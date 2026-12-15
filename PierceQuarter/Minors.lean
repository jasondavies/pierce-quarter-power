/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination

/-!
# Integer minors and triangular changes of columns

The determinant is evaluated on a fixed set of rows. Among nonzero
minors, minimise the sum of integer grades. Subtracting a lower-grade
combination from each column preserves that determinant. Integrality
therefore gives a lower bound of one for the corrected minor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset Submodule Module

namespace PierceQuarter

variable {ι J : Type}

theorem cast_det [Fintype J] [DecidableEq J] (M : Matrix J J ℤ) :
    (M.det : ℝ) = (Matrix.of fun i j => (M i j : ℝ)).det :=
  RingHom.map_det (Int.castRingHom ℝ) M

section
variable {F : Type} [Field F] [Fintype J]

/-- Coordinate evaluations span the full dual of an independent list. -/
theorem eval_span {f : J → ι → F} (hf : LinearIndependent F f) :
    span F (Set.range (fun i j => f j i)) = ⊤ := by
  classical
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro φ hφ
  have repr (v : J → F) : φ v = ∑ j, φ (Pi.single j 1) * v j := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1
    ext i
    simp [Pi.single_apply, mul_ite]
  have h0 : ∑ j, φ (Pi.single j 1) • f j = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← repr (fun j => f j i)]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (subset_span (Set.mem_range_self i))
  have hz := Fintype.linearIndependent_iff.mp hf _ h0
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro v
  rw [repr]
  simp [hz]

/-- Extract a square nonsingular evaluation matrix, even on an infinite set of rows. -/
theorem minor_of_li [DecidableEq J] {f : J → ι → F} (hf : LinearIndependent F f) :
    ∃ r : J → ι, (Matrix.of fun i j => f j (r i)).det ≠ 0 := by
  classical
  let g : ι → J → F := fun i j => f j i
  obtain ⟨κ,u,_,hu,hi⟩ := exists_linearIndependent' F g
  have := hi.finite
  let :=  Fintype.ofFinite κ
  have ht : span F (Set.range (g ∘ u)) = ⊤ := hu.trans (eval_span hf)
  have hc : Fintype.card J = Fintype.card κ := by
    have hm := finrank_span_eq_card hi
    rw [ht] at hm
    simpa using hm
  let e := Fintype.equivOfCardEq hc
  refine ⟨u ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  exact hi.comp e e.injective

theorem det_sum_pair [DecidableEq J] {R : Type} [CommRing R] (v w : J → J → R) :
    (Matrix.of (v+w)).det = ∑ s : Finset J, (Matrix.of (s.piecewise v w)).det :=
  (Matrix.detRowAlternating (n := J) (R := R)).toMultilinearMap.map_add_univ v w

theorem piecewise_det_card [DecidableEq J] {V : Submodule F (ι → F)}
    [Module.Finite F V] {v : J → ι → F} (hv : ∀ i, v i ∈ V)
    {s : Finset J} {r : J → ι} {w : J → J → F}
    (h : (Matrix.of (s.piecewise (fun i j => v i (r j)) w)).det ≠ 0) :
    s.card ≤ finrank F V := by
  classical
  have hind := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp
    (Subtype.val : ↥s → J) Subtype.val_injective
  have hli : LinearIndependent F (v ∘ (Subtype.val : ↥s → J)) := by
    let T : (ι → F) →ₗ[F] (J → F) := LinearMap.funLeft F F r
    apply LinearIndependent.of_comp T
    convert hind using 1
    ext i j
    simp [Finset.piecewise, i.property, T]
  simpa using (hli.codRestrict V (fun i => hv i)).fintype_card_le_finrank

end

variable {m D : ℕ} {Y Z : J → ι → ℝ} {d : J → ℕ}

def Lower (Y : J → ι → ℝ) (d : J → ℕ) (k : ℕ) :=
  span ℝ (Y '' {j | d j < k})

/-- On tuples up to the first nonzero grade, lower corrections preserve the value. -/
theorem preserve (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => ι → ℝ) ℝ)
    (h : ∀ j, Y j - Z j ∈ Lower Y d (d j))
    (hD : ∀ x : Fin m → J, (∑ i, d (x i)) < D → F (Y ∘ x) = 0)
    (S : Finset (Fin m)) (x : Fin m → J) (hx : (∑ i, d (x i)) ≤ D) :
    F (S.piecewise (Z ∘ x) (Y ∘ x)) = F (Y ∘ x) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    let t := S.piecewise (Z ∘ x) (Y ∘ x)
    let L := F.toLinearMap t i
    have hl : Lower Y d (d (x i)) ≤ LinearMap.ker L := by
      refine span_le.mpr ?_
      rintro _ ⟨j,hj,rfl⟩
      change d j < d (x i) at hj
      let y := Function.update x i j
      have hy : (∑ k, d (y k)) < D := by
        refine lt_of_lt_of_le (sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩) hx
        · intro k _
          by_cases hk : k = i
          · subst k; simpa [y] using hj.le
          · simp [y,hk]
        · simpa [y] using hj
      have he : Function.update t i (Y j) = S.piecewise (Z ∘ y) (Y ∘ y) := by
        ext k
        by_cases hk : k = i
        · subst k; simp [hi,y]
        · simp [t,y,hk,piecewise]
      apply LinearMap.mem_ker.mpr
      change F (Function.update t i (Y j)) = 0
      rw [he,ih y hy.le,hD y hy]
    have ha := LinearMap.mem_ker.mp (hl (h (x i)))
    rw [map_sub, sub_eq_zero] at ha
    have ht : L (Y (x i)) = F t := by
      have hh : Y (x i) = t i := by simp [t,hi]
      rw [hh,show L = F.toLinearMap t i from rfl, MultilinearMap.toLinearMap_apply,
        Function.update_eq_self]
    rw [piecewise_insert]
    exact ha.symm.trans (ht.trans (ih x hx))

theorem minimal (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => ι → ℝ) ℝ)
    (h : ∀ j, Y j - Z j ∈ Lower Y d (d j))
    {u : Fin m → J} (hu : F (Y ∘ u) ≠ 0) :
    ∃ x : Fin m → J, F (Y ∘ x) ≠ 0 ∧ F (Z ∘ x) = F (Y ∘ x) := by
  classical
  let P (v : ℕ) := ∃ x : Fin m → J, (∑ i, d (x i)) = v ∧ F (Y ∘ x) ≠ 0
  have hp : ∃ v, P v := ⟨_,u,rfl,hu⟩
  obtain ⟨x,hx,hn⟩ := Nat.find_spec hp
  refine ⟨x,hn,?_⟩
  have hr : ∀ y : Fin m → J, (∑ i, d (y i)) < Nat.find hp → F (Y ∘ y) = 0 :=
    fun y hy => by_contra fun hz => Nat.find_min hp hy ⟨y,rfl,hz⟩
  simpa using preserve F h hr univ x hx.le

def minor (r : Fin m → ι) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => ι → ℝ) ℝ :=
  (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap.compLinearMap
    (fun _ => LinearMap.funLeft ℝ ℝ r)

theorem minor_eq (r : Fin m → ι) (X : Fin m → ι → ℝ) :
    minor r X = (Matrix.of fun i j => X j (r i)).det := by
  rw [← Matrix.det_transpose]
  rfl

/-- Choose columns up to the full rank of their span. -/
theorem basis_columns [Fintype ι] (f : J → ι → ℝ) :
    ∃ a : Fin (finrank ℝ (span ℝ (Set.range f))) → J, LinearIndependent ℝ (f ∘ a) := by
  classical
  obtain ⟨κ,g,_,hh,hi⟩ := exists_linearIndependent' ℝ f
  have := hi.finite
  let := Fintype.ofFinite κ
  have hr := finrank_span_eq_card hi
  rw [hh] at hr
  let e : Fin (finrank ℝ (span ℝ (Set.range f))) ≃ κ :=
    Fintype.equivOfCardEq (by simp [hr])
  exact ⟨g ∘ e,hi.comp e e.injective⟩

abbrev Columns (ι : Type) := Submodule ℝ (ι → ℝ)

variable {κ : Type}

def project (V : Columns ι) (f : κ → ι) : Columns κ :=
  V.map (LinearMap.funLeft ℝ ℝ f)

def size [Fintype κ] (V : Columns ι) (f : κ → ι) : ℕ := finrank ℝ (project V f)

theorem size_le [Fintype κ] (V : Columns ι) (f : κ → ι) :
    size V f ≤ Fintype.card κ := by
  simpa [size] using (project V f).finrank_le

/-- Every finite restriction admits a full-rank minor of absolute value at least one
whose columns are bounded by B on the entire row type. -/
def Good (V : Columns ι) (B : ℝ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (f : κ → ι), ∃ (r : Fin (size V f) → κ)
    (Z : Fin (size V f) → ι → ℝ),
    (∀ j, Z j ∈ V) ∧ (∀ j i, |Z j i| ≤ B) ∧
    1 ≤ |(Matrix.of fun i j => Z j (f (r i))).det|

theorem good_of_lower {Y : J → ι → ℝ} {d : J → ℕ} {B : ℝ}
    (hint : ∀ j i, ∃ v : ℤ, Y j i = (v:ℝ))
    (h : ∀ j, ∃ z, Y j-z ∈ Lower Y d (d j) ∧ ∀ i, |z i| ≤ B) :
    Good (span ℝ (Set.range Y)) B := by
  classical
  intro κ _ f
  let U := span ℝ (Set.range Y)
  let S := fun j => Y j ∘ f
  have he : size U f = finrank ℝ (span ℝ (Set.range S)) := by
    rw [size,project]
    unfold U
    rw [map_span,← Set.range_comp]
    rfl
  obtain ⟨a,ha⟩ := basis_columns S
  obtain ⟨r,hr⟩ := minor_of_li ha
  choose Z hz hs using h
  have hZ (j) : Z j ∈ U := by
    have hu : Lower Y d (d j) ≤ U := span_mono (Set.image_subset_range _ _)
    have hY : Y j ∈ U := subset_span (Set.mem_range_self j)
    exact (sub_mem_iff_right _ hY).mp (hu (hz j))
  let R := f ∘ r
  have hm : minor R (Y ∘ a) ≠ 0 := by rw [minor_eq]; exact hr
  obtain ⟨z,hz',ht⟩ := minimal (minor R) hz hm
  change ∃ (r : Fin (size U f) → κ) (Z : Fin (size U f) → ι → ℝ), _
  rw [he]
  refine ⟨r,Z ∘ z,fun j => hZ _,fun j => hs _,?_⟩
  have hh : 1 ≤ |minor R (Z ∘ z)| := by
    rw [ht,minor_eq]
    rw [minor_eq] at hz'
    choose X hx using hint
    let M := Matrix.of fun i j => X (z j) (R i)
    have hc : (M.det:ℝ) = (Matrix.of fun i j => (Y ∘ z) j (R i)).det := by
      rw [cast_det]
      simp [M,hx]
    have hn : M.det ≠ 0 := fun h => hz' (by rw [← hc,h,Int.cast_zero])
    rw [← hc]
    exact_mod_cast Int.one_le_abs hn
  rwa [minor_eq] at hh

end PierceQuarter
