/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import PierceQuarter.Minors

/-!
# A rank estimate from two diagonal blocks

Expansion by multilinearity bounds the rank loss in passing from a
block diagonal matrix with large determinant to a nearby matrix. Apply
this to columns from two restrictions after weighting one group and
rescaling the evaluations. The entries are controlled on both groups.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset Submodule Module

namespace PierceQuarter

section

variable {J : Type}

variable [Fintype J] [DecidableEq J] {K E : ℕ}

theorem scaled_det (M : Matrix J J ℝ) (w : J → ℕ)
    (h : ∀ i j, |M i j| * 2^w i ≤ 2^K) (hm : Fintype.card J ≤ 2^K) :
    2^(∑ i, w i) * |M.det| ≤ 2^(2*K*Fintype.card J) := by
  let v (i : J) := (2:ℝ)^w i
  have hb : ∀ i j, |v i * M i j| ≤ 2^K := by
    intro i j
    rw [abs_mul,abs_of_pos (show 0 < v i by dsimp [v]; positivity),mul_comm]
    exact h _ _
  have ht := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := Matrix.of fun i j => v i * M i j) hb
  have hp : (∏ i, v i) = 2^(∑ i, w i) := prod_pow_eq_pow_sum _ _ _
  rw [AbsoluteValue.abs_apply,nsmul_eq_mul,Matrix.det_mul_column,hp,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^(∑ i, w i))] at ht
  refine ht.trans ?_
  have hf : ((Fintype.card J).factorial:ℝ) ≤ (2^K:ℝ)^(Fintype.card J) :=
    by exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hm _)
  rw [_root_.two_mul K,add_mul,pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

theorem mixed_det {V : Columns J} {A B : J → J → ℝ}
    (hv : ∀ i, A i ∈ V) (ha : ∀ i j, |A i j| ≤ 2^K)
    (hb : ∀ i j, |B i j| * 2^E ≤ 2^K) (hm : Fintype.card J ≤ 2^K) (s : Finset J) :
    2^(E*Fintype.card J) * |(Matrix.of (s.piecewise A B)).det| ≤
      2^(2*K*Fintype.card J + E*finrank ℝ V) := by
  by_cases h : (Matrix.of (s.piecewise A B)).det = 0
  · rw [h,abs_zero,mul_zero]
    positivity
  have hr := piecewise_det_card (r := id) hv (s := s) (w := B) h
  let w (i : J) : ℕ := if i ∈ s then 0 else E
  have hw : ∑ i, w i + E*s.card = E*Fintype.card J := by
    have hh : ∑ i, (if i ∈ s then E else 0) = E*s.card := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_comm]
    rw [← hh,← sum_add_distrib]
    simp only [w,ite_add_ite,zero_add,add_zero,ite_self,sum_const,
      smul_eq_mul,card_univ,mul_comm]
  have hs : ∀ i j, |(Matrix.of (s.piecewise A B)) i j| * 2^w i ≤ 2^K := by
    intro i j
    by_cases hi : i ∈ s
    · simpa [w,Finset.piecewise,hi] using ha i j
    · simpa [w,Finset.piecewise,hi] using hb i j
  have hd := scaled_det _ w hs hm
  rw [← hw,pow_add,mul_right_comm,pow_add]
  exact mul_le_mul hd (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left E hr))
    (by positivity) (by positivity)

def attenuation (l K : ℕ) := (l+1)*(2*K+1)

theorem approx_rank {V : Columns J} {A : J → J → ℝ} {D : Matrix J J ℝ}
    (hv : ∀ i, A i ∈ V) (ha : ∀ i j, |A i j| ≤ 2^K)
    {l : ℕ} (hb : ∀ i j, |D i j-A i j| * 2^attenuation l K ≤ 2^K)
    (hm : Fintype.card J ≤ 2^K) (hd : 1 ≤ |D.det|) :
    l*Fintype.card J ≤ (l+1)*finrank ℝ V := by
  let B i j := D i j-A i j
  have hsum : Matrix.of (A+B) = D := by ext i j; simp [B]
  let E := attenuation l K
  let m := Fintype.card J
  let r := finrank ℝ V
  have h1 : (2:ℝ)^(E*m) ≤ 2^((2*K+1)*m + E*r) := by
    refine (le_mul_of_one_le_right (by positivity) hd).trans ?_
    rw [← hsum,det_sum_pair]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (fun s _ => mixed_det (B := B) hv ha hb hm s)).trans ?_
    rw [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_add]
    apply le_of_eq
    congr 1
    unfold E m r
    ring
  have h2 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h1
  change l*m ≤ (l+1)*r
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*K+1 by omega)
  dsimp [E,attenuation] at h2
  nlinarith

end

section

variable {J : Type}

variable {α β κ : Type} {l K : ℕ}

def weighted (u : α → κ) (v : β → κ) (P : κ → ℝ) : (κ → ℝ) →ₗ[ℝ] (α ⊕ β → ℝ) where
  toFun f := Sum.elim (fun i => f (u i)) (fun j => f (v j) / P (v j))
  map_add' f g := by ext i; cases i <;> simp [add_div]
  map_smul' c f := by ext i; cases i <;> simp [mul_div_assoc]

@[simp] theorem weighted_left (u : α → κ) (v : β → κ) (P f : κ → ℝ) (i : α) :
    weighted u v P f (Sum.inl i) = f (u i) := rfl

@[simp] theorem weighted_right (u : α → κ) (v : β → κ) (P f : κ → ℝ) (j : β) :
    weighted u v P f (Sum.inr j) = f (v j) / P (v j) := rfl

variable [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq β]

theorem block_rank {W : Columns κ} {P : κ → ℝ}
    {u : α → κ} {v : β → κ} {Y : α → κ → ℝ} {Z : β → κ → ℝ}
    (hy : ∀ i, Y i ∈ W) (hz : ∀ j, P*Z j ∈ W)
    (hY : ∀ i j, |Y i j| ≤ 2^K) (hZ : ∀ i j, |Z i j| ≤ 2^K)
    (h1 : 1 ≤ |(Matrix.of fun i j => Y j (u i)).det|)
    (h2 : 1 ≤ |(Matrix.of fun i j => Z j (v i)).det|)
    (hp : ∀ i, |P (u i)| * 2^attenuation l K ≤ 1)
    (hq : ∀ j, 2^attenuation l K ≤ |P (v j)|)
    (hm : Fintype.card α + Fintype.card β ≤ 2^K) :
    l*(Fintype.card α+Fintype.card β) ≤ (l+1)*finrank ℝ W := by
  let L := weighted u v P
  let A := L ∘ (Sum.elim Y (fun j => P * Z j))
  let D : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks
    (Matrix.of fun i j => Y i (u j)) 0 0 (Matrix.of fun i j => Z i (v j))
  have hd : 1 ≤ |D.det| := by
    rw [Matrix.det_fromBlocks_zero₂₁,abs_mul,← Matrix.det_transpose,
      ← Matrix.det_transpose (Matrix.of fun i j => Z i (v j))]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hv : ∀ i, A i ∈ W.map L := by
    rintro (i|j)
    · exact mem_map_of_mem (hy i)
    · exact mem_map_of_mem (hz j)
  have hpos (j : β) : 0 < |P (v j)| := lt_of_lt_of_le (by positivity) (hq j)
  have he (i : α) (j : β) : |Y i (v j) / P (v j)| * 2^attenuation l K ≤ 2^K := by
    rw [abs_div,div_mul_eq_mul_div,div_le_iff₀ (hpos j)]
    exact mul_le_mul (hY _ _) (hq _) (by positivity) (by positivity)
  have hf (i : β) (j : α) : |P (u j) * Z i (u j)| * 2^attenuation l K ≤ 2^K := by
    rw [abs_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (hp j) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hZ i (u j))
  have drop {x : ℝ} (h : |x| * 2^attenuation l K ≤ 2^K) : |x| ≤ 2^K :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans h
  have hne (j : β) : P (v j) ≠ 0 := abs_pos.mp (hpos j)
  have ha : ∀ i j, |A i j| ≤ 2^K := by
    rintro (i|i) (j|j)
    · exact hY i (u j)
    · exact drop (he i j)
    · exact drop (hf i j)
    · simpa [A,L,hne,mul_div_cancel_left₀] using hZ i (v j)
  have hb : ∀ i j, |D i j - A i j| * 2^attenuation l K ≤ 2^K := by
    rintro (i|i) (j|j)
    · simp [D,A,L]
    · simpa [D,A,L] using he i j
    · simpa [D,A,L] using hf i j
    · simp [D,A,L,hne,mul_div_cancel_left₀]
  rw [← Fintype.card_sum] at hm ⊢
  have hr : finrank ℝ (W.map L) ≤ finrank ℝ W := finrank_map_le _ _
  have hm' := approx_rank (J := α ⊕ β) (V := W.map L) (A := A) (D := D)
    (K := K) (l := l) hv ha hb hm hd
  exact le_trans hm' (Nat.mul_le_mul_left (l+1) hr)

end

section

variable {ι : Type}

def rows (V : Columns ι) (s : Finset ι) : ℕ := size V (Subtype.val : s → ι)

theorem rows_le (V : Columns ι) (s : Finset ι) : rows V s ≤ s.card := by
  simpa [rows] using size_le V (Subtype.val : s → ι)

theorem rows_le_finrank [Fintype ι] (V : Columns ι) (s : Finset ι) :
    rows V s ≤ finrank ℝ V := finrank_map_le _ _

theorem rows_one {V : Columns ι} {s : Finset ι} (hs : s.Nonempty) (h1 : 1 ∈ V) :
    1 ≤ rows V s := by
  obtain ⟨i,hi⟩ := hs
  let W := project V (Subtype.val : s → ι)
  have hw : (1 : s → ℝ) ∈ W := mem_map_of_mem (f :=
    LinearMap.funLeft ℝ ℝ (Subtype.val : s → ι)) h1
  have hn : W ≠ ⊥ := by
    intro h
    rw [h,mem_bot] at hw
    have h0 := congrFun hw ⟨i,hi⟩
    exact one_ne_zero h0
  exact Submodule.one_le_finrank_iff.mpr hn

variable {l K : ℕ} {u v s : Finset ι} {V W : Columns ι}

theorem project_mem {f : ι → ℝ} (h : f ∈ V) (s : Finset ι) :
    (fun i : s => f i) ∈ project V (Subtype.val : s → ι) :=
  mem_map_of_mem (f := LinearMap.funLeft ℝ ℝ (Subtype.val : s → ι)) h

theorem combine (hgood : Good V (2^K)) (hsub : V ≤ W) (hu : u ⊆ s) (hv : v ⊆ s)
    (hm : u.card+v.card ≤ 2^K) {P : ι → ℝ}
    (hmul : ∀ f ∈ V, P*f ∈ W)
    (hp : ∀ i ∈ u, |P i| * 2^attenuation l K ≤ 1)
    (hq : ∀ j ∈ v, 2^attenuation l K ≤ |P j|) :
    l*(rows V u + rows V v) ≤ (l+1)*rows W s := by
  obtain ⟨a,Y,hy,hY,h1⟩ := hgood (Subtype.val : u → ι)
  obtain ⟨b,Z,hz,hZ,h2⟩ := hgood (Subtype.val : v → ι)
  let r : Fin (rows V u) → s := fun i => ⟨a i,hu (a i).property⟩
  let t : Fin (rows V v) → s := fun i => ⟨b i,hv (b i).property⟩
  have hcard : Fintype.card (Fin (rows V u)) + Fintype.card (Fin (rows V v)) ≤ 2^K := by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact (Nat.add_le_add (rows_le V u) (rows_le V v)).trans hm
  have ht := block_rank (W := project W (Subtype.val : s → ι)) (P := fun i : s => P i)
    (u := r) (v := t) (Y := fun j (i : s) => Y j i) (Z := fun j (i : s) => Z j i)
    (K := K) (l := l)
    (fun j => project_mem (hsub (hy j)) s) (fun j => project_mem (hmul _ (hz j)) s)
    (fun j i => hY j i) (fun j i => hZ j i) h1 h2
    (fun i => hp _ (a i).property) (fun j => hq _ (b j).property) hcard
  rw [← Fintype.card_fin (rows V u),← Fintype.card_fin (rows V v)]
  exact ht

end

end PierceQuarter
