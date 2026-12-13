/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import PierceQuarter.Minors
public import PierceQuarter.Dual

/-!
# Bounded representatives and full-rank minors

The norm on columns is the supremum norm. A norming functional on the
quotient bounds the distance to the lower-grade subspace. We then take
an approximate minimiser and apply the minimum-grade minor argument.
The resulting bound holds on the entire row type for every restriction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset Submodule Module

namespace PierceQuarter

section

variable {ι : Type}

theorem small_rep [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (y : ι → ℝ) {D : ℝ} (hd : 0 < D)
    (h : ∀ L : Form ι, Control L 1 → (∀ x ∈ V, L x = 0) → |L y| ≤ D) :
    ∃ z, y-z ∈ V ∧ ∀ i, |z i| ≤ 2*D := by
  obtain ⟨u,hu,he⟩ := exists_dual_vector'' ℝ (V.mkQ y)
  let L := u.toLinearMap.comp V.mkQ
  have hl : Control L 1 := by
    intro f r hr hf
    change |u (V.mkQ f)| ≤ _
    rw [← Real.norm_eq_abs,mul_one]
    have hv : ‖f‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by
      rw [Real.norm_eq_abs]
      exact hf i)
    refine (u.le_opNorm _).trans ?_
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
      (by rw [one_mul]; exact (Submodule.Quotient.norm_mk_le V f).trans hv)
  have hv : ∀ x ∈ V, L x = 0 := by
    intro x hx
    have hx' : V.mkQ x = 0 := Submodule.Quotient.mk_eq_zero V |>.mpr hx
    change u (V.mkQ x) = 0
    rw [hx',map_zero]
  have hn : ‖V.mkQ y‖ ≤ D := by
    have h1 := h L hl hv
    change |u (V.mkQ y)| ≤ D at h1
    rw [he] at h1
    simpa using h1
  obtain ⟨z,hz,hz'⟩ := Submodule.Quotient.norm_mk_lt (V.mkQ y) hd
  refine ⟨z,(Submodule.Quotient.eq V).mp hz.symm,fun i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm z i).trans (by linarith)

end

section

variable {ι : Type}

variable {g : Gauge} {n : ℕ}

/-- Separate positive rescalings of the monomial columns recover integer columns. -/
def Scaled (g : Gauge) (x y : Stream ι n) : Prop :=
  ∀ e : Word n, ∃ t : ℝ, 0 < t ∧ t ≤ 2^g.wt e ∧
    ∀ i, ∃ v : ℤ, t * power x y e i = (v:ℝ)

namespace Profile
variable (p : Profile g)

def space (x y : Stream ι n) (S : ℝ) : Columns ι :=
  span ℝ (power x y '' {e | p.level e ≤ S})

def before (x y : Stream ι n) (S : ℝ) : Columns ι :=
  span ℝ (power x y '' {e | p.level e < S})

abbrev Allow (n : ℕ) (S : ℝ) := {e : Word n // p.level e ≤ S}

/-- Integer grade for the minimum-minor argument. Rounding costs at most one bit
before multiplying by the geometric ratio. -/
def order (e : Word n) := ⌊p.level e⌋₊

def bound (g : Gauge) (n : ℕ) := (4*n+3)*g.N + 1

variable {p} {x y : Stream ι (n+1)} {C S : ℝ}

theorem representative [Fintype ι] (w : Window p x y C) (hn : n ≤ 100*p.l)
    (e : Word (n+1)) (hs : p.level e ≤ (g.N:ℝ)^20) (ht : p.level e ≤ g.p*p.step^n)
    {t : ℝ} (hp : 0 < t) (hb : t ≤ 2^g.wt e) :
    ∃ z, t • power x y e - z ∈ p.before x y (p.order e) ∧
      ∀ i, |z i| ≤ 2^bound g n := by
  have he := Nat.floor_le (p.level_nn e)
  let D := (4*(n:ℝ)+3)*g.N
  suffices hh : ∀ L : Form ι, Control L 1 → (∀ u ∈ p.before x y (p.order e), L u = 0) →
      |L (t • power x y e)| ≤ two D by
    obtain ⟨z,hz,hb⟩ := small_rep _ _ (two_pos D) hh
    refine ⟨z,hz,fun i => (hb i).trans ?_⟩
    rw [← two_nat,← two_one,← two_add]
    apply two_mono
    unfold D bound
    push_cast
    linarith
  intro L hL hvan
  have hl : p.Low x y (p.order e) 0 L := by
    intro f hf
    rw [hvan _ (subset_span ⟨f,hf,rfl⟩),abs_zero,mul_zero]
  have h := dual w hn (Nat.cast_nonneg _) (he.trans hs) (he.trans ht) le_rfl
    zero_le_one L hL hl e
  rw [allowance,mul_zero,zero_add,mul_one,← two_add] at h
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hp]
  refine (mul_le_mul hb h (abs_nonneg _) (by positivity)).trans ?_
  rw [← two_nat,← two_add]
  apply two_mono
  have h1 := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (p.level e)).le p.step_pos.le
  unfold mass loss D
  linarith [p.fast]

end Profile

end

section

variable {ι : Type}

variable {g : Gauge} {n : ℕ}
namespace Profile
variable {p : Profile g} {x y : Stream ι n} {S : ℝ}

theorem mem_space {e : Word n} (h : p.level e ≤ S) :
    power x y e ∈ p.space x y S := subset_span ⟨e,h,rfl⟩

theorem space_mono {T : ℝ} (h : S ≤ T) : p.space x y S ≤ p.space x y T := by
  apply span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  exact mem_space (le_trans he h)

theorem constant (p : Profile g) (x y : Stream ι n) (h : 0 ≤ S) :
    (1 : ι → ℝ) ∈ p.space x y S := by
  have hh : (1 : ι → ℝ) = power x y 0 := by ext; simp [power]
  rw [hh]
  exact mem_space (by simpa [level] using h)

theorem scaled_span (t : Word n → ℝ) (ht : ∀ e, 0 < t e) :
    p.space x y S = span ℝ (Set.range (fun e : p.Allow n S => t e • power x y e)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    have h1 : t e • power x y e ∈ span ℝ (Set.range
        (fun e : p.Allow n S => t e • power x y e)) := subset_span ⟨⟨e,he⟩,rfl⟩
    have hh := smul_mem _ (t e)⁻¹ h1
    rwa [inv_smul_smul₀ (ht e).ne'] at hh
  · apply span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact smul_mem _ _ (mem_space e.property)

theorem well_conditioned [Fintype ι] {u v : Stream ι (n+1)} {C : ℝ}
    (w : Window p u v C) (hn : n ≤ 100*p.l)
    (hs : S ≤ (g.N:ℝ)^20) (ht : S ≤ g.p*p.step^n) (hq : Scaled g u v) :
    Good (p.space u v S) (2^bound g n) := by
  choose t hp hb hi using hq
  rw [scaled_span t hp]
  let Y := fun e : p.Allow (n+1) S => t e • power u v e
  let d := fun e : p.Allow (n+1) S => p.order e.val
  intro κ _ f0
  refine good_of_lower (Y := Y) (d := d) (fun e i => hi e.val i) ?_ f0
  intro e
  obtain ⟨z,hz,hz'⟩ := representative w hn e.val (e.property.trans hs) (e.property.trans ht)
    (hp e) (hb e)
  refine ⟨z,?_,hz'⟩
  suffices p.before u v (p.order e.val) ≤ Lower Y d (d e) from this hz
  apply span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  change p.level f < (p.order e.val:ℝ) at hf
  have h1 : p.level f ≤ S := hf.le.trans ((Nat.floor_le (p.level_nn e.val)).trans e.property)
  have h2 : p.order f < p.order e.val :=
    by exact_mod_cast (Nat.floor_le (p.level_nn f)).trans_lt hf
  have hm : t f • power u v f ∈ Lower Y d (d e) := subset_span ⟨⟨f,h1⟩,h2,rfl⟩
  have h := smul_mem _ (t f)⁻¹ hm
  rwa [inv_smul_smul₀ (hp f).ne'] at h

end Profile

end

end PierceQuarter
