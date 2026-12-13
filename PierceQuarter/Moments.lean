/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Grades

/-!
# Pair reduction in a linear combination of rows

The window variables here are X=x/B and Y=y/C. The constraint
XY = 1 − X'/C holds at all positions except the last. In a linear
functional, multiplication by a column can be moved to the functional
using `acts`. We estimate the effect of removing one factor XY.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

section

variable {ι : Type}

variable {g : Gauge} {p : Profile g} {n : ℕ}

/-- A column of quotients is available at the final position too.
The division relation is needed only before that position. -/
structure Window (p : Profile g) (x y : Stream ι (n+1)) (C : ℝ) : Prop where
  lower : two (g.q-6) ≤ C
  left : ∀ i j, |x i j-1| * 2^(p.rate+5) ≤ 1
  right : ∀ i j, |y i j-1| * 2^(p.rate+5) ≤ 1
  link : ∀ (i : Fin n) j, x i.castSucc j * y i.castSucc j =
    1 - C⁻¹ * x i.succ j

namespace Window

variable {C : ℝ} {x y : Stream ι (n+1)} (w : Window p x y C)

private theorem tiny {u : ℝ} {a : ℕ} (h : |u-1| * 2^a ≤ 1) : |u| ≤ 2 := by
  have h1 := (le_mul_of_one_le_right (abs_nonneg (u-1)) (one_le_pow₀
    (by norm_num : (1:ℝ) ≤ 2) (n := a))).trans h
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

include w in
theorem xbound (i : Fin (n+1)) (j : ι) : |x i j| ≤ 2 := tiny (w.left i j)

include w in
theorem ybound (i : Fin (n+1)) (j : ι) : |y i j| ≤ 2 := tiny (w.right i j)

def middle (g : Gauge) (X Y : ι → ℝ) (b : ℕ × ℕ) : ι → ℝ :=
  fun i => (X i-1)^pos g b * (Y i-1)^neg g b

include w in
theorem small_middle {b : ℕ × ℕ} (hb : pure b) (i : ι) :
    |middle g (x 0) (y 0) b i| ≤ two (2*g.N-(wt g b:ℝ)) := by
  let r := (p.rate+5)*(pos g b+neg g b)
  have hu : |middle g (x 0) (y 0) b i| * 2^r ≤ 1 := by
    have hm := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (w.left 0 i) (pos g b))
      (pow_le_pow_left₀ (by positivity) (w.right 0 i) (neg g b))
      (by positivity) (by positivity)
    rw [one_pow,one_pow,one_mul] at hm
    refine le_trans (le_of_eq ?_) hm
    simp only [middle,r,abs_mul,abs_pow,mul_pow,Nat.mul_add,pow_add,pow_mul]
    ring
  refine le_trans (b := two (-(r:ℝ))) ?_ (two_mono ?_)
  · rw [two_neg,two_nat,← one_div,le_div_iff₀ (by positivity)]
    exact hu
  · have he : (wt g b:ℝ) ≤ (r:ℝ) + 2*g.N := by exact_mod_cast p.heights b hb
    linarith

variable {x' y' : Stream ι (n+1+1)}

theorem tail (h : Window p x' y' C) : Window p (Fin.tail x') (Fin.tail y') C :=
  ⟨h.lower,fun i => h.left i.succ,fun i => h.right i.succ,fun i => h.link i.succ⟩

end Window

end

section

variable {ι : Type}

variable {g : Gauge} {n : ℕ}

abbrev Form (ι : Type) := (ι → ℝ) →ₗ[ℝ] ℝ

def acts (L : Form ι) (U : ι → ℝ) : Form ι where
  toFun f := L (U*f)
  map_add' f h := by rw [mul_add,map_add]
  map_smul' a f := by rw [mul_smul_comm,map_smul,RingHom.id_apply]

@[simp] theorem acts_apply (L : Form ι) (U f : ι → ℝ) : acts L U f = L (U*f) := rfl

/-- An upper bound D on the norm dual to the supremum norm. -/
def Control (L : Form ι) (D : ℝ) : Prop :=
  ∀ (f : ι → ℝ) (r : ℝ), 0 ≤ r → (∀ i, |f i| ≤ r) → |L f| ≤ r * D

theorem Control.act {L : Form ι} {D E : ℝ} {U : ι → ℝ}
    (h : Control L D) (he : 0 ≤ E) (hu : ∀ i, |U i| ≤ E) :
    Control (acts L U) (E*D) := by
  intro f r hr hf
  rw [acts_apply,mul_left_comm,← mul_assoc]
  apply h _ _ (mul_nonneg he hr)
  intro i
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hu _) (hf _) (abs_nonneg _) he

namespace Profile
variable (p : Profile g)

/-- The normalised moments of grade strictly below S are at most A. -/
def Low (x y : Stream ι n) (S A : ℝ) (L : Form ι) : Prop :=
  ∀ e : Word n, p.level e < S → |L (power x y e)| ≤ two (p.mass e) * A

/-- The normalised moments of all grades are at most D. -/
def All (x y : Stream ι n) (D : ℝ) (L : Form ι) : Prop :=
  ∀ e : Word n, |L (power x y e)| ≤ two (p.mass e) * D

variable {p} {x y : Stream ι n} {D D' : ℝ} {L : Form ι}

theorem All.mono (h : p.All x y D L) (hd : D ≤ D') : p.All x y D' L :=
  fun e => (h e).trans (mul_le_mul_of_nonneg_left hd (two_nn _))

theorem simple (p : Profile g) (hx : ∀ i r, |x i r| ≤ 2) (hy : ∀ i r, |y i r| ≤ 2)
    (hd : 0 ≤ D) (h : Control L D) : p.All x y D L := by
  intro e
  refine (h _ (2^degree e) (by positivity) (power_bound (by norm_num) hx hy _)).trans ?_
  rw [← two_nat]
  exact mul_le_mul_of_nonneg_right (two_mono (p.mass_degree e)) hd

theorem All.times_X {x y : Stream ι (n+1)} (h : p.All x y D L) (hd : 0 ≤ D)
    (e : Word (n+1)) :
    |L (x 0 * power x y e)| ≤ two (p.mass e) * (two (g.q-10) * D) := by
  let u := (e 0).1
  let v := (e 0).2
  have he : Fin.cons (u,v) (Fin.tail e) = e := by
    simp [u,v]
  let e' := Fin.cons (u+1,v) (Fin.tail e)
  have h1 : x 0 * power x y e = power x y e' := by
    conv_lhs => rhs; rw [← he]
    unfold e'
    rw [power_cons,power_cons]
    ext i
    simp only [Pi.mul_apply,pairPow,pow_succ]
    ring
  rw [h1,← mul_assoc,← two_add]
  apply (h e').trans
  refine mul_le_mul_of_nonneg_right (two_mono ?_) hd
  have h2 := p.mass_more u v (Fin.tail e)
  rw [he] at h2
  exact h2

end Profile

end

section

variable {ι : Type}

variable {g : Gauge} {p : Profile g} {n : ℕ} {C : ℝ}

private theorem estimate {A B E F : ℝ} (hc : 1 ≤ C) (h : E ≤ C)
    (hb : 0 ≤ B) (ha : |A| ≤ B) (hf : |F| ≤ E*B) :
    |A - C⁻¹ * F| ≤ 4*B := by
  have cp : 0 < C := by linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < C⁻¹)]
  have hh : C⁻¹ * |F| ≤ B :=
    (inv_mul_le_iff₀ cp).mpr (hf.trans (mul_le_mul_of_nonneg_right h hb))
  linarith

theorem paired_estimate {x y : Stream ι (n+1+1)} (w : Window p x y C)
    (L : Form ι) (u v : ℕ) {D : ℝ} (hd : 0 ≤ D)
    (h : p.All (Fin.tail x) (Fin.tail y) D (acts L (pairPow (x 0) (y 0) (u,v)))) :
    p.All (Fin.tail x) (Fin.tail y) (4*D) (acts L (pairPow (x 0) (y 0) (u+1,v+1))) := by
  intro e
  let f := power (Fin.tail x) (Fin.tail y) e
  let U := pairPow (x 0) (y 0) (u,v)
  let F := acts L U
  have hx : pairPow (x 0) (y 0) (u+1,v+1) * f =
      U*f - C⁻¹ • (U*(Fin.tail x 0*f)) := by
    ext i
    have hi : x 0 i * y 0 i = 1 - C⁻¹ * Fin.tail x 0 i := w.link 0 i
    simp only [U,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      pairPow,pow_succ]
    linear_combination (x 0 i ^ u * y 0 i ^ v * f i) * hi
  have hh : 1 ≤ C := (le_two (by
      have hq : 6 ≤ g.q := by have := g.big; have := g.hq; omega
      exact sub_nonneg.mpr (by exact_mod_cast hq) :
      (0:ℝ) ≤ (g.q:ℝ)-6)).trans w.lower
  have hc : two (g.q-10) ≤ C := (two_mono (by linarith : (g.q:ℝ)-10 ≤ g.q-6)).trans w.lower
  have he := h.times_X hd e
  rw [mul_left_comm] at he
  rw [acts_apply,hx,map_sub,map_smul,smul_eq_mul,mul_left_comm (two _)]
  exact estimate hh hc (mul_nonneg (two_nn _) hd) (h e) he

namespace Profile

theorem mixed_factor (p : Profile g) (u v : ℕ) :
    4 * two (p.extra (u,v)) ≤ two (p.extra (u+1,v+1)) := by
  rw [show (4:ℝ) = two (2:ℕ) by rw [two_nat]; norm_num, ← two_add]
  apply two_mono
  unfold extra cost
  rw [g.cost_succ,Nat.mul_succ,Nat.cast_add]
  have hd : (2:ℝ) ≤ p.gap := by exact_mod_cast p.gap_ge
  norm_num only [Nat.cast_ofNat]
  linarith

end Profile

end

end PierceQuarter
