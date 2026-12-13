/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Order

/-!
# Monomial columns and the coefficients of centred products

A word of exponent pairs evaluates to a column on the row type ι.
The namespace `Site` handles the two-variable expansion at one position.
The leading coefficient has absolute value one. The estimates on all
other terms use the gap proved in Order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

variable {σ ι : Type} [Fintype σ]

abbrev Expo (σ : Type) := σ → ℕ × ℕ

def degree (e : Expo σ) := ∑ i, ((e i).1 + (e i).2)
def Gauge.wt (g : Gauge) (e : Expo σ) := ∑ i, (g.p*(e i).1 + g.q*(e i).2)

def power {R : Type} [CommMonoid R] (x y : σ → ι → R) (e : Expo σ) (j : ι) :=
  ∏ i, x i j ^ (e i).1 * y i j ^ (e i).2

def pureExp (e : Expo σ) := ∀ i, (e i).1 = 0 ∨ (e i).2 = 0

theorem power_mul {R : Type} [CommMonoid R] (x y : σ → ι → R)
    (e f : Expo σ) (j : ι) :
    power x y (e+f) j = power x y e j * power x y f j := by
  unfold power
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [pow_add,mul_mul_mul_comm]

theorem power_unit {R : Type} [CommMonoid R] [DecidableEq σ] (x y : σ → ι → R)
    (i : σ) (r s : ℕ) (j : ι) :
    power x y (Pi.single i (r,s)) j = x i j ^ r * y i j ^ s := by
  unfold power
  rw [prod_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne hbi]
  · simp

theorem power_bound {B : ℝ} {x y : σ → ι → ℝ}
    (hB : 0 ≤ B) (hx : ∀ i j, |x i j| ≤ B) (hy : ∀ i j, |y i j| ≤ B)
    (e : Expo σ) (j : ι) : |power x y e j| ≤ B^degree e := by
  unfold power degree
  rw [abs_prod, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_mul,abs_pow,abs_pow,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx i j) _)
    (pow_le_pow_left₀ (abs_nonneg _) (hy i j) _) (by positivity) (by positivity)

def binCoef (p e : ℕ × ℕ) : ℝ :=
  ((-1)^(e.1+p.1) * p.1.choose e.1) * ((-1)^(e.2+p.2) * p.2.choose e.2)

theorem abs_binCoef (p e : ℕ × ℕ) :
    |binCoef p e| = ((p.1.choose e.1 * p.2.choose e.2 : ℕ):ℝ) := by
  simp [binCoef,abs_mul,abs_pow]

theorem sub_product (p : ℕ × ℕ) (X Y : ℝ) :
    (X-1)^p.1 * (Y-1)^p.2 =
      ∑ e ∈ range (p.1+1) ×ˢ range (p.2+1), binCoef p e * (X^e.1*Y^e.2) := by
  rw [sub_pow,sub_pow,sum_product,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [binCoef,one_pow]
  ring

/-- The ordinary height exponent. -/
def wt (g : Gauge) (b : ℕ × ℕ) := g.p*b.1 + g.q*b.2

def pos (g : Gauge) (b : ℕ × ℕ) := b.1 + g.posEnd b.2
def neg (g : Gauge) (b : ℕ × ℕ) := b.2 + g.negEnd b.1

def cost (g : Gauge) (b : ℕ × ℕ) := g.cost b.1 b.2

def pure (b : ℕ × ℕ) := b.1 = 0 ∨ b.2 = 0

variable (g : Gauge) {b b' : ℕ × ℕ}

theorem sides (h : pure b) :
    (g.p*pos g b ≤ wt g b ∧ wt g b ≤ g.p*(pos g b + 1)) ∧
    (g.q*neg g b ≤ wt g b ∧ wt g b ≤ g.q*(neg g b + 1)) := by
  unfold wt pos neg
  rcases h with h|h
  · by_cases hb : b.2 = 0
    · simp [h,hb]
    have p := (g.pos_bounds b.2).1 (by omega)
    have q := (g.pos_bounds b.2).2
    simp only [h,mul_zero,zero_add,Gauge.negEnd_zero,add_zero]
    exact ⟨⟨p.le,q⟩,le_rfl,Nat.mul_le_mul_left _ (by omega)⟩
  · obtain ⟨p,q⟩ := g.neg_bounds b.1
    simp only [h,mul_zero,zero_add,Gauge.posEnd_zero,add_zero]
    exact ⟨⟨le_rfl,Nat.mul_le_mul_left _ (by omega)⟩,p,q.le⟩

theorem height (h : pure b) {r : ℕ} (hr : g.p*g.q ≤ (r+1)*g.N) (hr' : r < g.N) :
    wt g b ≤ (r+5)*(pos g b + neg g b) + 2*g.N := by
  have h1 : wt g b ≤ (r+1)*(pos g b + neg g b + 2) := by
    apply Nat.le_of_mul_le_mul_left _ g.pos
    have hp := Nat.mul_le_mul_left g.q (sides g h).1.2
    have hq := Nat.mul_le_mul_left g.p (sides g h).2.2
    have ht := Nat.mul_le_mul_right (pos g b + neg g b + 2) hr
    rw [← mul_assoc,mul_comm g.N (r+1)]
    refine le_trans ?_ ht
    rw [← g.sum]
    nlinarith
  nlinarith

def base (g : Gauge) := g.N^210
theorem base_pos : 1 ≤ base g := Nat.one_le_pow _ _ g.pos

theorem exp_sizes (hw : wt g b ≤ 2*g.N^200) :
    pos g b + 1 ≤ base g ∧ neg g b + 1 ≤ base g := by
  have hv : 2*g.N^200+1 ≤ base g := by
    have hb : 1 ≤ g.N^200 := Nat.one_le_pow _ _ g.pos
    have hn : 3 ≤ g.N^10 := (show 3 ≤ g.N by have := g.big; omega).trans
      (Nat.le_self_pow (by decide) _)
    rw [base,show 210 = 200+10 by decide,pow_add]
    nlinarith
  have h1 : g.p*pos g b ≤ wt g b := by
    unfold pos wt
    rw [Nat.mul_add]
    by_cases h : b.2 = 0
    · simp [h]
    exact Nat.add_le_add le_rfl ((g.pos_bounds _).1 (by omega)).le
  have h2 : g.q*neg g b ≤ wt g b := by
    unfold neg wt
    rw [Nat.mul_add,add_comm]
    exact Nat.add_le_add (g.neg_bounds _).1 le_rfl
  have := (Nat.le_mul_of_pos_left _ g.pp).trans h1
  have := (Nat.le_mul_of_pos_left _ g.qp).trans h2
  omega

namespace Site
variable {g : Gauge} {b j : ℕ × ℕ}

def expansion {g : Gauge} (b : ℕ × ℕ) :=
  range (pos g b + 1) ×ˢ range (neg g b + 1)

theorem main_term (hb : pure b) :
    b ∈ expansion (g := g) b ∧ |binCoef (pos g b,neg g b) b| = 1 := by
  rw [abs_binCoef]
  rcases hb with h|h <;> simp [expansion,pos,neg,h]

theorem term_cost (hb : pure b) (hj : j ∈ (expansion (g := g) b).erase b) :
    cost g j < cost g b := by
  obtain ⟨hne,h⟩ := mem_erase.mp hj
  simp only [expansion, mem_product, mem_range, Nat.lt_succ_iff] at h
  exact lt_of_not_ge fun hh => hne (Prod.ext_iff.mpr
    ((g.endpoint hb le_rfl le_rfl h.1 h.2).2 hh))

end Site

end PierceQuarter
