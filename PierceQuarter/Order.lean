/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination

/-!
# Ordering the powers at one position

For a pair (r,s), remove min(r,s) copies of xy. The remaining pure power
has signed exponent r−s. The `slot` orders these exponents by height with
the negative side first in a tie. Every nonleading term of the centred
product has smaller `cost`. The difference also pays for the two binomial
coefficients. These facts drive the inner induction in §4.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

/-- Heights in bits. The parameter M bounds the ratio of the two heights. -/
structure Gauge where
  N : ℕ
  p : ℕ
  q : ℕ
  M : ℕ
  big : 1000 ≤ N
  sum : p + q = N
  hp : 20 ≤ p
  hq : 20 ≤ q
  ratio : p ≤ M*q
  mp : 1 ≤ M

namespace Gauge
variable (g : Gauge)

theorem pos : 0 < g.N := by have := g.big; omega
theorem pp : 0 < g.p := by have := g.hp; omega
theorem qp : 0 < g.q := by have := g.hq; omega
theorem p3 : g.p ≤ 3*g.N := by have := g.sum; omega
theorem q3 : g.q ≤ 3*g.N := by have := g.sum; omega

/-- Endpoint on the negative side when the positive endpoint is added. -/
def negEnd (r : ℕ) := g.p*r / g.q

/-- Ties in the two heights are assigned to the negative endpoint first. -/
def posEnd (s : ℕ) := (g.q*s-1) / g.p

/-- Index of the residual pure power after cancelling all pairs xy, starting at zero. -/
def slot (r s : ℕ) := (r-s) + g.negEnd (r-s) + ((s-r) + g.posEnd (s-r))
/-- Secondary weight. A pair costs one and a step in the pure order costs two. -/
def cost (r s : ℕ) := 2 * g.slot r s + min r s

@[simp] theorem negEnd_zero : g.negEnd 0 = 0 := by simp [negEnd]
@[simp] theorem posEnd_zero : g.posEnd 0 = 0 := by simp [posEnd]

theorem negEnd_mono : Monotone g.negEnd := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem posEnd_mono : Monotone g.posEnd := by
  intro a b h
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _)

theorem neg_bounds (a : ℕ) :
    g.q * g.negEnd a ≤ g.p*a ∧ g.p*a < g.q*(g.negEnd a + 1) :=
  ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ g.qp⟩

theorem pos_bounds (a : ℕ) :
    (0 < a → g.p * g.posEnd a < g.q*a) ∧ g.q*a ≤ g.p*(g.posEnd a + 1) := by
  constructor
  · intro ha
    have hv := Nat.mul_pos g.qp ha
    exact (Nat.mul_div_le _ _).trans_lt (by omega)
  · have : g.q*a-1 < g.p*(g.posEnd a + 1) := Nat.lt_mul_div_succ _ g.pp
    omega

theorem cost_lower (r s : ℕ) : r+s ≤ 2*g.cost r s := by
  unfold cost slot
  omega

theorem cost_succ (r s : ℕ) : g.cost (r+1) (s+1) = g.cost r s + 1 := by
  simp only [cost,slot,Nat.add_sub_add_right]
  omega

theorem cost_left (r s : ℕ) : g.cost (r+1) s ≤ g.cost r s + (2*g.M+3) := by
  have h := g.posEnd_mono (show s-(r+1) ≤ s-r by omega)
  have h' : g.negEnd (r+1-s) ≤ g.negEnd (r-s)+g.M := by
    apply (g.negEnd_mono (show r+1-s ≤ r-s+1 by omega)).trans
    have h1 := (g.neg_bounds (r-s+1)).1
    have h2 := (g.neg_bounds (r-s)).2
    rw [Nat.mul_add, Nat.mul_one] at h1 h2
    by_contra! hh
    have h4 := Nat.mul_le_mul_left g.q (show g.negEnd (r-s)+1+g.M ≤ g.negEnd (r-s+1) by omega)
    nlinarith [g.ratio]
  unfold cost slot
  omega

theorem pos_neg {r s : ℕ} (hs : s ≤ g.negEnd r) (hr : 0 < r) : g.posEnd s < r := by
  rcases Nat.eq_zero_or_pos s with rfl|h
  · simpa using hr
  apply Nat.lt_of_mul_lt_mul_left
  exact ((g.pos_bounds s).1 h).trans_le
    ((Nat.mul_le_mul_left _ hs).trans (g.neg_bounds r).1)

theorem neg_pos {r s : ℕ} (hr : r ≤ g.posEnd s) (hs : 0 < s) : g.negEnd r < s := by
  apply Nat.lt_of_mul_lt_mul_left
  exact ((g.neg_bounds r).1.trans (Nat.mul_le_mul_left _ hr)).trans_lt
    ((g.pos_bounds s).1 hs)

variable {r s a b P Q : ℕ}

theorem cost_right_gap (ha : a ≤ r) (hb : b ≤ g.negEnd r) :
    (min a (r-a) + min b (g.negEnd r - b) + g.cost a b ≤ g.cost r 0) ∧
    (g.cost r 0 ≤ g.cost a b → a = r ∧ b = 0) := by
  simp only [cost,slot,Nat.sub_zero,Nat.zero_sub,posEnd_zero]
  rcases le_total b a with h|h
  · have h1 := g.negEnd_mono (show a-b ≤ r by omega)
    rw [Nat.sub_eq_zero_of_le h,g.posEnd_zero]
    omega
  · by_cases hr : r = 0
    · subst r; simp at ha hb; subst a; subst b; simp
    have h1 := g.pos_neg ((Nat.sub_le b a).trans hb) (by omega)
    rw [Nat.sub_eq_zero_of_le h, g.negEnd_zero]
    omega

theorem cost_left_gap (ha : a ≤ g.posEnd s) (hb : b ≤ s) :
    (min a (g.posEnd s-a) + min b (s-b) + g.cost a b ≤ g.cost 0 s) ∧
    (g.cost 0 s ≤ g.cost a b → a = 0 ∧ b = s) := by
  simp only [cost,slot,Nat.sub_zero,Nat.zero_sub,negEnd_zero]
  rcases le_total a b with h|h
  · have h1 := g.posEnd_mono (show b-a ≤ s by omega)
    rw [Nat.sub_eq_zero_of_le h,g.negEnd_zero]
    omega
  · by_cases hs : s = 0
    · subst s; simp at ha hb; subst a; subst b; simp
    have h1 := g.neg_pos ((Nat.sub_le a b).trans ha) (by omega)
    rw [Nat.sub_eq_zero_of_le h, g.posEnd_zero]
    omega

theorem endpoint (pure : r = 0 ∨ s = 0)
    (hp : P ≤ r + g.posEnd s) (hq : Q ≤ s + g.negEnd r)
    (ha : a ≤ P) (hb : b ≤ Q) :
    (min a (P-a) + min b (Q-b) + g.cost a b ≤ g.cost r s) ∧
    (g.cost r s ≤ g.cost a b → a = r ∧ b = s) := by
  rcases pure with rfl|rfl
  · simp only [negEnd_zero,add_zero,zero_add] at hp hq
    obtain ⟨h1,h2⟩ := g.cost_left_gap (ha.trans hp) (hb.trans hq)
    exact ⟨by omega,h2⟩
  · simp only [posEnd_zero,add_zero,zero_add] at hp hq
    obtain ⟨h1,h2⟩ := g.cost_right_gap (ha.trans hp) (hb.trans hq)
    exact ⟨by omega,h2⟩

theorem choose_le {R A d : ℕ} (hd : d ≤ A) (hA : A ≤ R) :
    Nat.choose A d ≤ R^(min d (A-d)) := by
  rcases le_total d (A-d) with h|h
  · rw [min_eq_left h]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hA _)
  rw [min_eq_right h,← Nat.choose_symm hd]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hA _)

theorem binom_le {R : ℕ} (hR : 1 ≤ R) (hP : P ≤ R) (hQ : Q ≤ R)
    (pure : r = 0 ∨ s = 0)
    (hp : P ≤ r + g.posEnd s) (hq : Q ≤ s + g.negEnd r)
    (ha : a ≤ P) (hb : b ≤ Q) :
    Nat.choose P a * Nat.choose Q b ≤ R^(g.cost r s-g.cost a b) := by
  refine (Nat.mul_le_mul (choose_le ha hP) (choose_le hb hQ)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right hR
  have h := (g.endpoint pure hp hq ha hb).1
  omega

end Gauge

end PierceQuarter
