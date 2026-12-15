/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import PierceQuarter.Grades

/-!
# Counting signed powers with geometric weights

At each position encode the pure power by a side and a nonnegative
exponent. The allowed degrees shrink geometrically. Summing their
logarithms gives a triangular sum, the source of the leading constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

open Real (exp log)

variable {g : Gauge} {n : ℕ}

abbrev Codes (g : Gauge) (p : Profile g) (n : ℕ) :=
  (i : Fin (n+1)) → Bool × Fin (⌊g.M*p.step^(n-i.val)⌋₊ + 1)

def word {p : Profile g} (f : Codes g p n) : Word (n+1) := fun i =>
  if (f i).1 then ((f i).2.val,0) else (0,(f i).2.val)

/-- Upper bound for the natural logarithm of the number of codes. -/
def logCount (M : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  (n+1)*log (4*M) + n*(n+1)*log z/2

private theorem sum_weights (n : ℕ) :
    ∑ i : Fin (n+1), ((n-i.val:ℕ):ℝ) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub,ih]
    push_cast
    ring

theorem codes_card (p : Profile g) (n : ℕ) :
    (Fintype.card (Codes g p n) : ℝ) ≤ exp (logCount g.M p.step n) := by
  have he : logCount g.M p.step n =
      ∑ i : Fin (n+1), (log (4*g.M)+(↑(n-i.val:ℕ):ℝ)*log p.step) := by
    rw [sum_add_distrib,← sum_mul,sum_weights,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold logCount
    push_cast
    ring
  rw [he,Real.exp_sum,Fintype.card_pi,Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  have hm : (1:ℝ) ≤ g.M := by exact_mod_cast g.mp
  have hz := p.step_pos
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Real.exp_add,
    Real.exp_log (by positivity),Real.exp_natCast_mul,Real.exp_log hz]
  push_cast
  have hw : (1:ℝ) ≤ g.M*p.step^(n-i.val) := one_le_mul_of_one_le_of_one_le hm
    (one_le_pow₀ p.step_one)
  linarith [Nat.floor_le (by linarith : 0 ≤ (g.M:ℝ)*p.step^(n-i.val))]

theorem Profile.entry_degree {p : Profile g} {e : Word (n+1)}
    (h : p.level e ≤ g.p*p.step^n) (i : Fin (n+1)) :
    (e i).1+(e i).2 ≤ ⌊g.M*p.step^(n-i.val)⌋₊ := by
  have hv : g.p*((e i).1+(e i).2) ≤ g.M*p.price (e i) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (p.price_base _))
    rw [wt,mul_add,mul_add g.M,← mul_assoc g.M,← mul_assoc g.M]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ g.mp))
      (Nat.mul_le_mul_right _ g.ratio)
  have hg : (0:ℝ) < g.p := by exact_mod_cast g.pp
  have hp := p.step_pos
  have hw : (g.p:ℝ) * ↑((e i).1+(e i).2) ≤ g.M*p.price (e i) := by exact_mod_cast hv
  apply Nat.le_floor
  apply le_of_mul_le_mul_left _ (show 0 < p.step^i.val * g.p by positivity)
  calc
    _ ≤ p.step^i.val * (g.M*p.price (e i)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = g.M * (p.step^i.val * p.price (e i)) := by ring
    _ ≤ g.M * (g.p*p.step^n) :=
      mul_le_mul_of_nonneg_left ((p.level_entry e i).trans h) (Nat.cast_nonneg _)
    _ = _ := by
      have hpow : p.step^i.val*p.step^(n-i.val) = p.step^n := by
        rw [← pow_add,Nat.add_sub_of_le (by omega)]
      rw [← hpow]
      ring

theorem Profile.encode {p : Profile g} {e : Word (n+1)} (hu : pureExp e)
    (h : p.level e ≤ g.p*p.step^n) : ∃ f : Codes g p n, word f = e := by
  refine ⟨fun i => (decide ((e i).2=0),⟨_,Nat.lt_succ_of_le (Profile.entry_degree h i)⟩),?_⟩
  funext i
  rcases hu i with hh|hh
  · by_cases ht : (e i).2 = 0
    · apply Prod.ext <;> simp [word,ht]
    · apply Prod.ext <;> simp [word,hh,ht]
  · apply Prod.ext <;> simp [word,hh]

end PierceQuarter
