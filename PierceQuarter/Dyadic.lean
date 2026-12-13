/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Cells

/-!
# The two elementary end estimates and the dyadic covering

Count positive remainders by their distinct values or their distinct
quotients. Each positive term lies in a dyadic interval indexed by
its binary logarithm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

variable {a b : ℕ} {A : ℝ}

private theorem card_by_values {s : Finset ℕ} {f : ℕ → ℕ} {R : ℝ} (hr : 0 ≤ R)
    (hinj : Set.InjOn f s) (h : ∀ i ∈ s, 0 < f i ∧ (f i:ℝ) ≤ R) :
    (s.card:ℝ) ≤ R := by
  have hc : s.card ≤ (Icc 1 ⌊R⌋₊).card := by
    apply card_le_card_of_injOn f _ hinj
    intro i hi
    exact mem_Icc.mpr ⟨(h i hi).1,Nat.le_floor (h i hi).2⟩
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hr)

theorem small_values (hA : 0 < A) : ((visits a b A).card:ℝ) ≤ 2*A := by
  apply card_by_values (f := orb a b) (by positivity)
  · intro i hi j hj
    exact orb_inj (mem_visits.mp hi).1 (mem_visits.mp hj).1
  · intro i hi
    have hh := mem_visits.mp hi
    exact ⟨orb_pos_of_lt hh.1,hh.2.2.le⟩

theorem small_quotients (hb : b < a) (hA : 0 < A) :
    ((visits a b A).card:ℝ) ≤ (a:ℝ)/A := by
  apply card_by_values (f := qq a b) (by positivity)
  · intro i hi j hj he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact ((qq_strictMono hh (mem_visits.mp hj).1).ne he).elim
    · exact hh
    · exact ((qq_strictMono hh (mem_visits.mp hi).1).ne he.symm).elim
  · intro i hi
    obtain ⟨hi,hx,_⟩ := mem_visits.mp hi
    refine ⟨qq_pos hb hi,(le_div_iff₀ hA).mpr ?_⟩
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast (quot_bounds hi).1

theorem dyadic_sum (hb : b < a) {R : ℝ}
    (h : ∀ A : ℝ, 1 ≤ A → A ≤ a → ((visits a b A).card:ℝ) ≤ R) :
    (P a b:ℝ) ≤ ((Nat.log 2 a:ℝ)+1)*R := by
  let K := Nat.log 2 a + 1
  let t (i : ℕ) := visits a b ((2:ℝ)^i)
  have ha : a ≠ 0 := by omega
  have hu : range (P a b) ⊆ (range K).biUnion t := by
    intro j hj
    have hj' := mem_range.mp hj
    let i := Nat.log 2 (orb a b j)
    have hi : i ≤ Nat.log 2 a := Nat.log_mono_right ((orb_le a b j).trans hb.le)
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),mem_visits.mpr ⟨hj',?_,?_⟩⟩
    · exact_mod_cast Nat.pow_log_le_self 2 (orb_ne_zero_of_lt hj')
    · rw [← pow_succ']
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (orb a b j)
  have hc := (card_le_card hu).trans card_biUnion_le
  rw [card_range] at hc
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_sum]
  have hh : ∑ _i ∈ range K, R = ((Nat.log 2 a:ℝ)+1)*R := by simp [K]
  rw [← hh]
  apply sum_le_sum
  intro i hi
  apply h _ (one_le_pow₀ (by norm_num))
  have he : i ≤ Nat.log 2 a := Nat.le_of_lt_succ (mem_range.mp hi)
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (Nat.pow_log_le_self 2 ha)

end PierceQuarter
