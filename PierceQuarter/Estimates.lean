/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Global

/-!
# The two quantitative bounds in natural logarithms

Choose thresholds uniformly in the start and the location of the
interval. These are the quantitative theorems for the canonical orbit.
Solution.lean restates them for arbitrary runs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (exp log)

variable {M a : ℕ} {s c N L : ℝ}

theorem choose_M (hc : 0 < c) : ∃ M : ℕ, 4 ≤ (M:ℝ) ∧ 2 ≤ M*c := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 4 (2/c))
  exact ⟨M,(le_max_left _ _).trans hM.le,
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hM.le)⟩

theorem choose_large (hm : 4 ≤ (M:ℝ)) (X : ℝ) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → 1 < (a:ℝ) ∧
      Large M (log a) (log (log a)) ∧ X ≤ log (log a) := by
  let Y := max (10^9*(M:ℝ)) X
  obtain ⟨a₀,ha₀⟩ := exists_nat_gt (exp (exp Y))
  refine ⟨a₀,fun a ha => ?_⟩
  have he := ha₀.trans_le (Nat.cast_le.mpr ha)
  have hp : 0 < (a:ℝ) := (Real.exp_pos _).trans he
  have hv := (Real.lt_log_iff_exp_lt hp).mpr he
  have hn := (Real.exp_pos _).trans hv
  have hL := (Real.lt_log_iff_exp_lt hn).mpr hv
  exact ⟨(Real.log_pos_iff hp.le).mp hn,large_of hm hn ((le_max_left _ _).trans hL.le),
    (le_max_right _ _).trans hL.le⟩

theorem globalLoss_pos : 0 < globalLoss := by norm_num [globalLoss,loss]

theorem P_sharp :
    ∃ C : ℝ, 0 < C ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ b : ℕ, b < a →
      let L := log (log a)
      (P a b:ℝ) ≤ (a:ℝ)^((1:ℝ)/4) * exp (L^2/(2*log 2) + C*L*log L) := by
  obtain ⟨a₀,h₀⟩ := choose_large (M := 10) (by norm_num) 0
  refine ⟨globalLoss,globalLoss_pos,a₀,fun a ha b hb => ?_⟩
  obtain ⟨hp,h,_⟩ := h₀ a ha
  have ha' : 0 < (a:ℝ) := by linarith
  dsimp only
  rw [Real.rpow_def_of_pos ha',← Real.exp_add]
  convert global_exp h (Real.exp_log ha') hb using 2
  ring

theorem visits_sharp (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ (b : ℕ) (A : ℝ), 1 ≤ A → A ≤ a →
      let s := log A/log a
      let L := log (log a)
      c ≤ s → s ≤ 1-c →
      ((visits a b A).card:ℝ) ≤ (a:ℝ)^(s*(1-s)) * exp (L^2/(2*log (1/s)) + C*L*log L) := by
  obtain ⟨M,hm,hm'⟩ := choose_M hc
  obtain ⟨a₀,h₀⟩ := choose_large hm 0
  have ht : 0 < loss M := by
    have : 0 < (M:ℝ) := by linarith
    unfold loss
    positivity
  refine ⟨loss M,ht,a₀,fun a ha b A hA hA' => ?_⟩
  obtain ⟨hp,h,_⟩ := h₀ a ha
  have ha' : 0 < (a:ℝ) := by linarith
  intro s L hlo hhi
  have u : Interior M s := ⟨hm'.trans (mul_le_mul_of_nonneg_left hlo (by positivity)),
    hm'.trans (mul_le_mul_of_nonneg_left (by linarith : c ≤ 1-s) (by positivity))⟩
  have he := Real.exp_log ha'
  have hB := (locate h.npos he hA hA').2.2
  rw [Real.rpow_def_of_pos ha',← Real.exp_add]
  convert interval_exp (b := b) h u he hB using 2
  unfold s L
  ring

end PierceQuarter
