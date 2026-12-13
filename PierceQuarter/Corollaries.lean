/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Estimates

/-!
# Power bounds uniform in the starting value and the interval

The error in the exponent is smaller than any fixed multiple of log a.
Use the elementary estimates near the two ends and absorb finitely many
small dividends into constants uniform in the starting value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (log exp)
variable {M a b : ℕ} {N L K d ε s A : ℝ}

private theorem error_le (h : Large M N L) (hε : 0 < ε) (hk : 0 ≤ K)
    (hd : 1 ≤ M*(2*d)) (hl : (M+K)/ε ≤ L) :
    L^2/(2*d)+K*L*log L ≤ ε*N := by
  have hp := h.pos
  have he : 0 < 2*d :=
    pos_of_mul_pos_right (by linarith : 0 < M*(2*d)) h.mpos.le
  have h1 : L^2/(2*d) ≤ M*L^2 := by
    rw [div_le_iff₀ he]
    linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg L)]
  have h2 : K*L*log L ≤ K*L^2 := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
      (by positivity : 0 ≤ K*L),show 0 ≤ K*L by positivity]
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hl) (sq_nonneg L)
  linarith [mul_le_mul_of_nonneg_left (h.power (by decide : 3 ≤ 10)) hε.le]

theorem P_le_quarter (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 0 < b → b < a →
      (P a b:ℝ) ≤ C*(a:ℝ)^((1:ℝ)/4+ε) := by
  obtain ⟨a₀,h₀⟩ := choose_large (M := 10) (by norm_num) ((10+globalLoss)/ε)
  refine ⟨a₀+1,by positivity,fun a b hb hba => ?_⟩
  by_cases ha : a₀ ≤ a
  · obtain ⟨hp,h,hL⟩ := h₀ a ha
    have ha' : 0 < (a:ℝ) := by linarith
    have hu := error_le (d := log 2) h hε globalLoss_pos.le
      (by norm_num; linarith [log2_lower]) (by simpa using hL)
    refine (global_exp h (Real.exp_log ha') hba).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by simp : (1:ℝ) ≤ a₀+1))
    rw [Real.rpow_def_of_pos ha',Real.exp_le_exp]
    linarith
  · have hu : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hu (by positivity)))
    exact_mod_cast (show P a b ≤ a₀+1 by have := P_le_self a b; omega)

private theorem visits_small_error (h : Large M N L) (hε : 0 < ε) (hm : 2 ≤ M*ε)
    (hl : (M+loss M)/ε ≤ L) (hb : b < a) (ha : exp N = a) (hA : exp (s*N) = A)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    ((visits a b A).card:ℝ) ≤ 2*exp ((s*(1-s)+ε)*N) := by
  have hp : 0 < A := hA ▸ Real.exp_pos _
  have hv : ε*N ≤ (s*(1-s)+ε)*N :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg hs (sub_nonneg.mpr ht))) h.npos.le
  have he := le_mul_of_one_le_left (Real.exp_pos ((s*(1-s)+ε)*N)).le
    (by norm_num : (1:ℝ) ≤ 2)
  by_cases h1 : 2 ≤ M*s
  · by_cases h2 : 2 ≤ M*(1-s)
    · have u : Interior M s := ⟨h1,h2⟩
      have hd : 1 ≤ M*(2*log (1/s)) := by
        linarith [mul_le_mul_of_nonneg_left (log_lower u) h.mpos.le]
      have hu := error_le h hε (loss_pos h).le hd hl
      exact (interval_exp h u ha hA).trans ((Real.exp_le_exp.mpr (by linarith)).trans he)
    · have hr : 1-s ≤ ε := le_of_mul_le_mul_left (by linarith) h.mpos
      have hh : (a:ℝ)/A = exp ((1-s)*N) := by
        rw [← ha,← hA,← Real.exp_sub]
        congr 1
        ring
      refine (small_quotients hb hp).trans ?_
      rw [hh]
      exact (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hr h.npos.le).trans hv)).trans he
  · have hr : s ≤ ε := le_of_mul_le_mul_left (by linarith) h.mpos
    refine (small_values (a := a) (b := b) hp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← hA,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hr h.npos.le).trans hv

theorem visits_le (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (A : ℝ), 0 < b → b < a → 1 ≤ A → A ≤ a →
      let s := log A/log a
      ((visits a b A).card:ℝ) ≤ C*(a:ℝ)^(s*(1-s)+ε) := by
  obtain ⟨M,hm,hm'⟩ := choose_M hε
  obtain ⟨a₀,h₀⟩ := choose_large hm ((M+loss M)/ε)
  refine ⟨a₀+2,by positivity,fun a b A hb hba hA hA' => ?_⟩
  intro s
  have ha' : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hp : 0 < (a:ℝ) := by linarith
  have he := Real.exp_log hp
  obtain ⟨hs,ht,hx⟩ := locate (Real.log_pos ha') he hA hA'
  by_cases ha : a₀ ≤ a
  · obtain ⟨_,h,hL⟩ := h₀ a ha
    have hv := visits_small_error h hε hm' hL hba he hx hs ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by simp : (2:ℝ) ≤ a₀+2) (by positivity))
    rw [Real.rpow_def_of_pos hp,mul_comm (log (a:ℝ))]
    exact hv
  · have hv : 0 ≤ s*(1-s)+ε := add_nonneg (mul_nonneg hs (sub_nonneg.mpr ht)) hε.le
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ha'.le hv))
    have hc : (visits a b A).card ≤ P a b :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    exact_mod_cast (show (visits a b A).card ≤ a₀+2 by have := P_le_self a b; omega)

end PierceQuarter
