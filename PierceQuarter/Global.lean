/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Interval
public import PierceQuarter.Dyadic

/-!
# Recovering the central coefficient without losing a logarithmic factor

Use the elementary estimates outside [1/5,4/5]. In the interior the
negative quadratic term from s(1−s) absorbs the linear change of the
logarithmic coefficient near s=1/2. Then sum over dyadic intervals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (exp log)

variable {M a b : ℕ} {N L s A : ℝ}

theorem locate (hn : 0 < N) (ha : exp N = a) (hA : 1 ≤ A) (hA' : A ≤ a) :
    let t := log A/N
    0 ≤ t ∧ t ≤ 1 ∧ exp (t*N) = A := by
  have hp : 0 < A := by linarith
  have he : log A ≤ N := (Real.log_le_iff_le_exp hp).mpr (ha.symm ▸ hA')
  exact ⟨div_nonneg (Real.log_nonneg hA) hn.le,(div_le_one hn).mpr he,
    by rw [div_mul_cancel₀ _ hn.ne',Real.exp_log hp]⟩

theorem log_lower (u : Interior M s) : 1-s ≤ log (1/s) := by
  rw [one_div,Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos u.pos]

private theorem log_compare (u : Interior 10 s) :
    1/(2*log (1/s)) ≤ 1/(2*log 2) + 10*|s-1/2| := by
  have hp := u.pos
  have h1 : 1/5 ≤ log (1/s) := by
    have hh := u.upper
    norm_num at hh
    linarith [log_lower u]
  have h2 : log 2 - log (1/s) ≤ 2*|s-1/2| := by
    rw [one_div,Real.log_inv,sub_neg_eq_add,← Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*s),le_abs_self (s-1/2)]
  have h3 : 1/10 ≤ log 2 * log (1/s) :=
    (by norm_num : (1:ℝ)/10 ≤ (1/2)*(1/5)).trans
      (mul_le_mul log2_lower h1 (by norm_num) log2_pos.le)
  have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (s-1/2))
  have h5 := log2_pos
  have h6 : 0 < log (1/s) := by linarith
  field_simp
  rw [show (2*s-1)/2 = s-1/2 by ring]
  linarith

theorem central (h : Large 10 N L) (u : Interior 10 s) :
    s*(1-s)*N + L^2/(2*log (1/s)) ≤ N/4 + L^2/(2*log 2) + 25 := by
  have ht := mul_le_mul_of_nonneg_left (log_compare u) (sq_nonneg L)
  have he := sq_nonneg (|s-1/2| * L^2-5)
  rw [sub_sq,mul_pow,sq_abs] at he
  have hv := mul_le_mul_of_nonneg_left (h.power (by decide : 4 ≤ 10)) (sq_nonneg (s-1/2))
  rw [div_eq_mul_one_div (L^2),div_eq_mul_one_div (L^2)]
  linarith

theorem global_cell (h : Large 10 N L) (ha : exp N = a) (hb : b < a)
    (hA : 1 ≤ A) (hA' : A ≤ a) :
    ((visits a b A).card:ℝ) ≤ exp (N/4 + L^2/(2*log 2) + 25 + loss 10*L*log L) := by
  let s := log A/N
  obtain ⟨_,_,hs⟩ := locate h.npos ha hA hA'
  have hp : 0 < A := by linarith
  have hh : N/4+1 ≤ N/4 + L^2/(2*log 2) + 25 + loss 10*L*log L := by
    have := log2_pos
    have := loss_pos h
    have := h.pos
    have : 0 < log L := by linarith [h.ll]
    linarith [show 0 ≤ L^2/(2*log 2) by positivity,show 0 ≤ loss 10*L*log L by positivity]
  by_cases h1 : 2 ≤ (10:ℝ)*s
  · by_cases h2 : 2 ≤ (10:ℝ)*(1-s)
    · have u : Interior 10 s := ⟨by norm_num; exact h1,by norm_num; exact h2⟩
      exact (interval_exp h u ha hs).trans
        (Real.exp_le_exp.mpr (add_le_add_left (central h u) _))
    · have he : (a:ℝ)/A = exp ((1-s)*N) := by
        rw [← ha,← hs,← Real.exp_sub]
        unfold s
        congr 1
        ring
      refine (small_quotients hb hp).trans ?_
      rw [he,Real.exp_le_exp]
      exact le_trans (by nlinarith [h.np,h.npos] : (1-s)*N ≤ N/4+1) hh
  · have he : 2*A = exp (log 2+s*N) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
      exact congrArg (2*·) hs.symm
    refine (small_values (a := a) (b := b) hp).trans ?_
    rw [he,Real.exp_le_exp]
    exact le_trans (by nlinarith [h.np,h.npos,log2_upper] : log 2+s*N ≤ N/4+1) hh

private theorem shells (h : Large 10 N L) (ha : exp N = a) :
    (Nat.log 2 a:ℝ)+1 ≤ exp (2*L) := by
  have ha' : 0 < (a:ℝ) := ha ▸ Real.exp_pos _
  have hp : 0 < a := by exact_mod_cast ha'
  have he : (2:ℝ)^(Nat.log 2 a) ≤ a := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  rw [two_pow_exp,← ha,Real.exp_le_exp] at he
  rw [_root_.two_mul,Real.exp_add,h.relation]
  nlinarith [h.np,mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg (α := ℝ) (Nat.log 2 a))]

def globalLoss := loss 10+3

theorem global_exp (h : Large 10 N L) (ha : exp N = a) (hb : b < a) :
    (P a b:ℝ) ≤ exp (N/4 + L^2/(2*log 2) + globalLoss*L*log L) := by
  refine (dyadic_sum hb (fun _ h1 h2 => global_cell h ha hb h1 h2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (shells h ha) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,globalLoss]
  linarith [h.lp,mul_le_mul_of_nonneg_left h.ll h.pos.le]

end PierceQuarter
