/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Elementary estimates for the two logarithmic scales

The analytic parameters are N=log a and L=log N. Large constants
allow all later estimates to be made uniformly on an interior interval
specified by a single natural number M.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (exp log)

variable {M : ℕ} {N L s : ℝ}

theorem log2_lower : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
theorem log2_upper : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
theorem log2_pos : 0 < log 2 := by linarith [log2_lower]

/-- Here N is the natural logarithm of the dividend, L its double logarithm. -/
structure Large (M : ℕ) (N L : ℝ) : Prop where
  m : 4 ≤ (M:ℝ)
  wide : 10000*M ≤ L
  ll : 1 ≤ log L
  light : 30*log L ≤ L
  big : L^10 ≤ N
  relation : exp L = N

theorem large_of (hm : 4 ≤ (M:ℝ)) (hn : 0 < N)
    (hl : 10^9*(M:ℝ) ≤ log N) : Large M N (log N) := by
  let u := log N
  have hu : 10^9 ≤ u := by unfold u; linarith
  have hp : 0 < u := by linarith
  have h1 : 1 ≤ log u := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_three])
  refine ⟨hm,by linarith,h1,?_,?_,Real.exp_log hn⟩
  · change 30*log u ≤ u
    have he := Real.pow_div_factorial_le_exp (log u) (by linarith : 0 ≤ log u) 2
    rw [Real.exp_log hp] at he
    norm_num [Nat.factorial] at he
    nlinarith [sq_nonneg (log u-60)]
  · change u^10 ≤ N
    have he := Real.pow_div_factorial_le_exp u hp.le 11
    rw [show exp u = N from Real.exp_log hn] at he
    norm_num [Nat.factorial] at he
    have hh : 39916800*u^10 ≤ u^11 := by
      rw [show (11:ℕ) = 10+1 by decide,pow_succ]
      exact (mul_le_mul_of_nonneg_right (by linarith : 39916800 ≤ u) (by positivity : 0 ≤ u^10)).trans
        (le_of_eq (mul_comm _ _))
    linarith

namespace Large
variable (h : Large M N L)
include h

theorem mp : (1:ℝ) ≤ M := by linarith [h.m]
theorem lp : 10000 ≤ L := by linarith [h.wide,h.m]
theorem ml : (M:ℝ) ≤ L := by linarith [h.wide,h.m]
theorem pos : 0 < L := by linarith [h.lp]
theorem mpos : 0 < (M:ℝ) := by linarith [h.m]
theorem power {i : ℕ} (hi : i ≤ 10) : L^i ≤ N :=
  (pow_le_pow_right₀ (by linarith [h.lp] : 1 ≤ L) hi).trans h.big
theorem ln : L ≤ N := by simpa using h.power (i := 1) (by decide)
theorem np : 10000 ≤ N := le_trans h.lp h.ln
theorem npos : 0 < N := h.pos.trans_le h.ln

theorem high : 1000*(M:ℝ)^2 ≤ N := by
  refine le_trans ?_ (h.power (i := 2) (by decide))
  nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 10000*M) h.wide 2]

theorem dominates : L^6 ≤ N/L := by
  rw [le_div_iff₀ h.pos,← pow_succ]
  exact h.power (by decide)

end Large

/-- Keeping s and 1-s at least 2/M separates both heights from zero. -/
structure Interior (M : ℕ) (s : ℝ) : Prop where
  lower : 2 ≤ M*s
  upper : 2 ≤ M*(1-s)

namespace Interior
variable (u : Interior M s)
include u

theorem mp : (0:ℝ) < M := by nlinarith [u.lower,u.upper]
theorem pos : 0 < s := pos_of_mul_pos_right (by linarith [u.lower] : 0 < M*s) u.mp.le
theorem lt : s < 1 := by
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith [u.upper] : 0 < M*(1-s)) u.mp.le)

theorem left (h : Large M N L) : 1000*M ≤ s*N := by
  have hh := mul_le_mul_of_nonneg_right u.lower h.mpos.le
  nlinarith [mul_le_mul_of_nonneg_left h.high u.pos.le,h.mp]

theorem right (h : Large M N L) : 1000*M ≤ (1-s)*N := by
  have hh := mul_le_mul_of_nonneg_right u.upper h.mpos.le
  nlinarith [mul_le_mul_of_nonneg_left h.high (sub_nonneg.mpr u.lt.le),h.mp]

end Interior

end PierceQuarter
