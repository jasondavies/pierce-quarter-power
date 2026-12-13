/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Size

/-!
# A geometric progression approaching the critical ratio

The choice z=1/(s+1/L) leaves a margin when a factor is passed along
the window. Replacing 1/log z by 1/log(1/s) costs O(1/L) on each
fixed compact interior interval.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (log exp)

variable {M : ℕ} {N L s z : ℝ}

/-- Analytic properties of the geometric ratio, rounded only in the window length. -/
structure Stride (M : ℕ) (L s z : ℝ) : Prop where
  law : z = 1/(s+1/L)
  low : 1 ≤ z
  high : z ≤ M
  speed : 1 ≤ M*log z
  close : log (1/s)-log z ≤ M/L

theorem stride_exists (h : Large M N L) (u : Interior M s) : ∃ z, Stride M L s z := by
  let v := s+1/L
  have hL := h.pos
  have hs := u.pos
  have hv : 0 < v := by unfold v; positivity
  have he : (M:ℝ)*(1/L) ≤ 1 := by
    rw [mul_one_div,div_le_iff₀ hL,one_mul]
    exact h.ml
  have hM := h.mpos
  have hm : 1 ≤ M*(1-v) := by unfold v; linarith [u.upper]
  have ht : v ≤ 1 := by nlinarith
  refine ⟨1/v,rfl,(one_le_div hv).mpr ht,(div_le_iff₀ hv).mpr ?_,?_,?_⟩
  · unfold v
    nlinarith [u.lower,show 0 < (M:ℝ)*(1/L) by positivity]
  · rw [one_div,Real.log_inv]
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv) hM.le]
  · rw [one_div,one_div,Real.log_inv,Real.log_inv,neg_sub_neg,← Real.log_div hv.ne' hs.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hs]
    unfold v
    field_simp
    linarith [u.lower]

namespace Stride
variable (w : Stride M L s z)
include w

theorem pos : 0 < z := by linarith [w.low]
theorem mp : (0:ℝ) < M := w.pos.trans_le w.high
theorem log_pos : 0 < log z :=
  pos_of_mul_pos_right (by linarith [w.speed] : 0 < M*log z) w.mp.le
theorem log_le : log z ≤ M := by linarith [Real.log_le_sub_one_of_pos w.pos,w.high]

theorem slower (h : Large M N L) (u : Interior M s) : log z ≤ log (1/s) := by
  apply Real.log_le_log w.pos
  rw [w.law]
  exact one_div_le_one_div_of_le u.pos (le_add_of_nonneg_right (one_div_nonneg.mpr h.pos.le))

theorem inv_loss (h : Large M N L) (u : Interior M s) :
    L^2/(2*log z) ≤ L^2/(2*log (1/s)) + M^3*L := by
  have hl := h.pos
  have ha := w.log_pos
  have hb := ha.trans_le (w.slower h u)
  have h1 : 1 ≤ M*log (1/s) :=
    w.speed.trans (mul_le_mul_of_nonneg_left (w.slower h u) w.mp.le)
  have h2 := one_le_mul_of_one_le_of_one_le w.speed h1
  have h3 := (le_div_iff₀ hl).mp w.close
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (M:ℝ)*L by positivity)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h3 hl.le]

end Stride

end PierceQuarter
