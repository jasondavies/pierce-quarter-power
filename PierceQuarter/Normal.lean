/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PierceQuarter.Orbit

/-!
# Normalising a run of consecutive divisions

These estimates connect the integer recurrence with the normalised
window variables. The closeness of the quotient follows from the floor
inequality, including at the last position of a window.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

variable {a b i j : ℕ}

theorem quot_bounds (h : i < P a b) :
    orb a b i * qq a b i ≤ a ∧ a < orb a b i * (qq a b i + 1) := by
  have he := orb_div h
  have hs : orb a b (i+1) < orb a b i := by
    rw [orb_succ_of_ne (orb_ne_zero_of_lt h)]
    exact Nat.mod_lt _ (orb_pos_of_lt h)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem orb_inj (hi : i < P a b) (hj : j < P a b)
    (h : orb a b i = orb a b j) : i = j := by
  have he : qq a b i = qq a b j := by simp [qq,h]
  rcases lt_trichotomy i j with h' | h' | h'
  · exact ((qq_strictMono h' hj).ne he).elim
  · exact h'
  · exact ((qq_strictMono h' hi).ne he.symm).elim

private theorem deviation {B u v : ℝ} (h : 0 < B) (he : |u-B| * v ≤ B) :
    |B⁻¹*u-1| * v ≤ 1 := by
  rw [show B⁻¹*u-1 = (u-B)/B by field_simp, abs_div, abs_of_pos h,
    div_mul_eq_mul_div,div_le_iff₀ h,one_mul]
  exact he

theorem close_pair {B C z v T U : ℝ}
    (hB : 0 < B) (hU : 1 ≤ U) (hT : 3*U ≤ T) (hC : T ≤ C)
    (hz : B ≤ z) (h : z*T ≤ B*T+B) (hv : 0 ≤ v)
    (hl : z*v ≤ B*C) (hq : B*C < z*(v+1)) :
    |B⁻¹*z-1| * U ≤ 1 ∧ |C⁻¹*v-1| * U ≤ 1 := by
  have ht : 0 < T := by linarith
  have hu : v ≤ C :=
    le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hz hv).trans hl) hB
  have hg : C*T < (T+1)*(v+1) := by
    apply lt_of_mul_lt_mul_left _ hB.le
    calc
      B*(C*T) = B*C*T := by ring
      _ < (z*(v+1))*T := mul_lt_mul_of_pos_right hq ht
      _ = z*T*(v+1) := by ring
      _ ≤ (B*T+B)*(v+1) := mul_le_mul_of_nonneg_right h (by linarith)
      _ = _ := by ring
  constructor
  · apply deviation hB
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : U ≤ T) (sub_nonneg.mpr hz)]
  · apply deviation (show 0 < C by linarith)
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hu)]

theorem normal_pair {B C z v w : ℝ} (hb : 0 < B) (hc : 0 < C)
    (he : z*v+w = B*C) :
    B⁻¹*z*(C⁻¹*v) = 1-C⁻¹*(B⁻¹*w) := by
  field_simp
  linarith

end PierceQuarter
