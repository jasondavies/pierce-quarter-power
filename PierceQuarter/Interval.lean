/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Cells
public import PierceQuarter.Length

/-!
# Uniform estimate with its leading constant on compact interior scales

Assemble the profile, window length and cell count. Conversion from
bits to natural logarithms retains the leading constant in the
estimate for the visits to one dyadic interval.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (log exp)
variable {M l n a b : ℕ} {N L s z A : ℝ} {g : Gauge}

theorem two_exp (x : ℝ) : two x = exp (x*log 2) := by
  rw [two,Real.rpow_def_of_pos (by norm_num),mul_comm]

theorem two_pow_exp (n : ℕ) : (2:ℝ)^n = exp (n*log 2) := by
  rw [← two_nat,two_exp]

theorem make_band (h : Large M N L) (u : Interior M s) (v : Heights M N s g)
    (w : Stride M L s z) (e : Scale M L l) (f : Length z L n)
    (ha : exp N = a) (hA : exp (s*N) = A)
    (p : Profile g) (hl : p.l = l) (hr : p.rate = g.rate) (hz : p.step = z) :
    ∃ d, Band a A p n d ∧ (d:ℝ)*log 2 ≤ logCount M z n+1 := by
  have h0 : 0 ≤ logCount M z n := by
    have hp : 0 ≤ log (4*M) := Real.log_nonneg (by linarith [h.m])
    have := w.log_pos
    unfold logCount
    positivity
  let d := ⌈logCount M z n/log 2⌉₊
  have hd : logCount M z n ≤ d*log 2 ∧ (d:ℝ)*log 2 ≤ logCount M z n+1 := ceil_bits h0
  have hv : (a:ℝ)/A = exp ((1-s)*N) := by
    rw [← ha,← hA,← Real.exp_sub]
    congr 1
    ring
  refine ⟨d,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hd.2⟩
  · rw [← hA]; exact Real.exp_pos _
  · have hb := Real.exp_le_exp.mpr v.p_lo
    rwa [Real.exp_add,hA,Real.exp_log (by norm_num : (0:ℝ) < 2),mul_comm A,← two_pow_exp] at hb
  · rw [hv,two_pow_exp]; exact Real.exp_le_exp.mpr v.q_lo
  · have he : (a:ℝ)/(2*A) = exp ((1-s)*N-log 2) := by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2),← hv]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [he,two_exp]
    exact Real.exp_le_exp.mpr (by linarith [v.q_hi,log2_lower])
  · rw [hr]; exact v.rate_gap h u
  · rw [hl]; have := f.short h w e; omega
  · rw [hl]; exact e.big
  · rw [hl]; exact e.square h v
  · rw [hl,hz]; exact f.cutoff h u v w e
  · rw [v.ratio,hz]; exact hd.1
  · rw [hl]
    have hd' : (d:ℝ) ≤ 12*l^2+2 := by
      linarith [f.crude h w e,hd.2,
        mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg (α := ℝ) d)]
    have hd'' : d ≤ 12*l^2+2 := by exact_mod_cast hd'
    have hh := e.big
    unfold tax limit
    nlinarith

/-- A deliberately generous constant, independent of the location inside the given range. -/
def loss (M : ℕ) : ℝ := 10^6*(M:ℝ)^3

theorem loss_pos (h : Large M N L) : 0 < loss M := by
  have := h.mpos
  unfold loss
  positivity

theorem absorb (h : Large M N L) (e : Scale M L l) :
    16 + tax l + 81*M^3*L*log L ≤ loss M*L*log L := by
  have hl := h.pos
  have hm := h.m
  have ht : 1 ≤ (M:ℝ)*L := by nlinarith [h.lp]
  have h1 : (M:ℝ)*L ≤ M^3*L*log L := by
    have h2 : (M:ℝ) ≤ M^3 := le_self_pow₀ h.mp (by decide)
    exact (mul_le_mul_of_nonneg_right h2 hl.le).trans
      (le_mul_of_one_le_right (by positivity) h.ll)
  unfold loss tax
  push_cast
  linarith [e.high]

theorem interval_exp (h : Large M N L) (u : Interior M s)
    (ha : exp N = a) (hA : exp (s*N) = A) :
    ((visits a b A).card:ℝ) ≤ exp (s*(1-s)*N + L^2/(2*log (1/s)) + loss M*L*log L) := by
  obtain ⟨g,v⟩ := heights_exist h u
  obtain ⟨z,w⟩ := stride_exists h u
  obtain ⟨l,e⟩ := scale_exists h
  obtain ⟨n,f⟩ := length_exists h w
  obtain ⟨p,hl,hr,hz⟩ := e.profile h u v w
  obtain ⟨d,hd,hc⟩ := make_band h u v w e f ha hA p hl hr hz
  have hv := hd.visits_bound (b := b)
  rw [hr,hl] at hv
  refine (Nat.cast_le (α := ℝ) |>.mpr hv).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,two_pow_exp,Real.exp_le_exp]
  push_cast
  have ht := mul_le_mul_of_nonneg_left log2_upper (Nat.cast_nonneg (α := ℝ) (tax l))
  linarith [v.rate_bound h u,f.sharp h u w,absorb h e,log2_upper]

end PierceQuarter
