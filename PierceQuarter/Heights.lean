/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Grades
public import PierceQuarter.Size

/-!
# Rounding the two logarithmic heights in bits

Round log₂(2A) and log₂(a/A) upwards. Their sum is `Gauge.N`,
distinct from the natural logarithm N. The rate floor(pq/(p+q))
determines the number of subintervals needed on this scale.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (log exp)
variable {M : ℕ} {N L s : ℝ} {g : Gauge}

theorem ceil_bits {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (⌈x/log 2⌉₊:ℝ)*log 2 ∧ (⌈x/log 2⌉₊:ℝ)*log 2 ≤ x+1 := by
  refine ⟨(div_le_iff₀ log2_pos).mp (Nat.le_ceil _),?_⟩
  have he := (Nat.ceil_lt_add_one (div_nonneg hx log2_pos.le)).le
  have hu := mul_le_mul_of_nonneg_right he log2_pos.le
  rw [add_mul,div_mul_cancel₀ _ log2_pos.ne'] at hu
  linarith [log2_upper]

structure Heights (M : ℕ) (N s : ℝ) (g : Gauge) : Prop where
  ratio : g.M = M
  p_lo : s*N+log 2 ≤ g.p*log 2
  p_hi : g.p*log 2 ≤ s*N+2
  q_lo : (1-s)*N ≤ g.q*log 2
  q_hi : g.q*log 2 ≤ (1-s)*N+1

theorem heights_exist (h : Large M N L) (u : Interior M s) :
    ∃ g, Heights M N s g := by
  let p := ⌈(s*N+log 2)/log 2⌉₊
  let q := ⌈((1-s)*N)/log 2⌉₊
  have hp := ceil_bits (by linarith [u.left h,h.m,log2_pos] : 0 ≤ s*N+log 2)
  have hq := ceil_bits (by linarith [u.right h,h.m] : 0 ≤ (1-s)*N)
  change s*N+log 2 ≤ p*log 2 ∧ p*log 2 ≤ s*N+log 2+1 at hp
  change (1-s)*N ≤ q*log 2 ∧ q*log 2 ≤ (1-s)*N+1 at hq
  have h1 : 1000 ≤ p := by
    have : 1000 ≤ (p:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left log2_upper (Nat.cast_nonneg (α := ℝ) p),
        u.left h,h.m,log2_pos]
    exact_mod_cast this
  have h2 : 1000 ≤ q := by
    have : 1000 ≤ (q:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left log2_upper (Nat.cast_nonneg (α := ℝ) q),
        u.right h,h.m]
    exact_mod_cast this
  have hr : p ≤ M*q := by
    have hq' : 2*N ≤ (M:ℝ)*(q*log 2) := by
      have := mul_le_mul_of_nonneg_right u.upper h.npos.le
      nlinarith [mul_le_mul_of_nonneg_left hq.1 h.mpos.le]
    have hp' : (p:ℝ)*log 2 ≤ 2*N := by linarith [u.right h,h.m,log2_upper,h.np]
    have he := hp'.trans hq'
    rw [← mul_assoc] at he
    exact_mod_cast le_of_mul_le_mul_right he log2_pos
  refine ⟨⟨p+q,p,q,M,by omega,rfl,by omega,by omega,hr,by exact_mod_cast h.mp⟩,
    rfl,hp.1,?_,hq.1,hq.2⟩
  change (p:ℝ)*log 2 ≤ _
  linarith [log2_upper]

def Gauge.rate (g : Gauge) := g.p*g.q/g.N

namespace Gauge
variable (g : Gauge)

theorem rate_lower : g.p*g.q ≤ (g.rate+1)*g.N := by
  rw [mul_comm (g.rate+1)]
  exact (Nat.lt_mul_div_succ _ g.pos).le

theorem rate_upper : g.rate*g.N ≤ g.p*g.q := Nat.div_mul_le_self _ _

theorem rate_lt : g.rate < g.N := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le g.N)
  have hp : g.p < g.N := by have := g.sum; have := g.qp; omega
  have hq : g.q ≤ g.N := by have := g.sum; omega
  exact g.rate_upper.trans_lt (Nat.mul_lt_mul_of_lt_of_le hp hq g.pos)

theorem total : (g.p:ℝ)+g.q = g.N := by exact_mod_cast g.sum

end Gauge

namespace Heights
variable (v : Heights M N s g)
include v

theorem lower : N ≤ g.N*log 2 := by rw [← g.total]; linarith [v.p_lo,v.q_lo,log2_pos]
theorem upper : g.N*log 2 ≤ N+3 := by rw [← g.total]; linarith [v.p_hi,v.q_hi]

theorem low : N ≤ g.N :=
  v.lower.trans (by nlinarith [mul_le_mul_of_nonneg_left log2_upper (Nat.cast_nonneg (α := ℝ) g.N)])

theorem high (h : Large M N L) : (g.N:ℝ) ≤ 3*N := by
  linarith [h.np,v.upper,mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg (α := ℝ) g.N)]

theorem ratio_left (h : Large M N L) (u : Interior M s) : (g.N:ℝ) ≤ M*g.p := by
  apply le_of_mul_le_mul_right _ log2_pos
  have hv : s*N ≤ g.p*log 2 := by linarith [v.p_lo,log2_pos]
  nlinarith [mul_le_mul_of_nonneg_left hv h.mpos.le,
    mul_le_mul_of_nonneg_right u.lower h.npos.le,v.upper,h.np]

theorem rate_gap (h : Large M N L) (u : Interior M s) : g.rate + 16 ≤ g.q := by
  have hq : 16*(g.M+1) ≤ g.q := by
    rw [v.ratio]
    have : 16*((M:ℝ)+1) ≤ g.q := by
      linarith [v.q_lo,u.right h,h.m,
        mul_le_mul_of_nonneg_left log2_upper (Nat.cast_nonneg (α := ℝ) g.q)]
    exact_mod_cast this
  apply Nat.le_of_mul_le_mul_right _ g.pos
  have ht := Nat.mul_le_mul_right g.q hq
  have hn := Nat.mul_le_mul_left 16 g.ratio
  rw [← g.sum] at *
  nlinarith [show g.rate*(g.p+g.q) ≤ g.p*g.q by rw [g.sum]; exact g.rate_upper]

theorem rate_bound (h : Large M N L) (u : Interior M s) :
    g.rate*log 2 ≤ s*(1-s)*N+4 := by
  have hp := h.npos
  have hs := u.pos
  have ht := sub_pos.mpr u.lt
  have hv : (g.rate:ℝ)*g.N ≤ g.p*g.q := by exact_mod_cast g.rate_upper
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ g.rate*log 2 * (g.N*log 2) :=
      mul_le_mul_of_nonneg_left v.lower (mul_nonneg (Nat.cast_nonneg _) log2_pos.le)
    _ ≤ (g.p*log 2)*(g.q*log 2) := by
      linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (log 2))]
    _ ≤ (s*N+2)*((1-s)*N+1) :=
      mul_le_mul v.p_hi v.q_hi (mul_nonneg (Nat.cast_nonneg _) log2_pos.le) (by positivity)
    _ ≤ _ := by nlinarith [h.np,mul_pos hs hp]

end Heights

end PierceQuarter
