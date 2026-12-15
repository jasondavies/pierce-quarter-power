/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Heights
public import PierceQuarter.Stride

/-!
# Choosing the grade gap and the step

Choose the integer parameter l close to M·L. This controls the loss
per split and the spacing of successive grades. Combining the height
bounds with the geometric ratio produces a profile.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (log exp)

variable {M l : ℕ} {N L s z : ℝ} {g : Gauge}

structure Scale (M : ℕ) (L : ℝ) (l : ℕ) : Prop where
  big : 1000 ≤ l
  low : M*L ≤ l
  high : (l:ℝ) ≤ M*L+1
  small : (l:ℝ) ≤ L^2

theorem scale_exists (h : Large M N L) : ∃ l, Scale M L l := by
  let l := ⌈M*L⌉₊
  have hlo : M*L ≤ l := Nat.le_ceil _
  have hhi : (l:ℝ) ≤ M*L+1 := (Nat.ceil_lt_add_one (mul_nonneg h.mpos.le h.pos.le)).le
  have hb : 1000 ≤ (l:ℝ) := by nlinarith [h.lp,h.m]
  refine ⟨l,by exact_mod_cast hb,hlo,hhi,?_⟩
  nlinarith [h.wide,h.pos,h.lp]

namespace Scale
variable (e : Scale M L l)
include e

theorem le (h : Large M N L) : L ≤ l := by nlinarith [e.low,h.m,h.pos]
theorem lp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by have := e.big; omega)

theorem square (h : Large M N L) (v : Heights M N s g) : l^2 ≤ g.N := by
  have hs : (l:ℝ)^2 ≤ g.N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) e.small 2).trans ?_
    rw [← pow_mul]
    exact (h.power (by decide)).trans v.low
  exact_mod_cast hs

theorem big_enough (h : Large M N L) (v : Heights M N s g) : g.N ≤ 2^l := by
  have hn : log 3 + L ≤ (l:ℝ)*log 2 := by
    have hu : 4*L ≤ l := (mul_le_mul_of_nonneg_right h.m h.pos.le).trans e.low
    linarith [mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg (α := ℝ) l),
      h.lp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have he := Real.exp_le_exp.mpr hn
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 3),h.relation,Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  exact_mod_cast (v.high h).trans he

private theorem overhead (h : Large M N L) :
    (2*(M:ℝ)+3)*(2000*l)+24 ≤ L^6 := by
  have hL := h.lp
  have hm : 2*(M:ℝ)+3 ≤ 3*L := by linarith [h.ml]
  have hb := mul_le_mul hm (mul_le_mul_of_nonneg_left e.small (by norm_num : (0:ℝ) ≤ 2000))
    (by positivity) (by linarith : 0 ≤ 3*L)
  have hl : 10000 ≤ L^3 :=
    hL.trans (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
  nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ L^3)]

theorem margin (h : Large M N L) (u : Interior M s) (v : Heights M N s g)
    (w : Stride M L s z) : z * (g.p + (2*(g.M:ℝ)+3)*(2000*l)) ≤ g.N - 20 := by
  have hp : (g.p:ℝ) ≤ s*g.N+4 := by
    apply le_of_mul_le_mul_right _ log2_pos
    linarith [v.p_hi,mul_le_mul_of_nonneg_left v.lower u.pos.le,log2_lower]
  have hn : L^6 ≤ (g.N:ℝ)/L :=
    h.dominates.trans (div_le_div_of_nonneg_right v.low h.pos.le)
  have ht : 0 < s+1/L := add_pos u.pos (one_div_pos.mpr h.pos)
  have hw : s+1/L ≤ 1 := (one_le_div ht).mp (w.law ▸ w.low)
  rw [v.ratio,w.law,one_div,inv_mul_le_iff₀ ht]
  linarith [e.overhead h,show (1/L)*g.N = (g.N:ℝ)/L by ring]

theorem profile (h : Large M N L) (u : Interior M s) (v : Heights M N s g)
    (w : Stride M L s z) : ∃ p : Profile g, p.l = l ∧ p.rate = g.rate ∧ p.step = z := by
  have hl := e.big
  have hf : z ≤ g.N := w.high.trans (h.ml.trans (h.ln.trans v.low))
  exact ⟨⟨l,g.rate,z,by omega,e.big_enough h v,w.low,hf,e.margin h u v w,
    fun _ hb => height g hb g.rate_lower g.rate_lt⟩,rfl,rfl,rfl⟩

end Scale

end PierceQuarter
