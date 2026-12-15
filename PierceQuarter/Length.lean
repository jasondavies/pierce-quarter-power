/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Scale
public import PierceQuarter.WindowBound

/-!
# Choosing the length of the window and evaluating its rank bound

Choose n just above (L+30 log L)/log z. This places the entire
grade range needed by the tree below the cutoff. The triangular
sum in `logCount` gives the leading term L²/(2 log(1/s)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

open Real (log exp)

variable {M l n : ℕ} {N L s z : ℝ} {g : Gauge}

structure Length (z L : ℝ) (n : ℕ) : Prop where
  low : L+30*log L ≤ n*log z
  high : n*log z ≤ L+30*log L+log z

theorem length_exists (h : Large M N L) (w : Stride M L s z) :
    ∃ n, Length z L n := by
  let B := L+30*log L
  have hp : 0 ≤ B := by unfold B; linarith [h.lp,h.ll]
  refine ⟨⌈B/log z⌉₊,(div_le_iff₀ w.log_pos).mp (Nat.le_ceil _),?_⟩
  have he := (Nat.ceil_lt_add_one (div_nonneg hp w.log_pos.le)).le
  have hu := mul_le_mul_of_nonneg_right he w.log_pos.le
  rwa [add_mul,div_mul_cancel₀ _ w.log_pos.ne',one_mul] at hu

namespace Length
variable (f : Length z L n)
include f

theorem short (h : Large M N L) (w : Stride M L s z) (e : Scale M L l) :
    n ≤ 3*l := by
  have hn : (n:ℝ)*log z ≤ 3*L := by linarith [f.high,h.light,w.log_le,h.ml]
  have he : (n:ℝ) ≤ 3*l := by
    linarith [mul_le_mul_of_nonneg_right w.speed (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hn h.mpos.le,e.low]
  exact_mod_cast he

theorem cutoff (h : Large M N L) (u : Interior M s) (v : Heights M N s g)
    (w : Stride M L s z) (e : Scale M L l) : (maximum g.N l:ℝ) ≤ g.p*z^n := by
  have hh := Real.exp_le_exp.mpr f.low
  rw [Real.exp_add,h.relation,show 30*log L = ((30:ℕ):ℝ)*log L by norm_num,
    Real.exp_natCast_mul,Real.exp_log h.pos,Real.exp_natCast_mul,Real.exp_log w.pos] at hh
  have hl : 3*M ≤ L^10 := by
    exact (show (3:ℝ)*M ≤ L by linarith [h.wide,h.m]).trans
      (le_self_pow₀ (by linarith [h.lp]) (by decide : 10 ≠ 0))
  unfold maximum
  push_cast
  have hn := h.npos
  rw [sq]
  calc
    _ ≤ (3*N)*(M*g.p)*(L^2)^10 := by
      exact mul_le_mul (mul_le_mul (v.high h) (v.ratio_left h u)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) e.small _)
        (by positivity) (by positivity)
    _ = g.p * N * L^20 * (3*M) := by ring
    _ ≤ g.p * N * L^20 * L^10 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = g.p * (N*L^30) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

def expanded (M : ℕ) (L : ℝ) := L+30*log L+9*M

theorem count (h : Large M N L) (w : Stride M L s z) :
    logCount M z n ≤ ((n:ℝ)+1)*expanded M L/2 := by
  have he := Real.log_le_sub_one_of_pos (by have := h.mpos; positivity : 0 < (4:ℝ)*M)
  have hf : 2*log (4*M)+(n:ℝ)*log z ≤ expanded M L := by
    unfold expanded
    linarith [w.log_le,f.high]
  unfold logCount
  linarith [mul_le_mul_of_nonneg_right hf (show (0:ℝ) ≤ n+1 by positivity)]

omit f in
private theorem expanded_le (h : Large M N L) : expanded M L ≤ 3*L := by
  unfold expanded
  linarith [h.light,h.wide,h.m]

theorem crude (h : Large M N L) (w : Stride M L s z) (e : Scale M L l) :
    logCount M z n ≤ 6*(l:ℝ)^2 := by
  have hn : (n:ℝ) ≤ 3*l := by exact_mod_cast f.short h w e
  have he : (n:ℝ)+1 ≤ 4*l := by linarith [h.lp,e.le h]
  have h1 : expanded M L ≤ 3*(l:ℝ) := by linarith [expanded_le h,e.le h]
  refine (f.count h w).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ n+1),
    mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 3*l)]

omit f in
private theorem cost_of_expansion (h : Large M N L) (w : Stride M L s z) :
    expanded M L ^ 2 / (2*log z) ≤ L^2 / (2*log z) + 80*M^2*L*log L := by
  have hm := h.mpos
  have hl := h.pos
  have he : expanded M L - L ≤ 40*M*log L := by
    unfold expanded
    nlinarith [h.ll,h.m]
  have hf : expanded M L + L ≤ 4*L := by linarith [expanded_le h]
  have hv : 0 ≤ expanded M L + L := by unfold expanded; linarith [h.ll]
  have ht : 0 < log L := by linarith [h.ll]
  have hh := mul_le_mul he hf hv (by positivity)
  have hn := mul_le_mul_of_nonneg_left w.speed
    (by positivity : 0 ≤ 160*M*L*log L)
  rw [div_le_iff₀ (by linarith [w.log_pos] : 0 < 2*log z),add_mul,
    div_mul_cancel₀ _ (by linarith [w.log_pos])]
  linarith

theorem sharp (h : Large M N L) (u : Interior M s) (w : Stride M L s z) :
    logCount M z n ≤ L^2 / (2*log (1/s)) + 81*M^3*L*log L := by
  have he : ((n:ℝ)+1)*log z ≤ expanded M L := by
    unfold expanded
    linarith [w.log_le,f.high,h.m]
  have hp : 0 ≤ expanded M L := (mul_nonneg (by positivity) w.log_pos.le).trans he
  have ht : ((n:ℝ)+1)*expanded M L/2 ≤ expanded M L ^ 2 / (2*log z) := by
    rw [le_div_iff₀ (by linarith [w.log_pos] : 0 < 2*log z)]
    linarith [mul_le_mul_of_nonneg_right he hp]
  have hL := h.pos
  have hb : 0 < log L := by linarith [h.ll]
  have h1 := mul_le_mul_of_nonneg_left h.mp
    (by positivity : 0 ≤ (M:ℝ)^2*L*log L)
  have h2 := mul_le_mul_of_nonneg_left h.ll (by positivity : 0 ≤ (M:ℝ)^3*L)
  linarith [f.count h w,cost_of_expansion h w,w.inv_loss h u]

end Length

end PierceQuarter
