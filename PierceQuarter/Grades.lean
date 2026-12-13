/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Powers

/-!
# Weights and charges for a finite window

Heights and grades are measured in bits. A profile gives a geometric
ratio `step` and a small additive penalty per unit of `cost`. The price
at one position and the level of a word correspond to g and σ in §3.
The mass is the exponent for dual estimates on normalised columns.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

section

def two (t : ℝ) : ℝ := (2:ℝ)^t

theorem two_pos (t : ℝ) : 0 < two t := Real.rpow_pos_of_pos (by norm_num) _

theorem two_nn (t : ℝ) : 0 ≤ two t := (two_pos t).le

@[simp] theorem two_zero : two 0 = 1 := by simp [two]

@[simp] theorem two_one : two 1 = 2 := by simp [two]

theorem two_nat (n : ℕ) : two n = 2^n := by simp [two]

theorem two_add (s t : ℝ) : two (s+t) = two s * two t :=
  Real.rpow_add (by norm_num) _ _

theorem two_neg (t : ℝ) : two (-t) = (two t)⁻¹ :=
  Real.rpow_neg (by norm_num) _

theorem two_mul (s : ℝ) (n : ℕ) : two (s*n) = two s ^ n :=
  Real.rpow_mul_natCast (by norm_num) _ _

theorem two_mono : Monotone two :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem le_two {s : ℝ} (h : 0 ≤ s) : 1 ≤ two s :=
  two_zero ▸ two_mono h

end

section

/-- The parameters used on one dyadic interval. All sizes are in bits. -/
structure Profile (g : Gauge) where
  l : ℕ
  rate : ℕ
  step : ℝ
  lp : 1 ≤ l
  large : g.N ≤ 2^l
  slow : 1 ≤ step
  fast : step ≤ g.N
  margin : step * (g.p + (2*(g.M:ℝ)+3)*(2000*l)) ≤ g.N - 20
  heights : ∀ b, pure b → wt g b ≤ (rate+5)*(pos g b + neg g b)+2*g.N

namespace Profile
variable {g : Gauge} (p : Profile g)

def gap := 2000*p.l
/-- One-position grade in bits, including the penalty for the secondary weight. -/
def price (b : ℕ × ℕ) : ℕ := wt g b + p.gap * cost g b
def extra (b : ℕ × ℕ) : ℝ := (p.gap * cost g b : ℕ)

theorem step_one : 1 ≤ p.step := p.slow
theorem step_pos : 0 < p.step := by linarith [p.slow]
theorem gap_ge : 2 ≤ p.gap := by unfold gap; have := p.lp; omega

@[simp] theorem price_zero : p.price 0 = 0 := by simp [price,wt,cost,Gauge.cost,Gauge.slot]

theorem price_real (b : ℕ × ℕ) : (p.price b:ℝ) = wt g b + p.extra b := by
  simp only [price,extra,Nat.cast_add]

theorem price_base (b : ℕ × ℕ) : wt g b ≤ p.price b := Nat.le_add_right _ _

theorem price_pair (u v : ℕ) :
    p.price (u,v) + g.N ≤ p.price (u+1,v+1) := by
  simp only [price,wt,cost,g.cost_succ, Nat.mul_succ]
  have := g.sum
  omega

theorem price_left (u v : ℕ) :
    p.price (u+1,v) ≤ p.price (u,v) + (g.p+(2*g.M+3)*p.gap) := by
  have h := Nat.mul_le_mul_left p.gap (g.cost_left u v)
  rw [Nat.mul_add p.gap,mul_comm p.gap (2*g.M+3)] at h
  simp only [price,wt,cost,Nat.mul_succ]
  omega

theorem price_cap : p.step * ((g.p+(2*g.M+3)*p.gap:ℕ):ℝ) ≤ g.N - 20 := by
  simp only [gap,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact p.margin

theorem price_limit : g.p + (2*g.M+3)*p.gap ≤ g.N := by
  have h := p.price_cap
  have hb := mul_le_mul_of_nonneg_right p.step_one (show (0:ℝ) ≤ ↑(g.p+(2*g.M+3)*p.gap) by positivity)
  have : ((g.p+(2*g.M+3)*p.gap:ℕ):ℝ) ≤ g.N := by linarith
  exact_mod_cast this

theorem price_last : p.step * g.p ≤ g.N := by
  have he : (g.p:ℝ) ≤ ↑(g.p+(2*g.M+3)*p.gap) := by exact_mod_cast Nat.le_add_right _ _
  exact (mul_le_mul_of_nonneg_left he p.step_pos.le).trans (p.price_cap.trans (by linarith))

end Profile
end

section

variable {ι : Type}

abbrev Word (n : ℕ) := Expo (Fin n)
abbrev Stream (ι : Type) (n : ℕ) := Fin n → ι → ℝ

variable {g : Gauge} {n : ℕ}

def pairPow (x y : ι → ℝ) (b : ℕ × ℕ) : ι → ℝ :=
  fun i => x i ^ b.1 * y i ^ b.2

theorem power_cons (x y : Stream ι (n+1)) (b : ℕ × ℕ) (e : Word n) :
    power x y (Fin.cons b e) = pairPow (x 0) (y 0) b * power (Fin.tail x) (Fin.tail y) e := by
  ext i
  rw [power,Fin.prod_univ_succ]
  simp [power,Fin.tail,pairPow]

theorem wt_cons (g : Gauge) (b : ℕ × ℕ) (e : Word n) :
    g.wt (Fin.cons b e) = wt g b + g.wt e := by
  rw [Gauge.wt,Fin.sum_univ_succ]
  simp [wt,Gauge.wt]

namespace Profile
variable (p : Profile g)

/-- Total grade of a formal monomial, before evaluating it on the rows. -/
def level (e : Word n) : ℝ := ∑ i, p.step ^ i.val * (p.price (e i) : ℝ)
/-- Exponent of two in the moment denominator, adjusted for normalised variables. -/
def mass (e : Word n) : ℝ := p.step * p.level e - g.wt e

theorem level_cons (b : ℕ × ℕ) (e : Word n) :
    p.level (Fin.cons b e) = p.price b + p.step * p.level e := by
  rw [level,Fin.sum_univ_succ,level,mul_sum]
  simp only [Fin.cons_zero,Fin.cons_succ, Fin.val_zero,pow_zero,one_mul,
    Fin.val_succ,pow_succ',mul_assoc]

theorem mass_cons (b : ℕ × ℕ) (e : Word n) :
    p.mass (Fin.cons b e) = p.step * (p.price b+p.step*p.level e) - wt g b - g.wt e := by
  rw [mass,level_cons,wt_cons,Nat.cast_add]
  ring

theorem level_wt (e : Word n) : (g.wt e:ℝ) ≤ p.level e := by
  unfold level Gauge.wt
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  exact (Nat.cast_le.mpr (p.price_base _)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ p.step_one))

theorem level_nn (e : Word n) : 0 ≤ p.level e :=
  (Nat.cast_nonneg _).trans (p.level_wt e)

theorem mass_degree (e : Word n) : (degree e:ℝ) ≤ p.mass e := by
  have hx (i : Fin n) : wt g (e i) + ((e i).1+(e i).2) ≤ p.price (e i) :=
    Nat.add_le_add_left ((g.cost_lower _ _).trans (Nat.mul_le_mul_right _ p.gap_ge)) _
  have hy : (↑(g.wt e + degree e):ℝ) ≤ p.level e := by
    unfold Gauge.wt degree level
    rw [← sum_add_distrib,Nat.cast_sum]
    exact sum_le_sum fun i _ => (Nat.cast_le.mpr (hx i)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ p.step_one))
  unfold mass
  rw [Nat.cast_add] at hy
  linarith [le_mul_of_one_le_left (p.level_nn e) p.step_one]

theorem level_entry (e : Word n) (i : Fin n) :
    p.step ^ i.val * p.price (e i) ≤ p.level e := by
  have hs := p.step_pos
  exact single_le_sum (f := fun i => p.step ^ i.val * (p.price (e i) : ℝ))
    (fun _ _ => by positivity) (mem_univ i)

theorem level_more (u v : ℕ) (e : Word n) :
    p.level (Fin.cons (u+1,v) e) ≤
    p.level (Fin.cons (u,v) e) + ((g.p+(2*g.M+3)*p.gap:ℕ):ℝ) := by
  rw [level_cons,level_cons,add_right_comm _ (p.step * p.level e)]
  exact add_le_add_left (by exact_mod_cast p.price_left u v) _

theorem mass_more (u v : ℕ) (e : Word n) :
    p.mass (Fin.cons (u+1,v) e) ≤ p.mass (Fin.cons (u,v) e) + ((g.q:ℝ)-10) := by
  have h := mul_le_mul_of_nonneg_left (p.level_more u v e) p.step_pos.le
  rw [mul_add] at h
  have hw : wt g (u+1,v) = wt g (u,v)+g.p := by simp [wt,Nat.mul_succ,add_right_comm]
  have he : (g.p:ℝ)+g.q = g.N := by exact_mod_cast g.sum
  rw [mass,mass,wt_cons,wt_cons,hw]
  push_cast
  linarith [p.price_cap]

end Profile

end

end PierceQuarter
