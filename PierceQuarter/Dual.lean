/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Transfer

/-!
# Controlling all moments from the moments below a cutoff

The outer induction is on the number of divisions. In the inner induction
`head_bound` treats a mixed power by removing one factor XY, a large
power by the slack in its grade, and all other pure powers by `one_pure`.
The conclusion `dual` corresponds to Proposition 4.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

section

variable {ι : Type}

namespace Profile
variable {g : Gauge} {p : Profile g} {n : ℕ}
variable {x y : Stream ι (n+1+1)} {C S A V : ℝ} {b : ℕ × ℕ}

theorem large_degree (p : Profile g) (hw : 2*g.N^200 < wt g b) :
    ((b.1+b.2:ℕ):ℝ)+(g.N:ℝ)^20 ≤ p.extra b := by
  have h := g.big
  have hh : g.N^20 ≤ b.1+b.2 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3*g.N)
    calc
      _ ≤ 2*g.N^200 := by
        rw [mul_assoc,← pow_succ']
        have hl : 3*g.N^21 ≤ g.N^200 := (Nat.mul_le_mul_right (g.N^21) (by omega : 3 ≤ g.N)).trans
          (by rw [← pow_succ']; exact Nat.pow_le_pow_right g.pos (by decide : 22 ≤ 200))
        change 3*g.N^21 ≤ 2*g.N^200
        omega
      _ ≤ wt g b := hw.le
      _ ≤ _ := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ g.p3) (Nat.mul_le_mul_right _ g.q3)
  have h1 : b.1+b.2 ≤ 2*cost g b := g.cost_lower _ _
  have hk : 4 ≤ p.gap := by have := p.lp; unfold gap; omega
  have h2 : b.1+b.2+g.N^20 ≤ p.gap * cost g b :=
    le_trans (by omega : b.1+b.2+g.N^20 ≤ 4*cost g b) (Nat.mul_le_mul_right _ hk)
  unfold extra
  exact_mod_cast h2

theorem big_power (w : Window p x y C) (hs : S ≤ (g.N:ℝ)^20)
    (ha : 0 ≤ A) (hv : 0 ≤ V) (L : Form ι) (hc : Control L V)
    (hw : 2*g.N^200 < wt g b) :
    p.All (Fin.tail x) (Fin.tail y) (two (p.extra b)*p.raised S (p.allowance (n+1) S A V))
      (acts L (pairPow (x 0) (y 0) b)) := by
  have h (i : ι) : |pairPow (x 0) (y 0) b i| ≤ two (b.1+b.2:ℕ) := by
    rw [pairPow,abs_mul,abs_pow,abs_pow,two_nat,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (w.xbound _ _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (w.ybound _ _) _) (by positivity) (by positivity)
  refine (p.simple w.tail.xbound w.tail.ybound (mul_nonneg (two_nn _) hv)
    (hc.act (two_nn _) h)).mono ?_
  unfold raised allowance
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) (two_nn _)) (two_nn _))
  rw [← mul_assoc,← mul_assoc,← two_add,← two_add]
  apply mul_le_mul_of_nonneg_right _ hv
  apply two_mono
  unfold loss
  have hnn : 0 ≤ (4*((n+1:ℕ):ℝ)+2)*g.N := by positivity
  linarith only [p.large_degree hw, hs, hnn]

end Profile

end

section

variable {ι : Type}

namespace Profile
variable {g : Gauge} {p : Profile g} {n : ℕ}
variable {x y : Stream ι (n+1+1)} {C S A V : ℝ}

theorem head_bound (w : Window p x y C)
    (hn : n+1 ≤ 100*p.l) (ht : p.Extends (Fin.tail x) (Fin.tail y))
    (hs : 0 ≤ S) (hs' : S ≤ (g.N:ℝ)^20) (hc : S ≤ g.p*p.step^(n+1))
    (ha : 0 ≤ A) (hv : 0 ≤ V) (L : Form ι) (hv' : Control L V) (hl : p.Low x y S A L)
    (b : ℕ × ℕ) :
    p.All (Fin.tail x) (Fin.tail y)
      (two (p.extra b)*p.raised S (p.allowance (n+1) S A V))
      (acts L (pairPow (x 0) (y 0) b)) := by
  induction h : cost g b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    by_cases hw : wt g b ≤ 2*g.N^200
    · by_cases hb : pure b
      · exact one_pure w hn ht hs hs' hc ha hv L hv' hl _ rfl hb hw
          (fun j hj => ih _ (hj.trans_eq h) j rfl)
      · obtain ⟨u,v⟩ := b
        cases u with
        | zero => exact False.elim (hb (Or.inl rfl))
        | succ u =>
          cases v with
          | zero => exact False.elim (hb (Or.inr rfl))
          | succ v =>
            have h1 : cost g (u,v) < k := by rw [← h]; simp [cost,g.cost_succ]
            have h2 := ih _ h1 (u,v) rfl
            have hd := p.raised_nn S (p.allowance_nn (n+1) S ha hv)
            refine (paired_estimate w L u v (mul_nonneg (two_nn _) hd) h2).mono ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (p.mixed_factor u v) hd
    · exact big_power w hs' ha hv L hv' (lt_of_not_ge hw)

theorem above (p : Profile g) {x y : Stream ι (n+1)} {D : ℝ}
    (L : Form ι) (hd : 0 ≤ D) (b : ℕ × ℕ)
    (hh : p.All (Fin.tail x) (Fin.tail y) (two (p.extra b)*p.raised S D)
        (acts L (pairPow (x 0) (y 0) b))) (e : Word n)
    (he : S ≤ p.level (Fin.cons b e)) :
    |L (power x y (Fin.cons b e))| ≤ two (p.mass (Fin.cons b e)) * D := by
  rw [power_cons]
  refine (hh e).trans ?_
  rw [raised,← mul_assoc,← mul_assoc,← two_add,← two_add]
  refine mul_le_mul_of_nonneg_right (two_mono ?_) hd
  rw [p.level_cons] at he
  have h := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr p.step_one)
  rw [p.mass_cons,mass,p.price_real] at *
  linarith

end Profile

end

section

variable {ι : Type}

namespace Profile
variable {g : Gauge} {p : Profile g} {n : ℕ}
variable {x y : Stream ι (n+1)} {C : ℝ}

theorem dual (w : Window p x y C) (hn : n ≤ 100*p.l) : p.Extends x y := by
  induction n with
  | zero =>
    intro S A V hs _ hc ha hv L hL _
    refine (p.simple w.xbound w.ybound hv hL).mono ?_
    rw [pow_zero,mul_one] at hc
    have h : 0 ≤ p.loss 0 S := by
      have he := (mul_le_mul_of_nonneg_left hc p.step_pos.le).trans p.price_last
      have hp := Nat.cast_nonneg (α := ℝ) g.N
      unfold loss
      push_cast
      linarith
    exact (le_mul_of_one_le_left hv (le_two h)).trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    intro S A V hs hs' hc ha hv L hL hl e
    by_cases h : p.level e < S
    · refine (hl e h).trans (mul_le_mul_of_nonneg_left ?_ (two_nn _))
      exact (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
        (le_add_of_nonneg_right (mul_nonneg (two_nn _) hv))
    · have h1 := head_bound w hn (ih w.tail (by omega)) hs hs' hc ha hv L hL hl (e 0)
      have h2 := p.above L (p.allowance_nn _ _ ha hv) _ h1 (Fin.tail e)
        (by simpa using le_of_not_gt h)
      simpa using h2

end Profile
end

end PierceQuarter
