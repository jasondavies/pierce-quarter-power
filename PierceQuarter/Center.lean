/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Moments

/-!
# The centred product and the lower terms in its expansion

For a pure leading power, split the binomial expansion of the centred
product into the leading term and the remaining terms. The hypothesis on
smaller costs makes the latter small on every tail monomial simultaneously.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

section

variable {g : Gauge} {n : ℕ} {b j : ℕ × ℕ}

theorem coefficient_margin (p : Profile g) (hn : n ≤ 100*p.l)
    (hw : wt g b ≤ 2*g.N^200) (hb : pure b)
    (hj : j ∈ (Site.expansion (g := g) b).erase b) :
    (base g:ℝ)^2 * |binCoef (pos g b,neg g b) j| * two (p.extra j) ≤
      two (p.extra b) / 2^(n+5) := by
  obtain ⟨hp,hq⟩ := exp_sizes g hw
  have h := (mem_erase.mp hj).2
  simp only [Site.expansion,mem_product,mem_range,Nat.lt_succ_iff] at h
  have hd := Site.term_cost hb hj
  have hu : (pos g b).choose j.1 * (neg g b).choose j.2 ≤
      (base g)^(cost g b-cost g j) :=
    g.binom_le (base_pos g) (by omega) (by omega) hb le_rfl le_rfl h.1 h.2
  let k := cost g b-cost g j
  have hk : 1 ≤ k := by unfold k; omega
  have he : 210*p.l*(2+k) + p.gap*cost g j + (n+5) ≤ p.gap * cost g b := by
    have h1 : cost g b = k + cost g j := by omega
    rw [h1,Nat.mul_add p.gap]
    have := Nat.le_mul_of_pos_right p.l hk
    have := p.lp
    unfold Profile.gap
    nlinarith
  have hx : base g ≤ 2^(210*p.l) := by
    rw [mul_comm 210, pow_mul]
    exact Nat.pow_le_pow_left p.large _
  have h1 :
      (base g)^2 * ((pos g b).choose j.1 * (neg g b).choose j.2) *
      2^(p.gap * cost g j) * 2^(n+5) ≤ 2^(p.gap * cost g b) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))).trans ?_
    rw [← pow_add]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _))).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  rw [le_div_iff₀ (by positivity), abs_binCoef,Profile.extra,Profile.extra,two_nat,two_nat]
  exact_mod_cast h1

theorem expansion_count (hw : wt g b ≤ 2*g.N^200) :
    ((Site.expansion (g := g) b).erase b).card ≤ base g ^ 2 := by
  have h := exp_sizes g hw
  refine (card_le_card (erase_subset _ _)).trans ?_
  rw [Site.expansion,card_product,card_range,card_range,sq]
  exact Nat.mul_le_mul h.1 h.2

end

section

variable {ι : Type}

variable {g : Gauge} {n : ℕ} {b : ℕ × ℕ}

theorem centered_form (L : Form ι) (X Y f : ι → ℝ) (hb : pure b) :
    abs (|L (Window.middle g X Y b * f)| - |L (pairPow X Y b * f)|) ≤
      |∑ j ∈ (Site.expansion (g := g) b).erase b,
        binCoef (pos g b,neg g b) j * L (pairPow X Y j * f)| := by
  let c := binCoef (pos g b,neg g b)
  have h : Window.middle g X Y b * f =
      ∑ j ∈ Site.expansion (g := g) b, c j • (pairPow X Y j * f) := by
    ext i
    simp only [Pi.mul_apply,Window.middle,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Site.expansion,pairPow]
    have ht := sub_product (pos g b,neg g b) (X i) (Y i)
    dsimp only at ht
    rw [ht,sum_mul]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _)
  have hc := Site.main_term (g := g) hb
  have h1 : |c b * L (pairPow X Y b * f)| = |L (pairPow X Y b * f)| := by
    rw [abs_mul,hc.2,one_mul]
  have he : L (Window.middle g X Y b * f) =
      c b * L (pairPow X Y b * f) +
      ∑ j ∈ (Site.expansion (g := g) b).erase b, c j * L (pairPow X Y j * f) := by
    rw [h,map_sum,← Finset.add_sum_erase _ (fun j => L (c j • (pairPow X Y j * f))) hc.1]
    simp only [map_smul,smul_eq_mul]
  rw [← h1]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [he,add_sub_cancel_left])

theorem center_difference {p : Profile g} {x y : Stream ι (n+1)}
    {R : ℝ} (hR : 0 ≤ R) (hn : n ≤ 100*p.l) (L : Form ι) (X Y : ι → ℝ)
    (hb : pure b) (hw : wt g b ≤ 2*g.N^200)
    (ih : ∀ j, cost g j < cost g b →
      p.All x y (two (p.extra j)*R) (acts L (pairPow X Y j)))
    (e : Word (n+1)) :
    abs (|L (Window.middle g X Y b * power x y e)| - |L (pairPow X Y b * power x y e)|) ≤
      two (p.mass e) * (two (p.extra b)*R / 2^(n+5)) := by
  refine (centered_form L X Y _ hb).trans ?_
  let S := (Site.expansion (g := g) b).erase b
  let Z := two (p.mass e) * (two (p.extra b)*R / 2^(n+5))
  have hz : 0 ≤ Z := by
    unfold Z
    exact mul_nonneg (two_nn _) (div_nonneg (mul_nonneg (two_nn _) hR) (by positivity))
  let f := fun j => binCoef (pos g b,neg g b) j * L (pairPow X Y j * power x y e)
  have hh (j) (hj : j ∈ S) : (base g:ℝ)^2 * |f j| ≤ Z := by
    have hj' := ih j (Site.term_cost hb hj) e
    rw [acts_apply] at hj'
    unfold f
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj' (abs_nonneg _))
      (by positivity)).trans ?_
    have ha := mul_le_mul_of_nonneg_right (coefficient_margin p hn hw hb hj)
      (mul_nonneg (two_nn (p.mass e)) hR)
    unfold Z
    convert ha using 1 <;> ring
  have hpos : 0 < (base g:ℝ)^2 := pow_pos (by exact_mod_cast base_pos g) _
  apply le_of_mul_le_mul_left _ hpos
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f S) hpos.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast expansion_count hw) hz

end

end PierceQuarter
