/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.WindowBound
public import PierceQuarter.Normal

/-!
# Embedding actual orbit segments in the column model

Index rows by possible starting positions of windows inside a single
short interval. Use its left endpoint B and C=a/B for scaling. The
start coordinate is injective, and rescaling any monomial gives an
integer column. At most n final terms are missed by the starts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

variable {g : Gauge} {a b n d i j : ℕ} {A B : ℝ} {p : Profile g}

/-- Conditions on the integer heights, width, and window length for one band. -/
structure Band (a : ℕ) (A : ℝ) (p : Profile g) (n d : ℕ) : Prop where
  pos : 0 < A
  left : 2*A ≤ 2^g.p
  right : (a:ℝ)/A ≤ 2^g.q
  lower : two (g.q-6) ≤ (a:ℝ)/(2*A)
  slack : p.rate+16 ≤ g.q
  length : n ≤ 100*p.l
  large : 1000 ≤ p.l
  square : p.l^2 ≤ g.N
  cutoff : (maximum g.N p.l:ℝ) ≤ g.p*p.step^n
  number : logCount g.M p.step n ≤ d*Real.log 2
  room : d+tax p.l < limit p.l

private theorem scaled_normal {ι : Type} (U V : Fin n → ι → ℕ) {C : ℝ}
    (hb : 0 < B) (hc : 0 < C) (hb' : B ≤ 2^g.p) (hc' : C ≤ 2^g.q) :
    Scaled g (fun i j => B⁻¹*(U i j:ℝ)) (fun i j => C⁻¹*(V i j:ℝ)) := by
  intro e
  refine ⟨∏ i, B^(e i).1 * C^(e i).2, prod_pos fun i _ => by positivity,?_,?_⟩
  · rw [Gauge.wt,← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun i _ => by positivity) ?_
    intro i _
    rw [pow_add,pow_mul,pow_mul]
    gcongr
  · intro j
    refine ⟨((power U V e j:ℕ):ℤ),?_⟩
    unfold power
    rw [Int.cast_natCast,Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [Nat.cast_mul,Nat.cast_pow,mul_mul_mul_comm (B^_) (C^_),
      ← mul_pow,mul_inv_cancel_left₀ hb.ne',mul_inv_cancel_left₀ hc.ne']

namespace Band

theorem scales (h : Band a A p n d) (hB : A ≤ B) (hB' : B ≤ 2*A) :
    let C := (a:ℝ)/B
    two (g.q-6) ≤ C ∧ (2:ℝ)^(p.rate+10) ≤ C ∧ C ≤ (2:ℝ)^g.q := by
  have hp := h.pos.trans_le hB
  have hv := (h.lower.trans (div_le_div_of_nonneg_left (by positivity) hp hB'))
  have hr : ((p.rate+10:ℕ):ℝ) ≤ g.q-6 := by
    have ht : (p.rate:ℝ)+16 ≤ g.q := by exact_mod_cast h.slack
    push_cast
    linarith
  have he : (2:ℝ)^(p.rate+10) ≤ two (g.q-6) := by
    rw [← two_nat]; exact two_mono hr
  exact ⟨hv,he.trans hv,(div_le_div_of_nonneg_left (by positivity) h.pos hB).trans h.right⟩

theorem run (h : Band a A p n d) (hB : A ≤ B) (hB' : B ≤ 2*A)
    (hj : j < P a b) (hz : B ≤ orb a b j)
    (ht : (orb a b i:ℝ)*2^(p.rate+10) ≤ B*2^(p.rate+10)+B)
    {m : ℕ} (hi : i+m+n ≤ j) :
    m+1 ≤ 2^(d+tax p.l) := by
  let C := (a:ℝ)/B
  let f (k : Fin (n+1)) (r : Fin (m+1)) := i + r.val + k.val
  let U k r := orb a b (f k r)
  let V k r := qq a b (f k r)
  let x k r := B⁻¹ * (U k r:ℝ)
  let y k r := C⁻¹ * (V k r:ℝ)
  have hp := h.pos.trans_le hB
  obtain ⟨h1,h2,h3⟩ := h.scales hB hB'
  have hc : 0 < C := (two_pos _).trans_le h1
  have he : B*C = (a:ℝ) := mul_div_cancel₀ _ hp.ne'
  have hf (k r) : i ≤ f k r ∧ f k r ≤ j := by unfold f; omega
  have hg (k r) : f k r < P a b := (hf k r).2.trans_lt hj
  have hu : 3*(2:ℝ)^(p.rate+5) ≤ 2^(p.rate+10) := by
    rw [show p.rate+10 = 5+(p.rate+5) by omega,pow_add (2:ℝ) 5]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hn (k r) : |x k r-1| * 2^(p.rate+5) ≤ 1 ∧ |y k r-1| * 2^(p.rate+5) ≤ 1 := by
    refine close_pair hp (one_le_pow₀ (by norm_num)) hu h2 ?_ ?_ (Nat.cast_nonneg _) ?_ ?_
    · exact hz.trans (Nat.cast_le.mpr (orb_antitone a b (hf k r).2))
    · exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (orb_antitone a b (hf k r).1)) (by positivity)).trans ht
    · rw [he]; unfold U V; exact_mod_cast (quot_bounds (hg k r)).1
    · rw [he]; unfold U V; exact_mod_cast (quot_bounds (hg k r)).2
  have hw : Window p x y C := by
    refine ⟨h1,fun k r => (hn k r).1,fun k r => (hn k r).2,?_⟩
    intro k r
    apply normal_pair hp hc
    rw [he]
    unfold U V
    exact_mod_cast orb_div (hg k.castSucc r)
  have hx : Function.Injective (x 0) := by
    intro r s hr
    have heq : U 0 r = U 0 s := by
      exact_mod_cast mul_left_cancel₀ (inv_ne_zero hp.ne') hr
    have hf' := orb_inj (hg 0 r) (hg 0 s) heq
    apply Fin.ext
    unfold f at hf'
    omega
  have hs : Scaled g x y := scaled_normal U V hp hc (hB'.trans h.left) h3
  simpa only [Fintype.card_fin] using hw.local_bound hs hx h.length h.large h.square h.cutoff
    h.number h.room

end Band

end PierceQuarter
