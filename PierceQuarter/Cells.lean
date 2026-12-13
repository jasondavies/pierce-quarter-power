/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Runs

/-!
# Subdivision of a real dyadic interval

Use equal half-open cells inside [A,2A). Strict decrease keeps all
visits to a given cell consecutive. Summing the window estimate over
the cells introduces the main power of a.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

variable {g : Gauge} {a b n d : ℕ} {A B : ℝ} {p : Profile g}

/-- All indices of positive terms in the half-open interval $[A,2A)$. -/
def visits (a b : ℕ) (A : ℝ) :=
  (range (P a b)).filter fun i => A ≤ orb a b i ∧ (orb a b i:ℝ) < 2*A

@[simp] theorem mem_visits {i : ℕ} :
    i ∈ visits a b A ↔ i < P a b ∧ A ≤ orb a b i ∧ (orb a b i:ℝ) < 2*A := by
  simp [visits]

namespace Band

theorem cell_bound (h : Band a A p n d) (hB : A ≤ B) (hB' : B ≤ 2*A) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k < P a b ∧ B ≤ orb a b k ∧
        (orb a b k:ℝ)*2^(p.rate+10) ≤ B*2^(p.rate+10)+B) :
    s.card ≤ 2^(d+tax p.l+1) := by
  rcases s.eq_empty_or_nonempty with rfl|he
  · simp
  let i := s.min' he
  let j := s.max' he
  have hh : s.card ≤ j+1-i := by
    rw [← Nat.card_Icc]
    exact card_le_card (fun k hk => mem_Icc.mpr ⟨s.min'_le k hk,s.le_max' k hk⟩)
  have hn : n ≤ 2^(d+tax p.l) :=
    h.length.trans ((show 100*p.l ≤ d+tax p.l by unfold tax; omega).trans
      Nat.lt_two_pow_self.le)
  rw [pow_succ]
  by_cases hi : i+n ≤ j
  · have hj := hs j (s.max'_mem he)
    have hm := h.run hB hB' hj.1 hj.2.1 (hs i (s.min'_mem he)).2.2
      (by omega : i+(j-(i+n))+n ≤ j)
    omega
  · omega

theorem visits_bound (h : Band a A p n d) :
    (visits a b A).card ≤ 2^(p.rate+10+(d+tax p.l+1)) := by
  let T : ℕ := 2^(p.rate+10)
  let B (k : ℕ) := A+A*k/T
  let s (k : ℕ) := (range (P a b)).filter fun i =>
    B k ≤ orb a b i ∧ (orb a b i:ℝ)*T ≤ B k*T+B k
  have ht : 0 < (T:ℝ) := by unfold T; positivity
  have ha := h.pos
  have hl (k) : A ≤ B k := le_add_of_nonneg_right (by positivity)
  have hh : visits a b A ⊆ (range T).biUnion s := by
    intro i hi
    obtain ⟨hi,hx,hx'⟩ := mem_visits.mp hi
    let v := ((orb a b i:ℝ)-A)*T/A
    let k := ⌊v⌋₊
    have hv : 0 ≤ v := div_nonneg (mul_nonneg (sub_nonneg.mpr hx) ht.le) ha.le
    have hk : k < T := by
      apply (Nat.floor_lt hv).mpr
      unfold v
      rw [div_lt_iff₀ ha]
      nlinarith
    have hu := (le_div_iff₀ ha).mp (Nat.floor_le hv)
    have hw := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one v)
    change (k:ℝ)*A ≤ ((orb a b i:ℝ)-A)*T at hu
    change ((orb a b i:ℝ)-A)*T < ((k:ℝ)+1)*A at hw
    have he : B k*T = A*T+A*k := by unfold B; field_simp
    refine mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_filter.mpr ⟨mem_range.mpr hi,?_,?_⟩⟩
    · apply le_of_mul_le_mul_right _ ht
      linarith
    · linarith [hl k]
  refine ((card_le_card hh).trans card_biUnion_le).trans ?_
  rw [pow_add]
  change ∑ k ∈ range T, (s k).card ≤ T * 2^(d+tax p.l+1)
  have hsum : ∑ _k ∈ range T, 2^(d+tax p.l+1) = T * 2^(d+tax p.l+1) := by
    simp
  rw [← hsum]
  apply sum_le_sum
  intro k hk
  have hk' : (k:ℝ) < T := by exact_mod_cast mem_range.mp hk
  have hu : B k ≤ 2*A := by
    unfold B
    have : A*k/T ≤ A := (div_le_iff₀ ht).mpr (by nlinarith)
    linarith
  refine h.cell_bound (b := b) (hl k) hu _ ?_
  intro i hi
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  exact ⟨mem_range.mp hi,by simpa [T] using hv⟩

end Band

end PierceQuarter
