/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter

/-!
# A quarter-power bound for finite Pierce expansions

We transfer all four estimates from the canonical orbit to any sequence satisfying
the division rule through its first zero.
-/

@[expose] public section

set_option autoImplicit false

namespace PierceQuarter

/-- A finite run starts at b and repeatedly takes the remainder of the fixed dividend a.
The first zero occurs at index n, so exactly n terms are positive before it.
For b = 0 the length is zero. Later entries of the sequence are arbitrary. -/
def Run (a b n : ℕ) (x : ℕ → ℕ) : Prop :=
  x 0 = b ∧ (∀ i < n, 0 < x i ∧ x (i + 1) = a % x i) ∧ x n = 0

theorem canonical (a b : ℕ) : Run a b (P a b) (orb a b) := by
  refine ⟨orb_zero a b, ?_, orb_P a b⟩
  exact fun _ hi => ⟨orb_pos_of_lt hi, orb_succ_of_ne (orb_ne_zero_of_lt hi)⟩

variable {a b n : ℕ} {x : ℕ → ℕ}

lemma agrees (h : Run a b n x) (i : ℕ) (hi : i ≤ n) : x i = orb a b i := by
  induction i with
  | zero => exact h.1.trans (orb_zero a b).symm
  | succ i ih =>
    have hh := h.2.1 i hi
    have he := ih (by omega)
    have hn : orb a b i ≠ 0 := he ▸ hh.1.ne'
    rw [hh.2, he, orb_succ_of_ne hn]

theorem length_eq (h : Run a b n x) : n = P a b := by
  apply le_antisymm
  · by_contra! hi
    have hpos := (h.2.1 _ hi).1
    rw [agrees h _ hi.le, orb_P] at hpos
    exact (lt_irrefl _) hpos
  · by_contra! hi
    have hpos := orb_pos_of_lt hi
    rw [← agrees h _ le_rfl, h.2.2] at hpos
    exact (lt_irrefl _) hpos

lemma run_visits (h : Run a b n x) (A : ℝ) :
    ((Finset.range n).filter fun i => A ≤ (x i : ℝ) ∧ (x i : ℝ) < 2 * A) = visits a b A := by
  obtain rfl := length_eq h
  apply Finset.filter_congr
  intro i hi
  rw [agrees h i (Finset.mem_range.mp hi).le]

/-- Every pair of natural inputs has a finite run. -/
theorem exists_run (a b : ℕ) : ∃ n x, Run a b n x := ⟨_, _, canonical a b⟩

/-- The starting value determines the length and all terms through the first zero. -/
theorem unique_run (a b n m : ℕ) (x y : ℕ → ℕ) (hx : Run a b n x) (hy : Run a b m y) :
    n = m ∧ ∀ i ≤ n, x i = y i := by
  have he := (length_eq hx).trans (length_eq hy).symm
  exact ⟨he, fun i hi => (agrees hx i hi).trans (agrees hy i (he ▸ hi)).symm⟩

/-- Theorem 1.1. The threshold and error constant are uniform in the starting value. -/
theorem quarter_power :
    ∃ C : ℝ, 0 < C ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ∀ (b n : ℕ) (x : ℕ → ℕ), 0 < b → b < a → Run a b n x →
        let L := Real.log (Real.log a)
        (n : ℝ) ≤ (a : ℝ) ^ ((1 : ℝ) / 4) *
          Real.exp (L ^ 2 / (2 * Real.log 2) + C * L * Real.log L) := by
  obtain ⟨C, hc, a₀, bound⟩ := P_sharp
  refine ⟨C, hc, a₀, ?_⟩
  intro a ha b n x _ hba h
  rw [length_eq h]
  exact bound a ha b hba

/-- Theorem 1.2. For each fixed c, the same threshold and error constant work for
all starts and all real interval endpoints with c ≤ s ≤ 1 − c. -/
theorem dyadic :
    ∀ c : ℝ, 0 < c → c < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
        ∀ (b n : ℕ) (x : ℕ → ℕ) (A : ℝ),
          0 < b → b < a → Run a b n x → 1 ≤ A → A ≤ a →
          let s := Real.log A / Real.log a
          let L := Real.log (Real.log a)
          c ≤ s → s ≤ 1 - c →
          (((Finset.range n).filter fun i => A ≤ (x i : ℝ) ∧ (x i : ℝ) < 2 * A).card : ℝ)
            ≤ (a : ℝ) ^ (s * (1 - s)) *
              Real.exp (L ^ 2 / (2 * Real.log (1 / s)) + C * L * Real.log L) := by
  intro c hc _
  obtain ⟨C, hC, a₀, bound⟩ := visits_sharp hc
  refine ⟨C, hC, a₀, ?_⟩
  intro a ha b n x A _ _ h hA hA'
  rw [run_visits h A]
  exact bound a ha b A hA hA'

/-- Corollary 1.3, first estimate. All admissible dividends are included. -/
theorem uniform :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b n : ℕ) (x : ℕ → ℕ), 0 < b → b < a → Run a b n x →
        (n : ℝ) ≤ C * (a : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  intro ε hε
  obtain ⟨C, hc, bound⟩ := P_le_quarter hε
  refine ⟨C, hc, ?_⟩
  intro a b n x hb hba h
  rw [length_eq h]
  exact bound a b hb hba

/-- Corollary 1.3, second estimate. The count is uniform up to the endpoint scales. -/
theorem local_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b n : ℕ) (x : ℕ → ℕ) (A : ℝ),
        0 < b → b < a → Run a b n x → 1 ≤ A → A ≤ a →
        let s := Real.log A / Real.log a
        (((Finset.range n).filter fun i => A ≤ (x i : ℝ) ∧ (x i : ℝ) < 2 * A).card : ℝ)
          ≤ C * (a : ℝ) ^ (s * (1 - s) + ε) := by
  intro ε hε
  obtain ⟨C, hc, bound⟩ := visits_le hε
  refine ⟨C, hc, ?_⟩
  intro a b n x A hb hba h hA hA'
  rw [run_visits h A]
  exact bound a b A hb hba hA hA'

end PierceQuarter
