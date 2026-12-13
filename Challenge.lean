/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A quarter-power bound for finite Pierce expansions

This independent specification imports only Mathlib. Each theorem is a Comparator
challenge with a deliberate proof hole. Solution.lean proves the same statements.
-/

@[expose] public section

set_option autoImplicit false

namespace PierceQuarter

/-- A finite run starts at b and repeatedly takes the remainder of the fixed dividend a.
The first zero occurs at index n, so exactly n terms are positive before it.
For b = 0 the length is zero. Later entries of the sequence are arbitrary. -/
def Run (a b n : ℕ) (x : ℕ → ℕ) : Prop :=
  x 0 = b ∧ (∀ i < n, 0 < x i ∧ x (i + 1) = a % x i) ∧ x n = 0

/-- Every pair of natural inputs has a finite run. -/
theorem exists_run (a b : ℕ) : ∃ n x, Run a b n x := by
  sorry

/-- The starting value determines the length and all terms through the first zero. -/
theorem unique_run (a b n m : ℕ) (x y : ℕ → ℕ) (hx : Run a b n x) (hy : Run a b m y) :
    n = m ∧ ∀ i ≤ n, x i = y i := by
  sorry

/-- Theorem 1.1. The threshold and error constant are uniform in the starting value. -/
theorem quarter_power :
    ∃ C : ℝ, 0 < C ∧ ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ∀ (b n : ℕ) (x : ℕ → ℕ), 0 < b → b < a → Run a b n x →
        let L := Real.log (Real.log a)
        (n : ℝ) ≤ (a : ℝ) ^ ((1 : ℝ) / 4) *
          Real.exp (L ^ 2 / (2 * Real.log 2) + C * L * Real.log L) := by
  sorry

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
  sorry

/-- Corollary 1.3, first estimate. All admissible dividends are included. -/
theorem uniform :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b n : ℕ) (x : ℕ → ℕ), 0 < b → b < a → Run a b n x →
        (n : ℝ) ≤ C * (a : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  sorry

/-- Corollary 1.3, second estimate. The count is uniform up to the endpoint scales. -/
theorem local_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b n : ℕ) (x : ℕ → ℕ) (A : ℝ),
        0 < b → b < a → Run a b n x → 1 ≤ A → A ≤ a →
        let s := Real.log A / Real.log a
        (((Finset.range n).filter fun i => A ≤ (x i : ℝ) ∧ (x i : ℝ) < 2 * A).card : ℝ)
          ≤ C * (a : ℝ) ^ (s * (1 - s) + ε) := by
  sorry

end PierceQuarter
