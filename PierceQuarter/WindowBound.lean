/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Counting
public import PierceQuarter.Reduction
public import PierceQuarter.Tree

/-!
# The number of starts in a narrow interval

Here the lower bound for the rank on a sample meets the upper bound
from pure powers. The parameters `budget`, `charge` and `maximum`
control the logarithmic size of the columns, the grade per split and
the total grade, respectively.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset Submodule Module

namespace PierceQuarter

variable {ι : Type}
variable {n : ℕ} {g : Gauge} {p : Profile g} {x y : Stream ι (n+1)} {C S : ℝ}

theorem Window.ceiling [Fintype ι] (w : Window p x y C) (hs : S ≤ g.p*p.step^n)
    {b : ℕ} (hb : logCount g.M p.step n ≤ b*Real.log 2) :
    finrank ℝ (p.space x y S) ≤ 2^b := by
  let B := fun f : Codes g p n => power x y (word f)
  let V := span ℝ (Set.range B)
  have hc : Fintype.card (Codes g p n) ≤ 2^b := by
    have hc := (codes_card p n).trans (Real.exp_le_exp.mpr hb)
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hc
    exact_mod_cast hc
  refine le_trans ?_ ((finrank_range_le_card (R := ℝ) B).trans hc)
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  refine w.reduce V ?_ e (le_trans he hs)
  intro f hu hf
  obtain ⟨a,rfl⟩ := Profile.encode hu hf
  exact subset_span ⟨a,rfl⟩

variable {l N : ℕ}

def budget (N l : ℕ) := 1000*l*N
def charge (N l : ℕ) := 4*N*boost l (budget N l)
def maximum (N l : ℕ) := N^2*l^10

theorem budget_big (hl : 1000 ≤ l) (hn : l^2 ≤ N) : limit l < budget N l := by
  unfold limit budget
  have hh : 0 < l^2 := by positivity
  exact (Nat.mul_lt_mul_of_pos_right (show 10000 < 1000*l by omega) hh).trans_le
    (Nat.mul_le_mul_left _ hn)

theorem budget_bound (hl : 1000 ≤ l) (hn : n ≤ 100*l) :
    Profile.bound g n ≤ budget g.N l := by
  have h := g.big
  have hh : 4*n+3+1 ≤ 1000*l := by omega
  have hv := Nat.mul_le_mul_right g.N hh
  rw [add_mul] at hv
  unfold Profile.bound budget
  omega

theorem boost_cost (hl : 1 ≤ l) (hn : 1 ≤ N) :
    boost l (budget N l) ≤ 48000*N*l^3 := by
  have hp : 1 ≤ budget N l := by unfold budget; exact Nat.mul_pos (by omega) hn
  have hh : attenuation l (budget N l) ≤ 2*l*(3*budget N l) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold boost
  calc
    _ ≤ 2*(2*l)*(2*l*(3*budget N l)+2*l*(3*budget N l)) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add hh hh)
    _ = _ := by unfold budget; ring

theorem charge_fit (hl : 1000 ≤ l) (hn : 1 ≤ N) :
    charge N l * depth l ≤ maximum N l := by
  have hh := boost_cost (N := N) (l := l) (by omega) hn
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4*N) hh)).trans ?_
  have hp : 7680000000 ≤ l^5 :=
    le_trans (by decide : 7680000000 ≤ 1000^5) (Nat.pow_le_pow_left hl _)
  calc
    _ = N^2*l^5*7680000000 := by unfold depth limit; ring
    _ ≤ N^2*l^5*l^5 := Nat.mul_le_mul_left _ hp
    _ = _ := by unfold maximum; ring

theorem Good.mono {V : Columns ι} {a b : ℝ} (h : Good V a) (he : a ≤ b) : Good V b := by
  intro κ _ f
  obtain ⟨r,Z,hz,hm,hd⟩ := h f
  exact ⟨r,Z,hz,fun i j => (hm i j).trans he,hd⟩

theorem Window.local_bound [Fintype ι] (w : Window p x y C) (hxy : Scaled g x y)
    (hx : Function.Injective (x 0)) (hn : n ≤ 100*p.l)
    (hl : 1000 ≤ p.l) (hN : p.l^2 ≤ g.N)
    (ha : (maximum g.N p.l:ℝ) ≤ g.p*p.step^n)
    {b : ℕ} (hb : logCount g.M p.step n ≤ b*Real.log 2)
    (htax : b+tax p.l < limit p.l) :
    Fintype.card ι ≤ 2^(b+tax p.l) := by
  let K := budget g.N p.l
  let e := charge g.N p.l
  let S (i : ℕ) : ℝ := (e*i:ℕ)
  let V i := p.space x y (S i)
  have hg : 1 ≤ g.N := by have := g.big; omega
  have hs (i) (hi : i ≤ depth p.l) : S i ≤ (maximum g.N p.l : ℝ) :=
    Nat.cast_le.mpr ((Nat.mul_le_mul_left e hi).trans (charge_fit hl hg))
  have hb' : (maximum g.N p.l:ℝ) ≤ (g.N:ℝ)^20 := by
    have hh : maximum g.N p.l ≤ g.N^20 := by
      unfold maximum
      have ht : p.l ≤ g.N := (Nat.le_self_pow (by decide : 2 ≠ 0) p.l).trans hN
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hg (by decide)
    exact_mod_cast hh
  refine sample (K := K) (V := V) (by omega) (budget_big hl hN) htax
    (fun i _ => p.constant _ _ (Nat.cast_nonneg _)) ?_
    (w.ceiling ((hs _ le_rfl).trans ha) hb)
  intro i hi
  have ht := hs i hi.le
  have hw : Good (V i) (2^K) :=
    Good.mono (Profile.well_conditioned w hn (ht.trans hb') (ht.trans ha) hxy)
      (pow_le_pow_right₀ (by norm_num) (budget_bound hl hn))
  have he : S (i+1) = S i+4*g.N*boost p.l K := by
    unfold S e charge K
    rw [Nat.mul_succ]
    push_cast
    rfl
  have hle : S i ≤ S (i+1) := by
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  refine rank_split (W := V (i+1)) hx hw (Profile.space_mono hle) ?_
  intro f hf z
  unfold V
  rw [he]
  exact Profile.multiply_affine hf z _

end PierceQuarter
