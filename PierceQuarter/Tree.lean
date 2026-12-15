/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PierceQuarter.Blocks
public import PierceQuarter.Annuli

/-!
# Separating powers and iteration over subsets

A power of a shifted coordinate separates the groups found in Annuli.
At each split the sums of child sizes and ranks satisfy the inequalities
in `Splits`. A depth bound controls both losses. The last step takes a
sample just large enough to contradict the dimension bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset Module

namespace PierceQuarter

section

variable {l K : ℕ} {z R h : ℝ}

def boost (l K : ℕ) := 2*(l+1)*(attenuation l K + attenuation l K)

theorem amplify (hR : 0 < R) (hh : 0 ≤ h) (hs : R ≤ (2:ℝ)*(l+1)*h) :
    (2:ℝ)^(attenuation l K + attenuation l K) * R^boost l K ≤
      (R+h)^boost l K := by
  have hb : (2:ℝ) ≤ ((R+h)/R)^(2*(l+1)) := by
    rw [add_div,div_self hR.ne']
    have h0 : 0 ≤ h/R := by positivity
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ h/R) _)
    push_cast
    rw [← mul_div_assoc]
    linarith [(le_div_iff₀ hR).mpr (show 1 * R ≤ 2*(l+1)*h by linarith)]
  have hn := pow_le_pow_left₀ (by norm_num) hb (attenuation l K + attenuation l K)
  rw [← pow_mul,div_pow] at hn
  exact (le_div_iff₀ (by positivity)).mp hn

def gain (l K : ℕ) (R h : ℝ) := (2:ℝ)^attenuation l K / (R+h)^boost l K

theorem inside (hR : 0 < R) (hh : 0 ≤ h) (hs : R ≤ (2:ℝ)*(l+1)*h)
    {x : ℝ} (hx : |x-z| ≤ R) :
    |gain l K R h * (x-z)^boost l K| * 2^attenuation l K ≤ 1 := by
  rw [abs_mul,abs_pow,abs_of_pos (show 0 < gain l K R h by unfold gain; positivity)]
  unfold gain
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,
    mul_right_comm,← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (by positivity)).trans (amplify hR hh hs)

theorem outside (hR : 0 < R) (hh : 0 ≤ h) {x : ℝ} (hx : R+h ≤ |x-z|) :
    (2:ℝ)^attenuation l K ≤ |gain l K R h * (x-z)^boost l K| := by
  rw [abs_mul,abs_pow,abs_of_pos (show 0 < gain l K R h by unfold gain; positivity)]
  unfold gain
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)

end

section

variable {ι : Type}

variable {l K : ℕ} {x : ι → ℝ} {V W : Columns ι}

/-- One split retains a fraction l/(l+1) in both size and rank, with the larger
column space W used on the parent. -/
def Splits (l K : ℕ) (V W : Columns ι) : Prop :=
  ∀ (s : Finset ι), 8 ≤ s.card → 2*s.card ≤ 2^K →
    ∃ u v : Finset ι, 4*u.card ≤ 3*s.card ∧ 4*v.card ≤ 3*s.card ∧
      l*s.card ≤ (l+1)*(u.card+v.card) ∧
      l*(rows V u+rows V v) ≤ (l+1)*rows W s

theorem rank_split (hx : Function.Injective x) (hg : Good V (2^K))
    (hw : V ≤ W) (hm : ∀ f ∈ V, ∀ z : ℝ, (fun i => (x i-z)^boost l K * f i) ∈ W) :
    Splits l K V W := by
  intro s hs hcap
  obtain ⟨u,v,z,R,h,hu,hv,h1,h2,h3,hR,hh,h4,h5,h6⟩ := split_rows hx hs l
  refine ⟨u,v,h1,h2,h3,?_⟩
  let P i := gain l K R h * (x i-z)^boost l K
  have hmul (f) (hf : f ∈ V) : P*f ∈ W := by
    have he : P*f = gain l K R h • (fun i => (x i-z)^boost l K * f i) := by
      ext i
      simp [P,mul_assoc]
    rw [he]
    exact W.smul_mem _ (hm f hf z)
  exact combine hg hw hu hv (by omega) hmul
    (fun i hi => inside hR hh h4 (h5 _ hi))
    (fun i hi => outside hR hh (h6 _ hi))

end

section

variable {ι : Type}

private theorem up {a b x y z m u v l : ℕ} (ha : u*a ≤ v*y) (hb : u*b ≤ v*z)
    (hg : l*m ≤ (l+1)*(a+b)) (hr : l*(y+z) ≤ (l+1)*x) :
    u*l^2*m ≤ v*(l+1)^2*x := by
  have hh := Nat.add_le_add ha hb
  rw [← mul_add,← mul_add] at hh
  calc
    _ = u*l*(l*m) := by ring
    _ ≤ u*l*((l+1)*(a+b)) := Nat.mul_le_mul_left _ hg
    _ = l*(l+1)*(u*(a+b)) := by ring
    _ ≤ l*(l+1)*(v*(y+z)) := Nat.mul_le_mul_left _ hh
    _ = v*(l+1)*(l*(y+z)) := by ring
    _ ≤ v*(l+1)*((l+1)*x) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

private theorem down {a m h : ℕ} (hg : 4*a ≤ 3*m) (hd : 3^(h+1)*m ≤ 4^(h+1)) :
    3^h*a ≤ 4^h := by
  rw [pow_succ,pow_succ,mul_assoc] at hd
  have he := (Nat.mul_le_mul_left (3^h) hg).trans hd
  rw [mul_left_comm,mul_comm _ 4] at he
  exact Nat.le_of_mul_le_mul_left he (by decide)

theorem tree {l K h : ℕ} {V : ℕ → Columns ι} {s : Finset ι}
    (h1 : ∀ i ≤ h, 1 ∈ V i)
    (hs : ∀ i < h, Splits l K (V i) (V (i+1)))
    (hm : 2*s.card ≤ 2^K) (hd : 3^h*s.card ≤ 4^h) :
    l^(2*h)*s.card ≤ 8*(l+1)^(2*h)*rows (V h) s := by
  induction h generalizing s with
  | zero =>
    simp at hd
    by_cases he : s.Nonempty
    · have hr := rows_one he (h1 0 le_rfl)
      simp only [Nat.mul_zero,pow_zero,one_mul,mul_one]
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]
  | succ h ih =>
    by_cases hsmall : s.card < 8
    · by_cases he : s.Nonempty
      · have hr := rows_one he (h1 _ le_rfl)
        rw [mul_comm, mul_assoc]
        exact Nat.mul_le_mul hsmall.le
          ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.le_mul_of_pos_right _ hr))
      · rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
        exact Nat.zero_le _
    · obtain ⟨u,v,hu,hv,hg,hr⟩ := hs h (Nat.lt_succ_self h) s (by omega) hm
      have ha := ih (s := u) (fun i hi => h1 i (by omega)) (fun i hi => hs i (by omega))
        (by omega) (down hu hd)
      have hb := ih (s := v) (fun i hi => h1 i (by omega)) (fun i hi => hs i (by omega))
        (by omega) (down hv hd)
      rw [mul_add,mul_one,pow_add,pow_add,← mul_assoc 8]
      exact up ha hb hg hr

end

section

variable {ι : Type}

def limit (l : ℕ) := 10000*l^2
def depth (l : ℕ) := 4*limit l
def tax (l : ℕ) := 160000*l+3

private theorem growth {l : ℕ} (hl : 0 < l) : (l+1)^l ≤ 4*l^l := by
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  have ht : ((l+1:ℝ)/l)^l ≤ 4 := by
    rw [add_div,div_self hp.ne',add_comm]
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/(l:ℝ))) _).trans ?_
    rw [← Real.exp_natCast_mul,mul_one_div,div_self hp.ne']
    linarith [Real.exp_one_lt_three]
  rw [div_pow,div_le_iff₀ (by positivity)] at ht
  exact_mod_cast ht

theorem total_tax {l : ℕ} (hl : 0 < l) :
    8*(l+1)^(2*depth l) ≤ 2^tax l * l^(2*depth l) := by
  have hh : 2*depth l = l*(80000*l) := by unfold depth limit; ring
  rw [hh,pow_mul,pow_mul l l]
  refine (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (growth hl) (80000*l))).trans ?_
  rw [mul_pow,← mul_assoc]
  have he : 8 * 4^(80000*l) = 2^tax l := by
    rw [show (8:ℕ) = 2^3 by decide,show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add]
    unfold tax
    congr 1
    ring
  rw [he]

theorem enough_depth {l m : ℕ} (h : m ≤ 2^limit l) : 3^depth l*m ≤ 4^depth l := by
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [depth,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem sample [Fintype ι] {l K b : ℕ} {V : ℕ → Columns ι}
    (hl : 0 < l) (hk : limit l < K) (hb : b+tax l < limit l)
    (h1 : ∀ i ≤ depth l, 1 ∈ V i)
    (hs : ∀ i < depth l, Splits l K (V i) (V (i+1)))
    (hr : finrank ℝ (V (depth l)) ≤ 2^b) :
    Fintype.card ι ≤ 2^(b+tax l) := by
  by_contra! he
  have hn : 2^(b+tax l)+1 ≤ (univ : Finset ι).card := by rw [card_univ]; exact he
  obtain ⟨s,_,hcard⟩ := exists_subset_card_eq hn
  have hc : s.card ≤ 2^limit l := by
    rw [hcard]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  have hm : 2*s.card ≤ 2^K := by
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hk
  have h := tree h1 hs hm (enough_depth hc)
  have hu := (rows_le_finrank (V (depth l)) s).trans hr
  have hv := h.trans (Nat.mul_le_mul (total_tax hl) hu)
  rw [mul_right_comm,← pow_add,add_comm (tax l),mul_comm _ (l^(2*depth l))] at hv
  have hle := Nat.le_of_mul_le_mul_left hv (pow_pos hl _)
  omega

end

end PierceQuarter
