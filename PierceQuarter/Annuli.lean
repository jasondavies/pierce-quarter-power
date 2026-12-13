/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination

/-!
# Separating a finite sample on the line

The shortest interval containing a quarter of the sample provides a
centre and a length. Discard a thin annulus about this centre. The sets
left inside and outside it each have at most three quarters of the rows.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset

namespace PierceQuarter

section

variable {ι : Type}

variable {s : Finset ι} {x : ι → ℝ}

def band (s : Finset ι) (x : ι → ℝ) (a b : ℝ) :=
  s.filter fun i => a ≤ x i ∧ x i ≤ b

private theorem endpoints (x : ι → ℝ) {t : Finset ι} (ht : t.Nonempty) :
    ∃ i ∈ t, ∃ j ∈ t, t ⊆ band t x (x i) (x j) := by
  obtain ⟨i,hi,hm⟩ := exists_min_image t x ht
  obtain ⟨j,hj,hM⟩ := exists_max_image t x ht
  exact ⟨i,hi,j,hj,fun k hk => mem_filter.mpr ⟨hk,hm k hk,hM k hk⟩⟩

theorem shortest (hx : Function.Injective x) (hs : 8 ≤ s.card) :
    ∃ a b : ℝ, a < b ∧ s.card ≤ 4*(band s x a b).card ∧
    ∀ c d : ℝ, d-c < b-a → 4*(band s x c d).card < s.card := by
  classical
  let t := (s ×ˢ s).filter (fun ij => s.card ≤ 4*(band s x (x ij.1) (x ij.2)).card)
  have ht : t.Nonempty := by
    obtain ⟨i,hi,j,hj,h⟩ := endpoints x (show s.Nonempty from card_pos.mp (by omega))
    exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,
      (card_le_card h).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))⟩⟩
  obtain ⟨ij,hij,hmin⟩ := exists_min_image t (fun ij => x ij.2 - x ij.1) ht
  have hh : s.card ≤ 4*(band s x (x ij.1) (x ij.2)).card := (mem_filter.mp hij).2
  refine ⟨x ij.1,x ij.2,?_,hh,?_⟩
  · by_contra! he
    have h1 : (band s x (x ij.1) (x ij.2)).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
      obtain ⟨_,h3,h4⟩ := mem_filter.mp hj
      exact hx (by linarith)
    omega
  · intro c d hd
    by_contra! h
    let u := band s x c d
    have hu : u.Nonempty := card_pos.mp (show 0 < (band s x c d).card by omega)
    obtain ⟨i,hi,j,hj,hsub⟩ := endpoints x hu
    obtain ⟨hi',hc,_⟩ := mem_filter.mp hi
    obtain ⟨hj',_,hd'⟩ := mem_filter.mp hj
    have h' : u ⊆ band s x (x i) (x j) := by
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_filter.mp (hsub hk)).2⟩
    have hm := hmin (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi',hj'⟩,
      h.trans (Nat.mul_le_mul_left _ (card_le_card h'))⟩)
    dsimp at hm
    linarith

def ball (s : Finset ι) (x : ι → ℝ) (z R : ℝ) := s.filter fun i => |x i-z| ≤ R

theorem radii (hx : Function.Injective x) (hs : 8 ≤ s.card) :
    ∃ z D : ℝ, 0 < D ∧ s.card ≤ 4*(ball s x z (D/2)).card ∧
      4*(ball s x z D).card ≤ 3*s.card := by
  classical
  obtain ⟨a,b,hab,hsmall,hmin⟩ := shortest hx hs
  let z := (a+b)/2
  let D := b-a
  have hd : 0 < D := sub_pos.mpr hab
  refine ⟨z,D,hd,?_,?_⟩
  · refine hsmall.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    obtain ⟨hi',h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',abs_le.mpr (by unfold z D; constructor <;> linarith)⟩
  · let u := band s x (z-D) (z-D/3)
    let v := band s x (z-D/3) (z+D/3)
    let w := band s x (z+D/3) (z+D)
    have hu : 4*u.card < s.card := hmin _ _ (by unfold D; linarith)
    have hv : 4*v.card < s.card := hmin _ _ (by unfold D; linarith)
    have hw : 4*w.card < s.card := hmin _ _ (by unfold D; linarith)
    have he : ball s x z D ⊆ u ∪ v ∪ w := by
      intro i hi
      obtain ⟨hi',hr⟩ := mem_filter.mp hi
      rw [abs_le] at hr
      simp only [u,v,w,mem_union,band,mem_filter,hi',true_and]
      rcases le_total (x i) (z-D/3) with h|h
      · exact Or.inl (Or.inl ⟨by linarith,h⟩)
      rcases le_total (x i) (z+D/3) with h'|h'
      · exact Or.inl (Or.inr ⟨h,h'⟩)
      · exact Or.inr ⟨h',by linarith⟩
    have := (card_le_card he).trans (card_union_le _ _)
    have := card_union_le u v
    omega

end

section

variable {ι : Type}

private theorem slice {l m : ℕ} (q : ℕ → ℕ) (hq : q (l+1) ≤ m) :
    ∃ i ≤ l, (l+1)*q (i+1) ≤ (l+1)*q i + m := by
  by_contra! h
  have hh (i : ℕ) (hi : i ≤ l) : (i+1)*m < (l+1)*q (i+1) := by
    induction i with
    | zero => simpa using (lt_of_le_of_lt (Nat.le_add_left _ _) (h 0 hi))
    | succ i ih =>
      rw [add_mul,one_mul]
      exact lt_trans (Nat.add_lt_add_right (ih (by omega)) _) (h _ hi)
  exact (hh l le_rfl).not_ge (Nat.mul_le_mul_left _ hq)

theorem split_rows {s : Finset ι} {x : ι → ℝ} (hx : Function.Injective x)
    (hs : 8 ≤ s.card) (l : ℕ) :
    ∃ (u v : Finset ι) (z R h : ℝ), u ⊆ s ∧ v ⊆ s ∧
      4*u.card ≤ 3*s.card ∧ 4*v.card ≤ 3*s.card ∧
      l*s.card ≤ (l+1)*(u.card+v.card) ∧
      0 < R ∧ 0 ≤ h ∧ R ≤ (2:ℝ)*(l+1)*h ∧
      (∀ i ∈ u, |x i-z| ≤ R) ∧ (∀ i ∈ v, R+h ≤ |x i-z|) := by
  obtain ⟨z,D,hd,hmin,hmax⟩ := radii hx hs
  let h := D/(2*((l:ℝ)+1))
  let r (i : ℕ) := D/2 + i*h
  have hh : 0 ≤ h := by unfold h; positivity
  have he : (2:ℝ)*(l+1)*h = D := mul_div_cancel₀ _ (by positivity)
  have hr (i : ℕ) : r (i+1) = r i + h := by unfold r; push_cast; ring
  obtain ⟨i,hi,hcount⟩ := slice (l := l) (m := s.card)
    (fun i => (ball s x z (r i)).card) (card_filter_le _ _)
  have hid : r i ≤ D := by
    have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hh
    unfold r
    linarith
  let u := ball s x z (r i)
  let v := s.filter fun j => ¬|x j-z| ≤ r (i+1)
  have hv : (ball s x z (r (i+1))).card + v.card = s.card :=
    card_filter_add_card_filter_not _
  have hb : ball s x z (D/2) ⊆ ball s x z (r (i+1)) :=
    by
      intro j hj
      have hj' := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj'.1,hj'.2.trans (le_add_of_nonneg_right (by positivity))⟩
  refine ⟨u,v,z,r i,h,filter_subset _ _,filter_subset _ _,?_,?_,?_,?_,hh,
    hid.trans he.ge,fun j hj => (mem_filter.mp hj).2,?_⟩
  · refine le_trans ?_ hmax
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro j hj
    have hj' := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj'.1,hj'.2.trans hid⟩
  · have := card_le_card hb
    omega
  · change (l+1)*(ball s x z (r (i+1))).card ≤ (l+1)*u.card + s.card at hcount
    nlinarith [congrArg (fun a => (l+1)*a) hv]
  · unfold r
    positivity
  · intro j hj
    rw [← hr]
    exact (lt_of_not_ge (mem_filter.mp hj).2).le

end

end PierceQuarter
