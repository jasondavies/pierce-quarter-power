/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Representatives

/-!
# Moving a factor along the window without increasing the charge

The relation between successive positions replaces a mixed factor
by a linear combination of lower-degree monomials. The margin on the
geometric ratio ensures that the grade does not increase. We also
bound the grade needed to multiply by a power of the first coordinate
translated by a real constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Finset Submodule Module

namespace PierceQuarter

section

namespace Profile
variable {g : Gauge} {n : ℕ}
variable (p : Profile g)

private theorem level_split (e : Word n) (i : Fin n) : p.level e =
    p.step^i.val * (p.price (e i):ℝ) +
    ∑ j ∈ univ.erase i, p.step^j.val * (p.price (e j):ℝ) :=
  (add_sum_erase _ _ (mem_univ i)).symm

theorem level_plus (e : Word n) (i : Fin n) :
    p.level (e+Pi.single i (1,0)) ≤ p.level e + p.step^i.val * ((g.p+(2*g.M+3)*p.gap:ℕ):ℝ) := by
  rw [p.level_split _ i,p.level_split _ i]
  rw [add_right_comm _ (∑ j ∈ univ.erase i, p.step^j.val * (p.price (e j):ℝ)),← mul_add]
  apply add_le_add
  · rw [Pi.add_apply,Pi.single_eq_same]
    have hs := p.step_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := p.price_left (e i).1 (e i).2
    change (p.price ((e i).1+1,(e i).2):ℝ) ≤ _
    exact_mod_cast h
  · apply le_of_eq
    refine sum_congr rfl (fun j hj => ?_)
    rw [Pi.add_apply,Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero]

theorem level_pair (e : Word n) (i : Fin n) :
    p.level e + p.step^i.val * (g.N) ≤ p.level (e+Pi.single i (1,1)) := by
  rw [p.level_split _ i,p.level_split _ i]
  rw [add_right_comm _ (∑ j ∈ univ.erase i, p.step^j.val * (p.price (e j):ℝ)),← mul_add]
  apply add_le_add
  · rw [Pi.add_apply,Pi.single_eq_same]
    have hs := p.step_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast p.price_pair (e i).1 (e i).2
  · apply le_of_eq
    refine sum_congr rfl (fun j hj => ?_)
    rw [Pi.add_apply,Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero]

theorem pair_next (e : Word (n+1)) (i : Fin n) :
    p.level (e+Pi.single i.succ (1,0)) ≤ p.level (e+Pi.single i.castSucc (1,1)) := by
  refine (p.level_plus _ _).trans (le_trans ?_ (p.level_pair _ _))
  rw [Fin.val_succ,Fin.val_castSucc,pow_succ,mul_assoc]
  have h := p.step_pos
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (p.price_cap.trans (by linarith)) (by positivity))

theorem pair_early (e : Word (n+1)) (i : Fin (n+1))
    (h : p.level (e+Pi.single i (1,1)) ≤ g.p*p.step^n) : i.val < n := by
  by_contra! hf
  have hi : i.val = n := by omega
  have he := (p.level_pair e i).trans h
  rw [hi] at he
  have ho := p.step_pos
  have hg : (0:ℝ) < g.N := by exact_mod_cast (show 0 < g.N by have := g.big; omega)
  have hq : (g.p:ℝ) < g.N := by exact_mod_cast (show g.p < g.N by have := g.qp; have := g.sum; omega)
  linarith [p.level_nn e, mul_lt_mul_of_pos_right hq (show 0 < p.step^n by positivity)]

end Profile

end

section

variable {ι : Type}

variable {n : ℕ} {g : Gauge} {p : Profile g} {x y : Stream ι (n+1)} {C : ℝ}

theorem deg_single (e : Word n) (i : Fin n) (u v : ℕ) :
    degree (e+Pi.single i (u,v)) = degree e + (u+v) := by
  have h : degree (Pi.single i (u,v)) = u+v := by
    unfold degree
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [← h,degree,degree,degree,← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
  omega

theorem split_word {e : Word n} (h : ¬pureExp e) :
    ∃ (i : Fin n) (f : Word n), e = f + Pi.single i (1,1) := by
  unfold pureExp at h
  push Not at h
  obtain ⟨i,h1,h2⟩ := h
  refine ⟨i,fun j => if j=i then ((e j).1-1,(e j).2-1) else e j,?_⟩
  ext j
  · by_cases hj : j = i
    · subst j
      simp
      omega
    · simp [hj,Pi.single_eq_of_ne]
  · by_cases hj : j = i
    · subst j
      simp
      omega
    · simp [hj,Pi.single_eq_of_ne]

theorem Window.mixed_eq (w : Window p x y C) (e : Word (n+1)) (i : Fin n) :
    power x y (e+Pi.single i.castSucc (1,1)) =
    power x y e - C⁻¹ • power x y (e+Pi.single i.succ (1,0)) := by
  ext j
  simp only [power_mul,power_unit,pow_one,pow_zero,mul_one,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,w.link]
  ring

theorem Window.reduce (w : Window p x y C) (V : Submodule ℝ (ι → ℝ))
    (h : ∀ e, pureExp e → p.level e ≤ g.p*p.step^n → power x y e ∈ V)
    (e : Word (n+1)) (he : p.level e ≤ g.p*p.step^n) : power x y e ∈ V := by
  induction e using (measure (fun f : Word (n+1) => degree f)).wf.induction with
  | h e ih =>
    change ∀ f : Word (n+1), degree f < degree e → p.level f ≤ g.p*p.step^n →
      power x y f ∈ V at ih
    by_cases hu : pureExp e
    · exact h e hu he
    obtain ⟨i,f,rfl⟩ := split_word hu
    let k : Fin n := ⟨i.val,p.pair_early f i he⟩
    have hi : i = k.castSucc := Fin.ext rfl
    rw [hi] at he ih ⊢
    rw [w.mixed_eq f k]
    have hf : p.level f ≤ g.p*p.step^n := by
      have hs := p.step_pos
      exact (le_add_of_nonneg_right (by positivity)).trans
        ((p.level_pair f k.castSucc).trans he)
    have hv := (p.pair_next f k).trans he
    have h1 : degree f < degree (f+Pi.single k.castSucc (1,1)) := by
      rw [deg_single]
      omega
    have h2 : degree (f+Pi.single k.succ (1,0)) < degree (f+Pi.single k.castSucc (1,1)) := by
      rw [deg_single,deg_single]
      omega
    have a := ih f h1 hf
    have b := ih _ h2 hv
    exact sub_mem a (V.smul_mem C⁻¹ b)

end

section

variable {ι : Type}

namespace Profile
variable {n : ℕ} {g : Gauge} {p : Profile g} {x y : Stream ι (n+1)} {S : ℝ}
variable {f : ι → ℝ}

theorem multiply_first (h : f ∈ p.space x y S) :
    x 0 * f ∈ p.space x y (S+4*g.N) := by
  unfold space at h
  induction h using span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul a u _ hu => rw [mul_smul_comm]; exact smul_mem _ _ hu
  | mem u hu =>
    obtain ⟨e,he,rfl⟩ := hu
    have hm : x 0 * power x y e =
        power x y (e + (Pi.single (0:Fin (n+1)) ((1,0):ℕ×ℕ) : Word (n+1))) := by
      ext j
      simp only [Pi.mul_apply,power_mul,power_unit,pow_one,pow_zero,one_mul,mul_comm]
    rw [hm]
    apply mem_space
    refine (p.level_plus e 0).trans (add_le_add he ?_)
    rw [Fin.val_zero,pow_zero,one_mul]
    exact_mod_cast (p.price_limit.trans (show g.N ≤ 4*g.N by omega))

theorem multiply_affine (h : f ∈ p.space x y S) (z : ℝ) (t : ℕ) :
    (fun i => (x 0 i-z)^t * f i) ∈ p.space x y (S+4*g.N*t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    have ht : S+4*g.N*(↑(t+1):ℝ) = S+4*g.N*t+4*g.N := by push_cast; ring
    rw [ht]
    have hl := space_mono (show S+4*g.N*t ≤ S+4*g.N*t+4*g.N by
      exact le_add_of_nonneg_right (by positivity)) ih
    refine (show (fun i => (x 0 i-z)^(t+1) * f i) =
      x 0 * (fun i => (x 0 i-z)^t * f i) - z • (fun i => (x 0 i-z)^t * f i)
      from ?_).symm ▸ sub_mem (multiply_first ih) (smul_mem _ _ hl)
    ext i
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring

end Profile

end

end PierceQuarter
