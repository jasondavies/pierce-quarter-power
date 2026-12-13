/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import PierceQuarter.Center

/-!
# Estimates for the induction on the length of a window

When the first position is removed, `rest` is the new cutoff and `raised`
accounts for the change of normalisation. The key step is `one_pure`.
It applies the induction hypothesis on the shorter window to the centred
product, using the smaller-cost estimates only to control its error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PierceQuarter

section

namespace Profile
variable {g : Gauge} {n : ℕ} (p : Profile g)

def rest (S : ℝ) (b : ℕ × ℕ) := max 0 ((S-p.price b)/p.step)
def loss (n : ℕ) (S : ℝ) := (4*(n:ℝ)+2)*g.N-p.step*S
/-- Upper bound for all moments from the low moments A and functional norm V. -/
def allowance (n : ℕ) (S A V : ℝ) := 2^n * A + two (p.loss n S) * V
def raised (S D : ℝ) := two ((p.step-1)*S) * D

theorem rest_nn (S : ℝ) (b : ℕ × ℕ) : 0 ≤ p.rest S b := le_max_left _ _

theorem rest_bound {S : ℝ} (b : ℕ × ℕ) (hs : 0 ≤ S) :
    p.rest S b ≤ S/p.step := max_le (div_nonneg hs p.step_pos.le)
  (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) p.step_pos.le)

theorem rest_caps {S : ℝ} (b : ℕ × ℕ) (hs : 0 ≤ S)
    (h : S ≤ g.p*p.step^(n+1)) :
    p.rest S b ≤ S ∧ p.rest S b ≤ g.p*p.step^n := by
  constructor
  · exact (p.rest_bound b hs).trans (div_le_self hs p.step_one)
  · refine (p.rest_bound b hs).trans ((div_le_iff₀ p.step_pos).mpr ?_)
    rwa [mul_assoc,← pow_succ]

theorem rest_lt {S t : ℝ} {b : ℕ × ℕ} (ht : 0 ≤ t) (h : t < p.rest S b) :
    p.price b+p.step*t < S := by
  have h1 : t < (S-p.price b)/p.step := (lt_max_iff.mp h).resolve_left ht.not_gt
  have := (lt_div_iff₀ p.step_pos).mp h1
  linarith

theorem rest_lower (S : ℝ) (b : ℕ × ℕ) :
    S ≤ p.price b+p.step*p.rest S b := by
  have h : (S-p.price b)/p.step ≤ p.rest S b := le_max_right _ _
  have := (div_le_iff₀ p.step_pos).mp h
  linarith

theorem allowance_nn (n : ℕ) (S : ℝ) {A V : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ V) :
    0 ≤ p.allowance n S A V :=
  add_nonneg (by positivity) (mul_nonneg (two_nn _) hv)

theorem raised_nn (S : ℝ) {D : ℝ} (hd : 0 ≤ D) : 0 ≤ p.raised S D :=
  mul_nonneg (two_nn _) hd

theorem rest_loss (n : ℕ) (S : ℝ) (b : ℕ × ℕ) :
    4 * two (p.loss n (p.rest S b)) * two (2*g.N-(wt g b:ℝ)) ≤
      two (p.extra b) * two ((p.step-1)*S) * two (p.loss (n+1) S) := by
  rw [show (4:ℝ) = two (2:ℕ) by rw [two_nat]; norm_num,← two_add,← two_add,
    ← two_add,← two_add]
  apply two_mono
  have h := p.rest_lower S b
  rw [p.price_real] at h
  have hn : (1000:ℝ) ≤ g.N := by exact_mod_cast g.big
  unfold loss
  push_cast
  linarith

end Profile

end

section

variable {ι : Type}

namespace Profile
variable {g : Gauge} (p : Profile g) {n : ℕ}

private theorem fraction {x y z A B D : ℝ} (n : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : 4*z ≤ B) (hd : D = 2*(2:ℝ)^n*A+B)
    (hx : x ≤ (2:ℝ)^n*(A+D/2^(n+5))+z) (hy : y ≤ x+D/2^(n+5)) :
    y ≤ D := by
  have h1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hn : 0 ≤ D := by rw [hd]; positivity
  have he : (2:ℝ)^n*(D/2^(n+5)) = D/32 := by
    rw [pow_add]
    field_simp
    ring
  have hf := le_mul_of_one_le_left (by positivity : 0 ≤ D / (2:ℝ)^(n+5)) h1
  have ht := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^n) ha
  linarith

theorem balance {S A V : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ V) (b : ℕ × ℕ)
    (n : ℕ) (D : ℝ) (hD : D = p.allowance (n+1) S A V) :
    let R := two (p.extra b)*p.raised S D
    let E := R / 2^(n+5)
    p.allowance n (p.rest S b) (two (p.extra b)*p.raised S A + E)
      (two (2*g.N-(wt g b:ℝ))*V) + E ≤ R := by
  intro R E
  let U := two (p.extra b)*two ((p.step-1)*S)
  have hu : 0 ≤ U := mul_nonneg (two_nn _) (two_nn _)
  have hr : R = 2*(2:ℝ)^n*(two (p.extra b)*p.raised S A)+U*two (p.loss (n+1) S)*V := by
    unfold R U raised
    rw [hD,allowance,pow_succ']
    ring
  let Z := two (p.loss n (p.rest S b))*(two (2*g.N-(wt g b:ℝ))*V)
  have hz : 4*Z ≤ U*two (p.loss (n+1) S)*V := by
    unfold Z U
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (p.rest_loss n S b) hv
  have h1 := mul_nonneg (two_nn (p.extra b)) (p.raised_nn S ha)
  have h2 := mul_nonneg (mul_nonneg hu (two_nn (p.loss (n+1) S))) hv
  exact fraction n h1 h2 hz hr le_rfl le_rfl

theorem below {S A : ℝ} {x y : Stream ι (n+1)} {L : Form ι}
    (ha : 0 ≤ A) (h : p.Low x y S A L) (b : ℕ × ℕ) :
    p.Low (Fin.tail x) (Fin.tail y) (p.rest S b) (two (p.extra b)*p.raised S A)
      (acts L (pairPow (x 0) (y 0) b)) := by
  intro e he
  have hg := p.rest_lt (p.level_nn e) he
  have h1 := h (Fin.cons b e) (by rwa [p.level_cons])
  rw [power_cons] at h1
  refine h1.trans ?_
  rw [raised,← mul_assoc,← mul_assoc,← two_add,← two_add]
  refine mul_le_mul_of_nonneg_right (two_mono ?_) ha
  have hh := mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr p.step_one)
  rw [p.mass_cons,mass,p.price_real] at *
  linarith

end Profile

end

section

variable {ι : Type}

namespace Profile
variable {g : Gauge} {p : Profile g} {n : ℕ}

/-- The induction hypothesis after discarding the first division. -/
def Extends (p : Profile g) (x y : Stream ι (n+1)) : Prop :=
  ∀ {S A V : ℝ}, 0 ≤ S → S ≤ (g.N:ℝ)^20 → S ≤ g.p*p.step^n →
    0 ≤ A → 0 ≤ V → ∀ L : Form ι, Control L V → p.Low x y S A L →
    p.All x y (p.allowance n S A V) L

variable {x y : Stream ι (n+1+1)} {C S A V : ℝ}

theorem one_pure (w : Window p x y C)
    (hn : n+1 ≤ 100*p.l) (ht : p.Extends (Fin.tail x) (Fin.tail y))
    (hs : 0 ≤ S) (hs' : S ≤ (g.N:ℝ)^20) (hc : S ≤ g.p*p.step^(n+1))
    (ha : 0 ≤ A) (hv : 0 ≤ V) (L : Form ι) (hv' : Control L V) (hl : p.Low x y S A L)
    (D : ℝ) (hd : D = p.allowance (n+1) S A V)
    {b : ℕ × ℕ} (hb : pure b) (hw : wt g b ≤ 2*g.N^200)
    (ih : ∀ j, cost g j < cost g b →
      p.All (Fin.tail x) (Fin.tail y) (two (p.extra j)*p.raised S D)
        (acts L (pairPow (x 0) (y 0) j))) :
    p.All (Fin.tail x) (Fin.tail y) (two (p.extra b)*p.raised S D)
      (acts L (pairPow (x 0) (y 0) b)) := by
  let E := two (p.extra b)*p.raised S D / 2^(n+5)
  let Z := Window.middle g (x 0) (y 0) b
  let U := pairPow (x 0) (y 0) b
  have hd' : 0 ≤ D := by rw [hd]; exact p.allowance_nn _ _ ha hv
  have he : 0 ≤ E := div_nonneg
    (mul_nonneg (two_nn _) (p.raised_nn _ hd')) (by positivity)
  have heq (e : Word (n+1)) :
      abs (|L (Z*power (Fin.tail x) (Fin.tail y) e)| -
        |L (U*power (Fin.tail x) (Fin.tail y) e)|) ≤ two (p.mass e)*E :=
    center_difference (p.raised_nn S hd') (by omega : n ≤ 100*p.l)
      L (x 0) (y 0) hb hw ih e
  have hc' := p.rest_caps b hs hc
  have hl' : p.Low (Fin.tail x) (Fin.tail y) (p.rest S b)
      (two (p.extra b)*p.raised S A + E) (acts L Z) := by
    intro e h
    rw [acts_apply,mul_add]
    have h1 := p.below ha hl b e h
    change |L (U * power (Fin.tail x) (Fin.tail y) e)| ≤ _ at h1
    linarith only [h1,(abs_le.mp (heq e)).2]
  have hth := ht (p.rest_nn _ _) (hc'.1.trans hs') hc'.2
    (add_nonneg (mul_nonneg (two_nn _) (p.raised_nn _ ha)) he)
    (mul_nonneg (two_nn (2*g.N-(wt g b:ℝ))) hv) _ (hv'.act (two_nn _) (w.small_middle hb)) hl'
  intro e
  have hb' := mul_le_mul_of_nonneg_left (p.balance ha hv b n D hd) (two_nn (p.mass e))
  change |L (U*power (Fin.tail x) (Fin.tail y) e)| ≤ _
  have ht' := hth e
  rw [acts_apply] at ht'
  rw [mul_add] at hb'
  linarith only [ht', (abs_le.mp (heq e)).1, hb']

end Profile

end

end PierceQuarter
