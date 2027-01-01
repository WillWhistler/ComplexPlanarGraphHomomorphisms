module

public import SymPlGH.Structure.Sheet.Presentation

/-!
# Moving the couplings `± i` into the Hadamard factor: the moments at the bit vector `0`

The step `GridPresentation.absorb`
moves every bit with coupling `± i` into the index. On each side, the moment of a class with
bit vector `0` after the step is the moment before the step of the class with the same index
and bit vector `0`, times a sign (`absorb_leftMoment_zero`, `absorb_rightMoment_zero`). Hence
if the moments at the bit vector `0` satisfy the profile law before the step (at each degree
they are multiples of one number by roots of unity or by zero), they do after it
(`absorb_leftProfileLawAtZero`, `absorb_rightProfileLawAtZero`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure

/-- **The profile law for the moments at the bit vector `0`**, on one side: at each degree `d`
there is one number `μ` such that the moment of every class with bit vector `0` is zero or `μ`
times a root of unity. -/
def ProfileLawAtZero {n : ℕ} {C E : Type} (core : Fin n → C) (word : Fin n → E → Bool)
    (θ : Fin n → ℂ) : Prop :=
  ∀ d : ℕ, ∃ μ : ℂ, ∀ a : C,
    labelMoment core word θ a (fun _ => false) d = 0 ∨
      ∃ ζ : ℂ, IsOfFinOrder ζ ∧ labelMoment core word θ a (fun _ => false) d = ζ * μ

theorem wordSign_eq_one_or_neg_one {E : Type} [Fintype E] (b s : E → Bool) :
    wordSign b s = 1 ∨ wordSign b s = -1 := by
  classical
  unfold wordSign
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => left; rw [Finset.prod_empty]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj]
    split_ifs
    · rcases ih with h | h <;> rw [h] <;> norm_num
    · rwa [one_mul]

namespace GridPresentation

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (P : GridPresentation A)

/-- One side of the step: the moments at the bit vector `0` after it are the moments at the bit
vector `0` before it, times signs. -/
theorem absorb_moment_zero {n : ℕ} (core : Fin n → P.Core) (word : Fin n → P.Axis → Bool)
    (θ : Fin n → ℂ) (law : MomentLaw core word θ) (d : ℕ) :
    ∃ ε : P.Core × ({j // P.Moved j} → Bool) → ℂ, (∀ c, ε c = 1 ∨ ε c = -1) ∧
      ∀ (a : P.Core) (t : {j // P.Moved j} → Bool),
        labelMoment (fun x => (core x, fun j : {j // P.Moved j} => word x j.1))
            (fun x (j : {j // ¬ P.Moved j}) => word x j.1) θ (a, t) (fun _ => false) d =
          ε (a, t) * labelMoment core word θ a (fun _ => false) d := by
  obtain ⟨b, hb⟩ := law d
  refine ⟨fun c => wordSign b (P.merge (fun _ => false) c.2),
    fun c => wordSign_eq_one_or_neg_one _ _, fun a t => ?_⟩
  rw [P.labelMoment_merge, hb a (P.merge (fun _ => false) t)]
  ring

/-- **Moments at the bit vector `0` after the step, rows**: the moment of the row class with
index `(a, t)` and bit vector `0` is the old moment of the row class with index `a` and bit
vector `0`, times a sign. -/
theorem absorb_leftMoment_zero (d : ℕ) :
    ∃ ε : P.Core × ({j // P.Moved j} → Bool) → ℂ, (∀ c, ε c = 1 ∨ ε c = -1) ∧
      ∀ (a : P.Core) (t : {j // P.Moved j} → Bool),
        labelMoment P.absorb.leftCore P.absorb.leftWord P.absorb.leftPhase (a, t)
            (fun _ => false) d =
          ε (a, t) * labelMoment P.leftCore P.leftWord P.leftPhase a (fun _ => false) d :=
  absorb_moment_zero P P.leftCore P.leftWord P.leftPhase P.leftMoment d

/-- **Moments at the bit vector `0` after the step, columns.** -/
theorem absorb_rightMoment_zero (d : ℕ) :
    ∃ ε : P.Core × ({j // P.Moved j} → Bool) → ℂ, (∀ c, ε c = 1 ∨ ε c = -1) ∧
      ∀ (a : P.Core) (t : {j // P.Moved j} → Bool),
        labelMoment P.absorb.rightCore P.absorb.rightWord P.absorb.rightPhase (a, t)
            (fun _ => false) d =
          ε (a, t) * labelMoment P.rightCore P.rightWord P.rightPhase a (fun _ => false) d :=
  absorb_moment_zero P P.rightCore P.rightWord P.rightPhase P.rightMoment d

theorem absorb_profileLawAtZero {n : ℕ} (core : Fin n → P.Core) (word : Fin n → P.Axis → Bool)
    (θ : Fin n → ℂ) (law : MomentLaw core word θ) (profile : ProfileLawAtZero core word θ) :
    ProfileLawAtZero (fun x => (core x, fun j : {j // P.Moved j} => word x j.1))
      (fun x (j : {j // ¬ P.Moved j}) => word x j.1) θ := by
  intro d
  obtain ⟨μ, hμ⟩ := profile d
  obtain ⟨ε, hε, heq⟩ := absorb_moment_zero P core word θ law d
  refine ⟨μ, ?_⟩
  rintro ⟨a, t⟩
  rw [heq a t]
  rcases hμ a with h | ⟨ζ, hζ, h⟩
  · left; rw [h, mul_zero]
  · right
    have sign : IsOfFinOrder (ε (a, t)) := by
      rcases hε (a, t) with e | e <;> rw [e]
      · exact IsOfFinOrder.one
      · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩
    exact ⟨ε (a, t) * ζ, sign.mul hζ, by rw [h, mul_assoc]⟩

/-- **The profile law at the bit vector `0` is kept by the step, rows.** -/
theorem absorb_leftProfileLawAtZero
    (profile : ProfileLawAtZero P.leftCore P.leftWord P.leftPhase) :
    ProfileLawAtZero P.absorb.leftCore P.absorb.leftWord P.absorb.leftPhase :=
  absorb_profileLawAtZero P P.leftCore P.leftWord P.leftPhase P.leftMoment profile

/-- **The profile law at the bit vector `0` is kept by the step, columns.** -/
theorem absorb_rightProfileLawAtZero
    (profile : ProfileLawAtZero P.rightCore P.rightWord P.rightPhase) :
    ProfileLawAtZero P.absorb.rightCore P.absorb.rightWord P.absorb.rightPhase :=
  absorb_profileLawAtZero P P.rightCore P.rightWord P.rightPhase P.rightMoment profile

end GridPresentation

end SymPlGH.Paper
