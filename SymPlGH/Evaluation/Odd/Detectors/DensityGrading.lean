module

public import SymPlGH.Decision.Spaces.Pair.GradedStrand
public import SymPlGH.Evaluation.Odd.Detectors.Lifts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Strong cancellation and the total-zero cable on a graded strand (Lemma 15.16, Step 3)

Lemma 15.16: for `x_a ∈ Π_a F(D)`, `x_b ∈ Π_b F(D)`,
the product naturality `R(μ ⊗ I) = (I ⊗ μ)(R ⊗ I)(I ⊗ R)` at `x_a ⊗ x_b ⊗ p_t` gives
`z_(a+b) ⊗ μ(x_a ⊗ x_b) = (I ⊗ μ)(R(x_a ⊗ z_b) ⊗ x_b)`; so `Δ := R(x_a ⊗ z_b) - z_(a+b) ⊗ x_a` satisfies
`(I ⊗ μ)(Δ ⊗ y) = 0` for every `y ∈ Π_b F(D)`, and with `u_b = Σ y_i ⊗ y'_i`, `y_i ∈ Π_b F(D)`, associativity
gives `Δ = (I ⊗ μ)(Δ ⊗ η) = Σ (I ⊗ μ)((I ⊗ μ)(Δ ⊗ y_i) ⊗ y'_i) = 0`. So
`F(R)(x_a ⊗ z_b) = z_(a+b) ⊗ x_a`; cabling letter by letter, a word in `D` and `Dᵛ` of total opened
grade zero sends `x ⊗ p_t` to `p_t ⊗ x`, with Section 15 (the opened strong grading:
`F(μ)(Π_a ⊗ Π_b)F(μ)^* = Π_(a+b)/s`,
`u_h := s μ_(h,−h)^* η` with `μ u_h = η`).

On a graded strand `G` (the opened probe on one unit component, `GradedStrand`) with a map
`R : A ⊗ Z → Z ⊗ A` natural for the product (the opened passage of the probe through a carrier `Z`)
and readings `z : Γ → (1 → Z)` with `R(x ⊗ z_0) = z_a ⊗ x` on `Π_a` (the initial reader):

* `GradedStrand.unitSplit`: `u_b` with `u_b μ = η`, supported on `Π_b` in the first leg;
* `gradedStrongCancellation`: `R(x ⊗ z_b) = z_(a+b) ⊗ x` on `Π_a`;
* `tupleProj`, `powerMap`: the tensor products of grade projections on the powers `Aⁿ`, and the
  passage of `Aⁿ` through `Z` factor after factor;
* `power_reading`: on the tuple of grades `a`, the passage of `Aⁿ` sends `x ⊗ z_b` to
  `z_(b + Σ a) ⊗ x`; `gradeZero_reading`: on the sum `Q₀` of the tuple projections of total grade
  zero it passes `z_0` literally.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure LiftDagger
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

section StrandLemmas

variable (G : GradedStrand d)

end StrandLemmas

section Cancellation

variable (G : GradedStrand d) {Z : C} (R : G.A.obj ⊗ Z ⟶ Z ⊗ G.A.obj)

/-- The reading `R(x ⊗ y) = w ⊗ x` on the grade `a`. -/
def Reads (a : G.ι) (y w : 𝟙_ C ⟶ Z) : Prop :=
  G.proj a ≫ (ρ_ _).inv ≫ G.A.obj ◁ y ≫ R = G.proj a ≫ (λ_ _).inv ≫ w ▷ G.A.obj

end Cancellation

section Powers

/-- The reading of a passage through `Z` of an object `B` on a projection `Q`:
`R(x ⊗ y) = w ⊗ x` on the range of `Q`. -/
def ReadsOn {B Z : C} (R : B ⊗ Z ⟶ Z ⊗ B) (Q : B ⟶ B) (y w : 𝟙_ C ⟶ Z) : Prop :=
  Q ≫ (ρ_ _).inv ≫ B ◁ y ≫ R = Q ≫ (λ_ _).inv ≫ w ▷ B

/-- The passage of `A ⊗ B` through `Z`, `B` first (the map of `Passage.tensorLeft`). -/
def tensorLeftMap {A B Z : C} (R₁ : A ⊗ Z ⟶ Z ⊗ A) (R₂ : B ⊗ Z ⟶ Z ⊗ B) :
    (A ⊗ B) ⊗ Z ⟶ Z ⊗ (A ⊗ B) :=
  (α_ A B Z).hom ≫ A ◁ R₂ ≫ (α_ A Z B).inv ≫ R₁ ▷ B ≫ (α_ Z A B).hom

variable (G : GradedStrand d) {Z : C} (R : G.A.obj ⊗ Z ⟶ Z ⊗ G.A.obj)
/-- The powers `Aⁿ` of the strand. -/
def strandPower : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => G.A.obj ⊗ strandPower n

/-- The tensor product of the grade projections of a tuple of grades. -/
def tupleProj : ∀ n, (Fin n → G.ι) → (strandPower G n ⟶ strandPower G n)
  | 0, _ => 𝟙 _
  | n + 1, a => G.proj (a 0) ⊗ₘ tupleProj n (Fin.tail a)

/-- The sum of the tuple projections of total grade zero (the opening of a total-zero range,
Section 15). -/
def gradeZeroProj (n : ℕ) : strandPower G n ⟶ strandPower G n :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n → G.ι => ∑ i, a i = 0), tupleProj G n a


end Powers

end SymPlGH.Evaluation.Odd.Detectors
