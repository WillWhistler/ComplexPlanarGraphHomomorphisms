module

public import SymPlGH.Core.StrongFusionAssociativity
public import SymPlGH.Core.StrongFusionFromTrace

/-!
# Strong fusion on the selected site component

The chosen component retains the physical split and its site
projections. The adjacent operator marginal and its selected
zero splits give the group grading on the original marked labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory MonoidalCategory

variable {C ι : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype ι] [DecidableEq ι] {X : C}

variable (D : MonoidalDagger C) (Δ : X ⟶ X ⊗ X) (P : ι → (X ⟶ X)) (scale : ℂ) (mark : ι)

local notation "S[" a "," b "]" => Δ ≫ (P a ⊗ₘ P b)

/-- A group law on the existing labels gives the strong split and
its exact normalized Gram at the same supported site. -/
def RealizesStrongSiteFusion (G : Group ι) : Prop :=
  letI : Group ι := G
  (1 : ι) = mark ∧
    (∀ a b, P (a*b) ≫ (S[a,b]) = S[a,b]) ∧
    ∀ a b, (S[a,b]) ≫ D.adjoint (S[a,b]) = scale • P (a*b)

/-- The component data needed for strong fusion are the genuine
projection resolution, one adjacent row marginal, and the
off-output vanishing supplied by the closed physical trace. -/
theorem exists_strongSiteFusionGroup_of_component (out : ι → ι → ι)
    (scaleLive : scale ≠ 0)
    (projections : ∀ i j, P i ≫ P j = if i = j then P i else 0)
    (nonzero : ∀ i, P i ≠ 0) (resolution : ∑ i, P i = 𝟙 X)
    (coassoc : Δ ≫ Δ ▷ X ≫ (α_ X X X).hom = Δ ≫ X ◁ Δ)
    (row : ∀ a, (∑ b, (S[a,b]) ≫ D.adjoint (S[a,b])) = scale • 𝟙 X)
    (off : ∀ a b c, c ≠ out a b → P c ≫ (S[a,b]) = 0)
    (rightUnit : ∀ a, out a mark = a) :
    ∃ G : Group ι, RealizesStrongSiteFusion D Δ P scale mark G ∧
      letI : Group ι := G
      ∀ a b, a * b = out a b := by
  let S (a b : ι) := S[a,b]
  obtain ⟨rows, support, gram⟩ :=
    strongFusion_of_marginal D P S out resolution nonzero scale scaleLive row off
  have idem (i : ι) : P i ≫ P i = P i := by simp only [projections, ↓reduceIte]
  have labels : Function.Injective P := by
    intro i j same
    by_contra different
    have vanish : P i ≫ P j = 0 := by simpa [different] using projections i j
    rw [← same, idem] at vanish
    exact (nonzero i) vanish
  have assoc := fusion_associative_of_strongSplit D Δ P out support idem scale gram coassoc scaleLive labels
  exact ⟨groupOfAssociativeFusionRows out mark assoc (fun a => (rows a).surjective) rightUnit,
    ⟨rfl, support, gram⟩, fun _ _ => rfl⟩

end SymPlGH
