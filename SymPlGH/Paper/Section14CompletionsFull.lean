module

public import SymPlGH.Paper.Section14StepsCompletions
public import SymPlGH.Paper.Section13StepsFamilyTree

/-!
# Lemma 14.44 at the algebra of numberings of a family of label wires

The algebra of numberings `𝒩` of a family `F` of label wires, in the orthonormal coordinates of a slot resolution `R`
(`famRegAlg R`), with its renumberings `g`, the slot permutations, acting by `ren_g = R.α g`; a numbering is adjoined
to a string `Y` passed by the codes of the family (a carrier `P : F.Carrier Y`) by the passage of the list wire
through `Y` (`famRefPass R P`). At these objects `completions_full` states Lemma 14.44 with no further hypothesis:
the laws of the algebra, of the renumberings and of the passages are those of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsCompletions

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record
  SymPlGH.Paper SymPlGH.Paper.Renumberings SymPlGH.Paper.StepsFamilyTree
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **Lemma 14.44 (Step 6: completions are conjugations)**, as printed, at the algebra of numberings `𝒩` of a family
of label wires and its renumberings. Let `f : Y → Y'` be a map between strings to which a numbering is adjoined (the
strings `Y`, `Y'` passed by the codes of the family through `P`, `Q`, with the passages `P_{𝒩Y}`, `P_{𝒩Y'}` of the
list wire), and `h : Y' → Y''` a further map. Then `compl_f` commutes with the right actions of `𝒩`; the completion
of `f` is `f̂(η ⊗ η' ⊗ y) = η · compl_f(η' ⊗ y)`, the only map commuting with both actions with
`f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`; `compl_{hf} = compl_h compl_f` and `compl_{f^*} = compl_f^*`. For every renumbering `g`
the component of `g` satisfies `compl^{(g)}_f(η ϱ) = ren_g(η) compl^{(g)}_f(ϱ)`; `compl_f = ∑_g compl^{(g)}_f`; and
the adjoint of the component of `g` of `compl_f` is the component of `g⁻¹` of `compl_{f^*}`. -/
theorem completions_full {Y V W : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (P : F.Carrier Y) (Q : F.Carrier V) (Q' : F.Carrier W) (f : Matrix V Y ℂ)
    (h : Matrix W V ℂ) :
    RightLin (famRegAlg R) (famRefPass R P) (famRefPass R Q) (compl (famRefPass R P) (famRefPass R Q) f) ∧
    completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f =
      leftExtend (famRegAlg R) (compl (famRefPass R P) (famRefPass R Q) f) ∧
    (∀ X : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
        (∀ x : Fin k → ℂ, X * edgeLeftAct (famRegAlg R) x =
          (leftMulR (famRegAlg R) x ⊗ₖ (1 : Matrix V V ℂ)) * X) →
        (∀ z : Fin k → ℂ, X * edgeRightAct (famRegAlg R) (famRefPass R P) z =
          numberedRightAct (famRegAlg R) (famRefPass R Q) z * X) →
        X * edgeUnits (famRegAlg R) = unitCols (famRegAlg R) * f →
        X = leftExtend (famRegAlg R) (compl (famRefPass R P) (famRefPass R Q) f)) ∧
    compl (famRefPass R P) (famRefPass R Q') (h * f) =
      compl (famRefPass R Q) (famRefPass R Q') h * compl (famRefPass R P) (famRefPass R Q) f ∧
    compl (famRefPass R Q) (famRefPass R P) fᴴ = (compl (famRefPass R P) (famRefPass R Q) f)ᴴ ∧
    (∀ (g : SlotPerm (F.slotCount sort)) (η : Fin k → ℂ),
        component (famRegAlg R) R.α (famRefPass R P) (famRefPass R Q) f g *
            (leftMulR (famRegAlg R) η ⊗ₖ (1 : Matrix Y Y ℂ)) =
          (leftMulR (famRegAlg R) (R.α g *ᵥ η) ⊗ₖ (1 : Matrix V V ℂ)) *
            component (famRegAlg R) R.α (famRefPass R P) (famRefPass R Q) f g) ∧
    ∑ g, component (famRegAlg R) R.α (famRefPass R P) (famRefPass R Q) f g =
      compl (famRefPass R P) (famRefPass R Q) f ∧
    (∀ g : SlotPerm (F.slotCount sort),
        (component (famRegAlg R) R.α (famRefPass R P) (famRefPass R Q) f g)ᴴ =
          component (famRegAlg R) R.α (famRefPass R Q) (famRefPass R P) fᴴ g⁻¹) :=
  completions_of_resolution R (famRefPass R P) (famRefPass R Q) (famRefPass R Q')
    (famRefPass_productLaw R P) (famRefPass_productLaw R Q) (famRefPass_unit R P) (famRefPass_unit R Q) rfl rfl f h

/-- **Lemma 14.44 (Step 6: completions are conjugations).** The printed statement: `completions_full`. -/
alias completions := completions_full

end SymPlGH.Paper.StepsCompletions
