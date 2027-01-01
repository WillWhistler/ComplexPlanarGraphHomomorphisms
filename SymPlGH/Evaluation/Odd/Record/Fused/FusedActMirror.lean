module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockMatesOf
public import SymPlGH.Evaluation.Odd.Structure.MateAdjointMirror

/-!
# The mirror of the fused actions (Section 15)

Lemma 15.17 (each selected piece has its own pair of blocks), Theorem 15.20.

The adjoint of the mate (`Structure.mateAdjoint`) is an involution for pairings whose evaluations are the adjoints of
the coevaluations of the reversed pairings (`mateAdjoint_mateAdjoint`). The host of four pairs `[d, dᵛ]` is paired
with itself by the nested pairing of
its word, the mirror of its letters (`RecordVacua.hostSelfPairing`). The mirror of the fused actions
(`RecordVacua.FusedActMirror`): the adjoint of the mate of each right fused action of a block is the left fused action
of a block, for the nested pairings of the fused pair word and of the host, and conversely.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

section Involution

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

omit [Preadditive C] [Linear ℂ C] in
/-- **A map bending like the mate is the mate**: `g ▷ X ≫ ε = Yᘁ ◁ f ≫ ε` gives `g = fᘁ`. -/
theorem eq_rightAdjointMate_of_evaluation_hom {X Y : C} [HasRightDual X] [HasRightDual Y] {f : X ⟶ Y}
    {g : Yᘁ ⟶ Xᘁ} (h : g ▷ X ≫ ε_ X Xᘁ = Yᘁ ◁ f ≫ ε_ Y Yᘁ) : g = fᘁ := by
  have h1 := tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) g
  rw [h, tensorRightHomEquiv_whiskerLeft_comp_evaluation] at h1
  exact (cancel_mono _).1 h1.symm

/-- **The adjoint of the mate is an involution** for pairings `X X'`, `Y Y'` and reversed pairings `X' X`, `Y' Y`
whose evaluations are the adjoints of the coevaluations. -/
theorem mateAdjoint_mateAdjoint {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing X' X) (qY : ExactPairing Y' Y) (hX : qX.evaluation' = d.adjoint pX.coevaluation')
    (hY : qY.evaluation' = d.adjoint pY.coevaluation') (f : X ⟶ Y) :
    mateAdjoint d qX qY (mateAdjoint d pX pY f) = f := by
  let _ : HasRightDual X := ⟨X'⟩
  let _ : HasRightDual Y := ⟨Y'⟩
  let _ : HasRightDual X' := ⟨X⟩
  let _ : HasRightDual Y' := ⟨Y⟩
  have key : d.adjoint f = (d.adjoint (fᘁ))ᘁ := by
    refine eq_rightAdjointMate_of_evaluation_hom (X := X') (Y := Y') ?_
    change d.adjoint f ▷ X' ≫ qX.evaluation' = Y ◁ d.adjoint (fᘁ) ≫ qY.evaluation'
    rw [hX, hY, ← d.adjoint_whiskerRight, ← d.adjoint_comp, ← d.adjoint_whiskerLeft, ← d.adjoint_comp]
    exact congrArg d.adjoint (coevaluation_comp_rightAdjointMate f).symm
  change d.adjoint ((d.adjoint (fᘁ))ᘁ) = f
  rw [← key, d.adjoint_adjoint]

end Involution

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (ξ : L.K)

/-- **The nested self-pairing of a host of four pairs `[d, dᵛ]`**: the tensor product of four nested pairings of
`[d, dᵛ]`, pairing each letter of the host with its mirror, transported to the host word of the vacuum. -/
@[instance_reducible]
def hostSelfPairing (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) : ExactPairing (X.rH v) (X.rH v) :=
  let PZ := fusedSelfPairing d P₁ P₂ true
  let P8 : ExactPairing (⟨[d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]⟩ : WordCat laws)
      ⟨[d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]⟩ :=
    @ExactPairing.tensor _ _ _ _ _ _ _ PZ (@ExactPairing.tensor _ _ _ _ _ _ _ PZ
      (@ExactPairing.tensor _ _ _ _ _ _ _ PZ PZ))
  @exactPairingCongr _ _ _ _ _ _ _ P8 (eqToIso (congrArg WordCat.mk hH)) (eqToIso (congrArg WordCat.mk hH))

/-- **The mirror of the fused actions** (Section 15): for the nested pairings of the fused pair
word of a side and of the host, the adjoint of the mate of the right fused action of some block is the left fused
action of each block, and the adjoint of the mate of the left fused action of some block is the right fused action of
each block. -/
def FusedActMirror (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (b : Bool) : Prop :=
  (∀ i : X.ι v, ∃ j : X.ι v, mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) (fusedSelfPairing d P₁ P₂ b)
        (X.hostSelfPairing d P₁ P₂ v hH)) (fusedSelfPairing d P₁ P₂ b)
      (wordRd laws (X.fusedRact d hdd ξ v j hH b) :
        (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[fusedX R d b, fusedY R d b]⟩) =
      (wordRd laws (X.fusedLact d hdd ξ v i hH b) :
        X.rH v ⊗ (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩)) ∧
  ∀ j : X.ι v, ∃ i : X.ι v, mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH)
        (fusedSelfPairing d P₁ P₂ b)) (fusedSelfPairing d P₁ P₂ b)
      (wordRd laws (X.fusedLact d hdd ξ v i hH b) :
        X.rH v ⊗ (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩) =
      (wordRd laws (X.fusedRact d hdd ξ v j hH b) :
        (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[fusedX R d b, fusedY R d b]⟩)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
