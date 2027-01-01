module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterMirrorOf
/-!
# The mirror of the whole turned actions up to a twist of the host (Lemmas 15.16 and 15.17)

Lemma 15.16 (the twisted vacuum), Lemma 15.17 (the Frobenius cup of the
vacuum pairs each block with itself through the twist), Lemmas 15.17 and 15.18.

For the nested pairing of the host, the adjoint of the mate carries the whole turned right action to the whole turned
left action after a map `θ` of the host, the realized twist of the two blocks (`RecordVacua.WholeLetterMirrorT`). The
realized twist is an isometry only on the realized blocks, so it enters as a map with a left inverse `θ'` on the range
of the projection of the vacuum. The left reader law still follows from the right one
(`wholeReaderLeft_of_twistedMirror`): the twist is undone by `θ'` against the projection carried by the left action.
The twisted mirror on the letters follows from the twisted mirror of the projection and of the turned side actions
(`RecordVacua.wholeLetterMirrorT_of_side`) and gives that on the fused pair word of the side `true`
(`RecordVacua.wholeFusedMirrorT_true_of_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
variable {P H : C} (pP : ExactPairing P P) (pH : ExactPairing H H)

/-- **The left reader law from the right one by the adjoint of the mate, up to a twist of the host**: if the adjoint
of the mate takes `Pc` to `Pc'` and the right action `MR` to the left action `ML` after a map `θ` of the host, and
`θ' ≫ θ` acts trivially on `ML`, then `(Pc ▷ H) ≫ MR = MR ≫ Pc` gives `(H ◁ Pc') ≫ ML = ML ≫ Pc'`. -/
theorem wholeReaderLeft_of_twistedMirror (Pc Pc' : P ⟶ P) (MR : P ⊗ H ⟶ P) (ML : H ⊗ P ⟶ P) (θ θ' : H ⟶ H)
    (hPc : mateAdjoint d pP pP Pc = Pc')
    (hM : mateAdjoint d (@ExactPairing.tensor C _ _ P H P H pP pH) pP MR = θ ▷ P ≫ ML)
    (hθ : (θ' ≫ θ) ▷ P ≫ ML = ML) (h : (Pc ▷ H) ≫ MR = MR ≫ Pc) : (H ◁ Pc') ≫ ML = ML ≫ Pc' := by
  have hW := mateAdjoint_whiskerRight_tensor d pP pH Pc
  rw [hPc] at hW
  have e := congrArg (mateAdjoint d (@ExactPairing.tensor C _ _ P H P H pP pH) pP) h
  rw [mateAdjoint_comp d _ (@ExactPairing.tensor C _ _ P H P H pP pH) pP,
    mateAdjoint_comp d _ pP pP, hW, hPc, hM] at e
  calc (H ◁ Pc') ≫ ML = (H ◁ Pc') ≫ (θ' ≫ θ) ▷ P ≫ ML := by rw [hθ]
    _ = θ' ▷ P ≫ (H ◁ Pc') ≫ θ ▷ P ≫ ML := by
      rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    _ = θ' ▷ P ≫ θ ▷ P ≫ ML ≫ Pc' := by rw [e, Category.assoc]
    _ = ML ≫ Pc' := by rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, hθ]

end Generic

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} (B : X.BlockLetterActs d) (ξ : L.K)

/-- **The mirror of the whole turned actions on the letters up to a twist `θ` of the host** (Lemmas 15.16 and 15.17). -/
def WholeLetterMirrorT (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (PH : ExactPairing (X.rH v) (X.rH v)) (θ : X.rH v ⟶ X.rH v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) : Prop :=
  mateAdjoint (wordDagger laws) (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ PH) P₂
    (X.wholeTurnedL B ξ v hH) = θ ▷ (⟨[d]⟩ : WordCat laws) ≫ X.wholeTurnedR B ξ v hH

variable {B ξ}

/-- **The twisted mirror of the whole turned actions on the letters** from the twisted mirror of the projection of the
vacuum and of the turned side actions, the scale being real. -/
theorem wholeLetterMirrorT_of_side (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (PH : ExactPairing (X.rH v) (X.rH v)) (θ : X.rH v ⟶ X.rH v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hξ : Star.star (L.complexEmbedding ξ) = L.complexEmbedding ξ)
    (hE : mateAdjoint (wordDagger laws) PH PH (X.rE v) ≫ θ = θ ≫ X.rE v)
    (hU : mateAdjoint (wordDagger laws) (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ PH) P₂
      (wordRd laws (X.turnedSideLU B v hH) : (⟨[R.dual d]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[R.dual d]⟩) =
      θ ▷ (⟨[d]⟩ : WordCat laws) ≫ (wordRd laws (X.turnedSideRU B v hH) : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩)) :
    X.WholeLetterMirrorT B ξ P₂ v PH θ hH := by
  have hEL : mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ PH)
      (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ PH)
      ((⟨[R.dual d]⟩ : WordCat laws) ◁ X.rE v) =
        mateAdjoint (wordDagger laws) PH PH (X.rE v) ▷ (⟨[d]⟩ : WordCat laws) := by
    rw [← MonoidalCategory.id_tensorHom, mateAdjoint_tensorHom, mateAdjoint_id, MonoidalCategory.tensorHom_id]
  unfold WholeLetterMirrorT wholeTurnedL wholeTurnedR
  rw [mateAdjoint_smul, hξ, mateAdjoint_comp (wordDagger laws) _
    (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ PH) P₂, hEL, hU, Linear.comp_smul,
    ← Category.assoc, ← comp_whiskerRight, hE, comp_whiskerRight, Category.assoc]

/-- **The twisted mirror of the whole turned actions on the fused pair word of the side `true`** from the twisted
mirror on the letters. -/
theorem wholeFusedMirrorT_true_of_letter (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V) (PH : ExactPairing (X.rH v) (X.rH v))
    (θ : X.rH v ⟶ X.rH v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hL : X.WholeLetterMirrorT B ξ P₂ v PH θ hH) :
    mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) (fusedSelfPairing d P₁ P₂ true) PH)
      (fusedSelfPairing d P₁ P₂ true) (wholeFusedRact B ξ v hH true) =
      θ ▷ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ≫ wholeFusedLact B ξ v hH true := by
  have eR : (wholeFusedRact B ξ v hH true :
      ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ⊗ X.rH v ⟶ (⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) =
      (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫
        (⟨[d]⟩ : WordCat laws) ◁ X.wholeTurnedL B ξ v hH := rfl
  have eL : (wholeFusedLact B ξ v hH true :
      X.rH v ⊗ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ⟶ (⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) =
      (α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩).inv ≫
        X.wholeTurnedR B ξ v hH ▷ (⟨[R.dual d]⟩ : WordCat laws) := rfl
  refine (congrArg (mateAdjoint _ _ _) eR).trans ?_
  rw [eL]
  have h := @rightAdjointMate_assoc_whiskerLeft (WordCat laws) _ _ ⟨[d]⟩ ⟨[R.dual d]⟩ ⟨[R.dual d]⟩ ⟨[d]⟩ (X.rH v)
    (X.rH v) P₁ P₂ PH (X.wholeTurnedL B ξ v hH)
  unfold WholeLetterMirrorT at hL
  unfold mateAdjoint at hL ⊢
  refine (congrArg (wordDagger laws).adjoint h).trans ?_
  rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_associator, (wordDagger laws).adjoint_whiskerRight, hL,
    comp_whiskerRight, ← associator_inv_naturality_left_assoc]
  rfl

/-- **A map of the host fixing the projection of the vacuum acts trivially on the whole turned left action on the
fused pair word of the side `true`.** -/
theorem whiskerRight_wholeFusedLact_true (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (g : X.rH v ⟶ X.rH v)
    (hg : g ≫ X.rE v = X.rE v) :
    g ▷ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ≫ wholeFusedLact B ξ v hH true = wholeFusedLact B ξ v hH true := by
  have eL : (wholeFusedLact B ξ v hH true :
      X.rH v ⊗ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ⟶ (⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) =
      (α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩).inv ≫
        X.wholeTurnedR B ξ v hH ▷ (⟨[R.dual d]⟩ : WordCat laws) := rfl
  have k : g ▷ (⟨[d]⟩ : WordCat laws) ≫ X.wholeTurnedR B ξ v hH = X.wholeTurnedR B ξ v hH := by
    unfold wholeTurnedR
    rw [Linear.comp_smul, ← Category.assoc, ← comp_whiskerRight, hg]
  rw [eL]
  erw [associator_inv_naturality_left_assoc]
  exact congrArg ((α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩).inv ≫ ·)
    ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (⟨[R.dual d]⟩ : WordCat laws)) k))

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
