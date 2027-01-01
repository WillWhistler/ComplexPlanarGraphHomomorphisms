module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterKron
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterMirror

/-!
# The charts of the turned block actions of a cut unit on the fused pair words (Lemma 15.17)

Lemma 15.17 (the code is brought past `Vᵛ` by its half-passage and acts by the `C`-actions in
the middle), Lemma 15.16 (the unit passes the letters), Lemma 15.17.

The left block action of a vacuum on the fused pair word of a side, through the unit cut by the block `k`, is
`λ⁻¹ ≫ ((u ≫ Q_k) ▷ PW) ≫ turnedFusedLact`. On `[d, dᵛ]` (side `true`) it is the action of the cut unit on `d` by
`turnedSideR`, beside `dᵛ`; on `[dᵛ, d]` (side `false`), when the cut unit passes `dᵛ`, it is that action beside `dᵛ`
on the left. Their charts are read from the Kronecker form of the value of the one-letter action of the cut unit.

* `stateAct_pairL`, `stateAct_passAct`: a state acting through `pairL` is its action on the first letter beside the
  second; a state passing the first letter acts through `passAct` as its action on the second letter beside the first;
* `RecordVacua.wordMatChart_turnedTL_false`, `RecordVacua.wordMatChart_turnedTL_true`: the charts of the two sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section States

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A state acting through `pairL`** acts on the first letter beside the second. -/
theorem stateAct_pairL {A x y : C} (l : A ⊗ x ⟶ x) (s : 𝟙_ C ⟶ A) :
    (λ_ (x ⊗ y)).inv ≫ (s ▷ (x ⊗ y)) ≫ pairL l y = ((λ_ x).inv ≫ (s ▷ x) ≫ l) ▷ y := by
  unfold pairL
  rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.leftUnitor_inv_whiskerRight, Category.assoc,
    ← MonoidalCategory.associator_inv_naturality_left_assoc]

end States

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

/-- **The chart of the block action of the cut unit on `[d, dᵛ]`** (side `true`): from the Kronecker form
`∑_w B_w ⊗ P_w` of the value of the action of the cut unit on `d` by `turnedSideR`, the chart is
`∑_w B_w ⊗ (P_w ⊗ 1_(dᵛ))`. -/
theorem wordMatChart_turnedTL_true (hB : B.Obimod) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) {ι : Type} [Fintype ι]
    (Bw : ι → Matrix R.Reg R.Reg ℂ) (P : ι → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hU : R.unitValC laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) =
      ∑ w, Bw w ⊗ₖ P w) :
    wordMatChart laws ((λ_ (⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((X.rU v ≫ X.rQ v k) ▷ (⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedFusedLact B ξ v k hH true)) =
      ∑ w, Bw w ⊗ₖ ((P w ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)).submatrix
          (appendEquiv R.letterDim [d] [R.dual d]) (appendEquiv R.letterDim [d] [R.dual d])) := by
  have hs := obimod_ocomp hq hu
  have e1 : X.rU v ≫ X.rQ v k = wordRd laws (ocomp laws (X.Q v k) (X.unit v)) := (wordRd_ocomp laws hu hq).symm
  have h := stateAct_pairL (y := (⟨[R.dual d]⟩ : WordCat laws)) (wordRd laws (X.turnedSideR B ξ v k hH))
    (X.rU v ≫ X.rQ v k)
  rw [← wordRd_turnedFusedLact_true hB v k hH] at h
  refine (congrArg (wordMatChart laws) h).trans ?_
  rw [e1]
  exact wordMatChart_stateAct_whiskerRight_kron hs (obimod_turnedSideR hB ξ v k hH) [R.dual d] Bw P hU

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
