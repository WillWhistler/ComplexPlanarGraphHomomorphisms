module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Detectors.Lifts

/-!
# The turned pair actions after a block cut are the whole turned pair actions after the cut (Lemma 15.17)

Lemma 15.17.

On both sides of a fused pair word, the turned left action of a vacuum after the cut of the block `i` is the whole
turned left action after the block cut `Q_i` of the host: on `[d, dᵛ]` the whole action on `d` beside `dᵛ`, on
`[dᵛ, d]` the whole action on `d` through the passage of the host over `dᵛ`, which the block cut passes
(`RecordDatum.RecordVacua.wordRd_turnedFusedLact_cut`); likewise for the turned right action
(`RecordDatum.RecordVacua.wordRd_turnedFusedRact_cut`). Hence a map of the pair word commuting with the whole turned
action commutes with the turned action after every block cut (`RecordDatum.RecordVacua.turnedLact_law_of_whole`,
`turnedRact_law_of_whole`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Whisker

variable {C : Type*} [Category C] [MonoidalCategory C] {H x y : C}

/-- **A cut of the host passes an action on the first letter of a pair.** -/
theorem pairL_comp_whisker (q : H ⟶ H) (W : H ⊗ x ⟶ x) :
    pairL ((q ▷ x) ≫ W) y = (q ▷ (x ⊗ y)) ≫ pairL W y := by
  unfold pairL
  rw [MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.associator_inv_naturality_left_assoc]

/-- **A cut of the host passing the first letter passes an action on the second letter through the passage.** -/
theorem passAct_comp_whisker {px : H ⊗ x ⟶ x ⊗ H} (q : H ⟶ H) (hq : (q ▷ x) ≫ px = px ≫ (x ◁ q))
    (W : H ⊗ y ⟶ y) : passAct px ((q ▷ y) ≫ W) = (q ▷ (x ⊗ y)) ≫ passAct px W := by
  unfold passAct
  rw [MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.associator_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← hq, MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.associator_inv_naturality_left_assoc]

/-- **A cut of the host passes an action on the second letter of a pair.** -/
theorem pairR_comp_whisker (q : H ⟶ H) (W : y ⊗ H ⟶ y) :
    pairR x ((y ◁ q) ≫ W) = ((x ⊗ y) ◁ q) ≫ pairR x W := by
  unfold pairR
  rw [MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.associator_naturality_right_assoc]

/-- **A cut of the host passing the second letter backwards passes an action on the first letter through the
return passage.** -/
theorem backAct_comp_whisker {py' : y ⊗ H ⟶ H ⊗ y} (q : H ⟶ H) (hq : (y ◁ q) ≫ py' = py' ≫ (q ▷ y))
    (W : x ⊗ H ⟶ x) : backAct py' ((x ◁ q) ≫ W) = ((x ⊗ y) ◁ q) ≫ backAct py' W := by
  unfold backAct
  rw [MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← hq, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.associator_naturality_right_assoc]

end Whisker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

/-- **The whole turned left action on a fused pair word** (Lemma 15.17): on `[d, dᵛ]` the whole action on `d` beside
`dᵛ`; on `[dᵛ, d]` through the passage of the host over `dᵛ`. -/
def wholeFusedLact (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, X.rH v ⊗ (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩
  | true => pairL (X.wholeTurnedR B ξ v hH) (⟨[R.dual d]⟩ : WordCat laws)
  | false => passAct (y := (⟨[d]⟩ : WordCat laws)) (X.rP v (R.dual d)) (X.wholeTurnedR B ξ v hH)

/-- **The whole turned right action on a fused pair word** (Lemma 15.17): on `[d, dᵛ]` the whole action on `dᵛ`
beside `d`; on `[dᵛ, d]` through the return of the host over `d`. -/
def wholeFusedRact (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[fusedX R d b, fusedY R d b]⟩
  | true => pairR (⟨[d]⟩ : WordCat laws) (X.wholeTurnedL B ξ v hH)
  | false => backAct (x := (⟨[R.dual d]⟩ : WordCat laws)) ((wordDagger laws).adjoint (X.rP v d))
      (X.wholeTurnedL B ξ v hH)

variable (hX : X.RecordLaws) (hB : B.Obimod)
include hX hB

/-- **The turned left action after a block cut is the whole one after the block cut of the host.** -/
theorem wordRd_turnedFusedLact_cut (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (b : Bool) :
    wordRd laws (X.turnedFusedLact B ξ v i hH b) = (X.rQ v i ▷ _) ≫ wholeFusedLact B ξ v hH b := by
  cases b with
  | true =>
    rw [wordRd_turnedFusedLact_true hB, wordRd_turnedSideR_eq hX hB]
    exact pairL_comp_whisker _ _
  | false =>
    rw [wordRd_turnedFusedLact_false hB, wordRd_turnedSideR_eq hX hB]
    exact passAct_comp_whisker _ (hX.pass_cut (R.dual d) v i) _

/-- **The turned right action after a block cut is the whole one after the block cut of the host.** -/
theorem wordRd_turnedFusedRact_cut (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (b : Bool) :
    wordRd laws (X.turnedFusedRact B ξ v j hH b) = (_ ◁ X.rQ v j) ≫ wholeFusedRact B ξ v hH b := by
  cases b with
  | true =>
    rw [wordRd_turnedFusedRact_true hB, wordRd_turnedSideL_eq hX hB]
    exact pairR_comp_whisker _ _
  | false =>
    rw [wordRd_turnedFusedRact_false hB, wordRd_turnedSideL_eq hX hB]
    refine backAct_comp_whisker _ ?_ _
    have h := congrArg (wordDagger laws).adjoint (hX.pass_cut d v j)
    simp only [Detectors.LiftDagger.adjoint_comp', Detectors.LiftDagger.adjoint_whiskerRight',
      Detectors.LiftDagger.adjoint_whiskerLeft', hX.Q_adj] at h
    exact h.symm

/-- **A map of the pair word commuting with the whole turned left action commutes with the turned left action after
every block cut** (Lemma 15.17). -/
theorem turnedLact_law_of_whole (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (b : Bool)
    {P : (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩}
    (hl : (X.rH v ◁ P) ≫ wholeFusedLact B ξ v hH b = wholeFusedLact B ξ v hH b ≫ P) :
    (X.rH v ◁ P) ≫ wordRd laws (X.turnedFusedLact B ξ v i hH b) =
      wordRd laws (X.turnedFusedLact B ξ v i hH b) ≫ P := by
  rw [wordRd_turnedFusedLact_cut hX hB v i hH b, MonoidalCategory.whisker_exchange_assoc, hl, Category.assoc]

/-- **A map of the pair word commuting with the whole turned right action commutes with the turned right action
after every block cut** (Lemma 15.17). -/
theorem turnedRact_law_of_whole (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (b : Bool)
    {P : (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩}
    (hl : (P ▷ X.rH v) ≫ wholeFusedRact B ξ v hH b = wholeFusedRact B ξ v hH b ≫ P) :
    (P ▷ X.rH v) ≫ wordRd laws (X.turnedFusedRact B ξ v j hH b) =
      wordRd laws (X.turnedFusedRact B ξ v j hH b) ≫ P := by
  rw [wordRd_turnedFusedRact_cut hX hB v j hH b, ← MonoidalCategory.whisker_exchange_assoc, hl, Category.assoc]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
