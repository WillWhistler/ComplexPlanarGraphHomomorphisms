module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The laws of the action of the centre on the head letters (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word by the host product), Lemmas 15.17 and 13.19.

The action `centreHeadAct` of the coordinates of the opened word of the centre on the head letters at the scale
`κ = a / s` (`centreKappa`) and the projection of the code of the centre: the turned action `centreTurnAct κ e` on
`l(L, −1)` and its conjugate by the unitary `Ū` of the grade of `l(R, 1)` on `l(R, 1)`.

* Its entries are algebraic, so are the slices of the host action of the centre (`centreHeadAct_algebraic`,
  `centreHeadAct_slices_algebraic`), for any opened code at the centre on the host word.
* At the codes of the cell at the sorts (`sortsLeftD` at `cellSorts`, whose code at the centre is the code of the
  centre on the host word), the action acts through the range of the code, multiplicatively and unitally on both
  shores, and with a `*`-law `A_wᴴ = Σ_v S(v, w) A_v` on `l(L, −1)` (transported to `l(R, 1)` by `conjAct_star`)
  restricting to the cup of the code it is an action by places (`centreHeadAct_placeAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open ResolvedChargedData
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.HostY Notation.CentreY

/-! ### Algebraic entries -/

/-- **The action of the centre on the head letters has algebraic entries** (both shores). -/
theorem centreHeadAct_algebraic {Dt : RNatSort → OpenedCode S}
    (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) :
    ∀ j w a b, IsAlgebraic ℚ (centreHeadAct hw (centreKappa Y) (zWordCode Y).eOf j w a b) := by
  intro j w a b
  fin_cases j
  · exact centreTurnAct_algebraic Y (wordCastAt Y hw w) a b
  · exact Codes.conjAct_algebraic (srcMat_algebraic _)
      (fun w => centreTurnAct_algebraic Y (wordCastAt Y hw w)) w a b

/-- **The slices of the host action of the centre for the action on the head letters are algebraic**
(Lemmas 15.17 and 13.19; the premise `hAalg` of the frame counts). -/
theorem centreHeadAct_slices_algebraic {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (j : Fin 2)
    (h : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H) (u v) :
    IsAlgebraic ℚ (placeSlice (centreHostAction Dt L (centreHeadAct hw (centreKappa Y) (zWordCode Y).eOf) j) h u v) :=
  centreHostAction_algebraic (centreHeadAct_algebraic Y hw) j h u v

/-! ### The action by places at the codes of the cell at the sorts -/

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH

set_option maxHeartbeats 320000 in
/-- The range law of the action on `l(L, −1)` at the codes of the cell at the sorts. -/
theorem centreHeadAct_sortsD_range0 (v : openedIdx S (DtS RNatSort.centre).word) :
    ∑ w, ((DtS RNatSort.centre).emb * ((DtS RNatSort.centre).emb)ᴴ) w v • (AH) 0 w = (AH) 0 v :=
  centreTurnAct_range (zWordCode Y) (centreKappa Y) v

set_option maxHeartbeats 320000 in
/-- The range law of the action on `l(R, 1)` at the codes of the cell at the sorts. -/
theorem centreHeadAct_sortsD_range1 (v : openedIdx S (DtS RNatSort.centre).word) :
    ∑ w, ((DtS RNatSort.centre).emb * ((DtS RNatSort.centre).emb)ᴴ) w v • (AH) 1 w = (AH) 1 v :=
  conjAct_centreTurnAct_range Y _ v

set_option maxHeartbeats 320000 in
/-- The product law of the action on `l(L, −1)` at the codes of the cell at the sorts. -/
theorem centreHeadAct_sortsD_mul0 (w w' : openedIdx S (DtS RNatSort.centre).word) :
    (AH) 0 w * (AH) 0 w' = ∑ v, (DtS RNatSort.centre).mulW v (w, w') • (AH) 0 v :=
  centreTurnAct_mul_kappa Y w w'

set_option maxHeartbeats 320000 in
/-- The product law of the action on `l(R, 1)` at the codes of the cell at the sorts. -/
theorem centreHeadAct_sortsD_mul1 (w w' : openedIdx S (DtS RNatSort.centre).word) :
    (AH) 1 w * (AH) 1 w' = ∑ v, (DtS RNatSort.centre).mulW v (w, w') • (AH) 1 v :=
  conjAct_centreTurnAct_mul Y _ w w'

set_option maxHeartbeats 300000 in
/-- The unit law of the action on `l(L, −1)` at the codes of the cell at the sorts. -/
theorem centreHeadAct_sortsD_unit0 : ∑ w, (DtS RNatSort.centre).unitW w () • (AH) 0 w = 1 :=
  centreTurnAct_unit_kappa Y

/-- The unit law of the action on `l(R, 1)` at the codes of the cell at the sorts. -/
theorem centreHeadAct_sortsD_unit1 : ∑ w, (DtS RNatSort.centre).unitW w () • (AH) 1 w = 1 :=
  conjAct_centreTurnAct_unit Y _

/-- The `*`-law on `l(L, −1)` is the `*`-law of the turned action. -/
theorem centreHeadAct_sortsD_star0
    (Sz : Matrix (openedIdx S (DtS RNatSort.centre).word) (openedIdx S (DtS RNatSort.centre).word) ℂ)
    (hstar : ∀ w, (centreTurnAct Y (centreKappa Y) (CentreY).e w)ᴴ =
      ∑ v, Sz v w • centreTurnAct Y (centreKappa Y) (CentreY).e v) (w : openedIdx S (DtS RNatSort.centre).word) :
    ((AH) 0 w)ᴴ = ∑ v, Sz v w • (AH) 0 v :=
  hstar w

/-- The `*`-law on `l(R, 1)` is the conjugate of the `*`-law of the turned action. -/
theorem centreHeadAct_sortsD_star1
    (Sz : Matrix (openedIdx S (DtS RNatSort.centre).word) (openedIdx S (DtS RNatSort.centre).word) ℂ)
    (hstar : ∀ w, (centreTurnAct Y (centreKappa Y) (CentreY).e w)ᴴ =
      ∑ v, Sz v w • centreTurnAct Y (centreKappa Y) (CentreY).e v) (w : openedIdx S (DtS RNatSort.centre).word) :
    ((AH) 1 w)ᴴ = ∑ v, Sz v w • (AH) 1 v :=
  Codes.conjAct_star _ hstar w

/-- **The action of the centre on the head letters is an action by places** at the codes of the cell at the sorts
(Lemmas 15.17 and 13.19; the premise `hρZ` of the frame counts): through the range of
the code of the centre (`centreTurnAct_range`), multiplicatively for its product at the scale `κ = a / s`
(`centreTurnAct_mul_kappa`), unitally (`centreTurnAct_unit_kappa`), on `l(R, 1)` by the conjugate laws, and with
the `*`-law `A_wᴴ = Σ_v S(v, w) A_v` of the turned action, `S` restricting to the cup of the code. -/
theorem centreHeadAct_placeAction (L : CrossLaws (DtS))
    (Sz : Matrix (openedIdx S (DtS RNatSort.centre).word) (openedIdx S (DtS RNatSort.centre).word) ℂ)
    (hstar : ∀ w, (centreTurnAct Y (centreKappa Y) (CentreY).e w)ᴴ =
      ∑ v, Sz v w • centreTurnAct Y (centreKappa Y) (CentreY).e v)
    (hS : ∀ c h, (((DtS RNatSort.centre).emb)ᴴ * Sz * (DtS RNatSort.centre).emb.map (starRingEnd ℂ)) c h =
      ((openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)).cup h c)
    (j : Fin 2) :
    ((openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)).PlaceAction
      (centreHostAction (DtS) L (AH) j) :=
  centreHostAction_placeAction
    (Fin.forall_fin_two.mpr ⟨centreHeadAct_sortsD_range0 Y hper Hg Hz comp kc Dd,
      centreHeadAct_sortsD_range1 Y hper Hg Hz comp kc Dd⟩)
    (Fin.forall_fin_two.mpr ⟨centreHeadAct_sortsD_mul0 Y hper Hg Hz comp kc Dd,
      centreHeadAct_sortsD_mul1 Y hper Hg Hz comp kc Dd⟩)
    (Fin.forall_fin_two.mpr ⟨centreHeadAct_sortsD_unit0 Y hper Hg Hz comp kc Dd,
      centreHeadAct_sortsD_unit1 Y hper Hg Hz comp kc Dd⟩) Sz
    (Fin.forall_fin_two.mpr ⟨centreHeadAct_sortsD_star0 Y hper Hg Hz comp kc Dd Sz hstar,
      centreHeadAct_sortsD_star1 Y hper Hg Hz comp kc Dd Sz hstar⟩) hS j

end RNatCell

end SymPlGH.Evaluation.Odd.Record
