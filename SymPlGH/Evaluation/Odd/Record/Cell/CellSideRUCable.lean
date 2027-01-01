module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSides
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActDNatural
public import SymPlGH.Evaluation.Odd.Chains.TensorActCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left action of the host on `d` is the cable passage followed by a right action (Lemmas 15.16 and 15.17)

Lemma 15.17 (each block passes the letter by its half-passage, then acts on the right by its
`C`-action), Lemma 15.16 (the passage of the host is the cable of the strands of its two vacua), Lemma 15.16 (the
anchor rule, which makes the strands natural for the `C`-actions).

`RNatCell.cellSideRU_eq_cable`: **the left action `cellSideRU` of the host on `d`** (the turned action of the second
block, then that of the first) **is the cable passage of the two blocks through `d` followed by the passage of the
first block through the second and the two right `C`-actions**: the passage of the first strand through `d ⊗ B_f` is
the successive passage (`StrandPassages.tensor`), and it is natural for the right `C`-action of the second block
(`strand_natural_cellActD`, the half square).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY


variable (hcup : cupWire Y ∈ (EActY).actual)

include hcup in
/-- **The left action of the host on `d` is the cable passage followed by a right action**
(Lemmas 15.16 and 15.17): `cellSideRU = cable(B_t B_f, d) ≫ (d ◁ p_t(B_f)) ≫ (ρ_f ▷ B_t) ≫ ρ_t`. -/
theorem cellSideRU_eq_cable :
    cellSideRU Y =
      ((α_ (blockWord Y true) (blockWord Y false) (wireListWord Y [true])).hom ≫
          (blockWord Y true ◁ blockPassMap Y false true) ≫
          (α_ (blockWord Y true) (wireListWord Y [true]) (blockWord Y false)).inv ≫
          (blockPassMap Y true true ▷ blockWord Y false) ≫
          (α_ (wireListWord Y [true]) (blockWord Y true) (blockWord Y false)).hom) ≫
        ((wireListWord Y [true] ◁ (PassY).pass true (blockWord Y false)) ≫
          (α_ (wireListWord Y [true]) (blockWord Y false) (blockWord Y true)).inv ≫
          (cellActD Y false ▷ blockWord Y true) ≫ cellActD Y true) :=
  Chains.tensorAct_eq_cable_pass (blockPassMap Y true true)
    ((PassY).pass true (wireListWord Y [true] ⊗ blockWord Y false)) ((PassY).pass true (blockWord Y false))
    (blockPassMap Y false true) (cellActD Y true) (cellActD Y false)
    ((PassY).tensor true (wireListWord Y [true]) (blockWord Y false))
    (strand_natural_cellActD Y true false hcup)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
