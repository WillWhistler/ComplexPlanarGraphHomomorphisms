module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdemCell
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The range of the comparison code with the end cuts at the cell, on the record (Lemma 15.17)

Lemma 15.17 (the lifted block units `p̂_i = (γ_i ⊗ 1)(m^* η)`), Section 15 (the copy
index of a point moved by an old passage is kept), Lemma 15.17.

At the cell of a support pair, with the code of the centre placed as a new code (so that its positions are literal on
the copies) and a code on a word `U` over the alphabet of the cell realized as a host of opened maps:

* `cellCopyEndCut c`: **the end cut of the realized host by the copies** `c_i`, `x ↦ Σ_i c_i x c_i` in the realized
  host product (`RecordDatum.oEndCut`); a bimodule map (`obimod_cellCopyEndCut`), idempotent for orthogonal idempotent
  copies (`cellCopyEndCut_idem`) and self-adjoint for copies fixed by the involution with self-adjoint right copy cuts
  (`cellCopyEndCut_oadj`);
* `pairEquiv`, `realNatAt_pair_eq_ocast`: the coordinates of two juxtaposed record words of `U`, in which the
  realization of a map of `U ⊗ U` is the realization along the identification of the record words;
* `cellJCopyCut`: **the range `J` of the comparison code on the record**, the end cuts on both host letters after the
  realization of the range `J′` before the end cuts; a bimodule map (`obimod_cellJCopyCut`), and an orthogonal
  projection when the end cuts commute with the realized `J′` (`cellJCopyCut_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY SymPlGH.Evaluation.Odd.Record.Notation.EDagY
  Notation.cw

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) {ι : Type} [Fintype ι]

/-- **The coordinates of two juxtaposed record words of `U`**, as for the realized product. -/
abbrev pairEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    WordIdx (Rn).letterDim (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U) ≃
      Fine.wordTy (YB) ((CBaseY) (U ⊗ U)) :=
  (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
    ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm

variable {c : ι → (Rn).OMap [] (cellHostWord Y N R' X E U)}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
