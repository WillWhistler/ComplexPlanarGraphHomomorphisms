module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOrbit
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The stabiliser of the cell fixes the product of the realized host (Lemma 13.27 and Section 15)

Lemma 13.27 (the slot arrows act on the maps by conjugation with `α_g`).

* `otwist_cellHostMul_stab`: the slot twist by a slot permutation fixing the frame slots of the last two slots of the
  opening fixes the product of the realized host (the hypothesis `hstabm` of `otwist_centreCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY

/-- **The stabiliser of the cell fixes the product of the realized host** (`hstabm`). -/
theorem otwist_cellHostMul_stab (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR) :
    RecordDatum.otwist (RLaws) k (cellHostMul Y N R' X E hK hO K) = cellHostMul Y N R' X E hK hO K := by
  unfold cellHostMul
  rw [RecordDatum.otwist_smul]
  congr 1
  exact otwist_cellRealize_stab Y N R' X E hK hO mu (CellWordCode.hmu K) _ _ k hkL hkR

end RNatCell

end SymPlGH.Evaluation.Odd.Record
