module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadings
public import SymPlGH.Evaluation.Odd.Record.VacuaCableLists
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The base naturality of the cable of the realized host for slot twists (Section 15)

See Section 15.

The record cable of the realized host through its own word is the realization of the cable of the cut passages through
the word of its realization list (`letterCable_host`). The slot conjugate of the transport of an actual map is over the
field of the record (`kronConj_cellTransport_overL`), so the slot twist of a realized map is the realization of the
slot conjugate of its transport (`otwist_realNatAt`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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
open scoped Kronecker


namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.TPk

without_info_trees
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
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


/-- The coordinates of the record words of two equal lists, along the identification. -/
theorem wireEquiv_cast {l l' : List Bool} (h : l = l') :
    (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (List.map (cw)) h))).trans (wireEquiv Y N R' X E l') =
      (wireEquiv Y N R' X E l).trans (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) (wireBase Y l)) h)) := by
  subst h
  exact Equiv.ext fun _ => rfl

/-- The record word of the word of the realization list of a word is the record word of the word. -/
theorem cellWord_wireListWord_rword (V : Detectors.Alpha.AWords (LObjY)) :
    cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = cellWord Y N R' X E V :=
  congrArg (List.map (cw)) (rword_wireListWord Y ((AlphY).rword V))

/-- The identification of the base words of the word of the realization list of a word with those of the word. -/
abbrev rwordCast (V : Detectors.Alpha.AWords (LObjY)) :
    Fine.wordTy (YB) (wireBase Y ((AlphY).rword V)) ≃
      Fine.wordTy (YB) (wireBase Y ((AlphY).rword (wireListWord Y ((AlphY).rword V)))) :=
  Equiv.cast (congrArg (fun l => Fine.wordTy (YB) (wireBase Y l)) (rword_wireListWord Y ((AlphY).rword V)).symm)

/-- The coordinates of the record word of the word of the realization list, read back on the word. -/
theorem cellWordEquiv_wireListWord_rword (V : Detectors.Alpha.AWords (LObjY)) :
    (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (cellWord_wireListWord_rword Y N R' X E V).symm)).trans
        (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) =
      (cellWordEquiv Y N R' X E V).trans (rwordCast Y V) :=
  wireEquiv_cast Y N R' X E (rword_wireListWord Y ((AlphY).rword V)).symm


include hO in
/-- **The slot conjugate of the transport of an actual map is over the field of the record**: it is the compression
of the slot conjugate of a member of the bank of the cell, again a member. -/
theorem kronConj_cellTransport_overL {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    MatOverL X.L (kronConj (Y.O.res.α g₀) ((CTY) g)) := by
  obtain ⟨Mb, hMb, -, -, -, e⟩ := exists_cellTransport_whole Y hg
  have hmem : Fine.slotConj g₀ Mb ∈ (BBY).mem ((CBaseY) V) ((CBaseY) W) := by
    have h := (BBY).comp_mem ((BBY).comp_mem ((BBY).adjoint_mem (bank_slotExchange_cell Y g₀ _)) hMb)
      (bank_slotExchange_cell Y g₀ _)
    rwa [← Matrix.mul_assoc] at h
  rw [e, ← Fine.cmp_slotConj]
  exact cmp_overL Y N R' X hO hmem

/-- **The slot twist of the realization of an actual map is the realization of the slot conjugate of its transport**
by the old slot move (`otwist_cellRealizeAtL`). -/
theorem otwist_realNatAt (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) {x y : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO g hg ex ey) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK (oldUnitCol_overL Y N R' X hO)
        (kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) hg g₀) :=
  otwist_cellRealizeAtL Y N R' X E hK hO k g₀ hg₀ ex ey (realNat_leftLin Y hg) (realNat_overL Y N R' X hO hg) _


end RNatCell

end SymPlGH.Evaluation.Odd.Record
