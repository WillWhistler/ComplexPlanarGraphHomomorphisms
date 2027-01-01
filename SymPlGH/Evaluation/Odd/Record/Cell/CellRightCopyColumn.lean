module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostContracted
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnTurned
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnPinRead
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The copy column of the single-wire pair action at the reference pin (Lemma 15.17)

Lemma 15.17.

The coefficient of the single-letter expansion of the right action of the copy at the reference pin, before the
register twist: the pinned reading `P₀` of the host cable through `dᵛ` followed by the right action of the host on it,
renumbered on record words, contracted with the column `k` of the range of the code of the centre at the reference pin
and scaled by the root and the turn scale, is `κ' L_k` renumbered on the letter, `κ' = a / c_S` and `L_k` the middle
action of the probe leg against the included column `k` of the centre (`right_copy_column`, from
`single_host_contracted`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker
open SymPlGH.Even.Record (pointReaders)
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY Notation.cw Notation.Rn
  Notation.W1

set_option hygiene false in
local notation "gW" => hostCable Y (hostLetterPassesWhole Y) [false] ≫ cellSideLU Y

set_option maxHeartbeats 1600000 in
/-- **The copy column of the single-wire pair action at the reference pin** (Lemma 15.17): with `P₀` the pinned
reading at the reference pin of the host cable through `dᵛ` followed by the right action of the host on it,
renumbered on record words, and `C₀` the column `k` of the range of the code of the centre at the reference pin,
`(r ξ) (P₀ colExt C₀) = ((a / c_S) L_k)` renumbered on the letter `dᵛ`, for the root `r` and the turn scale `ξ`. -/
theorem right_copy_column (hcup : cupWire Y ∈ (EActY).actual) (hn : turnedClassCount pair ≠ 0)
    (hw : [cw false] = cellWord Y N R' X E (W1))
    (hu : cellWord Y N R' X E (HostY).obj ++ [cw false] = cellWord Y N R' X E ((HostY).obj ⊗ (W1)))
    (k : (zWordCode Y).codeR.H) :
    (X.L.complexEmbedding (cellBlockRoot Y X) * X.L.complexEmbedding (cellTurnedScale Y X)) •
      (HMul.hMul
        (((Matrix.of fun z y => pairReadAll Y (gW) (cellPairPt S, z) (cellPairPt S, y)).submatrix
          (cellWordEquiv Y N R' X E (W1)) (cellWordEquiv Y N R' X E ((HostY).obj ⊗ (W1)))).submatrix
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw))
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hu)))
        (RecordDatum.colExt [cw false] (Matrix.of fun
          (z : WordIdx (Rn).letterDim (cellWord Y N R' X E (HostY).obj))
          (_ : WordIdx (Rn).letterDim []) =>
            (zWordCode Y).rangeIso (cellPairEquiv Y (cellPairPt S), cellWordEquiv Y N R' X E (HostY).obj z) k))) =
      (((zWordCode Y).a / (cSY)) •
        ∑ b, (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b)
          (cellPairPt S, cellKeptEquiv Y (HostY).obj w) * (zWordCode Y).embR (cellPairPt S, w) k) •
        cellMidL Y (cellLegL Y Y.jHostChartW) b).submatrix
          (fun i => cellWEquiv Y (cellWordEquiv Y N R' X E (W1)
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw) i)))
          (fun i => cellWEquiv Y (cellWordEquiv Y N R' X E (W1)
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw) i))) := by
  have hs : X.L.complexEmbedding (cellTurnedScale Y X) * X.L.complexEmbedding (cellBlockRoot Y X) * (cSY) ^ 2 =
      (zWordCode Y).a := cellTurned_root_scale Y X hn
  have hp : ∀ (i : WordIdx (Rn).letterDim [cw false])
      (a : WordIdx (Rn).letterDim (cellWord Y N R' X E (HostY).obj))
      (j : WordIdx (Rn).letterDim [cw false]),
      (((Matrix.of fun z y => pairReadAll Y (gW) (cellPairPt S, z) (cellPairPt S, y)).submatrix
          (cellWordEquiv Y N R' X E (W1)) (cellWordEquiv Y N R' X E ((HostY).obj ⊗ (W1)))).submatrix
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw))
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hu)))
        i ((SymPlGH.Evaluation.Odd.Record.appendEquiv (Rn).letterDim (cellWord Y N R' X E (HostY).obj)
          [cw false]).symm (a, j)) =
      pairReadAll Y (gW)
        (cellPairPt S, (cellWEquiv Y).symm (cellWEquiv Y (cellWordEquiv Y N R' X E (W1)
          (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw) i))))
        (cellPairPt S, (cellAppendEquiv Y (HostY).obj (W1)).symm
          (cellWordEquiv Y N R' X E (HostY).obj a, (cellWEquiv Y).symm (cellWEquiv Y (cellWordEquiv Y N R' X E (W1)
            (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw) j))))) := by
    intro i a j
    have h1 := cellWordEquiv_cast_append_apply Y N R' X E (U := (HostY).obj) (U' := W1) rfl hw hu a j
    simp only [Equiv.symm_apply_apply]
    exact congrArg (fun x => pairReadAll Y (gW) (cellPairPt S, cellWordEquiv Y N R' X E (W1)
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw) i)) (cellPairPt S, x)) h1
  have hc : ∀ a : WordIdx (Rn).letterDim (cellWord Y N R' X E (HostY).obj),
      (Matrix.of fun (z : WordIdx (Rn).letterDim (cellWord Y N R' X E (HostY).obj))
          (_ : WordIdx (Rn).letterDim []) =>
            (zWordCode Y).rangeIso (cellPairEquiv Y (cellPairPt S), cellWordEquiv Y N R' X E (HostY).obj z) k) a () =
        (zWordCode Y).embR (cellPairPt S,
          (cellKeptEquiv Y (HostY).obj).symm (cellWordEquiv Y N R' X E (HostY).obj a)) k := by
    intro a
    have e1 := embR_apply Y (zWordCode Y)
      (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm (cellWordEquiv Y N R' X E (HostY).obj a)) k
    have e2 := congrArg (fun v => (zWordCode Y).rangeIso (cellPairEquiv Y (cellPairPt S), v) k)
      (Equiv.apply_symm_apply (cellKeptEquiv Y (HostY).obj) (cellWordEquiv Y N R' X E (HostY).obj a))
    kernel_exact e2.symm.trans e1.symm
  have ht := single_host_contracted Y hcup (R := Rn) (H := cellWord Y N R' X E (HostY).obj) (W := [cw false])
    (cellWordEquiv Y N R' X E (HostY).obj)
    (fun i => cellWEquiv Y (cellWordEquiv Y N R' X E (W1)
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw) i))) _ _ k
    (X.L.complexEmbedding (cellBlockRoot Y X)) (X.L.complexEmbedding (cellTurnedScale Y X)) hs hp hc
  kernel_exact ht

end RNatCell

end SymPlGH.Evaluation.Odd.Record
