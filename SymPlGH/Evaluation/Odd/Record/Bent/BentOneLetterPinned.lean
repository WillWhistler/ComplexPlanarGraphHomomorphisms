module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOneLetterRightAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The pinned value of the bent single-letter composite on the dual wire (Lemma 15.17)

Lemma 15.17.

The composite of the right action of the host on `dᵛ` with the cable of the host through `dᵛ` has the pinned value
with the pinned readings of `cab ≫ cellSideLU` (`RNatCell.unitValC_bentOneLetter_pinned`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.HostY Notation.KW Notation.PW Notation.eH
  Notation.Rn_2 Notation.UL₀ Notation.p₀

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.EActY Notation.cw Notation.dW_3 Notation.cab1 Notation.S1L_G1 Notation.W1

set_option maxHeartbeats 3000000 in
/-- The value at the unit of the pinned bent single-letter composite on the dual wire, from the naturality of the
block passages and cell charts. -/
theorem unitValC_bentOneLetter_pinned
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNE : CellNatural Y N R' X (Eb) (𝟙 (blockWord Y false)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (hw : [cw false] = cellWord Y N R' X E (W1))
    (hu : cellHostWord Y N R' X E (HostY).obj ++ [cw false] = cellWord Y N R' X E ((HostY).obj ⊗ (W1)))
    (hv : [cw false] ++ cellHostWord Y N R' X E (HostY).obj = cellWord Y N R' X E ((W1) ⊗ (HostY).obj)) :
    (Rb).unitValC (lawsb) (G1) = ∑ s : oneSlotPt S,
      frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) ⊗ₖ
      ((Matrix.of fun z y => pairReadAll Y (cab1 ≫ cellSideLU Y) (s, z) (s, y)).submatrix
        (cellWordEquiv Y N R' X E (W1)) (cellWordEquiv Y N R' X E ((HostY).obj ⊗ (W1)))).submatrix
          (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw))
          (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hu)) := by
  have hpt := obimod_cellBlockPass Y N R' X (Eb) hK hO true false (hNB true false)
  have hct := obimod_realNat Y N R' X (Eb) hK hO (cellChart_actual Y true) (hNC true)
  have hef := obimod_realNat Y N R' X (Eb) hK hO (g := 𝟙 (blockWord Y false)) ((EActY).id_mem _) hNE
  have hLU := cellSideLU_actual Y hcup
  have hs : (S1L) = realNat Y N R' X E hK hO (cellSideLU Y) hLU :=
    eq_of_heq (heq_realNat_cellSideLU_base Y N R' X E hK hO hcup hpiv hpt hct hef).symm
  have hb := letterCable_bendDatum_eq (N := N) (R' := R') (X := X) (E := E) (eH) (p₀) [cw false]
  have hg := (EActY).comp_mem (hostCable_actual Y (KW) (PW) [false]) hLU
  have hG : HEq (G1) (realNat Y N R' X E hK hO (cab1 ≫ cellSideLU Y) hg) := by
    have hj := RecordDatum.heq_ocomp (R := Rb) (laws := lawsb) rfl rfl rfl (heq_of_eq hs) (heq_of_eq hb)
    exact hj.trans (heq_oneLetterAct_realNat Y R' X E hK hO hcup hu hv)
  exact RecordDatum.unitValC_kron_of_heq (lawsb) hu hw hG _ _
    (unitValC_realNat_eq_sum_pairReadAll Y N R' X E hK hO hg)

end RNatCell
end Bent
end SymPlGH.Evaluation.Odd.Record
