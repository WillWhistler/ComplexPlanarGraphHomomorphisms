module

public import SymPlGH.Evaluation.Odd.Record.ForwardSelectorJoin
public import SymPlGH.Evaluation.Odd.Record.RightWitnessOfImages
public import SymPlGH.Evaluation.Odd.Record.SelectorImageMember
public import SymPlGH.Evaluation.Odd.Record.RightCutBendWireSlot
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSelectorLeafParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A right block lands on the copy of a member from the forward comparison at the slots (Lemma 15.17)

See Lemma 15.17.

At the bend datum, from the middle data of the right blocks, the carry of the centre images at the moved slot, the
forward comparison and the field data, some right block fixes the copy of a member
(`RNatCell.CellBentData.land_of_forward_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker Matrix
namespace SymPlGH.Evaluation.Odd.Record
open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 Notation.lawsb_3

set_option hygiene false in
local notation "Y₁" => WordIdx (Rb).letterDim [dW]
set_option hygiene false in
local notation "Y₂" => WordIdx (Rb).letterDim [(Rb).dual dW]
set_option hygiene false in
local notation "AC" => (X.adjoinWireLetterCarrier R' E false dW).ofEquiv (Equiv.prodPUnit _)
set_option hygiene false in
local notation "Pa" => (Rb).wordPassC (lawsb) [dW]

include Np in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- At the bend datum, from the middle data of the right blocks, the carry of the centre images at the moved slot, the
forward comparison and the field data, some right block fixes the copy of a member (Lemma 15.17). -/
theorem CellBentData.land_of_forward_slots (I : CellBentData Y Np R' X E)
    {ι T Q : Type} [Fintype ι] [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    (dW : Fin (Rb).letters) (sJ sZ : Bool ⊕ N.τ)
    (i : Fin (Fintype.card (Cd.X sJ))) (j : ι → Fin (Fintype.card (Cd.X sZ)))
    (hP : ∀ l, (N.family.code l).P = 1)
    (p : Matrix Q ((N.family.code sJ).H × Q) ℂ) (hp : (N.family.code sJ).PlaceAction p)
    (eP : (Y₁ × Y₂) ≃ Q)
    (F : T → Matrix (Fin k') (Fin k') ℂ) (o : T) (a : ℂ)
    (Bv : ι → Matrix ((Rb).Reg × Y₂) ((Rb).Reg × Y₂) ℂ)
    (e : (Rb).Reg → X.L.K)
    (hAt : ∃ c, ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).IsAtom c ∧ (Rb).prod c e = e)
    (U : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y₁ × Y₂)) ((Rb).Reg × (Y₁ × Y₂)) ℂ)
    (ho : ∀ r, F o * F r = if r = o then F o else 0)
    (hB : ∑ k, Bv k = a • (F o ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) :
    let Θ := ((Rb).leftMulC e ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θo
    let V := ((Rb).leftMulC e ⊗ₖ U) * Θo
    let Tot := RecordDatum.rightCutOp (Pa) (∑ k, Bv k)
    let Rk := fun k => RecordDatum.rightCutOp (Pa) (Bv k)
    (show Matrix ((Rb).Reg × (Y₁ × Y₂)) ((Rb).Reg × (Y₁ × Y₂)) ℂ from
     (actionReader R'.toSlotFrame.mul (R'.copyImage sJ i) (fun b => (placeSlice p b)ᴴ)).submatrix
      (Equiv.prodCongr (Equiv.refl _) eP) (Equiv.prodCongr (Equiv.refl _) eP)) * Θ = Θ →
    V ≠ 0 → MatOverL X.L V → (∀ k, MatOverL X.L (Rk k * V)) →
    Tot * V = V → (∀ k, Tot * (Rk k * V) = Rk k * V) →
    (∀ k, Rk k * (Rk k * V) = Rk k * V) → (∑ k, Rk k * V = V) →
    (∀ G ∈ (Rb).refAlgebra (lawsb), Tot * (G ⊗ₖ 1) = (G ⊗ₖ 1) * Tot ∧
      ∀ k, Rk k * (G ⊗ₖ 1) = (G ⊗ₖ 1) * Rk k) →
    (∀ k, Rk k * V ≠ 0 →
      ∃ (f : Matrix (N.family.code sJ).H (N.family.code sZ).H ℂ)
        (A : (N.family.code sZ).H → T → Matrix Y₂ Y₂ ℂ)
        (M : (N.family.code sZ).H → Matrix Y₂ Y₂ ℂ),
      MatrixPassNatural ((frobPairCarrier period N.V' N.W' 0).pass sZ)
        ((frobPairCarrier period N.V' N.W' 0).pass sJ) f ∧
      (∀ l, MatrixPassNatural (N.family.T sZ l) (N.family.T sJ l) f) ∧
      Bv k = ∑ r, ∑ h, (F r * rightMulM R'.toSlotFrame.mul (R'.copyImage sZ (j k) h)) ⊗ₖ A h r ∧
      (∀ h, A h o = ∑ b, (N.family.code sZ).cup h b • M b) ∧
      (∀ m, (∑ b, passageBlock ((AC).pass sZ) b m ⊗ₖ M b) * U =
        U * (∑ c, f c m • placeSlice (CentreSelector.splitPlace p eP) c))) →
    ∃ k, Rk k * V = V := by
  intro Θ V Tot Rk hD hne hvf htf h0 h1 hid hsum hcomm hloc
  have hV : V = ((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ U) * Θ := by
    unfold Θ V
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine RecordDatum.LetterAlgebra.land_of_member_images e hAt U Θo V hV hne Rk hid hsum
    (fun G hg => (hcomm G hg).2) ?_
  intro k hk
  obtain ⟨f,A,M,hf0,hf,hK,hN,hF⟩ := hloc k hk
  have hc := fun z => (hcomm _ (RecordDatum.leftMulM_mem_span_leftMulC (R := Rb) X.emb_mul_eq z)).1
  have hm := ResolvedChargedData.rightCutMat_bendWire_slot R' X E false dW sZ (j k)
  have he := right_image_of_forward_slot R' i (j k) hP (Pa) (AC) p hp eP f hf
    F o a (∑ r, Bv r) (Bv k) A M U Θ V ho hB hK hm hN hF hD hc hV h0 (h1 k)
  let W₀ := frobPairCarrier period N.V' N.W' 0
  kernel_exact I.mem_of_selector_image hP (sJ := sJ) (sZ := sZ)
    (BentCup.dualRead (N.family.code sJ) (N.family.code sZ) f)
    (BentCup.dualRead_adj_nat (W₀.laws sZ) (W₀.laws sJ) hf0)
    (fun l => BentCup.dualRead_adj_nat (N.family.laws sZ l) (N.family.laws sJ l) (hf l))
    i (j k) V (Rk k * V) hvf (htf k) he

end RNatCell
end HostData
end SymPlGH.Evaluation.Odd.Record
