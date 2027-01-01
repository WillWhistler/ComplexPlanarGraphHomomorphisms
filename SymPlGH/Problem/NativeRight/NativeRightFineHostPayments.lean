module

public import SymPlGH.Problem.NativeRight.NativeRightFineSplitPayment
public import SymPlGH.Problem.NativeRight.NativeRightInterleavedSplit

/-!
# Read host COPY and the paid suffix exchange on the same fine cuts

The suffix retains its original fine inclusion at both ends.
The host exchange has the same field receipt as the encoded
physical passage. On its matching host and class it just
reorders those two occupied coordinates.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r}
  {embed : P.field.K →+* ℂ} (C : CheckerboardEncoderControl R side colour embed)

/-- Native host COPY on the exact neutral chart used by the
paid right entrance. -/
def CheckerboardEncoderControl.paidHostCopy :
    C.hostPacketCut.PaidMap (C.hostPacketCut.tensor C.hostPacketCut) coordinateCopy where
  placed := MarkedCheckerboardWrapper.checkerboardControlCopy C
  scale := Units.map C.conjugate.toMonoidHom (C.wireScale^2)
  read := by
    let J := physicalPinChart (singleHostNumbering colour)
    change _ = (embed (C.conjugate ((C.wireScale : P.field.K)^2)) *
      (↑(((1 : ℂˣ) * 1) / 1) : ℂ)) • (orderedProductChart J J * coordinateCopy * Jᴴ)
    rw [div_one,mul_one,Units.val_one,mul_one]
    exact MarkedCheckerboardWrapper.table_map_checkerboardControlCopy C

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (tag : RightCarryLabel period phasePeriod)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "host" => DR.control.hostPacketCut
local notation "F" => C.rightFinePacketCut DL DR tag
local notation "A" => (C.packetAt DL.control tag).val
local notation "Colour" => Fin q ⊕ Fin q
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- The encoding of the carrier roster. -/
abbrev fineHostCarrierEncoding :
    NativeSourceOneEncoding (nativeSourceOne C.large) (A) :=
  (C.sourceOneRoster DL DR).encoding tag

local notation "E" => fineHostCarrierEncoding DL DR C tag

omit [Nonempty (Fin q)] in
theorem NativeRightFineHostPayments.chartChange {a b : ℕ} {X Y U V : Type} [Fintype X] [Fintype Y]
    (J : Matrix (Fin a → Colour) X ℂ) (H : Matrix (Fin b → Colour) Y ℂ)
    (J₀ : Matrix X U ℂ) (H₀ : Matrix Y V ℂ) :
    orderedProductChart J H * (J₀ ⊗ₖ H₀) = orderedProductChart (J * J₀) (H * H₀) := by
  unfold orderedProductChart
  rw [Matrix.mul_kronecker_mul]
  exact (Matrix.submatrix_mul (J ⊗ₖ H) (J₀ ⊗ₖ H₀) (Fin.appendEquiv a b).symm
    id id Function.bijective_id).symm
open NativeRightFineHostPayments

set_option maxHeartbeats 300000 in
/-- The original paid reorder as a map between fine carriers.
Only the literal old write and read are used to change charts. -/
def paidRightFineHostExchange :
    ((F).tensor host).PaidMap ((host).tensor (F)) ((A).right.operatorᴴ) where
  placed := (C.paidRightSuffixHostExchange DL DR tag).placed
  scale := (C.paidRightSuffixHostExchange DL DR tag).scale
  read := by
    let actual := C.paidRightSuffixHostExchange DL DR tag
    let h := (host).chart
    let enc := (E).encoded.cut.chart
    let I : Matrix (Fin q) (Fin q) ℂ := 1
    let H : Matrix (Fin (E).arity → Colour) Fine ℂ := (E).ambientInclusion
    let B : Matrix Fine (E).Index ℂ := (E).inclusionᴴ
    let J : Matrix (E).Index Fine ℂ := (E).inclusion
    have output : orderedProductChart h enc * (I ⊗ₖ J) = orderedProductChart h H := by
      rw [chartChange,show h*I = h from Matrix.mul_one _]
      rfl
    have input : (B ⊗ₖ I) * (orderedProductChart enc h)ᴴ = (orderedProductChart H h)ᴴ := by
      have source : orderedProductChart enc h * (J ⊗ₖ I) = orderedProductChart H h := by
        rw [chartChange,show h*I = h from Matrix.mul_one _]
        rfl
      have mirrored := congrArg Matrix.conjTranspose source
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,show Iᴴ = I from Matrix.conjTranspose_one] at mirrored
      exact mirrored
    rw [show actual.placed.table.map embed = _ from actual.read]
    change (_ : ℂ) • (orderedProductChart h enc * ((I ⊗ₖ J) * ((A).right.operatorᴴ * (B ⊗ₖ I))) *
        (orderedProductChart enc h)ᴴ) = _ • (orderedProductChart h H * (A).right.operatorᴴ *
        (orderedProductChart H h)ᴴ)
    rw [← Matrix.mul_assoc (orderedProductChart h enc),output,Matrix.mul_assoc,
      Matrix.mul_assoc (A).right.operatorᴴ,input,Matrix.mul_assoc]
    rfl

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
