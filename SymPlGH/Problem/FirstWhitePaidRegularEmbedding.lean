module

public import SymPlGH.Problem.FirstWhiteOriginalHostPacket
public import SymPlGH.Problem.Native.NativeFringeShoreUnit
public import SymPlGH.Problem.NativePacket.NativePacketSuffixUnit
public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup

/-!
# The actual paid regular corner embeddings in the original host chart
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle Matrix SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

def regularSupply {I : Type} [DecidableEq I] (side : Bool) : Matrix (I × I) I ℂ :=
  Matrix.of fun pair i => if (if side then pair.2 else pair.1) = i then 1 else 0

theorem regularSupply_chart {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (side : Bool) :
    checkerboardHostLR H * regularSupply side = checkerboardRegularHost H side := by
  let P (i : I) := checkerboardRowProjection (K := ℂ) i
  let Q (i : I) := checkerboardColumnProjection H i
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have rowTotal : (∑ i, P i) = 1 := by
    have read := map_one (checkerboardRegularHostEmbedding hadamard live false)
    change (∑ i, (1 : I → ℂ) i • P i) = 1 at read
    simpa only [Pi.one_apply,one_smul] using read
  have colTotal : (∑ i, Q i) = 1 := by
    have read := map_one (checkerboardRegularHostEmbedding hadamard live true)
    change (∑ i, (1 : I → ℂ) i • Q i) = 1 at read
    simpa only [Pi.one_apply,one_smul] using read
  ext ⟨a,b⟩ i
  cases side
  · change (∑ j : I × I, (P j.1 * Q j.2) a b * (if j.1 = i then 1 else 0)) = P i a b
    simp only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [← Matrix.sum_apply,← Matrix.mul_sum,colTotal,Matrix.mul_one]
  · change (∑ j : I × I, (P j.1 * Q j.2) a b * (if j.2 = i then 1 else 0)) = Q i a b
    simp only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [← Matrix.sum_apply,← Matrix.sum_mul,rowTotal,Matrix.one_mul]

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers rightControl period phasePeriod}
  {leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  (chart : C.OriginalHostPacketChart leftControl)

local notation "L" => leftControl.hostPacketCut
local notation "Rcut" => rightControl.hostPacketCut
local notation "Host" => (C.source leftControl (nativeSourceOne C.large)).matrix
local notation "J" => checkerboardHostLR (Host)
local notation "I" => (1 : Matrix (Fin q) (Fin q) ℂ)
local notation "eta" => (Matrix.of (fun (_ : Fin q) (_ : Unit) => (1 : ℂ)))

set_option maxRecDepth 2350 in
/-- The physical row embedding is the original left wire and
the genuine right uniform point, followed by the original chart. -/
def originalHostPaidRegularRow :
    (L).PaidMap chart.cut (checkerboardRegularHost (Host) false) := by
  let source := ((PaidMap.identity (L)).tensor rightControl.paidUnit).removeEmptyInputRight
  let paid := source.series chart.forward
  have supply :
      (I ⊗ₖ eta).submatrix id (Equiv.prodUnique (Fin q) Unit).symm = regularSupply false := by
    ext ⟨a,b⟩ i
    change I a i * 1 = if a = i then 1 else 0
    rw [mul_one,Matrix.one_apply]
  have entry : (J) * (I ⊗ₖ eta).submatrix id (Equiv.prodUnique (Fin q) Unit).symm =
      checkerboardRegularHost (Host) false := by
    rw [supply]
    exact regularSupply_chart (Host) (C.source leftControl (nativeSourceOne C.large)).hadamard false
  refine ⟨paid.placed,paid.scale,?_⟩
  rw [← entry]
  exact paid.read

set_option maxRecDepth 2350 in
/-- The physical column embedding retains the original right
wire and supplies the left uniform point at its own chart port. -/
def originalHostPaidRegularColumn :
    (Rcut).PaidMap chart.cut (checkerboardRegularHost (Host) true) := by
  let source := (leftControl.paidUnit.tensor (PaidMap.identity (Rcut))).removeEmptyInputLeft
  let paid := source.series chart.forward
  have supply :
      (eta ⊗ₖ I).submatrix id (Equiv.uniqueProd (Fin q) Unit).symm = regularSupply true := by
    ext ⟨a,b⟩ i
    change 1 * I b i = if b = i then 1 else 0
    rw [one_mul,Matrix.one_apply]
  have entry : (J) * (eta ⊗ₖ I).submatrix id (Equiv.uniqueProd (Fin q) Unit).symm =
      checkerboardRegularHost (Host) true := by
    rw [supply]
    exact regularSupply_chart (Host) (C.source leftControl (nativeSourceOne C.large)).hadamard true
  refine ⟨paid.placed,paid.scale,?_⟩
  rw [← entry]
  exact paid.read

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
