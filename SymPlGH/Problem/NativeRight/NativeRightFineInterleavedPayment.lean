module

public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments

/-!
# Read the exact paid interleaving on its occupied fine cuts

The three consecutive stages split the class, copy the host,
and pass that host through the actual retained suffix. Each
stage keeps its original numbered payment and physical order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.RightCarryLabel
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (s : Adjacent period phasePeriod)

local notation "F[" t "]" => C.rightFinePacketCut DL DR t
local notation "parent" => F[joined s]
local notation "arm" => F[s.val.1]
local notation "suffix" => F[s.val.2]
local notation "host" => DR.control.hostPacketCut
local notation "I" => Fin q
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass rows

def separateFine :=
  ((C.paidRightFineSplit DL DR s).tensor (PaidMap.identity host)).associateOutputRight

def duplicateFine :=
  (PaidMap.identity (arm)).tensor
    (((PaidMap.identity (suffix)).tensor DR.control.paidHostCopy).associateOutputLeft)

def distributeFine :=
  ((PaidMap.identity (arm)).tensor
    (((C.paidRightFineHostExchange DL DR s.val.2).tensor
        (PaidMap.identity host)).associateOutputRight)).associateOutputLeft

/-- The precise normalized matrix and field payment of the
literal interleaved split on the two matched fine banks. -/
def paidRightFineInterleavedSplit :
    Σ f : Matrix ((Fine × I) × (Fine × I)) (Fine × I) ℂ,
      ((parent).tensor host).PaidMap (((arm).tensor host).tensor ((suffix).tensor host)) f :=
  ⟨_,((C.separateFine DL DR s).series (C.duplicateFine DL DR s)).series (C.distributeFine DL DR s)⟩

/-- The paid interleaved split is placed as the interleaved right split. -/
theorem paidRightFineInterleavedSplit_placed :
    (C.paidRightFineInterleavedSplit DL DR s).2.placed = C.interleavedRightSplit DL DR s := rfl

omit [Nonempty (Fin q)] in
private theorem copy_column {X : Type*} [DecidableEq X] (i : X) :
    (coordinateCopy (C := X)).col i = Pi.single (i,i) (1 : ℂ) := by
  funext a
  simp [Matrix.col_apply,coordinateCopy,Pi.single_apply]

omit [Nonempty (Fin q)] in
private theorem identityColumn {X : Type*} [DecidableEq X] (i : X) :
    (1 : Matrix X X ℂ).col i = Pi.single i 1 := by
  funext a
  simp [Matrix.col_apply,Matrix.one_apply,Pi.single_apply,eq_comm]

omit [Nonempty (Fin q)] in
private theorem parallel_column {A B X Y : Type*} [DecidableEq A] [DecidableEq B]
    (F : Matrix A X ℂ) (G : Matrix B Y ℂ) {i : X} {j : Y} {a : A} {b : B}
    (f : F.col i = Pi.single a 1) (g : G.col j = Pi.single b 1) :
    (F ⊗ₖ G).col (i,j) = Pi.single (a,b) 1 := by
  funext ⟨x,y⟩
  change F.col i x * G.col j y = Pi.single (M := fun _ : A × B => ℂ) (a,b) 1 (x,y)
  rw [f,g]
  by_cases one : x = a <;> by_cases two : y = b <;> simp [Prod.ext_iff,one,two]

omit [Nonempty (Fin q)] in
private theorem relabel_column {A B X : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (F : Matrix B X ℂ) {i : X} {j : B} (col : F.col i = Pi.single j 1) :
    (F.submatrix e id).col i = Pi.single (e.symm j) 1 := by
  funext a
  change F.col i (e a) = Pi.single (M := fun _ : A => ℂ) (e.symm j) 1 a
  rw [col]
  simp only [Pi.single_apply,Equiv.eq_symm_apply]

omit [Nonempty (Fin q)] in
private theorem composed_column {A B X : Type*} [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype X] [DecidableEq X]
    (F : Matrix B X ℂ) (G : Matrix A B ℂ) {i : X} {j : B} {a : A}
    (f : F.col i = Pi.single j 1) (g : G.col j = Pi.single a 1) :
    (G*F).col i = Pi.single a 1 := by
  rw [← Matrix.mulVec_single_one,← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,f,Matrix.mulVec_single_one,g]

omit [Nonempty (Fin q)] in
private theorem suffix_column (i : I) :
    (C.packetAt DL.control s.val.2).val.right.operatorᴴ.col (fieldReaderClass rows i,i) =
      Pi.single (i,fieldReaderClass rows i) 1 := by
  let A := (C.packetAt DL.control s.val.2).val.right
  change A.operatorᴴ.col (fieldReaderClass rows i,i) = _
  have source : A.operator *ᵥ Pi.single (i,fieldReaderClass rows i) 1 =
      Pi.single (fieldReaderClass rows i,i) 1 := C.packetAt_rightPoint DL.control s.val.2 i
  rw [← Matrix.mulVec_single_one,← source,Matrix.mulVec_mulVec,A.unitary.1,Matrix.one_mulVec]

/-- In the exact fine and host charts the original split sends
the occupied matching pair to that same pair on both outputs. -/
theorem paidRightFineInterleavedSplit_column (i : I) :
    let j := fieldReaderClass rows i
    (C.paidRightFineInterleavedSplit DL DR s).1.col (j,i) = Pi.single ((j,i),(j,i)) 1 := by
  intro j
  let Δ : Matrix (Fine × Fine) Fine ℂ := coordinateCopy
  let Γ : Matrix (I × I) I ℂ := coordinateCopy
  let H : Matrix I I ℂ := 1
  let J : Matrix Fine Fine ℂ := 1
  let S : Matrix (I × Fine) (Fine × I) ℂ := (C.packetAt DL.control s.val.2).val.right.operatorᴴ
  let sep := (Δ ⊗ₖ H).submatrix (Equiv.prodAssoc Fine Fine I).symm id
  let dup := J ⊗ₖ (J ⊗ₖ Γ).submatrix (Equiv.prodAssoc Fine I I) id
  let dist := (J ⊗ₖ (S ⊗ₖ H).submatrix (Equiv.prodAssoc I Fine I).symm id).submatrix
    (Equiv.prodAssoc Fine I (Fine × I)) id
  change (dist * (dup * sep)).col (j,i) = _
  have first := relabel_column (Equiv.prodAssoc Fine Fine I).symm (Δ ⊗ₖ H)
    (parallel_column Δ H (copy_column j) (identityColumn i))
  have middle := parallel_column J _ (identityColumn j)
    (relabel_column (Equiv.prodAssoc Fine I I) (J ⊗ₖ Γ)
      (parallel_column J Γ (identityColumn j) (copy_column i)))
  have last := relabel_column (Equiv.prodAssoc Fine I (Fine × I)) (J ⊗ₖ _)
    (parallel_column J _ (identityColumn j)
      (relabel_column (Equiv.prodAssoc I Fine I).symm (S ⊗ₖ H)
        (parallel_column S H (C.suffix_column DL DR s i) (identityColumn i))))
  exact composed_column (dup * sep) dist (composed_column sep dup first middle) last

/-- The literal interleaved split sends the length-scaled
occupied input column to the matching output column. All
internal chart lengths cancel, leaving the exact field unit. -/
theorem paidRightFineInterleavedSplit_normalized (i : I) :
    let j := fieldReaderClass rows i
    let A := (parent).tensor host
    let B := ((arm).tensor host).tensor ((suffix).tensor host)
    let gain := (C.paidRightFineInterleavedSplit DL DR s).2.scale
    (C.interleavedRightSplit DL DR s).table.map D.presentation.field.complexEmbedding *ᵥ
        ((A.gauge : ℂ) • A.chart.col (j,i)) =
      D.presentation.field.complexEmbedding (gain : D.presentation.field.K) •
        ((B.gauge : ℂ) • B.chart.col ((j,i),(j,i))) := by
  intro j A B gain
  let F := C.paidRightFineInterleavedSplit DL DR s
  have dual : A.chartᴴ *ᵥ A.chart.col (j,i) = Pi.single (j,i) 1 := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,A.isometry,Matrix.one_mulVec]
  rw [Matrix.mulVec_smul,← C.paidRightFineInterleavedSplit_placed DL DR s,F.2.read,
    Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dual,
    Matrix.mulVec_single_one,C.paidRightFineInterleavedSplit_column DL DR s i,Matrix.mulVec_single_one,
    smul_smul,smul_smul]
  congr 1
  change (A.gauge : ℂ) * (D.presentation.field.complexEmbedding (gain : D.presentation.field.K)
    * (↑(B.gauge / A.gauge) : ℂ)) = _
  rw [mul_left_comm,← Units.val_mul,mul_comm A.gauge,div_mul_cancel]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
