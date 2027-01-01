module

public import SymPlGH.Problem.Native.NativeSignedMatrixTwirl
public import SymPlGH.Problem.Native.NativeBasedCurrentTwirlResult
public import SymPlGH.Problem.CurrentTransportBankChart
public import SymPlGH.Problem.NativePacket.NativePacketCompletionPay

/-!
# Transport a current through an occupied signed word

The signed word gives an actual twirl on the original neutral
host. The output support chooses its bank label, and the
restricted passage uses the fixed marked atom charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {w : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb w p X}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "Id" => (1 : Matrix X X ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "J[" a
    "]" => C.carriedAtomProbeChart (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected a)) D.root

/-- The matrix restrictions of the old word on the two selected
current charts. The old carrier has its original coordinates. -/
structure SignedBankCurrentCrossing (W : NativePacketPassage A side colour) (a b : D.Label) where
  transport : Matrix (Atom × X) (X × Atom) ℂ
  slide : W.sameShoreEnd * (Id ⊗ₖ J[a]) = (J[b] ⊗ₖ Id) * transport
  iso : transportᴴ * transport = 1
  coiso : transport * transportᴴ = 1
  vacuum : transport * cornerRegisterEmbedding (sourceVacuum (X := X) D.root) =
    cornerRegisterEmbedding (targetVacuum (X := X) D.root)
  decoder : W.operatorᴴ * (Id ⊗ₖ ((δ)ᴴ * J[a])) = (((δ)ᴴ * J[b]) ⊗ₖ Id) * transport

namespace NativePacketPassage

variable (W : NativePacketPassage A side colour)

private theorem adjoint_block (z i : I) :
    oldCarrierPassageBlock W.operatorᴴ z i = passageBlock W.operator i z := by
  ext x y
  exact congrArg (fun (M : Matrix X X ℂ) => M x y) (W.blocks.hermitian i z).eq

private theorem companion_eq : oppositeProbePassage W.operatorᴴ = W.sameShoreCompanion := by
  ext ⟨i,x⟩ ⟨y,j⟩
  rfl

private theorem adjoint_copy :
    MatrixPassNatural (successiveCablePassage (secondProbeExchange W.operatorᴴ)
      (secondProbeExchange W.operatorᴴ)) (secondProbeExchange W.operatorᴴ) (δ)ᴴ := by
  apply (matrixPassNatural_copyProduct_iff (secondProbeExchange W.operatorᴴ)).mpr
  intro z i j
  change oldCarrierPassageBlock W.operatorᴴ z i * oldCarrierPassageBlock W.operatorᴴ z j =
    if i = j then oldCarrierPassageBlock W.operatorᴴ z i else 0
  simpa only [adjoint_block] using W.blocks.columnProduct z i j

variable [Nonempty I] [Nonempty X]

/-- The paid signed twirl gives a native transported current. Its
output support fixes the bank label and the same marked vacuum is
read in the chosen chart of that label. -/
theorem exists_signedBankCurrentCrossing (a : D.Label) :
    ∃ b, Nonempty (SignedBankCurrentCrossing D W a b) := by
  let M := a.selected
  let G := leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)
  have input : NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) emb
      (normalizedGramChannel G 1) := M.channel
  obtain ⟨channel,channelMate⟩ := W.native_signed_matrix_twirl D.control G Nat.one_pos input
  rw [← W.companion_eq] at channel channelMate
  let B := W.operatorᴴ
  have leftIso : Bᴴ * B = 1 := by simpa only [B,Matrix.conjTranspose_conjTranspose] using W.unitary.2
  have rightIso : B * Bᴴ = 1 := by simpa only [B,Matrix.conjTranspose_conjTranspose] using W.unitary.1
  have hermitian (z i : I) : (oldCarrierPassageBlock B z i).IsHermitian := by
    simpa only [B, W.adjoint_block] using W.blocks.hermitian i z
  have idem (z i : I) : IsIdempotentElem (oldCarrierPassageBlock B z i) := by
    change oldCarrierPassageBlock B z i * oldCarrierPassageBlock B z i = oldCarrierPassageBlock B z i
    rw [show B = W.operatorᴴ from rfl,W.adjoint_block,W.blocks.columnProduct,ite_eq_left rfl]
  have rows (z : I) : (∑ i, oldCarrierPassageBlock B z i) = 1 := by
    simpa only [B,W.adjoint_block] using W.blocks.columnSum z
  have columns (i : I) : (∑ z, oldCarrierPassageBlock B z i) = 1 := by
    simpa only [B,W.adjoint_block] using W.blocks.rowSum i
  obtain ⟨V,β,iso,coiso,unit,_,anchored,⟨perm,components⟩,⟨Q,s,live,read⟩,slide,bIso,bCoiso,_,vac,dec⟩ :=
    C.exists_nativeBasedCurrentTransport_of_twirl D.root D.line D.typed D.control.complete D.finiteHost D.finiteSite
      M.representative M.iso M.coiso M.unit D.classes D.size D.sizeLive D.sizes D.average M.componentPermutation
      M.components B leftIso rightIso hermitian idem rows columns W.adjoint_copy channel channelMate
      D.control.mirror D.control.conjugate D.control.compatible D.control.edge D.control.left D.control.right
  let output : NativeBasedCurrentPlacement C D.root D.classes :=
    ⟨V,iso,coiso,unit,perm,components,anchored,Q,Units.mk0 s live,read⟩
  let b := ActualCurrentBank.label output
  let K := C.carriedAtomProbeChart V D.root
  let U := J[b]ᴴ * K
  let changeChart := U ⊗ₖ Id
  have same : output.occupiedRange = b.selected.occupiedRange := (ActualCurrentBank.selected_range b).symm
  have root : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨charts,uIso,uCoiso,_,diag,fixed,_⟩ := output.chartChange_sameRange b.selected root same
  change J[b] * U = K at charts
  change Uᴴ * U = 1 at uIso
  change U * Uᴴ = 1 at uCoiso
  have cIso : changeChartᴴ * changeChart = 1 := by
    unfold changeChart
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      uIso,Matrix.one_mul,Matrix.one_kronecker_one]
  have cCoiso : changeChart * changeChartᴴ = 1 := by
    unfold changeChart
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      uCoiso,Matrix.one_mul,Matrix.one_kronecker_one]
  let move := changeChart * β
  have placedSlide : W.sameShoreEnd * (Id ⊗ₖ J[a]) = (J[b] ⊗ₖ Id) * move := by
    rw [W.sameShoreEnd_eq_mixed,← W.companion_eq]
    change _ = (J[b] ⊗ₖ Id) * ((U ⊗ₖ Id) * β)
    rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,charts,Matrix.one_mul]
    exact slide
  have forwards : moveᴴ * move = 1 := by
    change (changeChart * β)ᴴ * (changeChart * β) = _
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc changeChartᴴ,cIso,Matrix.one_mul,bIso]
  have backwards : move * moveᴴ = 1 := by
    change (changeChart * β) * (changeChart * β)ᴴ = _
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc changeChart,← Matrix.mul_assoc β,bCoiso,Matrix.one_mul,cCoiso]
  have col (j : Atom) : U j D.root = if j = D.root then 1 else 0 := by
    by_cases eq : j = D.root
    · subst j
      simpa only [ite_true] using fixed
    · exact (diag j D.root eq).trans (ite_eq_right eq).symm
  have keeps : changeChart * cornerRegisterEmbedding (targetVacuum (X := X) D.root) =
      cornerRegisterEmbedding (targetVacuum (X := X) D.root) := by
    ext ⟨a,d⟩ x
    change (∑ q : Atom × X, changeChart (a,d) q * (if q = (D.root,x) then 1 else 0)) =
      (if (a,d) = (D.root,x) then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change U a D.root * Id d x = _
    rw [col,Matrix.one_apply]
    by_cases eq : a = D.root <;> simp [eq]
  let before : Matrix (X × Atom) X ℂ := cornerRegisterEmbedding (sourceVacuum (X := X) D.root)
  let after : Matrix (Atom × X) X ℂ := cornerRegisterEmbedding (targetVacuum (X := X) D.root)
  have vacuum : move * before = after := by
    calc
      _ = changeChart * (β * before) := Matrix.mul_assoc changeChart β before
      _ = changeChart * after := congrArg (changeChart * ·) vac
      _ = _ := keeps
  have decoder : W.operatorᴴ * (Id ⊗ₖ ((δ)ᴴ * J[a])) = (((δ)ᴴ * J[b]) ⊗ₖ Id) * move := by
    change _ = (((δ)ᴴ * J[b]) ⊗ₖ Id) * ((U ⊗ₖ Id) * β)
    rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_assoc _ (J[b]) U,charts,Matrix.one_mul]
    exact dec
  exact ⟨b,⟨⟨move,placedSlide,forwards,backwards,vacuum,decoder⟩⟩⟩

end NativePacketPassage
end SymPlGH.TwoSorted
