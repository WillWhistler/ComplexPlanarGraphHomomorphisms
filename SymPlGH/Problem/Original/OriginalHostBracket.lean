module

public import SymPlGH.Problem.Original.OriginalHostForwardPassage
public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart
public import SymPlGH.Problem.FirstWhitePaidRegularEmbedding
public import SymPlGH.Problem.Native.NativeCurriedHostProduct

/-!
# Place an archived unary node on the original two charged rails
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open Matrix SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Record SymPlGH.TwoSorted.NativePacketCut
open scoped Matrix Kronecker

theorem pairing_closesFirst {X U Z : Type} [Fintype X] [DecidableEq X]
    [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    (M : Matrix (X × Z) U ℂ) (y : Z) (t : X) (s : U) :
    closePairedStartMatrix M (pairingRow (1 : Matrix X X ℂ)) y (t,s) = M (t,y) s := by
  simp [closePairedStartMatrix,Matrix.mul_apply,Fintype.sum_prod_type,
    pairingRow,Matrix.one_apply,ite_mul,mul_ite]

theorem whole_host_slice {I X T : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {W : Matrix (X × (I × I)) ((I × I) × X) ℂ}
    (f : Matrix (I × I) T ℂ) (a b : I) (t s : X) (x : T) :
    (W * (f ⊗ₖ (1 : Matrix X X ℂ))) (t,(a,b)) (x,s) =
      whiteBigonHostSlice W s t (Matrix.of fun i j => f (i,j) x) a b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    whiteBigonHostSlice,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Prod.mk.eta]

variable {q period phasePeriod n m : ℕ} [Nonempty (Fin q)] {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers rightControl period phasePeriod}
  {leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {u : Fin n → Bool} {p : Fin n → D.residuePalette.PortCurrent}
  {v : Fin m → Bool} {r : Fin m → D.residuePalette.PortCurrent}
  {X T : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  (packet : NativeMarkedSourcePacket (C.source leftControl)
    (nativeSourceOne C.large) (nativeSourceOne C.large) u p X)
  (chart : C.OriginalHostPacketChart leftControl)
  {A : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v r T}
  {f : Matrix (Fin q × Fin q) T ℂ}


set_option maxRecDepth 2450 in
/-- Bracket the actual child by the dual of the old word on the left
and the word on the right. The paid native Γ and the old genuine cap
occur once, with the matrix rails remaining in their original order. -/
def originalHostBracket (child : A.PaidMap chart.cut f) :
    (packet.cut.dual.tensor (A.tensor packet.cut)).PaidMap chart.cut
      (Matrix.of fun ab std =>
        packet.sourceOneArchiveRead.whole.block std.1 std.2.2
          (Matrix.of fun i j => f (i,j) std.2.1) ab.1 ab.2) := by
  let pass := originalHostForwardPassage packet chart
  let cap := packet.cut.genuineCap leftControl
  let assembled := ((child.tensor (PaidMap.identity packet.cut)).series pass).closePairedStart cap
  refine ⟨assembled.placed,assembled.scale,?_⟩
  have value : closePairedStartMatrix (packet.sourceOneHostMatrix * (f ⊗ₖ (1 : Matrix X X ℂ)))
        (pairingRow (1 : Matrix X X ℂ)) =
      Matrix.of (fun ab : Fin q × Fin q => fun std : X × (T × X) =>
        packet.sourceOneArchiveRead.whole.block std.1 std.2.2
          (Matrix.of fun i j => f (i,j) std.2.1) ab.1 ab.2) := by
    ext ⟨a,b⟩ ⟨t,x,s⟩
    rw [pairing_closesFirst]
    exact whole_host_slice f a b t s x
  rw [← value]
  exact assembled.read

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
