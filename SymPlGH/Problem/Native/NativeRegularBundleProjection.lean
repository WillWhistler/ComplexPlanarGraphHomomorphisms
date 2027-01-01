module

public import SymPlGH.Problem.Native.NativeFixedFieldRegularProjection
public import SymPlGH.Problem.Native.NativeReferenceSector

/-!
# The fixed regular read of the native code bundle

Each constituent projection is recovered from the literal
code's COPY tests in the common field. The joint read
uses the original mixed chart and the same factor order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
local notation "Colour" => Fin l ⊕ Fin r
local notation "K" => P.field.K

/-- The original full occupied chart and its fixed linear
restriction use the same fine port order. -/
structure NativeReferenceProjection (A : NativeReferenceChart R emb) where
  operator : Matrix A.Label A.Label ℂ
  projection : operator * operator = operator
  table : Matrix (Fin A.width → Colour) (Fin A.width → Colour) K
  read : table.map emb = A.cut.linearTable A.cut operator

namespace NativeReferenceProjection

variable {A B : NativeReferenceChart R emb}

/-- Tensor the fixed reference reads in the order of their two
original port intervals. -/
def tensor (left : NativeReferenceProjection A) (right : NativeReferenceProjection B) :
    NativeReferenceProjection (A.pair B) where
  operator := left.operator ⊗ₖ right.operator
  projection := by
    change (left.operator ⊗ₖ right.operator) * (left.operator ⊗ₖ right.operator) = left.operator ⊗ₖ right.operator
    rw [← Matrix.mul_kronecker_mul,left.projection,right.projection]
  table := orderedFieldTensor left.table right.table
  read := by
    change (orderedFieldTensor left.table right.table).map emb =
      (A.cut.tensor B.cut).linearTable (A.cut.tensor B.cut) (left.operator ⊗ₖ right.operator)
    rw [orderedFieldTensor_map,left.read,right.read,NativePacketCut.linearTable_tensor]

/-- On a code with one position the full occupied identity is
its regular projection. -/
def identity (A : NativeReferenceChart R emb) : NativeReferenceProjection A where
  operator := 1
  projection := Matrix.mul_one _
  table := A.cut.fieldIdentity
  read := A.cut.fieldIdentity_map

end NativeReferenceProjection

namespace NativeCodeDiagramPlacement

variable {width m : ℕ} {side : Bool} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  {S : CodeDiagramSeed X} (D : NativeCodeDiagramPlacement R side width emb S)
  (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
  (self : S.exchangeᴴ = S.exchange)
  (fix : ∀ c x, S.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (copy : CodeDiagramWord.CopyRead S) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (edge : ∀ x y, P.block x y ^ (M.period - 1) = conj (P.block x y))
  (left : ∀ k x, P.leftFields.get (M.leftLabel k) x = conj (P.leftFields.get k x))
  (right : ∀ k x, P.rightFields.get (M.rightLabel k) x = conj (P.rightFields.get k x))
  (compatible : ∀ x, emb (conj x) = star (emb x)) (natural : SatisfiesCopyNaturality S.exchange)

include copy M conj edge left right compatible in
/-- The exact regular read on the chosen length of the original
code word, retained as a finite field table. -/
def regularReferenceProjection : NativeReferenceProjection (D.occupiedReference (m+2)) := by
  let O := physicalDistinctTupleProjection (n := m) S.exchange square braid self fix natural
  have field := D.exists_originalFieldRegularProjection (m := m) square braid self fix copy M conj edge left right
    compatible natural
  exact ⟨O.val,congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := m)
    S.exchange square braid self fix natural),field.choose,field.choose_spec⟩

end NativeCodeDiagramPlacement

end SymPlGH.TwoSorted
