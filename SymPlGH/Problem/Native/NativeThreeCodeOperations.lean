module

public import SymPlGH.Problem.Native.NativeTypedReferencePath
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup
public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import SymPlGH.Core.GroupedReferenceCopyNaturality

/-!
# Paid operations on the three chosen code intervals

The grouped COPY uses the original mixed exchanges between
intervals. The product is its genuine marked adjoint. The
regular projection belongs to the fixed linear read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {U : NativePacketCut R emb u p A} {V : NativePacketCut R emb v q B} {W : NativePacketCut R emb w s C}
  {f : Matrix (A × A) A ℂ} {g : Matrix (B × B) B ℂ} {h : Matrix (C × C) C ℂ}
  {sAB : Matrix (B × A) (A × B) ℂ} {sAC : Matrix (C × A) (A × C) ℂ}
  {sBC : Matrix (C × B) (B × C) ℂ}

variable {I : Type} [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

local notation "Empty" => (empty R emb)

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.NativeReferenceProjection

open Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A B : NativeReferenceChart R emb}
  (source : NativeReferenceProjection A) (target : NativeReferenceProjection B)
  {f : Matrix B.Label A.Label ℂ} (F : A.cut.PaidMap B.cut f)

end SymPlGH.TwoSorted.NativeReferenceProjection
