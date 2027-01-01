module

public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# Signed packet words for measured body contractions

Every port retains its original marked cut and its two inverse
passage matrices. A rectangular payment is natural on those same
coordinates. Placing and composing payments use their original graphs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r}

/-- Read the signed chart and both carrier actions of one old port,
allowing its size and occupied coordinate type to depend on the port. -/
structure NativeBodyPort (R : ResiduePalette P) (embed : P.field.K →+* ℂ) (I : Type) where
  arity : ℕ
  shores : Fin arity → Bool
  currents : Fin arity → R.PortCurrent
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  cut : NativePacketCut R embed shores currents Index
  inverse : Bool → Matrix (I × Index) (Index × I) ℂ

attribute [instance] NativeBodyPort.finiteIndex NativeBodyPort.decidableIndex

namespace NativeBodyPort

variable {R : ResiduePalette P} {embed : P.field.K →+* ℂ} {I : Type}

local notation "Port" => NativeBodyPort R embed I

variable [Fintype I] [DecidableEq I]

/-- The genuine empty cut and its scalar carrier. -/
def empty : Port := ⟨0,Fin.elim0,0,Unit,NativePacketCut.empty R embed,fun _ => unitCarrierPassage⟩

/-- Juxtapose two original signed cuts in the contour order. -/
def tensor (A B : Port) : Port :=
  ⟨A.arity+B.arity,Fin.append A.shores B.shores,Fin.append A.currents B.currents,
    A.Index × B.Index,A.cut.tensor B.cut,fun side => successiveCablePassage (A.inverse side) (B.inverse side)⟩

variable {A : Type}

/-- The original port order with a right-associated occupied chart. -/
def word (port : A → Port) : List A → Port
  | [] => empty
  | a :: rest => (port a).tensor (word port rest)

variable {U X : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {a b : U} {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent} [Fintype X] [DecidableEq X]

/-- Use the signed cut of the original placed packet unchanged. -/
def ofPacket (A : NativeMarkedSourcePacket source a b u p X) : Port :=
  ⟨n,u,p,X,A.cut,fun side => if side then A.right.operatorᴴ else A.left.operatorᴴ⟩


/-- A literal paid old rectangle natural for both original probe
strands. The matrix and the marked gadget refer to the same two cuts. -/
structure Paid (start finish : Port) where
  matrix : Matrix finish.Index start.Index ℂ
  payment : start.cut.PaidMap finish.cut matrix
  natural : ∀ side, MatrixPassNatural (start.inverse side) (finish.inverse side) matrix

namespace Paid

/-- The neighboring cut keeps its actual paid projector. -/
def identity (A : Port) : A.Paid A :=
  ⟨1,NativePacketCut.PaidMap.identity A.cut,fun side => MatrixPassNatural.one (A.inverse side)⟩

/-- Sew both original paid placements at the common signed cut. -/
def series {A B C : Port} (before : A.Paid B) (after : B.Paid C) : A.Paid C := by
  refine ⟨after.matrix * before.matrix,?_,?_⟩
  · exact NativePacketCut.PaidMap.series before.payment after.payment
  · intro side
    exact MatrixPassNatural.mul (after.natural side) (before.natural side)

/-- Place two rectangles side by side in their original order. -/
def tensor {A B C D : Port} (first : A.Paid B) (last : C.Paid D) : (A.tensor C).Paid (B.tensor D) := by
  refine ⟨first.matrix ⊗ₖ last.matrix,?_,?_⟩
  · exact NativePacketCut.PaidMap.tensor first.payment last.payment
  · intro side
    exact MatrixPassNatural.kronecker (first.natural side) (last.natural side)

end Paid

end NativeBodyPort
end SymPlGH.TwoSorted
