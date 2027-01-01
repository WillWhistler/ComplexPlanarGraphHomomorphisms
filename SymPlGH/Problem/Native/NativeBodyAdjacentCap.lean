module

public import SymPlGH.Problem.Native.NativeBodyWord
public import SymPlGH.Problem.NativePacket.NativePacketSignedPair
public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation

/-!
# Place a genuine cap at its original contour position

The two selected directed ports are the word and its signed mate.
The cap keeps the remaining original port order and pays the
projectors of its untouched contour blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Port" => NativeBodyPort R embed I

/-- Retype the same placed payment at an equality of named words. -/
def Paid.castOutput {A B C : Port} (F : A.Paid B) (same : B = C) : A.Paid C := same ▸ F

/-- Casting the output port of a paid operator does not change its payment scale. -/
@[simp] theorem Paid.castOutput_scale {A B C : Port} (F : A.Paid B) (same : B = C) :
    (F.castOutput same).payment.scale = F.payment.scale := by
  cases same
  rfl

variable {U Z : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {s t : U} {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent} [Fintype Z] [DecidableEq Z]

/-- An original dart reads the word at its forward end, and its
literal signed mate at the other end. -/
def directed (A : NativeMarkedSourcePacket source s t u p Z) (forward : Bool) : Port :=
  if forward then ofPacket A else ofPacket A.dual

variable (control : CheckerboardEncoderControl R false lc embed)

local notation "Eval" => pairingRow (1 : Matrix Z Z ℂ)

theorem right_frame_natural {A B : Port} (D : Port) (cap : (A.tensor B).Paid (empty : Port)) (side : Bool) :
    MatrixPassNatural ((A.tensor (B.tensor D)).inverse side) (D.inverse side)
      ((cap.matrix ⊗ₖ (1 : Matrix D.Index D.Index ℂ)).submatrix
        (Equiv.uniqueProd D.Index Unit).symm (Equiv.prodAssoc A.Index B.Index D.Index).symm) := by
  let source := (Equiv.prodAssoc A.Index B.Index D.Index).symm
  let target := (Equiv.uniqueProd D.Index Unit).symm
  let first := A.inverse side
  let last := B.inverse side
  let right := D.inverse side
  have before : reindexMatrixPassage source (successiveCablePassage (successiveCablePassage first last) right) =
      successiveCablePassage first (successiveCablePassage last right) := by
    ext ⟨i,a,b,d⟩ ⟨⟨x,y,z⟩,j⟩
    change ((passageBlock first a x * passageBlock last b y) * passageBlock right d z) i j =
      (passageBlock first a x * (passageBlock last b y * passageBlock right d z)) i j
    rw [Matrix.mul_assoc]
  have after : reindexMatrixPassage target (successiveCablePassage unitCarrierPassage right) = right := by
    ext ⟨i,d⟩ ⟨z,j⟩
    change ((1 : Matrix I I ℂ) * passageBlock right d z) i j = right (i,d) (z,j)
    rw [Matrix.one_mul]
    rfl
  have framed := ((cap.natural side).kronecker (MatrixPassNatural.one right)).reindex source target
  change MatrixPassNatural (reindexMatrixPassage source
      (successiveCablePassage (successiveCablePassage first last) right))
    (reindexMatrixPassage target (successiveCablePassage unitCarrierPassage right)) _ at framed
  rwa [before,after] at framed

/-- Close the first pair with its existing cap, leaving the entire
right contour untouched. Reassociation changes no field factor. -/
def capBefore {A B : Port} (D : Port) (cap : (A.tensor B).Paid (empty : Port)) : (A.tensor (B.tensor D)).Paid D :=
  ⟨_, ((cap.payment.tensor (NativePacketCut.PaidMap.identity D.cut)).removeEmptyOutputLeft).associateInputRight,
    right_frame_natural D cap⟩

/-- Placing a cap before multiplies its scale by the projector scale. -/
@[simp] theorem capBefore_scale {A B : Port} (D : Port) (cap : (A.tensor B).Paid (empty : Port)) :
    (capBefore D cap).payment.scale = cap.payment.scale * D.cut.projectorScale := rfl

/-- Close the cap at the indicated offset of the original word. -/
def capAt {T : Type} (port : T → Port) (first last : T)
    (cap : ((port first).tensor (port last)).Paid (empty : Port)) (back : List T) : (front : List T) →
    (word port (front ++ first :: last :: back)).Paid (word port (front ++ back))
  | [] => capBefore (word port back) cap
  | a :: front => (Paid.identity (port a)).tensor (capAt port first last cap back front)

end SymPlGH.TwoSorted.NativeBodyPort
