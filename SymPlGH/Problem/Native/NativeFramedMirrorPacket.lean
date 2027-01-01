module

public import SymPlGH.Problem.Native.NativeFramedMirrorPayment

/-!
# Exchange both passages of a marked source packet

The two source crossings are exchanged by their genuine adjoints.
Both marked passages retain their coefficient tables in the original
shore order. The opposite-source cube follows from unitarity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem exchange_source_cube {S T : Matrix (I × I) (I × I) ℂ}
    {L W : Matrix (X × I) (I × X) ℂ}
    (s : S * Sᴴ = 1) (t : Tᴴ * T = 1) (cube : NativeSourceCube S T L W) :
    NativeSourceCube Sᴴ Tᴴ W L := by
  let B := successiveCablePassage W L
  let A := successiveCablePassage L W
  let Id : Matrix X X ℂ := 1
  change A * (S ⊗ₖ Id) = (Id ⊗ₖ T) * B at cube
  change B * (Sᴴ ⊗ₖ Id) = (Id ⊗ₖ Tᴴ) * A
  have out : (Id ⊗ₖ Tᴴ) * (Id ⊗ₖ T) = 1 := by
    rw [← Matrix.mul_kronecker_mul,show Id * Id = Id from Matrix.one_mul Id,t]
    exact Matrix.one_kronecker_one
  have input : (S ⊗ₖ Id) * (Sᴴ ⊗ₖ Id) = 1 := by
    rw [← Matrix.mul_kronecker_mul,show Id * Id = Id from Matrix.one_mul Id,s]
    exact Matrix.one_kronecker_one
  calc
    _ = ((Id ⊗ₖ Tᴴ) * (Id ⊗ₖ T)) * B * (Sᴴ ⊗ₖ Id) := by rw [out,Matrix.one_mul]
    _ = (Id ⊗ₖ Tᴴ) * (((Id ⊗ₖ T) * B) * (Sᴴ ⊗ₖ Id)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← cube,Matrix.mul_assoc A,input,Matrix.mul_one]

namespace FramedProductData

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  [Nonempty I] {U : Type}
  {lc rc : I ↪ Fin r ⊕ Fin l}
  {u : Fin n → Bool} {p : Fin n → D.transpose.residuePalette.PortCurrent}
  {a b : U}

local notation "emb" => D.presentation.field.complexEmbedding

/-- The mirrored packet becomes an actual packet on the original
shores when its original global source crossings are the adjoints. -/
def unmirrorPacket
    {mirrored : U → PlacedCheckerboardSource D.transpose.residuePalette false true lc rc emb}
    (original : U → PlacedCheckerboardSource D.residuePalette false true
      (oppositePacketColour rc) (oppositePacketColour lc) emb)
    (F : NativeMarkedSourcePacket mirrored a b u p X)
    (first : (checkerboardSourceCrossing (mirrored a).matrix)ᴴ = checkerboardSourceCrossing (original a).matrix)
    (last : (checkerboardSourceCrossing (mirrored b).matrix)ᴴ = checkerboardSourceCrossing (original b).matrix) :
    NativeMarkedSourcePacket original a b (Bool.not ∘ u) (Prod.swap ∘ p) X where
  cut := D.unmirrorCut F.cut
  left := D.unmirrorPassage F.right
  right := D.unmirrorPassage F.left
  cube := by
    have swapped := exchange_source_cube (checkerboardSourceCrossing_unitary (mirrored a).hadamard).2
      (checkerboardSourceCrossing_unitary (mirrored b).hadamard).1 F.cube
    rw [first,last] at swapped
    exact swapped

end FramedProductData
end SymPlGH.TwoSorted
