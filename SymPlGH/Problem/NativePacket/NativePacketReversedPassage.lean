module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket

/-!
# Read the native forward passage from its marked reverse

The genuine adjoint exchanges precisely the two original ordered cuts.
Reversing a source cube exchanges its two passage sequences and takes
adjoints of its two original sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)

/-- Recover the forward passage by the genuine adjoint of the
supplied reverse rectangle, with its actual field multiplier. -/
def NativePacketPassage.ofReverse (control : CheckerboardEncoderControl R side colour embed)
    (A : NativePacketCut R embed u p X) (op : Matrix (X × I) (I × X) ℂ)
    (blocks : CheckerboardBlockProjections op)
    (G : MarkedRectangularOperator R (Fin.append u site) (Fin.append site u) (Fin.append p 0) (Fin.append 0 p))
    (s : P.field.Kˣ) (read : G.table.map embed = embed (s : P.field.K) •
      (orderedProductChart H A.chart * opᴴ * (orderedProductChart A.chart H)ᴴ)) :
    NativePacketPassage A side colour where
  operator := op
  blocks := blocks
  placed := G.adjoint control.mirror
  scale := Units.map control.conjugate.toMonoidHom s
  read := by
    rw [G.table_map_adjoint control.mirror embed control.edge control.left control.right, read,
      Matrix.conjTranspose_smul, ← control.compatible]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl

/-- The same source cube in the reverse host order uses the
adjoint at each source, even when the two sources are different. -/
theorem NativeSourceCube.adjoint_sources {S T : Matrix (I × I) (I × I) ℂ}
    {L W : Matrix (X × I) (I × X) ℂ} (cube : NativeSourceCube S T L W)
    (sIso : S * Sᴴ = 1) (tIso : Tᴴ * T = 1) : NativeSourceCube Sᴴ Tᴴ W L := by
  let Id := (1 : Matrix X X ℂ)
  change successiveCablePassage L W * (S ⊗ₖ Id) = (Id ⊗ₖ T) * successiveCablePassage W L at cube
  change successiveCablePassage W L * (Sᴴ ⊗ₖ Id) = (Id ⊗ₖ Tᴴ) * successiveCablePassage L W
  calc
    _ = ((Id ⊗ₖ Tᴴ) * (Id ⊗ₖ T)) * (successiveCablePassage W L * (Sᴴ ⊗ₖ Id)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, tIso, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = (Id ⊗ₖ Tᴴ) * ((successiveCablePassage L W * (S ⊗ₖ Id)) * (Sᴴ ⊗ₖ Id)) := by
      rw [Matrix.mul_assoc (Id ⊗ₖ Tᴴ), ← Matrix.mul_assoc (Id ⊗ₖ T), ← cube]
    _ = _ := by
      rw [Matrix.mul_assoc (successiveCablePassage L W), ← Matrix.mul_kronecker_mul,
        sIso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

end SymPlGH.TwoSorted
