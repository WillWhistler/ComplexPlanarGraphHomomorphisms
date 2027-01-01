module

public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup

/-!
# Remove the trailing empty input of a paid rectangle

The empty word has zero ports. Removing it leaves every original
input current, physical colour and field payment unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}

local notation "Empty" => NativePacketCut.empty R embed

/-- Removing the zero-port interval does not permute or rescale
the occupied portion of the original signed input. -/
def removeEmptyInputRight {f : Matrix Y (X × Unit) ℂ} (F : (A.tensor Empty).PaidMap B f) :
    A.PaidMap B (f.submatrix id (Equiv.prodUnique X Unit).symm) := by
  let e := (Equiv.prodUnique X Unit).symm
  have word : Fin.append u Fin.elim0 = u := by rw [Fin.append_elim0]; rfl
  have current : Fin.append p (0 : Fin 0 → R.PortCurrent) = p := by
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _,Fin.append_elim0]
    rfl
  let placed := F.placed.castWordsAndCurrents word rfl current rfl
  refine ⟨placed,F.scale,?_⟩
  have same : placed.table = F.placed.table := table_castWordsAndCurrents _ _ _ _ _
  have gauge : (A.tensor Empty).multiplier B F.scale = A.multiplier B F.scale := by
    change embed (F.scale : P.field.K) * ((B.gauge / (A.gauge * 1) : ℂˣ) : ℂ) = _
    rw [mul_one]
    rfl
  let J := (A.tensor Empty).chart
  have chart : J.submatrix id e = A.chart := by
    ext pin x
    have pinned : Fin.append pin Fin.elim0 = pin := by rw [Fin.append_elim0]; rfl
    change orderedProductChart A.chart emptyPacketChart pin (x,()) = A.chart pin x
    nth_rewrite 1 [← pinned]
    change (A.chart ⊗ₖ emptyPacketChart)
      ((Fin.appendEquiv a 0).symm ((Fin.appendEquiv a 0) (pin,Fin.elim0))) (x,()) = A.chart pin x
    rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
    simp only [emptyPacketChart,Matrix.of_apply,mul_one]
  have adjoint : Jᴴ.submatrix e id = A.chartᴴ := by
    rw [← Matrix.conjTranspose_submatrix,chart]
  have trim := Matrix.submatrix_mul_equiv (B.chart * f) Jᴴ id e id
  rw [Matrix.submatrix_id_id,adjoint,Matrix.submatrix_mul _ _ id id e Function.bijective_id,
    Matrix.submatrix_id_id] at trim
  rw [same,F.read,gauge]
  exact congrArg (A.multiplier B F.scale • ·) trim.symm

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
