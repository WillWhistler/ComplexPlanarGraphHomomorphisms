module

public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart

/-!
# Feed one whole cup beside a signed word

The nullary input of the cup is removed from the placed cut.
The original signed inputs remain in their current order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}

local notation "Colour" => Fin l ⊕ Fin r

def inputCast {k m n : ℕ} {x : Fin m → Bool} {y : Fin n → Bool}
    {j : Fin m → R.PortCurrent} {s : Fin n → R.PortCurrent}
    (F : MarkedRectangularOperator R x y j s) (same : k = m) :
    MarkedRectangularOperator R (x ∘ Fin.cast same) y (j ∘ Fin.cast same) s := by
  subst m
  exact F

theorem table_inputCast {k m n : ℕ} {x : Fin m → Bool} {y : Fin n → Bool}
    {j : Fin m → R.PortCurrent} {s : Fin n → R.PortCurrent}
    (F : MarkedRectangularOperator R x y j s) (same : k = m) (out : Fin n → Colour) (input : Fin k → Colour) :
    (inputCast F same).table out input = F.table out (input ∘ Fin.cast same.symm) := by
  subst m
  rfl

theorem unpad_input {T : Type} (x : Fin a → T) :
    Fin.append Fin.elim0 x ∘ Fin.cast (Nat.zero_add a).symm = x := by
  rw [Fin.elim0_append]
  rfl

/-- The empty input interval of an adjoined state contributes
no port. Remove it with exactly the same paid table. -/
def removeEmptyInputLeft {f : Matrix Y (Unit × X) ℂ}
    (F : ((empty R embed).tensor A).PaidMap B f) :
    A.PaidMap B (f.submatrix id (Equiv.uniqueProd X Unit).symm) := by
  let cols := fun pins : Fin a → Colour => pins ∘ Fin.cast (Nat.zero_add a)
  let e := (Equiv.uniqueProd X Unit).symm
  let raw := inputCast F.placed (Nat.zero_add a).symm
  have currents : (Fin.append (0 : Fin 0 → R.PortCurrent) p) ∘ Fin.cast (Nat.zero_add a).symm = p := by
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
    exact unpad_input p
  let placed := raw.castWordsAndCurrents (unpad_input u) rfl currents rfl
  refine ⟨placed,F.scale,?_⟩
  have charts : placed.table.map embed = (F.placed.table.map embed).submatrix id cols := by
    ext y x
    change embed (placed.table y x) = embed (F.placed.table y (cols x))
    rw [show placed.table = raw.table from table_castWordsAndCurrents _ _ _ _ _,table_inputCast]
  have gauge : ((empty R embed).tensor A).multiplier B F.scale = A.multiplier B F.scale := by
    simp only [NativePacketCut.multiplier,NativePacketCut.tensor,empty,one_mul]
  let J := ((empty R embed).tensor A).chart
  have chart : J.submatrix cols e = A.chart := by
    ext x i
    have pins : cols x = Fin.append Fin.elim0 x := (Fin.elim0_append x).symm
    change (orderedProductChart emptyPacketChart A.chart) (cols x) ((),i) = A.chart x i
    rw [pins]
    change (emptyPacketChart ⊗ₖ A.chart) ((Fin.appendEquiv 0 a).symm ((Fin.appendEquiv 0 a) (Fin.elim0,x)))
      ((),i) = A.chart x i
    rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
    simp only [emptyPacketChart,Matrix.of_apply,one_mul]
  have adj : Jᴴ.submatrix e cols = A.chartᴴ := by
    rw [← Matrix.conjTranspose_submatrix,chart]
  have product : (B.chart * f * Jᴴ).submatrix id cols = B.chart * f.submatrix id e * A.chartᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ id e cols,adj,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id]
  rw [charts,F.read,gauge]
  exact congrArg (A.multiplier B F.scale • ·) product

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
