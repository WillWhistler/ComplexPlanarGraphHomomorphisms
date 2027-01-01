module

public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Problem.NeutralCodeMapBankAssociator
public import SymPlGH.Core.Native.NativePacketTraceClose

/-!
# Reassociate paid packet outputs on the same ports

Changing parentheses and removing a nullary interval preserve the
original marked table and all its field payments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {v : Fin a → Bool} {u : Fin b → Bool} {w : Fin c → Bool} {t : Fin d → Bool}
  {j : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent} {q : Fin c → R.PortCurrent} {s : Fin d → R.PortCurrent}
  {U : NativePacketCut R embed v j I} {A : NativePacketCut R embed u p X}
  {B : NativePacketCut R embed w q Y} {C : NativePacketCut R embed t s Z}

local notation "Colour" => Fin l ⊕ Fin r

/-- Reassociate the original output to the right, retaining the
currents on every port and the original placement scale. -/
def associateOutputRight {f : Matrix ((X × Y) × Z) I ℂ}
    (F : U.PaidMap ((A.tensor B).tensor C) f) :
    U.PaidMap (A.tensor (B.tensor C)) (f.submatrix (Equiv.prodAssoc X Y Z).symm id) where
  placed := F.placed.associateOutputRight
  scale := F.scale
  read := by
    let rows := fun pins : Fin (b + (c + d)) → Colour => pins ∘ Fin.cast (Nat.add_assoc b c d)
    let e := (Equiv.prodAssoc X Y Z).symm
    let J := ((A.tensor B).tensor C).chart
    let K := (A.tensor (B.tensor C)).chart
    have tags : F.placed.associateOutputRight.table.map embed = (F.placed.table.map embed).submatrix rows id := by
      ext y x
      change embed (F.placed.associateOutputRight.table y x) = embed (F.placed.table (rows y) x)
      rw [MarkedRectangularOperator.associateOutputRight, table_castOutputWord, table_castOutputArity]
    have gauge : U.multiplier ((A.tensor B).tensor C) F.scale =
        U.multiplier (A.tensor (B.tensor C)) F.scale := by
      simp only [NativePacketCut.multiplier, NativePacketCut.tensor, mul_assoc]
    rw [tags,F.read,gauge]
    have chart : J.submatrix rows e = K := orderedProductChart_assocRight A.chart B.chart C.chart
    have product : (J * f * U.chartᴴ).submatrix rows id = K * f.submatrix e id * U.chartᴴ := by
      rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, ← chart]
      congr 1
      exact (Matrix.submatrix_mul_equiv J f rows e id).symm
    exact congrArg (U.multiplier (A.tensor (B.tensor C)) F.scale • ·) product

omit [Fintype X] [DecidableEq X] in
theorem empty_right_chart (J : Matrix (Fin b → Colour) X ℂ) :
    orderedProductChart J emptyPacketChart = J.submatrix id (Equiv.prodUnique X Unit) := by
  ext u ⟨x,⟨⟩⟩
  have entry : (orderedProductChart J emptyPacketChart) (Fin.append u Fin.elim0) (x,()) = J u x := by
    change (J ⊗ₖ emptyPacketChart) ((Fin.appendEquiv b 0).symm ((Fin.appendEquiv b 0) (u,Fin.elim0)))
      (x,()) = J u x
    rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
    simp only [emptyPacketChart, Matrix.of_apply, mul_one]
  rw [(Fin.append_elim0 u).trans (show u ∘ _ = u from rfl)] at entry
  exact entry

/-- Remove an empty right output interval from the original
rectangle, leaving the occupied cut in its given order. -/
def removeEmptyOutputRight {f : Matrix (X × Unit) I ℂ}
    (F : U.PaidMap (A.tensor (empty R embed)) f) :
    U.PaidMap A (f.submatrix (Equiv.prodUnique X Unit).symm id) where
  placed := F.placed.castOutputWord (by rw [Fin.append_elim0]; rfl) (by
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
    rw [Fin.append_elim0]
    rfl)
  scale := F.scale
  read := by
    rw [show (F.placed.castOutputWord _ _).table = F.placed.table from
      Matrix.ext (table_castOutputWord F.placed _ _)]
    rw [F.read]
    have gauge : U.multiplier (A.tensor (empty R embed)) F.scale = U.multiplier A F.scale := by
      change embed (F.scale : P.field.K) * (((A.gauge * 1) / U.gauge : ℂˣ) : ℂ) = _
      rw [mul_one]
      rfl
    rw [gauge]
    change _ • (orderedProductChart A.chart emptyPacketChart * f * U.chartᴴ) = _
    rw [empty_right_chart]
    have trim := Matrix.submatrix_mul_equiv (A.chart.submatrix id (Equiv.prodUnique X Unit)) f
      id (Equiv.prodUnique X Unit).symm id
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id] at trim
    rw [← trim]

/-- Apply a genuine cap at the final consecutive pair of cuts.
The first map and the cap each occur once, in their given order. -/
def closePairedEnd {f : Matrix (X × Y) I ℂ} {g : Matrix Unit (Y × Z) ℂ}
    (F : U.PaidMap (A.tensor B) f) (G : (B.tensor C).PaidMap (empty R embed) g) :
    (U.tensor C).PaidMap A (closePairedEndMatrix f g) :=
  ((((F.tensor (identity C)).associateOutputRight).series ((identity A).tensor G)).removeEmptyOutputRight)

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
