module

public import SymPlGH.Problem.NativePacket.NativePacketCutAssociation
public import SymPlGH.Core.Native.NativePacketClosureNaturality

/-!
# Close consecutive left ends of a signed packet

The whole cap meets the same two original intervals, in order.
Reassociation and removal of the empty interval retain the
physical table and its field factor.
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

/-- Reassociate the original output to the left, retaining
every circuit port and the field factor. -/
def associateOutputLeft {f : Matrix (X × (Y × Z)) I ℂ}
    (F : U.PaidMap (A.tensor (B.tensor C)) f) :
    U.PaidMap ((A.tensor B).tensor C) (f.submatrix (Equiv.prodAssoc X Y Z) id) where
  placed := F.placed.associateOutputLeft
  scale := F.scale
  read := by
    let rows := fun pins : Fin ((b + c) + d) → Colour => pins ∘ Fin.cast (Nat.add_assoc b c d).symm
    let e := Equiv.prodAssoc X Y Z
    let J := (A.tensor (B.tensor C)).chart
    let K := ((A.tensor B).tensor C).chart
    have tags : F.placed.associateOutputLeft.table.map embed = (F.placed.table.map embed).submatrix rows id := by
      ext y x
      change embed (F.placed.associateOutputLeft.table y x) = embed (F.placed.table (rows y) x)
      rw [MarkedRectangularOperator.associateOutputLeft, table_castOutputWord, table_castOutputArity]
    have gauge : U.multiplier (A.tensor (B.tensor C)) F.scale =
        U.multiplier ((A.tensor B).tensor C) F.scale := by
      simp only [NativePacketCut.multiplier, NativePacketCut.tensor, mul_assoc]
    rw [tags,F.read,gauge]
    have chart : J.submatrix rows e = K := orderedProductChart_assocLeft A.chart B.chart C.chart
    have product : (J * f * U.chartᴴ).submatrix rows id = K * f.submatrix e id * U.chartᴴ := by
      rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, ← chart]
      congr 1
      exact (Matrix.submatrix_mul_equiv J f rows e id).symm
    exact congrArg (U.multiplier ((A.tensor B).tensor C) F.scale • ·) product

theorem append_empty_strip {T : Type} (x : Fin d → T) :
    Fin.append Fin.elim0 x ∘ Fin.cast (Nat.zero_add d).symm = x := by
  rw [Fin.elim0_append]
  rfl

omit [Fintype Z] [DecidableEq Z] in
theorem empty_left_chart (J : Matrix (Fin d → Colour) Z ℂ) :
    (orderedProductChart emptyPacketChart J).submatrix
      (fun pins => pins ∘ Fin.cast (Nat.zero_add d)) (Equiv.uniqueProd Z Unit).symm = J := by
  ext u z
  have entry : (orderedProductChart emptyPacketChart J) (Fin.append Fin.elim0 u) ((),z) = J u z := by
    change (emptyPacketChart ⊗ₖ J) ((Fin.appendEquiv 0 d).symm ((Fin.appendEquiv 0 d) (Fin.elim0,u)))
      ((),z) = J u z
    rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
    simp only [emptyPacketChart, Matrix.of_apply, one_mul]
  change (orderedProductChart emptyPacketChart J) (u ∘ Fin.cast (Nat.zero_add d)) ((),z) = J u z
  rwa [Fin.elim0_append] at entry

/-- Remove an empty left output interval, keeping the same
placed ports and the original field payment. -/
def removeEmptyOutputLeft {f : Matrix (Unit × Z) I ℂ}
    (F : U.PaidMap ((empty R embed).tensor C) f) :
    U.PaidMap C (f.submatrix (Equiv.uniqueProd Z Unit).symm id) := by
  let rows := fun pins : Fin d → Colour => pins ∘ Fin.cast (Nat.zero_add d)
  let e := (Equiv.uniqueProd Z Unit).symm
  let raw := F.placed.castOutputArity (Nat.zero_add d).symm
  have typeRow : Fin.append (Fin.elim0 : Fin 0 → Bool) t ∘ Fin.cast (Nat.zero_add d).symm = t :=
    append_empty_strip t
  have currents : (Fin.append (0 : Fin 0 → R.PortCurrent) s) ∘ Fin.cast (Nat.zero_add d).symm = s := by
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
    exact append_empty_strip s
  let placed := raw.castOutputWord typeRow currents
  refine ⟨placed,F.scale,?_⟩
  have tags : placed.table.map embed = (F.placed.table.map embed).submatrix rows id := by
    ext y x
    change embed ((raw.castOutputWord typeRow currents).table y x) = embed (F.placed.table (rows y) x)
    rw [table_castOutputWord]
    change embed ((F.placed.castOutputArity (Nat.zero_add d).symm).table y x) = _
    rw [table_castOutputArity]
  have gauge : U.multiplier ((empty R embed).tensor C) F.scale = U.multiplier C F.scale := by
    simp only [NativePacketCut.multiplier, NativePacketCut.tensor,empty,one_mul]
  rw [tags,F.read,gauge]
  let J := ((empty R embed).tensor C).chart
  have chart : J.submatrix rows e = C.chart := empty_left_chart C.chart
  have product : (J * f * U.chartᴴ).submatrix rows id = C.chart * f.submatrix e id * U.chartᴴ := by
    rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, ← chart]
    congr 1
    exact (Matrix.submatrix_mul_equiv J f rows e id).symm
  exact congrArg (U.multiplier C F.scale • ·) product

/-- Attach the cap to the first consecutive pair of outputs. -/
def closePairedStart {f : Matrix (Y × Z) I ℂ} {g : Matrix Unit (X × Y) ℂ}
    (F : U.PaidMap (B.tensor C) f) (G : (A.tensor B).PaidMap (empty R embed) g) :
    (A.tensor U).PaidMap C (closePairedStartMatrix f g) :=
  ((((identity A).tensor F).associateOutputLeft).series (G.tensor (identity C))).removeEmptyOutputLeft

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
