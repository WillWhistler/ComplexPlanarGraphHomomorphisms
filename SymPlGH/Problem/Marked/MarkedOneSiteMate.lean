module

public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderMate

/-!
# The genuine mate on a single marked shore
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C I : Type} [Fintype C] [Fintype I] {d : R.PortCurrent}
  {side : Bool} (colour : I ↪ (Fin l ⊕ Fin r))

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "site" => one[side]
local notation "two" => (Fin.append site site)
local notation "Colour" => Fin l ⊕ Fin r
local notation "H" => physicalPinChart (singleHostNumbering colour)

/-- The genuine mate has the original shore and the opposite
carrier grade, with the physical base on the same typed cuts. -/
def placedOneSiteMate
    (G : MarkedRectangularOperator R two two (Fin.append one[0] one[d]) (Fin.append one[d] one[0])) :
    MarkedRectangularOperator R two two (Fin.append one[0] one[-d]) (Fin.append one[-d] one[0]) :=
  G.dualTranspose.castWordsAndCurrents
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    (by
      funext i
      fin_cases i
      · exact neg_zero
      · rfl)
    (by
      funext i
      fin_cases i
      · rfl
      · exact neg_zero)

private def reversePair (X : Type) : (Fin (1+1) → X) ≃ (Fin (1+1) → X) where
  toFun x := x ∘ Fin.rev
  invFun x := x ∘ Fin.rev
  left_inv x := by funext i; simp [Function.comp_apply]
  right_inv x := by funext i; simp [Function.comp_apply]

private theorem reversed_append {X : Type} (x y : Fin 1 → X) :
    reversePair X (Fin.append x y) = Fin.append y x := by
  funext i
  fin_cases i <;> rfl

private theorem orderedProduct_two_apply {U V : Type}
    (A : Matrix (Fin 1 → Colour) U ℂ) (B : Matrix (Fin 1 → Colour) V ℂ)
    (x y : Fin 1 → Colour) (u : U) (v : V) :
    orderedProductChart A B (Fin.append x y) (u,v) = A x u * B y v := by
  change (A ⊗ₖ B) ((Fin.appendEquiv 1 1).symm (Fin.appendEquiv 1 1 (x,y))) (u,v) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype C] in
private theorem reversed_pair_chart {D : Type}
    (A : Matrix (Fin 1 → Colour) C ℂ) (B : Matrix (Fin 1 → Colour) D ℂ) :
    ((orderedProductChart A B).map (starRingEnd ℂ)).submatrix (reversePair Colour) (Equiv.prodComm D C) =
      orderedProductChart (B.map (starRingEnd ℂ)) (A.map (starRingEnd ℂ)) := by
  ext xy ⟨d,c⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective xy
  change star (orderedProductChart A B (reversePair Colour (Fin.append x y)) (c,d)) =
    orderedProductChart (B.map (starRingEnd ℂ)) (A.map (starRingEnd ℂ)) (Fin.append x y) (d,c)
  rw [reversed_append, orderedProduct_two_apply, orderedProduct_two_apply, star_mul]
  rfl

/-- Read the actual mate in conjugate carrier coordinates, with
the same original field multiplier and the original base chart. -/
theorem placedOneSiteMate_table
    (G : MarkedRectangularOperator R two two (Fin.append one[0] one[d]) (Fin.append one[d] one[0]))
    (embed : P.field.K →+* ℂ) (U : Matrix (Fin 1 → Colour) C ℂ)
    (L : Matrix (C × I) (I × C) ℂ) (s : P.field.K)
    (read : G.table.map embed = embed s • (orderedProductChart U H * L * (orderedProductChart H U)ᴴ)) :
    let V := U.map (starRingEnd ℂ)
    (placedOneSiteMate G).table.map embed = embed s •
      (orderedProductChart V H * checkerboardMatePassage L * (orderedProductChart H V)ᴴ) := by
  intro V
  let rev := reversePair Colour
  let e := Equiv.prodComm C I
  let A := orderedProductChart H U
  let B := orderedProductChart U H
  have physical : (placedOneSiteMate G).table.map embed = (G.table.map embed)ᵀ.submatrix rev rev := by
    ext y x
    rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.map_apply, placedOneSiteMate,
      table_castWordsAndCurrents]
    change embed (G.dualTranspose.table y x) = embed (G.table (x ∘ Fin.rev) (y ∘ Fin.rev))
    have undo (p : Fin (1+1) → Colour) : (p ∘ Fin.rev) ∘ Fin.rev = p := by
      funext i
      simp only [Function.comp_apply, Fin.rev_rev]
    exact congrArg embed (by
      simpa only [undo] using G.table_dualTranspose (y ∘ Fin.rev) (x ∘ Fin.rev))
  have real : (H).map (starRingEnd ℂ) = H := by
    ext x i
    by_cases same : x = singleHostNumbering colour i <;> simp [physicalPinChart, same]
  have source : (Aᴴ)ᵀ.submatrix rev e = orderedProductChart V H := by
    change (A.map (starRingEnd ℂ)).submatrix rev e = _
    rw [show A = orderedProductChart H U from rfl, reversed_pair_chart, real]
  have target : Bᵀ.submatrix e.symm rev = (orderedProductChart H V)ᴴ := by
    have pair := reversed_pair_chart (A := U) (B := H)
    rw [real] at pair
    have h := congrArg Matrix.conjTranspose pair
    rw [Matrix.conjTranspose_submatrix] at h
    have unmap : (B.map (starRingEnd ℂ))ᴴ = Bᵀ := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply,
        star_star, Matrix.transpose_apply]
    change ((B.map (starRingEnd ℂ))ᴴ).submatrix e.symm rev = _ at h
    rwa [unmap] at h
  have mate : Lᵀ.submatrix e e.symm = checkerboardMatePassage L := by
    ext ⟨j,y⟩ ⟨x,i⟩
    rfl
  rw [physical, read, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul]
  change embed s • (((Aᴴ)ᵀ * (Lᵀ * Bᵀ)).submatrix rev rev) = _
  rw [← Matrix.submatrix_mul_equiv _ _ rev e rev, ← Matrix.submatrix_mul_equiv _ _ e e.symm rev,
    source, target, mate, Matrix.mul_assoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
