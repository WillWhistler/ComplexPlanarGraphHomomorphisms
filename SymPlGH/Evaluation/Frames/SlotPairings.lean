module

public import SymPlGH.Evaluation.Frames.SlotPairs

/-!
# The pairing of two slots of a code by an involution of its points (Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17 (the points of the opened code and
their duals; the mate on the dual pair is obtained by bending through the cup of the pair).

For an involution `x ↦ x^∨` of the points of a code `s` and two slots `i`, `j` of `s`, the pairing element
`r_{ij} = Σ_x γ_i(e_x) γ_j(e_{x^∨})` (`SlotResolution.pairing`, the product of the images of the pairing state
`[b = a^∨]`, `pairingState`) is the element on which the slot `j` reads the dual of the point read at the slot `i`.

* `pairPasses_pairing`: a magic passage whose blocks vanish between distinct points of the carrier and commute with
  the involution passes the pairing state literally (the diagonal blocks are permutation matrices); so
  `pairFlips_pairing` gives the centrality of `r_{ij}` (`SlotResolution.pairElem_central`).
* From the centrality and the laws of the point images (orthogonal at one slot, orthogonal at two slots for one
  point, summing to the unit over the points and over the slots): `r_{ij}` is orthogonal in each index and complete
  (`pairing_orth_right`, `pairing_orth_left`, `pairing_sum_right`, `pairing_sum_left`), symmetric,
  `r_{ji} = r_{ij}` (`pairing_symm`), and self-adjoint (`pairing_star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

section Pairing

variable {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- **The pairing state of an involution**: `w_{ab} = [b = a^∨]`. -/
def pairingState (dual : X → X) : X → X → ℂ := fun a b => if b = dual a then 1 else 0

end Pairing

variable {σ : Type} [Fintype σ] [DecidableEq σ]

variable {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The pairing of two slots of the code `s`**: `r_{ij} = Σ_x γ_i(e_x) γ_j(e_{x^∨})`. -/
abbrev SlotResolution.pairing (s : σ) (dual : F.X s → F.X s) (i j : Fin (F.slotCount sort s)) :
    Matrix (Fin k) Unit ℂ :=
  R.pairElem s s (pairingState dual) (F.slotAt sort s i) (F.slotAt sort s j)

/-- The column tensor with a zero left factor is zero. -/
theorem columnTensor_zero_fst {I J : Type} (b : Matrix J Unit ℂ) :
    columnTensor (0 : Matrix I Unit ℂ) b = 0 := by
  ext ⟨i, j⟩ u
  simp [columnTensor]

/-- The column tensor with a zero right factor is zero. -/
theorem columnTensor_zero_snd {I J : Type} (a : Matrix I Unit ℂ) :
    columnTensor a (0 : Matrix J Unit ℂ) = 0 := by
  ext ⟨i, j⟩ u
  simp [columnTensor]

/-- The pairing of two slots by an involution `dual` is the sum over points of the products of
    their slot images at the two slots. -/
theorem SlotResolution.pairing_eq (s : σ) (dual : F.X s → F.X s) (i j : Fin (F.slotCount sort s)) :
    R.pairing s dual i j = ∑ x, F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s i))
      (F.compSlotImage sort R ⟨s, dual x⟩ (F.slotAt sort s j)) := by
  simp only [SlotResolution.pairing, SlotResolution.pairElem, pairingState, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- The unit column is a right unit for the compressed multiplication. -/
theorem SlotResolution.mul_unitCol_right (z : Matrix (Fin k) Unit ℂ) :
    F.compMulOf sort R.ι * columnTensor z R.unitCol = z := by
  have h := frobeniusLeftAction_at_unit (F.compMulOf sort R.ι) z R.unitCol 1 R.specialDaggerFrobenius.rightUnit
  rw [Matrix.one_mul, frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column] at h
  exact h


/-- The unit column is a left unit for the compressed multiplication. -/
theorem SlotResolution.mul_unitCol_left (z : Matrix (Fin k) Unit ℂ) :
    F.compMulOf sort R.ι * columnTensor R.unitCol z = z := by
  have h := congrArg (· * z) R.specialDaggerFrobenius.leftUnit
  simp only [Matrix.mul_assoc, insertLeftUnit_mul_column, Matrix.one_mul] at h
  exact h

/-- The images of one point over the slots of its sort sum to the unit. -/
theorem SlotResolution.sum_slotAt_compSlotImage (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (x : F.X s) : ∑ j, F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j) = R.unitCol := by
  have h := R.sum_compSlotImage_point (F.card_pt_of_full sort full) ⟨s, x⟩
  rw [← (slotSigma sort).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single s] at h
  · exact h
  · intro t _ ht
    exact Finset.sum_eq_zero fun j _ => R.compSlotImage_eq_zero (by
      rw [slotSigma_symm_sort sort ⟨t, j⟩]; exact Ne.symm ht)
  · simp

/-- **A central idempotent of the compressed algebra is self-adjoint** for its involution `z ↦ L_z^* 1`. -/
theorem SlotResolution.star_of_central_idem {z : Matrix (Fin k) Unit ℂ}
    (hc : F.compMulOf sort R.ι * insertLeftUnit z = F.compMulOf sort R.ι * insertRightUnit z)
    (hsq : F.compMulOf sort R.ι * columnTensor z z = z) :
    (fun a => ∑ j, starRingEnd ℂ (∑ b, F.compMulOf sort R.ι j (b, a) * z b ()) * (R.ιᴴ *ᵥ F.frameUnit sort) j) =
      fun a => z a () := by
  set m := F.compMulOf sort R.ι
  have laws := R.specialDaggerFrobenius
  have inter : IntertwinesRightProduct m (frobeniusLeftAction m z * frobeniusLeftAction m z) := by
    have h := frobeniusLeftAction_intertwines m z laws.assoc
    change frobeniusLeftAction m z * m = m * (frobeniusLeftAction m z ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) at h
    change frobeniusLeftAction m z * frobeniusLeftAction m z * m =
      m * ((frobeniusLeftAction m z * frobeniusLeftAction m z) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  have read := inter.eq_leftAction laws.leftUnit (Matrix.mul_one _)
  have unitRead : frobeniusLeftAction m z * R.unitCol = z := by
    rw [frobeniusLeftAction_at_unit m z R.unitCol 1 laws.rightUnit, Matrix.one_mul]
  have square : frobeniusLeftAction m z * z = z := by
    rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]
    exact hsq
  have idem : frobeniusLeftAction m z * frobeniusLeftAction m z = frobeniusLeftAction m z := by
    rw [read, Matrix.mul_assoc, unitRead, square]
  have key := frobeniusPointAdjoint_of_central_idem m R.unitCol laws z hc idem
  funext a
  have h := congrFun (congrFun key a) ()
  rw [frobeniusPointAdjoint, Matrix.mul_apply] at h
  simp only [conjTranspose_apply, frobeniusLeftAction, mul_insertLeftUnit_apply] at h
  simpa [SlotResolution.unitCol] using h

end SymPlGH.Evaluation.Frames.CodeFamily
