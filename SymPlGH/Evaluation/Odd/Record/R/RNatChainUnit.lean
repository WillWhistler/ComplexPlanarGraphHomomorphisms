module

public import SymPlGH.Evaluation.Odd.Record.RecordChainRealize
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodOfHom
public import SymPlGH.Evaluation.Odd.Record.PhysMemberUnit

/-!
# The value at the unit of a map realized along a column chain

Lemma 15.17 (the realization of the maps of the old reference at the regular reference),
Lemma 13.19 (central case: restriction at `1_K` is inverse to the extension).

A map `f` of openings over the reference of a slot resolution is realized on the opened words of a record datum along
a column chain `K` (`RecordDatum.recordWordRealizeAtL`). The induced map at the unit of the target is the chain after
the map after the unit column (`RecordDatum.realizeMat_mul_unit`); so when the unit of the chain's target is the unit
of the record, the value of the realized map at the unit, read in `ℂ`, is `(K ⊗ 1) f (η ⊗ 1)` in the coordinates of
the words (`RecordDatum.unitRead_recordWordRealizeAtL`): the realized map sends `η ⊗ y` to `K f (η ⊗ y)`. The realized
map commutes with the left multiplications of the record (`RecordDatum.leftComm_recordWordRealizeAtL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
  (hK : MatOverL L C.K) (hu : MatOverL L R.unitCol)

/-- The word wire on the left of a matrix reindexes its rows. -/
theorem wordWire_mul (X : Matrix (Fin Rr.rdim × Z) Y ℂ) :
    wordWire ev * X = X.submatrix (wordOpenEquiv ev) id := by
  ext ⟨r, w⟩ y
  have h1 : ∀ b, wordWire ev (r, w) b = if (r, ev w) = b then 1 else 0 := fun b => rfl
  rw [Matrix.mul_apply, Fintype.sum_eq_single (r, ev w) (fun b hb => by rw [h1, ite_eq_right (Ne.symm hb), zero_mul]),
    h1, ite_eq_left rfl, one_mul]
  rfl

include hm in
/-- **The realization along the chain commutes with the left multiplications of the record**, in `ℂ`. -/
theorem recordWordRealizeMatAt_left (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) {a : Matrix Rr.Reg Rr.Reg ℂ}
    (ha : a ∈ Rr.refAlgebra laws) :
    recordWordRealizeMatAt C eu ev f * (a ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ)) =
      (a ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim v) (WordIdx Rr.letterDim v) ℂ)) * recordWordRealizeMatAt C eu ev f := by
  have hreg := refAlgebra_le laws C.laws hm ha
  have hL := IntertwinesRightProduct.eq_leftAction C.laws.leftUnit (Matrix.mul_one _) hreg
  have hR : C.realizeMat f * (a ⊗ₖ (1 : Matrix Y Y ℂ)) = (a ⊗ₖ (1 : Matrix Z Z ℂ)) * C.realizeMat f := by
    rw [hL]
    exact C.leftLin_realizeMat f _
  unfold recordWordRealizeMatAt
  calc wordWire ev * C.realizeMat f * (wordWire eu)ᴴ *
        (a ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ))
      = wordWire ev * (C.realizeMat f * (a ⊗ₖ (1 : Matrix Y Y ℂ))) * (wordWire eu)ᴴ := by
        rw [Matrix.mul_assoc _ (wordWire eu)ᴴ, wordWire_adj_left eu]
        simp only [Matrix.mul_assoc]
    _ = (wordWire ev * (a ⊗ₖ (1 : Matrix Z Z ℂ))) * C.realizeMat f * (wordWire eu)ᴴ := by
        rw [hR]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [wordWire_left ev]
        simp only [Matrix.mul_assoc]

include hm in
/-- **The realization along the chain over `L` commutes with the left multiplications of the record.** -/
theorem leftComm_recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) :
    Rr.LeftComm laws (recordWordRealizeAtL laws C hm eu ev hK hu hf) := by
  intro x
  have h := recordWordRealizeMatAt_left laws C hm eu ev f (a := Rr.leftMulC x) (Submodule.subset_span ⟨x, rfl⟩)
  rw [← atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf, leftMulC, kron_one_map, kron_one_map,
    ← Matrix.map_mul, ← Matrix.map_mul] at h
  exact (map_injective' h).symm

/-- **The induced map at the unit of the target is the chain after the map after the unit column** (the induced map
is determined by its values at the unit): `realize f (η' ⊗ 1) = (K ⊗ 1) f (η ⊗ 1)`. -/
theorem realizeMat_mul_unit (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    C.realizeMat f * (η' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (C.K ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (R.unitCol ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hR : ∀ b : Matrix (Fin Rr.rdim) Unit ℂ, frobRight m' b * η' = b := fun b => by
    rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction m' η' = 1 from C.laws.leftUnit, Matrix.one_mul]
  conv_rhs => rw [eq_sum_blockAt f]
  unfold RefChain.realizeMat indMat
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hR, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, fcol, Matrix.mul_assoc]

/-- **The value at the unit of the realization along the chain**, read in `ℂ`: the chain after the map after the unit
column of the reference, in the coordinates of the words, when the unit of the target is the unit of the record. -/
theorem unitRead_recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f)
    (hη : ∀ i, L.complexEmbedding (Rr.unit i) = η' i ()) :
    (Rr.unitRead (atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eu ev hK hu hf))).map
        L.complexEmbedding =
      ((C.K ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (R.unitCol ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (wordOpenEquiv ev)
        (eu.trans (Equiv.punitProd Y).symm) := by
  have hU : (wordWire eu)ᴴ * (Rr.unitBeside u).map L.complexEmbedding =
      (η' ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (eu.trans (Equiv.punitProd Y).symm) := by
    ext ⟨r, y⟩ w
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single r (fun r' hr' => Finset.sum_eq_zero
      fun w' _ => by simp [wordWire, hr'])]
    rw [Fintype.sum_eq_single (eu.symm y) (fun w' hw' => by
      have : eu w' ≠ y := fun h => hw' (by rw [← h, Equiv.symm_apply_apply])
      simp [wordWire, this])]
    simp only [wordWire, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, id,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, Equiv.apply_symm_apply, Matrix.map_apply, unitBeside,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Equiv.trans_apply, Equiv.punitProd_symm_apply, map_mul, hη r,
      ite_true, star_one, one_mul]
    by_cases hw : eu.symm y = w
    · subst hw
      simp
    · have : y ≠ eu w := fun h => hw (by rw [h, Equiv.symm_apply_apply])
      simp [hw, this]
  have hW := realizeMat_mul_unit C f
  rw [unitRead_eq_mul, Matrix.map_mul, atUnit_recordWordRealizeAtL]
  unfold recordWordRealizeMatAt
  rw [Matrix.mul_assoc, hU, ← hW, wordWire_mul]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
