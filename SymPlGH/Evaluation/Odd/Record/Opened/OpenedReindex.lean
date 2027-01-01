module

public import SymPlGH.Evaluation.Odd.Record.Completion

/-!
# Reindexing the coordinates of opened maps

Lemma 13.25 (the opened maps `E F(u) → F(v)`, their composition, completion and tensor rule are defined
in coordinates and do not depend on how the coordinates of the words are numbered).

The composition, the reading at the unit, the left extension, the conjugation by passages and the second branch of the
tensor rule commute with renumbering the coordinates of the words by equivalences. `RefPassage.reindex` renumbers the
coordinates of the carrier of a passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V W Y' V' W' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']
  [Fintype W'] [DecidableEq W']

/-- The renumbering of the right coordinates of an opened map. -/
abbrev renumRow (e : V' ≃ V) : Λ × V' → Λ × V := Prod.map id e

/-- The renumbering of the source coordinates of an opened map. -/
abbrev renumCol (e : V' ≃ V) : (Λ × Λ) × V' → (Λ × Λ) × V := Prod.map id e

/-- The node composite commutes with reindexing the coordinates. -/
theorem compNode_reindex (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (eW : W' ≃ W) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    compNode A (Z.submatrix (renumRow eW) (renumCol eV)) (X.submatrix (renumRow eV) (renumCol eY)) =
      (compNode A Z X).submatrix (renumRow eW) (renumCol eY) := by
  ext p q
  simp only [compNode, Matrix.of_apply, Matrix.submatrix_apply, Prod.map, id_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Fintype.sum_equiv eV _ _ fun v => rfl

/-- The unit reading commutes with reindexing the coordinates. -/
theorem atUnit_reindex (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    atUnit A (X.submatrix (renumRow eV) (renumCol eY)) = (atUnit A X).submatrix (renumRow eV) (renumRow eY) := by
  ext p q
  rfl

/-- The left extension commutes with reindexing the coordinates. -/
theorem leftExtend_reindex (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    leftExtend A (X.submatrix (renumRow eV) (renumRow eY)) = (leftExtend A X).submatrix (renumRow eV) (renumCol eY) := by
  ext p q
  rfl

/-- **The renumbering of the carrier of a passage.** -/
def RefPassage.reindex (P : RefPassage Λ Y 𝕜) (e : Y' ≃ Y) : RefPassage Λ Y' 𝕜 where
  c := P.c.submatrix (Prod.map e id) (Prod.map id e)
  cinv := P.cinv.submatrix (Prod.map id e) (Prod.map e id)
  c_cinv := by
    rw [show (Prod.map id e : Λ × Y' → Λ × Y) = Equiv.prodCongr (Equiv.refl Λ) e from rfl,
      show (Prod.map e id : Y' × Λ → Y × Λ) = Equiv.prodCongr e (Equiv.refl Λ) from rfl,
      Matrix.submatrix_mul_equiv, P.c_cinv, Matrix.submatrix_one_equiv]
  cinv_c := by
    rw [show (Prod.map id e : Λ × Y' → Λ × Y) = Equiv.prodCongr (Equiv.refl Λ) e from rfl,
      show (Prod.map e id : Y' × Λ → Y × Λ) = Equiv.prodCongr e (Equiv.refl Λ) from rfl,
      Matrix.submatrix_mul_equiv, P.cinv_c, Matrix.submatrix_one_equiv]

/-- Conjugation through passages commutes with reindexing the coordinates. -/
theorem conjugate_reindex (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (f : Matrix V Y 𝕜) (eV : V' ≃ V)
    (eY : Y' ≃ Y) :
    conjugate (PY.reindex eY) (PV.reindex eV) (f.submatrix eV eY) =
      (conjugate PY PV f).submatrix (renumRow eV) (renumRow eY) := by
  have hk : (f.submatrix eV eY) ⊗ₖ (1 : Matrix Λ Λ 𝕜) =
      (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)).submatrix (Equiv.prodCongr eV (Equiv.refl Λ))
        (Equiv.prodCongr eY (Equiv.refl Λ)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [conjugate, RefPassage.reindex, hk]
  rw [show (Prod.map id eV : Λ × V' → Λ × V) = Equiv.prodCongr (Equiv.refl Λ) eV from rfl,
    show (Prod.map eV id : V' × Λ → V × Λ) = Equiv.prodCongr eV (Equiv.refl Λ) from rfl,
    show (Prod.map id eY : Λ × Y' → Λ × Y) = Equiv.prodCongr (Equiv.refl Λ) eY from rfl,
    show (Prod.map eY id : Y' × Λ → Y × Λ) = Equiv.prodCongr eY (Equiv.refl Λ) from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- The completion commutes with reindexing the coordinates. -/
theorem completion_reindex (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (f : Matrix V Y 𝕜) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    completion A (PY.reindex eY) (PV.reindex eV) (f.submatrix eV eY) =
      (completion A PY PV f).submatrix (renumRow eV) (renumCol eY) := by
  rw [completion_eq_leftExtend, completion_eq_leftExtend, conjugate_reindex, leftExtend_reindex]

/-- The tensor conjugation commutes with reindexing the coordinates. -/
theorem tensorConj_reindex (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    {V₂ Y₂ V₂' Y₂' : Type} [Fintype V₂] [DecidableEq V₂] [Fintype Y₂] [DecidableEq Y₂] [Fintype V₂']
    [DecidableEq V₂'] [Fintype Y₂'] [DecidableEq Y₂']
    (eV : V₂ ≃ V) (eY : Y₂ ≃ Y) (eV' : V₂' ≃ V') (eY' : Y₂' ≃ Y') :
    tensorConj A (PY.reindex eY) (Z.submatrix (renumRow eV) (renumCol eY)) (X.submatrix (renumRow eV') (renumCol eY')) =
      (tensorConj A PY Z X).submatrix (Prod.map id (Prod.map eV eV')) (Prod.map id (Prod.map eY eY')) := by
  ext p q
  simp only [tensorConj, Matrix.of_apply, Matrix.submatrix_apply, Prod.map, id_eq, Matrix.mul_apply,
    atUnit_reindex, RefPassage.reindex]
  refine Fintype.sum_equiv eY _ _ fun y₁ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s₂ _ => ?_
  congr 2
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl Λ) eY) _ _ fun j => rfl

end SymPlGH.Evaluation.Odd.Record
