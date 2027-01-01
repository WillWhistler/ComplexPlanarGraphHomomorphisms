module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData

/-!
# The tags of `A` given by the grade maps between block units

See Lemma 17.27.

For matrix units acting on a letter (`MatrixUnitActs`), the block unit of a block on the left, the sum of the diagonal
left units of the block, commutes with every unit and is idempotent (`blockUnitL_comm_ML`, `blockUnitL_comm_MR`,
`blockUnitL_idem`); likewise on the right. A family of the form `G * E_L * E_R`, with `G` commuting with the units and
`E_L`, `E_R` the block units of two blocks, commutes with every unit (`tagBlk_comm_units`) and is absorbed by its two
block units (`tagBlk_absorb`): the hypotheses on the tags of `A` of the existence of a coherent matrix-unit gauge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open Matrix
open scoped Matrix BigOperators

section BlockUnits

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {y : L} (hU : MatrixUnitActs ML MR y)
include hU

/-- A diagonal left unit of a block times a left unit. -/
theorem blockUnitL_mul_ML (j i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ p', ML y j p' p' l m) * ML y i p q l m = if j = i then ML y i p q l m else 0 := by
  rw [Finset.sum_mul]
  simp only [hU.mulL]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- A left unit times a diagonal left unit of a block. -/
theorem ML_mul_blockUnitL (j i : Blk) (p q : Fin B) (l m : J₀) :
    ML y i p q l m * (∑ q', ML y j q' q' l m) = if j = i then ML y i p q l m else 0 := by
  rw [Finset.mul_sum]
  simp only [hU.mulL]
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- A diagonal right unit of a block times a right unit. -/
theorem blockUnitR_mul_MR (j i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ q', MR y j q' q' l m) * MR y i p q l m = if j = i then MR y i p q l m else 0 := by
  rw [Finset.sum_mul]
  simp only [hU.mulR]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- A right unit times a diagonal right unit of a block. -/
theorem MR_mul_blockUnitR (j i : Blk) (p q : Fin B) (l m : J₀) :
    MR y i p q l m * (∑ q', MR y j q' q' l m) = if j = i then MR y i p q l m else 0 := by
  rw [Finset.mul_sum]
  simp only [hU.mulR]
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **The left block unit of a block commutes with every left unit.** -/
theorem blockUnitL_comm_ML (j i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ p', ML y j p' p' l m) * ML y i p q l m = ML y i p q l m * (∑ p', ML y j p' p' l m) := by
  rw [blockUnitL_mul_ML ML MR hU, ML_mul_blockUnitL ML MR hU]

/-- **The left block unit of a block commutes with every right unit.** -/
theorem blockUnitL_comm_MR (j i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ p', ML y j p' p' l m) * MR y i p q l m = MR y i p q l m * (∑ p', ML y j p' p' l m) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p' _ => hU.commLR l m j p' p' i p q

/-- **The right block unit of a block commutes with every right unit.** -/
theorem blockUnitR_comm_MR (j i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ q', MR y j q' q' l m) * MR y i p q l m = MR y i p q l m * (∑ q', MR y j q' q' l m) := by
  rw [blockUnitR_mul_MR ML MR hU, MR_mul_blockUnitR ML MR hU]

/-- **The right block unit of a block commutes with every left unit.** -/
theorem blockUnitR_comm_ML (j i : Blk) (p q : Fin B) (l m : J₀) :
    (∑ q', MR y j q' q' l m) * ML y i p q l m = ML y i p q l m * (∑ q', MR y j q' q' l m) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q' _ => (hU.commLR l m i p q j q' q').symm

/-- The left block unit of a block is idempotent. -/
theorem blockUnitL_idem (j : Blk) (l m : J₀) :
    (∑ p', ML y j p' p' l m) * (∑ p', ML y j p' p' l m) = ∑ p', ML y j p' p' l m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [blockUnitL_mul_ML ML MR hU, ite_eq_left rfl]

/-- The right block unit of a block is idempotent. -/
theorem blockUnitR_idem (j : Blk) (l m : J₀) :
    (∑ q', MR y j q' q' l m) * (∑ q', MR y j q' q' l m) = ∑ q', MR y j q' q' l m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [blockUnitR_mul_MR ML MR hU, ite_eq_left rfl]

/-- The left and the right block units commute. -/
theorem blockUnitL_comm_blockUnitR (j j' : Blk) (l m : J₀) :
    (∑ p', ML y j p' p' l m) * (∑ q', MR y j' q' q' l m) = (∑ q', MR y j' q' q' l m) * (∑ p', ML y j p' p' l m) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => blockUnitL_comm_MR ML MR hU j j' q q l m

variable {G' : Type} (Gm TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (blkOf : G' → Blk × Blk)
  (hTag : ∀ g l m, TA g l m = Gm g l m * (∑ p, ML y (blkOf g).1 p p l m) * (∑ q, MR y (blkOf g).2 q q l m))
  (hG : ∀ g i p q l m, Gm g l m * ML y i p q l m = ML y i p q l m * Gm g l m ∧
    Gm g l m * MR y i p q l m = MR y i p q l m * Gm g l m)
include hTag hG

/-- **A family given by grade maps between block units commutes with every unit.** -/
theorem tagBlk_comm_units (g : G') (i : Blk) (p q : Fin B) (l m : J₀) :
    TA g l m * ML y i p q l m = ML y i p q l m * TA g l m ∧
      TA g l m * MR y i p q l m = MR y i p q l m * TA g l m := by
  rw [hTag]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, blockUnitR_comm_ML ML MR hU, ← Matrix.mul_assoc, Matrix.mul_assoc (Gm g l m),
      blockUnitL_comm_ML ML MR hU, ← Matrix.mul_assoc, (hG g i p q l m).1]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, blockUnitR_comm_MR ML MR hU, ← Matrix.mul_assoc, Matrix.mul_assoc (Gm g l m),
      blockUnitL_comm_MR ML MR hU, ← Matrix.mul_assoc, (hG g i p q l m).2]
    simp only [Matrix.mul_assoc]

omit hG in
/-- **A family given by grade maps between block units is absorbed by its two block units.** -/
theorem tagBlk_absorb (g : G') (l m : J₀) :
    TA g l m * (∑ p, ML y (blkOf g).1 p p l m) = TA g l m ∧
      TA g l m * (∑ q, MR y (blkOf g).2 q q l m) = TA g l m := by
  rw [hTag]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, ← blockUnitL_comm_blockUnitR ML MR hU, ← Matrix.mul_assoc, Matrix.mul_assoc (Gm g l m),
      blockUnitL_idem ML MR hU]
  · rw [Matrix.mul_assoc, blockUnitR_idem ML MR hU]

end BlockUnits

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
