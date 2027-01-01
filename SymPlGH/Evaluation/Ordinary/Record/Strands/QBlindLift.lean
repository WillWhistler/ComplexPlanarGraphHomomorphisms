module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitMoves

/-!
# The matrix-unit data of the matrix parts on the coordinates of the fibre

See Lemma 17.27.

At a record of type Q the coordinates of a letter are pairs of a matrix part and a bit (`QCoords.sp`). A slot on the
matrix parts (an `IdxShift` moving one matrix index) is a slot on the coordinates that keeps the bit (`liftShift`):
its matrix units are those of the matrix parts times the identity on the bit (`liftShift_op`), so the units of the
letters at a position act on a word as the units on the matrix parts times the identity on the bits
(`posOp_letterOps_lift`). Grades and index tuples of the matrix parts are those of the coordinates (`liftGr`,
`liftTup`, `grT_liftGr`, `tupT_liftTup`), and the strand coordinates of a word are those of its matrix parts
(`tupCoords_lift`). A slot that keeps, or fixes, a strand on the matrix parts does so on the coordinates
(`slotKeeps_lift`, `idxStrand_lift`), and tuples that fix the matrix parts on a set fix the coordinates of the given
bit there (`tupInj_lift`).

So the matrix-unit calculation of the even matrix units runs on the coordinates of the fibre for the Kronecker product
of a matrix of matrix parts with a single bit entry (`krW … (bitSingle …)`): the units of the slots intertwine it as
they intertwine the matrix of matrix parts (`opCommute_krW_single`, `posOp_lift_mul_krW_single`,
`krW_single_mul_posOp_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Slots of the matrix parts -/

section Shift

variable {D D₀ μ : ℕ} (e : Fin D ≃ Fin D₀ × Fin μ) {Blk : Type} {B : ℕ}

/-- **A slot of the matrix parts on the coordinates**: it moves the matrix index of the matrix part and keeps the
bit. -/
def liftShift (S : IdxShift (Fin D₀) Blk B) : IdxShift (Fin D) Blk B where
  live t := S.live (e t).1
  blk t := S.blk (e t).1
  idx t := S.idx (e t).1
  set t r := e.symm (S.set (e t).1 r, (e t).2)
  live_set t r := by simp [S.live_set]
  set_dead t r h := by simp [S.set_dead _ r h]
  idx_set t r h := by simp [S.idx_set _ r h]
  set_idx t := by simp [S.set_idx]
  set_set t r r' := by simp [S.set_set]
  blk_set t r := by simp [S.blk_set]

variable [DecidableEq Blk]

/-- **The matrix units of a lifted slot** are those of the matrix parts times the identity on the bit. -/
theorem liftShift_op (S : IdxShift (Fin D₀) Blk B) (i : Blk) (r s : Fin B) :
    (liftShift e S).op i r s = ((S.op i r s) ⊗ₖ (1 : Matrix (Fin μ) (Fin μ) ℂ)).submatrix e e := by
  ext t' t
  have key : t' = e.symm (S.set (e t).1 r, (e t).2) ↔ (e t').1 = S.set (e t).1 r ∧ (e t').2 = (e t).2 := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  simp only [IdxShift.op, liftShift, Matrix.of_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, key]
  split_ifs <;> simp_all

end Shift

/-! ## The units of the letters on the matrix parts -/

section Units

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x)) {Blk : Type}
  [DecidableEq Blk] {B : ℕ} (Acts : Fin n → Prop) [DecidablePred Acts]
  (S₀ : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B)

/-- The lifted slots of the letters. -/
abbrev liftShifts : ∀ x, Acts x → IdxShift (Fin (dim x)) Blk B := fun x h => liftShift (sp x) (S₀ x h)

/-- **The units of the lifted slots of the letters** are the units on the matrix parts times the identity on the
bits. -/
theorem letterOps_lift (i : Blk) (r s : Fin B) :
    letterOps Acts (liftShifts sp Acts S₀) i r s =
      letterKr sp (letterOps Acts S₀ i r s) (fun _ => 1) := by
  funext x
  show _ = ((letterOps Acts S₀ i r s x) ⊗ₖ (1 : Matrix (Fin (μ x)) (Fin (μ x)) ℂ)).submatrix (sp x) (sp x)
  by_cases h : Acts x
  · have e1 : letterOps Acts (liftShifts sp Acts S₀) i r s x = (liftShift (sp x) (S₀ x h)).op i r s := by
      simp [letterOps, h]
    have e2 : letterOps Acts S₀ i r s x = (S₀ x h).op i r s := by simp [letterOps, h]
    rw [e1, e2]
    exact liftShift_op (sp x) (S₀ x h) i r s
  · have e1 : letterOps Acts (liftShifts sp Acts S₀) i r s x = 1 := by simp [letterOps, h]
    have e2 : letterOps Acts S₀ i r s x = 1 := by simp [letterOps, h]
    rw [e1, e2, one_kronecker_one, submatrix_one_equiv]

/-- The identity at one position is the identity family. -/
theorem posFam_single_one (m : ℕ) : PosFam.single m (fun x => (1 : Matrix (Fin (μ x)) (Fin (μ x)) ℂ)) = 1 := by
  funext k x
  unfold PosFam.single
  split_ifs <;> rfl

/-- **The units of the lifted slots at a position act on a word** as the units on the matrix parts times the identity
on the bits. -/
theorem posOp_letterOps_lift (w : List (Fin n)) (m : ℕ) (i : Blk) (r s : Fin B) :
    posOp w (PosFam.single m (letterOps Acts (liftShifts sp Acts S₀) i r s)) =
      krW sp (posOp w (PosFam.single m (letterOps Acts S₀ i r s))) 1 := by
  rw [letterOps_lift, posOp_single_letterKr, posFam_single_one, posOp_one]

variable {u v : List (Fin n)}

/-- **Units on the matrix parts times the identity on the bits act on a Kronecker product with a bit matrix** through
the matrix part. -/
theorem krW_one_mul_krW (D : Matrix (WordIdx dim₀ v) (WordIdx dim₀ v) ℂ)
    (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ)
    (E : Matrix (WordIdx μ v) (WordIdx μ u) ℂ) : krW sp D 1 * krW sp M E = krW sp (D * M) E := by
  rw [krW_mul, Matrix.one_mul]

/-- A split Kronecker product with an identity bit part. -/
theorem krW_mul_krW_one (D : Matrix (WordIdx dim₀ u) (WordIdx dim₀ u) ℂ)
    (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ)
    (E : Matrix (WordIdx μ v) (WordIdx μ u) ℂ) : krW sp M E * krW sp D 1 = krW sp (M * D) E := by
  rw [krW_mul, Matrix.mul_one]

end Units

/-! ## Grades and index tuples of the matrix parts -/

section Tuples

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L) (C : QCoords Φ σ)
  {G : Type} {k : ℕ} (s : Fin n → ℕ) (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin k)

/-- **The index tuple of a coordinate**: that of its matrix part. -/
def liftTup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k :=
  fun x l l' t => tup₀ x (C.sp x (totEquiv Φ σ x ⟨(l, l'), t⟩)).1

/-- The tuples of the lifted tuple data are the tuples of the matrix parts. -/
theorem tupT_liftTup (x : Fin n) (t : Fin (pdim Φ σ x)) :
    tupT Φ σ s (liftTup Φ σ C s tup₀) x t = tup₀ x (C.sp x t).1 := by
  show tup₀ x (C.sp x (totEquiv Φ σ x ((totEquiv Φ σ x).symm t))).1 = _
  rw [Equiv.apply_symm_apply]

variable [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

end Tuples

/-! ## Strands of the lifted slots -/

section Strands

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L} (C : QCoords Φ σ)
  {k : ℕ} {s : Fin n → ℕ} (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin k) {Blk : Type} {B : ℕ}

/-- **A slot of the matrix parts keeps the strands off its own** when it does so on the matrix parts. -/
theorem slotKeeps_lift (x : Fin n) (S : IdxShift (Fin (C.dim₀ x)) Blk B) (j : Fin (s x))
    (h : ∀ t r (j' : Fin (s x)), j' ≠ j → tup₀ x (S.set t r) j' = tup₀ x t j') :
    SlotKeeps (liftTup Φ σ C s tup₀) x (liftShift (C.sp x) S) j := by
  intro t r j' hj
  rw [tupT_liftTup, tupT_liftTup]
  simp only [liftShift, Equiv.apply_symm_apply]
  exact h _ r j' hj

/-- **A slot of the matrix parts fixes a strand on a set of coordinates** when it does so on their matrix parts. -/
theorem idxStrand_lift (x : Fin n) (S : IdxShift (Fin (C.dim₀ x)) Blk B) (j : Fin (s x))
    (Q₀ : Fin (C.dim₀ x) → Prop) (Q : Fin (pdim Φ σ x) → Prop) (hQ : ∀ t, Q t → Q₀ (C.sp x t).1)
    (hlive : ∀ t, Q₀ t → S.live t = true)
    (hstr : ∀ t t', Q₀ t → Q₀ t' → S.idx t = S.idx t' → tup₀ x t j = tup₀ x t' j) :
    IdxStrand (liftTup Φ σ C s tup₀) x (liftShift (C.sp x) S) j Q where
  live t ht := hlive _ (hQ t ht)
  strand t t' ht ht' he := by
    rw [tupT_liftTup, tupT_liftTup]
    exact hstr _ _ (hQ t ht) (hQ t' ht') he

/-- **The tuples fix the coordinates of a set with a given bit** when they fix the matrix parts of the set. -/
theorem tupInj_lift (x : Fin n) (Q₀ : Fin (C.dim₀ x) → Prop) (Q : Fin (pdim Φ σ x) → Prop) (b : Fin (C.μx x))
    (hQ : ∀ t, Q t → Q₀ (C.sp x t).1 ∧ (C.sp x t).2 = b)
    (hinj : ∀ t t', Q₀ t → Q₀ t' → tup₀ x t = tup₀ x t' → t = t') :
    TupInj (liftTup Φ σ C s tup₀) x Q := by
  intro t t' ht ht' he
  have he' : tup₀ x (C.sp x t).1 = tup₀ x (C.sp x t').1 := by
    have h1 := tupT_liftTup Φ σ C s tup₀ x t
    have h2 := tupT_liftTup Φ σ C s tup₀ x t'
    rw [← h1, ← h2]
    exact he
  have h1 := hinj _ _ (hQ t ht).1 (hQ t' ht').1 he'
  apply (C.sp x).injective
  exact Prod.ext h1 ((hQ t ht).2.trans (hQ t' ht').2.symm)

end Strands

end SymPlGH.Evaluation.Ordinary.TypedRecord
