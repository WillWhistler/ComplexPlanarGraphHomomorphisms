module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupMatchAlg
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization

/-!
# Coherent bases of two commuting families of matrix units

See Lemma 17.19.

Let left and right matrix units of a family of blocks act on a finite coordinate space (`UnitRelations`): the left
units multiply as matrix units and the right ones as matrix units of the opposite algebra, both reversed by adjoints,
each resolving the identity, the left ones commuting with the right ones. Fix a matrix index `z` and orthonormal
vectors `ξ_k`, the columns of `Ξ`, each in the corner `L_i(z,z) R_j(z,z)` of its pair of blocks `blk k = (i, j)` and
together spanning the sum of the corners. The vectors `L_i(p,z) R_j(z,q) ξ_k` are an orthonormal basis (`unitBasis`,
`unitBasis_conjTranspose_mul`, `unitBasis_mul_conjTranspose`), in which a left unit moves the row index of the vectors
of its block and a right unit their column index (`unitBasis_left`, `unitBasis_right`). A map commuting with the units
and diagonal on the corner vectors is diagonal on the basis (`unitBasis_diag`), and a pairing carrying the left
(right) units of one space to the transposed right (left) units of another pairs the basis vectors through the pairing
of the corner vectors, with the row and column indices exchanged (`unitBasis_pair`). The gauge whose rows are the
conjugated vectors of an orthonormal basis, numbered by a bijection, is unitary and reads every map in that basis
(`basisGauge`, `basisGauge_conj`, `basisGauge_pair`).

The corner vectors come from a basis diagonalizing a complete family of orthogonal projections, at the coordinates of
the corner members of the family (`cornerVecs`, `cornerVecs_orth`, `cornerVecs_mul_of`, `cornerVecs_span`). Two
families are used. Tags commuting with the units and lying under the units of their two blocks, refined by the
diagonal units of the blocks (`refineTags`), are again a complete family of orthogonal projections. When the tags have
rank at most the square of the size of the blocks, the refined tags have rank at most one, since the matrix units
move each refined tag of a tag to every other one and so preserve their traces (`refineTags_trace`,
`refineTags_rank`). A pairing carrying the tags and the units to the transposed ones carries the refined tags to the
transposed refined tags of the reversed tag with exchanged indices (`refineTags_cup`). The products of the unit of a
left block and the unit of a right block (`blockTags`) are such tags.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

section Relations

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- **Left and right matrix units of the blocks on one coordinate space** (Lemma 17.19): the left units multiply as
matrix units and the right ones as matrix units of the opposite algebra, both reversed by adjoints, each resolving the
identity, the left ones commuting with the right ones. -/
structure UnitRelations (L R : Blk → Fin B → Fin B → Matrix α α ℂ) : Prop where
  mulL : ∀ i p q i' p' q', L i p q * L i' p' q' = if i = i' ∧ q = p' then L i p q' else 0
  mulR : ∀ i p q i' p' q', R i p q * R i' p' q' = if i = i' ∧ q' = p then R i p' q else 0
  adjL : ∀ i p q, (L i p q)ᴴ = L i q p
  adjR : ∀ i p q, (R i p q)ᴴ = R i q p
  sumL : ∑ i, ∑ p, L i p p = 1
  sumR : ∑ i, ∑ p, R i p p = 1
  commLR : ∀ i p q i' p' q', L i p q * R i' p' q' = R i' p' q' * L i p q

/-- **The corner of a pair of blocks** at a matrix index `z`: `L_i(z,z) R_j(z,z)`. -/
def cornerP (L R : Blk → Fin B → Fin B → Matrix α α ℂ) (z : Fin B) (i j : Blk) : Matrix α α ℂ :=
  L i z z * R j z z

variable {L R : Blk → Fin B → Fin B → Matrix α α ℂ}

namespace UnitRelations

variable (hU : UnitRelations L R)
include hU

/-- A product of two products of a left and a right unit is the product of the left units times that of the right
ones. -/
theorem lr_mul_lr (i : Blk) (p q : Fin B) (j : Blk) (r s : Fin B) (i' : Blk) (p' q' : Fin B) (j' : Blk)
    (r' s' : Fin B) :
    L i p q * R j r s * (L i' p' q' * R j' r' s') = L i p q * L i' p' q' * (R j r s * R j' r' s') := by
  calc L i p q * R j r s * (L i' p' q' * R j' r' s')
      = L i p q * ((R j r s * L i' p' q') * R j' r' s') := by simp only [Matrix.mul_assoc]
    _ = L i p q * ((L i' p' q' * R j r s) * R j' r' s') := by rw [hU.commLR i' p' q' j r s]
    _ = L i p q * L i' p' q' * (R j r s * R j' r' s') := by simp only [Matrix.mul_assoc]

/-- The adjoint of a product of a left and a right unit. -/
theorem adj_lr (i : Blk) (p q : Fin B) (j : Blk) (r s : Fin B) : (L i p q * R j r s)ᴴ = L i q p * R j s r := by
  rw [conjTranspose_mul, hU.adjL, hU.adjR, hU.commLR]

/-- **The corners multiply as orthogonal projections.** -/
theorem cornerP_mul (z : Fin B) (i j i' j' : Blk) :
    cornerP L R z i j * cornerP L R z i' j' = if i = i' ∧ j = j' then cornerP L R z i j else 0 := by
  rw [cornerP, cornerP, hU.lr_mul_lr, hU.mulL, hU.mulR]
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and]
  exact if_congr (by simp only [and_true]) rfl rfl

/-- **The inner products of the moved corners** (the isometries of Section 17). -/
theorem inner_units (z : Fin B) (i' : Blk) (p' : Fin B) (j' : Blk) (q' : Fin B) (i : Blk) (p : Fin B) (j : Blk)
    (q : Fin B) :
    (L i' p' z * R j' z q')ᴴ * (L i p z * R j z q) =
      if i' = i ∧ p' = p ∧ j' = j ∧ q' = q then cornerP L R z i' j' else 0 := by
  rw [hU.adj_lr, hU.lr_mul_lr, hU.mulL, hU.mulR]
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and]
  exact if_congr ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d.symm⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d.symm⟩⟩ rfl rfl

/-- **A left unit between moved corners** moves the row index of its block. -/
theorem left_units (z : Fin B) (i' : Blk) (p' : Fin B) (j' : Blk) (q' : Fin B) (i₀ : Blk) (r s : Fin B) (i : Blk)
    (p : Fin B) (j : Blk) (q : Fin B) :
    (L i' p' z * R j' z q')ᴴ * L i₀ r s * (L i p z * R j z q) =
      if i' = i₀ ∧ p' = r ∧ i₀ = i ∧ s = p ∧ j' = j ∧ q' = q then cornerP L R z i' j' else 0 := by
  have e : L i₀ r s * (L i p z * R j z q) = L i₀ r s * L i p z * R j z q := (Matrix.mul_assoc _ _ _).symm
  rw [hU.adj_lr, Matrix.mul_assoc, e, hU.mulL i₀ r s i p z]
  by_cases h : i₀ = i ∧ s = p
  · rw [ite_eq_left h, hU.lr_mul_lr, hU.mulL, hU.mulR]
    simp only [ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, h.1, h.2, c, d.symm⟩,
      fun ⟨a, b, _, _, c, d⟩ => ⟨⟨a, b⟩, c, d.symm⟩⟩ rfl rfl
  · rw [ite_eq_right h, Matrix.zero_mul, Matrix.mul_zero, ite_eq_right fun hc => h ⟨hc.2.2.1, hc.2.2.2.1⟩]

/-- **A right unit between moved corners** moves the column index of its block. -/
theorem right_units (z : Fin B) (i' : Blk) (p' : Fin B) (j' : Blk) (q' : Fin B) (i₀ : Blk) (r s : Fin B) (i : Blk)
    (p : Fin B) (j : Blk) (q : Fin B) :
    (L i' p' z * R j' z q')ᴴ * R i₀ r s * (L i p z * R j z q) =
      if i' = i ∧ p' = p ∧ i₀ = j ∧ q = r ∧ j' = i₀ ∧ q' = s then cornerP L R z i' j' else 0 := by
  have e : R i₀ r s * (L i p z * R j z q) = L i p z * (R i₀ r s * R j z q) := by
    rw [← Matrix.mul_assoc, ← hU.commLR i p z i₀ r s, Matrix.mul_assoc]
  rw [hU.adj_lr, Matrix.mul_assoc, e, hU.mulR i₀ r s j z q]
  by_cases h : i₀ = j ∧ q = r
  · rw [ite_eq_left h, hU.lr_mul_lr, hU.mulL, hU.mulR]
    simp only [ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, h.1, h.2, c, d.symm⟩,
      fun ⟨a, b, _, _, c, d⟩ => ⟨⟨a, b⟩, c, d.symm⟩⟩ rfl rfl
  · rw [ite_eq_right h, Matrix.mul_zero, Matrix.mul_zero, ite_eq_right fun hc => h ⟨hc.2.2.1, hc.2.2.2.1⟩]

/-- **A map commuting with the units passes between moved corners.** -/
theorem comm_units (T : Matrix α α ℂ) (hT : ∀ i p q, T * L i p q = L i p q * T ∧ T * R i p q = R i p q * T)
    (z : Fin B) (i' : Blk) (p' : Fin B) (j' : Blk) (q' : Fin B) (i : Blk) (p : Fin B) (j : Blk) (q : Fin B) :
    (L i' p' z * R j' z q')ᴴ * T * (L i p z * R j z q) = T * ((L i' p' z * R j' z q')ᴴ * (L i p z * R j z q)) := by
  rw [hU.adj_lr]
  calc L i' z p' * R j' q' z * T * (L i p z * R j z q)
      = L i' z p' * (R j' q' z * T) * (L i p z * R j z q) := by simp only [Matrix.mul_assoc]
    _ = L i' z p' * (T * R j' q' z) * (L i p z * R j z q) := by rw [(hT j' q' z).2]
    _ = (L i' z p' * T) * R j' q' z * (L i p z * R j z q) := by simp only [Matrix.mul_assoc]
    _ = (T * L i' z p') * R j' q' z * (L i p z * R j z q) := by rw [(hT i' z p').1]
    _ = T * (L i' z p' * R j' q' z * (L i p z * R j z q)) := by simp only [Matrix.mul_assoc]

end UnitRelations

/-- **A pairing carrying the units of one space to the transposed units of another pairs the moved corners** with the
row and column indices exchanged. -/
theorem UnitRelations.pair_units {β : Type} [Fintype β] [DecidableEq β] (hU : UnitRelations L R)
    {L' R' : Blk → Fin B → Fin B → Matrix β β ℂ} (hU' : UnitRelations L' R') (C : Matrix α β ℂ)
    (hC1 : ∀ i p q, L i p q * C = C * (R' i p q)ᵀ) (hC2 : ∀ i p q, R i p q * C = C * (L' i p q)ᵀ) (z : Fin B)
    (i' : Blk) (p' : Fin B) (j' : Blk) (q' : Fin B) (i : Blk) (p : Fin B) (j : Blk) (q : Fin B) :
    (L i' p' z * R j' z q')ᴴ * C * (L' i p z * R' j z q).map star =
      if i' = j ∧ p' = q ∧ j' = i ∧ q' = p then cornerP L R z i' j' * C else 0 := by
  have hm : (L' i p z * R' j z q).map star = (R' j q z)ᵀ * (L' i z p)ᵀ := by
    rw [← conjTranspose_transpose, hU'.adj_lr, transpose_mul]
  have e1 : C * ((R' j q z)ᵀ * (L' i z p)ᵀ) = L j q z * R i z p * C := by
    rw [← Matrix.mul_assoc, ← hC1, Matrix.mul_assoc, ← hC2, ← Matrix.mul_assoc]
  have sq : L i' z p' * R j' q' z * (L j q z * R i z p) =
      if i' = j ∧ p' = q ∧ j' = i ∧ q' = p then cornerP L R z i' j' else 0 := by
    rw [hU.lr_mul_lr, hU.mulL, hU.mulR]
    simp only [ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d.symm⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d.symm⟩⟩ rfl rfl
  rw [hU.adj_lr, hm, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, sq]
  split_ifs
  · rfl
  · exact Matrix.zero_mul C

end Relations

section Basis

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The diagonal indicator of the corner vectors of a pair of blocks. -/
def blkDiag (blk : κ → Blk × Blk) (i j : Blk) : Matrix κ κ ℂ :=
  diagonal fun k => if blk k = (i, j) then 1 else 0

/-- **The coherent basis of matrix units** (Lemma 17.19): the vector of index `(k, p, q)` is `L_i(p,z) R_j(z,q) ξ_k`,
with `(i, j) = blk k` the pair of blocks of the corner vector `ξ_k`, the column `k` of `Ξ`. -/
def unitBasis (L R : Blk → Fin B → Fin B → Matrix α α ℂ) (blk : κ → Blk × Blk) (Ξ : Matrix α κ ℂ) (z : Fin B) :
    Matrix α (κ × Fin B × Fin B) ℂ :=
  fun x t => (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2 * Ξ) x t.1

variable {L R : Blk → Fin B → Fin B → Matrix α α ℂ} (blk : κ → Blk × Blk) (Ξ : Matrix α κ ℂ) (z : Fin B)

/-- An entry of a map in the coherent basis is the entry of the map between the moved corners, read on the corner
vectors. -/
theorem unitBasis_conj_apply (M : Matrix α α ℂ) (t' t : κ × Fin B × Fin B) :
    ((unitBasis L R blk Ξ z)ᴴ * M * unitBasis L R blk Ξ z) t' t =
      (Ξᴴ * ((L (blk t'.1).1 t'.2.1 z * R (blk t'.1).2 z t'.2.2)ᴴ * M *
        (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2)) * Ξ) t'.1 t.1 := by
  have e : ((unitBasis L R blk Ξ z)ᴴ * M * unitBasis L R blk Ξ z) t' t =
      ((L (blk t'.1).1 t'.2.1 z * R (blk t'.1).2 z t'.2.2 * Ξ)ᴴ * M *
        (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2 * Ξ)) t'.1 t.1 := rfl
  rw [e, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- An entry of a pairing between two coherent bases is the entry of the pairing between the vectors of the
bases. -/
theorem unitBasis_pair_apply {β κ' : Type} [Fintype β] [DecidableEq β] [Fintype κ'] [DecidableEq κ']
    {L' R' : Blk → Fin B → Fin B → Matrix β β ℂ} (blk' : κ' → Blk × Blk) (Ξ' : Matrix β κ' ℂ) (C : Matrix α β ℂ)
    (t' : κ × Fin B × Fin B) (t : κ' × Fin B × Fin B) :
    ((unitBasis L R blk Ξ z)ᴴ * C * (unitBasis L' R' blk' Ξ' z).map star) t' t =
      ((L (blk t'.1).1 t'.2.1 z * R (blk t'.1).2 z t'.2.2 * Ξ)ᴴ * C *
        (L' (blk' t.1).1 t.2.1 z * R' (blk' t.1).2 z t.2.2 * Ξ').map star) t'.1 t.1 := rfl

/-- A pairing of two moved families of vectors, regrouped around the pairing of the moving maps. -/
theorem conj_mul_mul_map_star {β κ' : Type} [Fintype β] [Fintype κ'] (A' : Matrix α α ℂ) (A : Matrix β β ℂ)
    (C : Matrix α β ℂ) (Ξ' : Matrix β κ' ℂ) :
    (A' * Ξ)ᴴ * C * (A * Ξ').map star = Ξᴴ * (A'ᴴ * C * A.map star) * Ξ'.map star := by
  have hm : (A * Ξ').map star = A.map star * Ξ'.map star := by
    ext a b
    simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
  rw [hm, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The indicator of the corner vectors of a pair of blocks is self-adjoint. -/
theorem blkDiag_conjTranspose (i j : Blk) : (blkDiag blk i j)ᴴ = blkDiag blk i j := by
  rw [blkDiag, diagonal_conjTranspose]
  congr 1
  funext k
  rw [Pi.star_apply]
  split_ifs <;> simp

/-- The corners read on the corner vectors: the indicator of the corner vectors of the pair of blocks. -/
theorem corner_entry (hΞ : Ξᴴ * Ξ = 1) (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) (i j : Blk)
    (k' k : κ) : (Ξᴴ * cornerP L R z i j * Ξ) k' k = if k' = k ∧ blk k = (i, j) then 1 else 0 := by
  rw [Matrix.mul_assoc, hcorner, ← Matrix.mul_assoc, hΞ, Matrix.one_mul, blkDiag, diagonal_apply]
  by_cases h : k' = k
  · subst h
    simp only [true_and, ite_true]
  · rw [ite_eq_right h, ite_eq_right fun hc => h hc.1]

omit [DecidableEq α] in
/-- A conditional map read on the corner vectors. -/
theorem ite_entry {β κ' : Type} [Fintype β] (c : Prop) [Decidable c] (X : Matrix α β ℂ) (Y : Matrix β κ' ℂ)
    (k' : κ) (k : κ') : (Ξᴴ * (if c then X else 0) * Y) k' k = if c then (Ξᴴ * X * Y) k' k else 0 := by
  split_ifs
  · rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

/-- **The coherent basis is orthonormal** (the isometries of Section 17). -/
theorem unitBasis_conjTranspose_mul (hU : UnitRelations L R) (hΞ : Ξᴴ * Ξ = 1)
    (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) :
    (unitBasis L R blk Ξ z)ᴴ * unitBasis L R blk Ξ z = 1 := by
  ext t' t
  have h := unitBasis_conj_apply (L := L) (R := R) blk Ξ z 1 t' t
  simp only [Matrix.mul_one] at h
  rw [h, hU.inner_units, ite_entry, corner_entry blk Ξ z hΞ hcorner, ← ite_and, Matrix.one_apply]
  obtain ⟨k', p', q'⟩ := t'
  obtain ⟨k, p, q⟩ := t
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨⟨-, h2, -, h4⟩, rfl, -⟩
    dsimp only at h2 h4
    rw [h2, h4]
  · intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, Prod.mk.eta.symm⟩

/-- The corner vectors of a pair of blocks span its corner. -/
theorem corner_span (hU : UnitRelations L R) (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j)
    (hspan : Ξ * Ξᴴ = ∑ i, ∑ j, cornerP L R z i j) (i j : Blk) :
    Ξ * blkDiag blk i j * Ξᴴ = cornerP L R z i j := by
  rw [← hcorner, Matrix.mul_assoc, hspan, Finset.mul_sum]
  simp only [Finset.mul_sum, hU.cornerP_mul]
  rw [Fintype.sum_eq_single i fun i' hi' => Finset.sum_eq_zero fun j' _ => ite_eq_right fun h => hi' h.1.symm,
    Fintype.sum_eq_single j fun j' hj' => ite_eq_right fun h => hj' h.2.symm, ite_eq_left ⟨rfl, rfl⟩]

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
/-- The sums over the pairs of blocks of the terms of the corner vectors of each pair. -/
theorem sum_blk (g : Blk → Blk → κ → ℂ) [Fintype κ] :
    ∑ i, ∑ j, ∑ k, (if blk k = (i, j) then g i j k else 0) = ∑ k, g (blk k).1 (blk k).2 k := by
  calc ∑ i, ∑ j, ∑ k, (if blk k = (i, j) then g i j k else 0)
      = ∑ i, ∑ k, ∑ j, (if blk k = (i, j) then g i j k else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (if blk k = (i, j) then g i j k else 0) := Finset.sum_comm
    _ = ∑ k, g (blk k).1 (blk k).2 k := Finset.sum_congr rfl fun k _ => by
        rw [Fintype.sum_eq_single (blk k).1 fun i hi => Finset.sum_eq_zero fun j _ =>
            ite_eq_right fun h => hi (congrArg Prod.fst h).symm,
          Fintype.sum_eq_single (blk k).2 fun j hj => ite_eq_right fun h => hj (congrArg Prod.snd h).symm,
          ite_eq_left Prod.mk.eta.symm]

/-- A moved corner times its adjoint is the product of the diagonal units of its indices. -/
theorem UnitRelations.moved_corner (hU : UnitRelations L R) (i : Blk) (p : Fin B) (j : Blk) (q : Fin B) :
    L i p z * R j z q * cornerP L R z i j * (L i p z * R j z q)ᴴ = L i p p * R j q q := by
  have h1 : L i p z * R j z q * cornerP L R z i j = L i p z * R j z q := by
    rw [cornerP, hU.lr_mul_lr, hU.mulL, hU.mulR]
    simp only [true_and, ite_true]
  rw [h1, hU.adj_lr, hU.lr_mul_lr, hU.mulL, hU.mulR]
  simp only [true_and, ite_true]

/-- **The coherent basis is complete**: the matrix units resolve the identity, and the corner vectors span the
corners. -/
theorem unitBasis_mul_conjTranspose (hU : UnitRelations L R)
    (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) (hspan : Ξ * Ξᴴ = ∑ i, ∑ j, cornerP L R z i j) :
    unitBasis L R blk Ξ z * (unitBasis L R blk Ξ z)ᴴ = 1 := by
  have hY : ∀ (Y : Matrix α κ ℂ) (d : κ → ℂ) (x y : α),
      (Y * diagonal d * Yᴴ) x y = ∑ k, Y x k * d k * star (Y y k) := fun Y d x y => by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply]
  have key : ∀ i j p q, L i p z * R j z q * (Ξ * blkDiag blk i j * Ξᴴ) * (L i p z * R j z q)ᴴ =
      (L i p z * R j z q * Ξ) * blkDiag blk i j * (L i p z * R j z q * Ξ)ᴴ := fun i j p q => by
    simp only [Matrix.mul_assoc, conjTranspose_mul]
  have hE : ∀ x k p q, unitBasis L R blk Ξ z x (k, p, q) = (L (blk k).1 p z * R (blk k).2 z q * Ξ) x k :=
    fun _ _ _ _ => rfl
  have hsum : unitBasis L R blk Ξ z * (unitBasis L R blk Ξ z)ᴴ =
      ∑ p, ∑ q, ∑ i, ∑ j, L i p z * R j z q * (Ξ * blkDiag blk i j * Ξᴴ) * (L i p z * R j z q)ᴴ := by
    ext x y
    simp only [Matrix.sum_apply, key]
    simp only [blkDiag, hY, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [sum_blk blk]
    conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, conjTranspose_apply, hE]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hsum]
  simp only [corner_span blk Ξ z hU hcorner hspan, hU.moved_corner]
  have e : ∑ p, ∑ q, ∑ i, ∑ j, L i p p * R j q q = (∑ p, ∑ i, L i p p) * (∑ q, ∑ j, R j q q) := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul_sum]
  rw [e, Finset.sum_comm, hU.sumL, Finset.sum_comm, hU.sumR, Matrix.one_mul]

/-- **A left unit in the coherent basis** moves the row index of the vectors of its block Section 17. -/
theorem unitBasis_left (hU : UnitRelations L R) (hΞ : Ξᴴ * Ξ = 1)
    (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) (i₀ : Blk) (r s : Fin B) :
    (unitBasis L R blk Ξ z)ᴴ * L i₀ r s * unitBasis L R blk Ξ z = Matrix.of fun t' t =>
      if (blk t.1).1 = i₀ ∧ t.2.1 = s ∧ t'.1 = t.1 ∧ t'.2.1 = r ∧ t'.2.2 = t.2.2 then 1 else 0 := by
  ext t' t
  rw [unitBasis_conj_apply, hU.left_units, ite_entry, corner_entry blk Ξ z hΞ hcorner, ← ite_and, Matrix.of_apply]
  obtain ⟨k', p', q'⟩ := t'
  obtain ⟨k, p, q⟩ := t
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨⟨-, h2, h3, h4, -, h6⟩, h7, -⟩
    exact ⟨h3.symm, h4.symm, h7, h2, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    subst h3
    exact ⟨⟨h1, h4, h1.symm, h2.symm, rfl, h5⟩, rfl, Prod.mk.eta.symm⟩

/-- **A right unit in the coherent basis** moves the column index of the vectors of its block Section 17. -/
theorem unitBasis_right (hU : UnitRelations L R) (hΞ : Ξᴴ * Ξ = 1)
    (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) (i₀ : Blk) (r s : Fin B) :
    (unitBasis L R blk Ξ z)ᴴ * R i₀ r s * unitBasis L R blk Ξ z = Matrix.of fun t' t =>
      if (blk t.1).2 = i₀ ∧ t.2.2 = r ∧ t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ t'.2.2 = s then 1 else 0 := by
  ext t' t
  rw [unitBasis_conj_apply, hU.right_units, ite_entry, corner_entry blk Ξ z hΞ hcorner, ← ite_and, Matrix.of_apply]
  obtain ⟨k', p', q'⟩ := t'
  obtain ⟨k, p, q⟩ := t
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨⟨-, h2, h3, h4, -, h6⟩, h7, -⟩
    exact ⟨h3.symm, h4, h7, h2, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    subst h3
    exact ⟨⟨rfl, h4, h1.symm, h2, h1, h5⟩, rfl, Prod.mk.eta.symm⟩

/-- A map commuting with the units and diagonal on the corner vectors is diagonal on the coherent basis. -/
theorem unitBasis_mul_diag (T : Matrix α α ℂ) (hT : ∀ i p q, T * L i p q = L i p q * T ∧ T * R i p q = R i p q * T)
    (d : κ → ℂ) (hTΞ : T * Ξ = Ξ * diagonal d) :
    T * unitBasis L R blk Ξ z = unitBasis L R blk Ξ z * diagonal fun t => d t.1 := by
  ext x t
  obtain ⟨k, p, q⟩ := t
  have hTA : T * (L (blk k).1 p z * R (blk k).2 z q) = L (blk k).1 p z * R (blk k).2 z q * T := by
    rw [← Matrix.mul_assoc, (hT _ _ _).1, Matrix.mul_assoc, (hT _ _ _).2, ← Matrix.mul_assoc]
  have e1 : (T * unitBasis L R blk Ξ z) x (k, p, q) = (T * (L (blk k).1 p z * R (blk k).2 z q * Ξ)) x k := rfl
  rw [e1, mul_diagonal, ← Matrix.mul_assoc, hTA, Matrix.mul_assoc, hTΞ, ← Matrix.mul_assoc, mul_diagonal]
  rfl

/-- **A map commuting with the units and diagonal on the corner vectors is diagonal in the coherent basis.** -/
theorem unitBasis_diag (hU : UnitRelations L R) (hΞ : Ξᴴ * Ξ = 1)
    (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) (T : Matrix α α ℂ)
    (hT : ∀ i p q, T * L i p q = L i p q * T ∧ T * R i p q = R i p q * T) (d : κ → ℂ)
    (hTΞ : T * Ξ = Ξ * diagonal d) :
    (unitBasis L R blk Ξ z)ᴴ * T * unitBasis L R blk Ξ z = diagonal fun t => d t.1 := by
  rw [Matrix.mul_assoc, unitBasis_mul_diag blk Ξ z T hT d hTΞ, ← Matrix.mul_assoc,
    unitBasis_conjTranspose_mul blk Ξ z hU hΞ hcorner, Matrix.one_mul]

/-- **A pairing carrying the units of one space to the transposed units of another pairs the coherent bases**
through the pairing of the corner vectors, the row and column indices exchanged and the blocks reversed. -/
theorem unitBasis_pair {β κ' : Type} [Fintype β] [DecidableEq β] [Fintype κ'] [DecidableEq κ']
    (hU : UnitRelations L R) (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j)
    {L' R' : Blk → Fin B → Fin B → Matrix β β ℂ} (hU' : UnitRelations L' R') (blk' : κ' → Blk × Blk)
    (Ξ' : Matrix β κ' ℂ) (C : Matrix α β ℂ) (hC1 : ∀ i p q, L i p q * C = C * (R' i p q)ᵀ)
    (hC2 : ∀ i p q, R i p q * C = C * (L' i p q)ᵀ) (t' : κ × Fin B × Fin B) (t : κ' × Fin B × Fin B) :
    ((unitBasis L R blk Ξ z)ᴴ * C * (unitBasis L' R' blk' Ξ' z).map star) t' t =
      if (blk t'.1).1 = (blk' t.1).2 ∧ (blk t'.1).2 = (blk' t.1).1 ∧ t'.2.1 = t.2.2 ∧ t'.2.2 = t.2.1 then
        (Ξᴴ * C * Ξ'.map star) t'.1 t.1 else 0 := by
  have hP : ∀ i j, Ξᴴ * cornerP L R z i j = blkDiag blk i j * Ξᴴ := fun i j => by
    have hs : (cornerP L R z i j)ᴴ = cornerP L R z i j := hU.adj_lr i z z j z z
    rw [← hs, ← conjTranspose_mul, hcorner, conjTranspose_mul, blkDiag_conjTranspose]
  rw [unitBasis_pair_apply, conj_mul_mul_map_star, hU.pair_units hU' C hC1 hC2, ite_entry]
  obtain ⟨k', p', q'⟩ := t'
  obtain ⟨k, p, q⟩ := t
  dsimp only
  by_cases hc : (blk k').1 = (blk' k).2 ∧ p' = q ∧ (blk k').2 = (blk' k).1 ∧ q' = p
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2⟩, ← Matrix.mul_assoc, hP, blkDiag,
      Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul, ite_eq_left Prod.mk.eta.symm, one_mul]
    simp only [Matrix.mul_assoc]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩]

/-- **The coherent basis of algebraic data is algebraic.** -/
theorem unitBasis_alg (hL : ∀ i p q a b, L i p q a b ∈ algNum) (hR : ∀ i p q a b, R i p q a b ∈ algNum)
    (hΞa : ∀ a k, Ξ a k ∈ algNum) (x : α) (t : κ × Fin B × Fin B) : unitBasis L R blk Ξ z x t ∈ algNum := by
  simp only [unitBasis, Matrix.mul_apply]
  exact sum_mem fun b _ => mul_mem (sum_mem fun c _ => mul_mem (hL _ _ _ _ _) (hR _ _ _ _ _)) (hΞa _ _)

end Basis

section Tags

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {G' : Type} [Fintype G'] [DecidableEq G']

/-- **The tags refined by the diagonal units of their blocks** (Lemma 17.19): the tag `g` at the row index `p` and
the column index `q`, `T_g L_i(p,p) R_j(q,q)` with `(i, j)` the blocks of `g`. -/
def refineTags (L R : Blk → Fin B → Fin B → Matrix α α ℂ) (blkOf : G' → Blk × Blk) (TA : G' → Matrix α α ℂ) :
    G' × Fin B × Fin B → Matrix α α ℂ :=
  fun g => TA g.1 * L (blkOf g.1).1 g.2.1 g.2.1 * R (blkOf g.1).2 g.2.2 g.2.2

variable {L R : Blk → Fin B → Fin B → Matrix α α ℂ} (hU : UnitRelations L R) (blkOf : G' → Blk × Blk)
  (TA : G' → Matrix α α ℂ) (hcomm : ∀ g i p q, TA g * L i p q = L i p q * TA g ∧ TA g * R i p q = R i p q * TA g)
include hU hcomm

/-- A product of two refined tags is the product of the tags times those of the units. -/
theorem refineTags_mul (g : G') (p q : Fin B) (h : G') (p' q' : Fin B) :
    refineTags L R blkOf TA (g, p, q) * refineTags L R blkOf TA (h, p', q') =
      TA g * TA h * (L (blkOf g).1 p p * L (blkOf h).1 p' p') * (R (blkOf g).2 q q * R (blkOf h).2 q' q') := by
  simp only [refineTags]
  calc TA g * L (blkOf g).1 p p * R (blkOf g).2 q q * (TA h * L (blkOf h).1 p' p' * R (blkOf h).2 q' q')
      = TA g * (L (blkOf g).1 p p * ((R (blkOf g).2 q q * TA h) * L (blkOf h).1 p' p' *
          R (blkOf h).2 q' q')) := by simp only [Matrix.mul_assoc]
    _ = TA g * (L (blkOf g).1 p p * ((TA h * R (blkOf g).2 q q) * L (blkOf h).1 p' p' *
          R (blkOf h).2 q' q')) := by rw [← (hcomm h _ q q).2]
    _ = TA g * ((L (blkOf g).1 p p * TA h) * ((R (blkOf g).2 q q * L (blkOf h).1 p' p') *
          R (blkOf h).2 q' q')) := by simp only [Matrix.mul_assoc]
    _ = TA g * ((TA h * L (blkOf g).1 p p) * ((L (blkOf h).1 p' p' * R (blkOf g).2 q q) *
          R (blkOf h).2 q' q')) := by rw [← (hcomm h _ p p).1, ← hU.commLR]
    _ = TA g * TA h * (L (blkOf g).1 p p * L (blkOf h).1 p' p') * (R (blkOf g).2 q q * R (blkOf h).2 q' q') := by
        simp only [Matrix.mul_assoc]

/-- **The refined tags are self-adjoint.** -/
theorem refineTags_herm (hH : ∀ g, (TA g)ᴴ = TA g) (g : G' × Fin B × Fin B) :
    (refineTags L R blkOf TA g)ᴴ = refineTags L R blkOf TA g := by
  obtain ⟨g, p, q⟩ := g
  simp only [refineTags, conjTranspose_mul, hH, hU.adjL, hU.adjR]
  calc R (blkOf g).2 q q * (L (blkOf g).1 p p * TA g) = R (blkOf g).2 q q * (TA g * L (blkOf g).1 p p) := by
        rw [← (hcomm g _ p p).1]
    _ = (R (blkOf g).2 q q * TA g) * L (blkOf g).1 p p := (Matrix.mul_assoc _ _ _).symm
    _ = (TA g * R (blkOf g).2 q q) * L (blkOf g).1 p p := by rw [← (hcomm g _ q q).2]
    _ = TA g * (L (blkOf g).1 p p * R (blkOf g).2 q q) := by rw [Matrix.mul_assoc, ← hU.commLR]
    _ = TA g * L (blkOf g).1 p p * R (blkOf g).2 q q := (Matrix.mul_assoc _ _ _).symm

/-- **The refined tags are idempotent.** -/
theorem refineTags_idem (hidem : ∀ g, TA g * TA g = TA g) (g : G' × Fin B × Fin B) :
    refineTags L R blkOf TA g * refineTags L R blkOf TA g = refineTags L R blkOf TA g := by
  obtain ⟨g, p, q⟩ := g
  rw [refineTags_mul hU blkOf TA hcomm, hidem, hU.mulL, hU.mulR]
  simp only [true_and, ite_true]
  rfl

/-- **Distinct refined tags are orthogonal.** -/
theorem refineTags_orth (horth : ∀ g h, g ≠ h → TA g * TA h = 0) (g h : G' × Fin B × Fin B) (hne : g ≠ h) :
    refineTags L R blkOf TA g * refineTags L R blkOf TA h = 0 := by
  obtain ⟨g, p, q⟩ := g
  obtain ⟨h, p', q'⟩ := h
  rw [refineTags_mul hU blkOf TA hcomm]
  by_cases hg : g = h
  · subst hg
    by_cases hp : p = p'
    · subst hp
      have hq : q ≠ q' := fun e => hne (by rw [e])
      rw [hU.mulR, ite_eq_right fun c => hq c.2.symm, Matrix.mul_zero]
    · rw [hU.mulL, ite_eq_right fun c => hp c.2, Matrix.mul_zero, Matrix.zero_mul]
  · rw [horth g h hg, Matrix.zero_mul, Matrix.zero_mul]

omit hcomm in
/-- The refined tags of one tag add up to the tag, when it lies under the diagonal units of its two blocks. -/
theorem refineTags_sum_of (g : G')
    (hunder : TA g * (∑ p, L (blkOf g).1 p p) = TA g ∧ TA g * (∑ q, R (blkOf g).2 q q) = TA g) :
    ∑ p, ∑ q, refineTags L R blkOf TA (g, p, q) = TA g := by
  simp only [refineTags]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hunder.1, hunder.2]

omit hcomm in
/-- **The refined tags resolve the identity.** -/
theorem refineTags_sum (hsum : ∑ g, TA g = 1)
    (hunder : ∀ g, TA g * (∑ p, L (blkOf g).1 p p) = TA g ∧ TA g * (∑ q, R (blkOf g).2 q q) = TA g) :
    ∑ g, refineTags L R blkOf TA g = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun g _ => refineTags_sum_of hU blkOf TA g (hunder g), hsum]

/-- The refined tags of one tag have equal traces: the matrix units move one to another. -/
theorem refineTags_trace (g : G') (p q p' q' : Fin B) :
    (refineTags L R blkOf TA (g, p', q')).trace = (refineTags L R blkOf TA (g, p, q)).trace := by
  set i := (blkOf g).1
  set j := (blkOf g).2
  have hUT : (L i p' p * R j q q') * TA g = TA g * (L i p' p * R j q q') := by
    rw [Matrix.mul_assoc, ← (hcomm g j q q').2, ← Matrix.mul_assoc, ← (hcomm g i p' p).1, Matrix.mul_assoc]
  have hA : refineTags L R blkOf TA (g, p', q') =
      (L i p' p * R j q q') * refineTags L R blkOf TA (g, p, q) * (L i p' p * R j q q')ᴴ := by
    have e1 : (L i p' p * R j q q') * (L i p p * R j q q) * (L i p' p * R j q q')ᴴ = L i p' p' * R j q' q' := by
      rw [hU.lr_mul_lr, hU.mulL, hU.mulR, hU.adj_lr]
      simp only [true_and, ite_true]
      rw [hU.lr_mul_lr, hU.mulL, hU.mulR]
      simp only [true_and, ite_true]
    have e2 : refineTags L R blkOf TA (g, p, q) = TA g * (L i p p * R j q q) := Matrix.mul_assoc _ _ _
    have e3 : refineTags L R blkOf TA (g, p', q') = TA g * (L i p' p' * R j q' q') := Matrix.mul_assoc _ _ _
    rw [e2, e3, ← e1]
    calc TA g * (L i p' p * R j q q' * (L i p p * R j q q) * (L i p' p * R j q q')ᴴ)
        = (TA g * (L i p' p * R j q q')) * (L i p p * R j q q) * (L i p' p * R j q q')ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (L i p' p * R j q q' * TA g) * (L i p p * R j q q) * (L i p' p * R j q q')ᴴ := by rw [hUT]
      _ = L i p' p * R j q q' * (TA g * (L i p p * R j q q)) * (L i p' p * R j q q')ᴴ := by
          simp only [Matrix.mul_assoc]
  have hB : (L i p' p * R j q q')ᴴ * (L i p' p * R j q q') = L i p p * R j q q := by
    rw [hU.adj_lr, hU.lr_mul_lr, hU.mulL, hU.mulR]
    simp only [true_and, ite_true]
  have hC : refineTags L R blkOf TA (g, p, q) * (L i p p * R j q q) = refineTags L R blkOf TA (g, p, q) := by
    have e2 : refineTags L R blkOf TA (g, p, q) = TA g * (L i p p * R j q q) := Matrix.mul_assoc _ _ _
    rw [e2, Matrix.mul_assoc, hU.lr_mul_lr, hU.mulL, hU.mulR]
    simp only [true_and, ite_true]
  rw [hA, trace_mul_comm, ← Matrix.mul_assoc, hB, trace_mul_comm, hC]

/-- **The refined tags of a tag of rank at most `B * B` have rank at most one.** -/
theorem refineTags_rank (hidem : ∀ g, TA g * TA g = TA g)
    (hunder : ∀ g, TA g * (∑ p, L (blkOf g).1 p p) = TA g ∧ TA g * (∑ q, R (blkOf g).2 q q) = TA g)
    (hrank : ∀ g, (TA g).rank ≤ B * B) (g : G' × Fin B × Fin B) : (refineTags L R blkOf TA g).rank ≤ 1 := by
  obtain ⟨g, p, q⟩ := g
  have hB : 0 < B := p.pos
  have hT : ((TA g).rank : ℂ) = ((B * B : ℕ) : ℂ) * ((refineTags L R blkOf TA (g, p, q)).rank : ℂ) := by
    rw [← SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (hidem g),
      ← SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (refineTags_idem hU blkOf TA hcomm hidem _),
      ← refineTags_sum_of hU blkOf TA g (hunder g), trace_sum]
    simp only [trace_sum, refineTags_trace hU blkOf TA hcomm g p q, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hn : (TA g).rank = B * B * (refineTags L R blkOf TA (g, p, q)).rank := by exact_mod_cast hT
  have h1 := hrank g
  rw [hn] at h1
  exact Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact h1) (Nat.mul_pos hB hB)

omit hU hcomm in
/-- The refined tags of algebraic data are algebraic. -/
theorem refineTags_alg (hL : ∀ i p q a b, L i p q a b ∈ algNum) (hR : ∀ i p q a b, R i p q a b ∈ algNum)
    (hT : ∀ g a b, TA g a b ∈ algNum) (g : G' × Fin B × Fin B) (a b : α) :
    refineTags L R blkOf TA g a b ∈ algNum := by
  simp only [refineTags, Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem (sum_mem fun d _ => mul_mem (hT _ _ _) (hL _ _ _ _ _)) (hR _ _ _ _ _)

/-- **A pairing carrying the tags and the units to the transposed ones carries the refined tags** to the transposed
refined tags of the reversed tag with exchanged indices. -/
theorem refineTags_cup {β : Type} [Fintype β] [DecidableEq β] {L' R' : Blk → Fin B → Fin B → Matrix β β ℂ}
    (TA' : G' → Matrix β β ℂ)
    (hcomm' : ∀ g i p q, TA' g * L' i p q = L' i p q * TA' g ∧ TA' g * R' i p q = R' i p q * TA' g)
    (ιg : G' → G') (hblk : ∀ g, blkOf (ιg g) = (blkOf g).swap) (C : Matrix α β ℂ)
    (hC3 : ∀ g, TA g * C = C * (TA' (ιg g))ᵀ) (hC1 : ∀ i p q, L i p q * C = C * (R' i p q)ᵀ)
    (hC2 : ∀ i p q, R i p q * C = C * (L' i p q)ᵀ) (g : G') (p q : Fin B) :
    refineTags L R blkOf TA (g, p, q) * C = C * (refineTags L' R' blkOf TA' (ιg g, q, p))ᵀ := by
  have hb1 : (blkOf (ιg g)).1 = (blkOf g).2 := by rw [hblk]; rfl
  have hb2 : (blkOf (ιg g)).2 = (blkOf g).1 := by rw [hblk]; rfl
  simp only [refineTags, hb1, hb2]
  rw [Matrix.mul_assoc, hC2, ← Matrix.mul_assoc, Matrix.mul_assoc (TA g), hC1, ← Matrix.mul_assoc, hC3]
  have e : TA' (ιg g) * L' (blkOf g).2 q q * R' (blkOf g).1 p p =
      L' (blkOf g).2 q q * R' (blkOf g).1 p p * TA' (ιg g) := by
    calc TA' (ιg g) * L' (blkOf g).2 q q * R' (blkOf g).1 p p
        = L' (blkOf g).2 q q * TA' (ιg g) * R' (blkOf g).1 p p := by rw [(hcomm' (ιg g) _ q q).1]
      _ = L' (blkOf g).2 q q * (TA' (ιg g) * R' (blkOf g).1 p p) := Matrix.mul_assoc _ _ _
      _ = L' (blkOf g).2 q q * (R' (blkOf g).1 p p * TA' (ιg g)) := by rw [(hcomm' (ιg g) _ p p).2]
      _ = L' (blkOf g).2 q q * R' (blkOf g).1 p p * TA' (ιg g) := (Matrix.mul_assoc _ _ _).symm
  rw [e, transpose_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

omit hU hcomm in
/-- A tag kills the left units of the blocks other than its left block. -/
theorem tag_mul_left_zero (hU : UnitRelations L R) (g : G')
    (hunder : TA g * (∑ p, L (blkOf g).1 p p) = TA g ∧ TA g * (∑ q, R (blkOf g).2 q q) = TA g) (i : Blk)
    (hi : i ≠ (blkOf g).1) (p q : Fin B) : TA g * L i p q = 0 := by
  rw [← hunder.1, Matrix.mul_assoc, Finset.sum_mul]
  simp only [hU.mulL, ite_eq_right fun h : (blkOf g).1 = i ∧ _ => hi h.1.symm, Finset.sum_const_zero,
    Matrix.mul_zero]

omit hU hcomm in
/-- A tag kills the right units of the blocks other than its right block. -/
theorem tag_mul_right_zero (hU : UnitRelations L R) (g : G')
    (hunder : TA g * (∑ p, L (blkOf g).1 p p) = TA g ∧ TA g * (∑ q, R (blkOf g).2 q q) = TA g) (j : Blk)
    (hj : j ≠ (blkOf g).2) (p q : Fin B) : TA g * R j p q = 0 := by
  rw [← hunder.2, Matrix.mul_assoc, Finset.sum_mul]
  simp only [hU.mulR, ite_eq_right fun h : (blkOf g).2 = j ∧ _ => hj h.1.symm, Finset.sum_const_zero,
    Matrix.mul_zero]

/-- **A corner on a refined tag at the corner index** is the refined tag or zero, as the blocks of the tag are or
are not those of the corner. -/
theorem cornerP_mul_refineTags (z : Fin B) (i j : Blk) (g : G') :
    cornerP L R z i j * refineTags L R blkOf TA (g, z, z) =
      (if blkOf g = (i, j) then (1 : ℂ) else 0) • refineTags L R blkOf TA (g, z, z) := by
  simp only [cornerP, refineTags]
  have e : L i z z * R j z z * (TA g * L (blkOf g).1 z z * R (blkOf g).2 z z) =
      TA g * (L i z z * L (blkOf g).1 z z) * (R j z z * R (blkOf g).2 z z) := by
    calc L i z z * R j z z * (TA g * L (blkOf g).1 z z * R (blkOf g).2 z z)
        = L i z z * ((R j z z * TA g) * L (blkOf g).1 z z * R (blkOf g).2 z z) := by simp only [Matrix.mul_assoc]
      _ = L i z z * ((TA g * R j z z) * L (blkOf g).1 z z * R (blkOf g).2 z z) := by rw [← (hcomm g j z z).2]
      _ = (L i z z * TA g) * ((R j z z * L (blkOf g).1 z z) * R (blkOf g).2 z z) := by simp only [Matrix.mul_assoc]
      _ = (TA g * L i z z) * ((L (blkOf g).1 z z * R j z z) * R (blkOf g).2 z z) := by
          rw [← (hcomm g i z z).1, ← hU.commLR]
      _ = TA g * (L i z z * L (blkOf g).1 z z) * (R j z z * R (blkOf g).2 z z) := by simp only [Matrix.mul_assoc]
  rw [e, hU.mulL, hU.mulR]
  by_cases h : blkOf g = (i, j)
  · have h1 : i = (blkOf g).1 := by rw [h]
    have h2 : j = (blkOf g).2 := by rw [h]
    rw [ite_eq_left ⟨h1, rfl⟩, ite_eq_left ⟨h2, rfl⟩, ite_eq_left h, one_smul, h1, h2]
  · rw [ite_eq_right h, zero_smul]
    by_cases h1 : i = (blkOf g).1
    · have h2 : j ≠ (blkOf g).2 := fun h2 => h (Prod.ext h1.symm h2.symm)
      rw [ite_eq_left ⟨h1, rfl⟩, ite_eq_right fun c => h2 c.1, Matrix.mul_zero]
    · rw [ite_eq_right fun c => h1 c.1, Matrix.mul_zero, Matrix.zero_mul]

omit hcomm in
/-- **The corners add up to the refined tags at the corner index.** -/
theorem refineTags_corner_sum (hsum : ∑ g, TA g = 1)
    (hunder : ∀ g, TA g * (∑ p, L (blkOf g).1 p p) = TA g ∧ TA g * (∑ q, R (blkOf g).2 q q) = TA g)
    (hcomm : ∀ g i p q, TA g * L i p q = L i p q * TA g ∧ TA g * R i p q = R i p q * TA g) (z : Fin B) :
    ∑ i, ∑ j, cornerP L R z i j = ∑ g, refineTags L R blkOf TA (g, z, z) := by
  have h1 : ∀ i j, cornerP L R z i j = ∑ g, TA g * L i z z * R j z z := fun i j => by
    rw [cornerP, ← Finset.sum_mul, ← Finset.sum_mul, hsum, Matrix.one_mul]
  simp only [h1]
  calc ∑ i, ∑ j, ∑ g, TA g * L i z z * R j z z = ∑ i, ∑ g, ∑ j, TA g * L i z z * R j z z :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ g, ∑ i, ∑ j, TA g * L i z z * R j z z := Finset.sum_comm
    _ = ∑ g, refineTags L R blkOf TA (g, z, z) := Finset.sum_congr rfl fun g _ => by
        rw [Fintype.sum_eq_single (blkOf g).1 fun i hi => Finset.sum_eq_zero fun j _ => by
            rw [tag_mul_left_zero blkOf TA hU g (hunder g) i hi, Matrix.zero_mul],
          Fintype.sum_eq_single (blkOf g).2 fun j hj => by
            rw [(hcomm g _ z z).1, Matrix.mul_assoc, tag_mul_right_zero blkOf TA hU g (hunder g) j hj,
              Matrix.mul_zero]]
        rfl

end Tags

section BlockTags

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {L R : Blk → Fin B → Fin B → Matrix α α ℂ}

/-- **The block tags**: the products of the unit of a left block and the unit of a right block. -/
def blockTags (L R : Blk → Fin B → Fin B → Matrix α α ℂ) (ij : Blk × Blk) : Matrix α α ℂ :=
  (∑ p, L ij.1 p p) * ∑ q, R ij.2 q q

variable (hU : UnitRelations L R)
include hU

/-- The diagonal left units act as block idempotents on the left units. -/
theorem UnitRelations.unitL_mul (i : Blk) (i' : Blk) (p q : Fin B) :
    (∑ r, L i r r) * L i' p q = if i = i' then L i' p q else 0 := by
  rw [Finset.sum_mul]
  simp only [hU.mulL]
  by_cases h : i = i'
  · subst h
    rw [Fintype.sum_eq_single p fun r hr => ite_eq_right fun c => hr c.2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right fun c => h c.1

/-- The diagonal right units act as block idempotents on the right units. -/
theorem UnitRelations.unitR_mul (j : Blk) (j' : Blk) (p q : Fin B) :
    (∑ r, R j r r) * R j' p q = if j = j' then R j' p q else 0 := by
  rw [Finset.sum_mul]
  simp only [hU.mulR]
  by_cases h : j = j'
  · subst h
    rw [Fintype.sum_eq_single q fun r hr => ite_eq_right fun c => hr c.2.symm, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right fun c => h c.1

/-- The diagonal left units commute with the left units. -/
theorem UnitRelations.unitL_comm (i : Blk) (i' : Blk) (p q : Fin B) :
    (∑ r, L i r r) * L i' p q = L i' p q * ∑ r, L i r r := by
  rw [hU.unitL_mul, Finset.mul_sum]
  simp only [hU.mulL]
  by_cases h : i = i'
  · subst h
    rw [Fintype.sum_eq_single q fun r hr => ite_eq_right fun c => hr c.2.symm]
    simp
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun r _ => ite_eq_right fun c => h c.1.symm).symm

/-- The diagonal right units commute with the right units. -/
theorem UnitRelations.unitR_comm (j : Blk) (j' : Blk) (p q : Fin B) :
    (∑ r, R j r r) * R j' p q = R j' p q * ∑ r, R j r r := by
  rw [hU.unitR_mul, Finset.mul_sum]
  simp only [hU.mulR]
  by_cases h : j = j'
  · subst h
    rw [Fintype.sum_eq_single p fun r hr => ite_eq_right fun c => hr c.2]
    simp
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun r _ => ite_eq_right fun c => h c.1.symm).symm

/-- The block tags commute with the units. -/
theorem blockTags_comm (ij : Blk × Blk) (i : Blk) (p q : Fin B) :
    blockTags L R ij * L i p q = L i p q * blockTags L R ij ∧
      blockTags L R ij * R i p q = R i p q * blockTags L R ij := by
  have hRL : ∀ (j : Blk) (i : Blk) (p q : Fin B), (∑ r, R j r r) * L i p q = L i p q * ∑ r, R j r r :=
    fun j i p q => by rw [Finset.sum_mul, Finset.mul_sum]; simp only [← hU.commLR]
  have hLR : ∀ (i : Blk) (j : Blk) (p q : Fin B), (∑ r, L i r r) * R j p q = R j p q * ∑ r, L i r r :=
    fun i j p q => by rw [Finset.sum_mul, Finset.mul_sum]; simp only [hU.commLR]
  refine ⟨?_, ?_⟩
  · rw [blockTags, Matrix.mul_assoc, hRL, ← Matrix.mul_assoc, hU.unitL_comm, Matrix.mul_assoc]
  · rw [blockTags, Matrix.mul_assoc, hU.unitR_comm, ← Matrix.mul_assoc, hLR, Matrix.mul_assoc]

/-- The block tags are self-adjoint. -/
theorem blockTags_herm (ij : Blk × Blk) : (blockTags L R ij)ᴴ = blockTags L R ij := by
  rw [blockTags, conjTranspose_mul, conjTranspose_sum, conjTranspose_sum]
  simp only [hU.adjL, hU.adjR]
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← hU.commLR]

/-- The block tags are idempotent. -/
theorem blockTags_idem (ij : Blk × Blk) : blockTags L R ij * blockTags L R ij = blockTags L R ij := by
  have hRL : ∀ (j : Blk) (i : Blk), (∑ r, R j r r) * (∑ r, L i r r) = (∑ r, L i r r) * ∑ r, R j r r :=
    fun j i => by simp only [Finset.sum_mul, Finset.mul_sum, ← hU.commLR]; exact Finset.sum_comm
  rw [blockTags, Matrix.mul_assoc, ← Matrix.mul_assoc (∑ q, R ij.2 q q), hRL, Matrix.mul_assoc,
    ← Matrix.mul_assoc (∑ p, L ij.1 p p)]
  have hL : (∑ p, L ij.1 p p) * (∑ p, L ij.1 p p) = ∑ p, L ij.1 p p := by
    rw [Finset.mul_sum]; simp only [hU.unitL_mul, ite_true]
  have hR : (∑ q, R ij.2 q q) * (∑ q, R ij.2 q q) = ∑ q, R ij.2 q q := by
    rw [Finset.mul_sum]; simp only [hU.unitR_mul, ite_true]
  rw [hL, hR]

/-- Distinct block tags are orthogonal. -/
theorem blockTags_orth (ij kl : Blk × Blk) (hne : ij ≠ kl) : blockTags L R ij * blockTags L R kl = 0 := by
  have hRL : ∀ (j : Blk) (i : Blk), (∑ r, R j r r) * (∑ r, L i r r) = (∑ r, L i r r) * ∑ r, R j r r :=
    fun j i => by simp only [Finset.sum_mul, Finset.mul_sum, ← hU.commLR]; exact Finset.sum_comm
  rw [blockTags, blockTags, Matrix.mul_assoc, ← Matrix.mul_assoc (∑ q, R ij.2 q q), hRL, Matrix.mul_assoc,
    ← Matrix.mul_assoc (∑ p, L ij.1 p p)]
  have hL : (∑ p, L ij.1 p p) * (∑ p, L kl.1 p p) = if ij.1 = kl.1 then ∑ p, L kl.1 p p else 0 := by
    rw [Finset.mul_sum]; simp only [hU.unitL_mul]
    split_ifs <;> simp
  have hR : (∑ q, R ij.2 q q) * (∑ q, R kl.2 q q) = if ij.2 = kl.2 then ∑ q, R kl.2 q q else 0 := by
    rw [Finset.mul_sum]; simp only [hU.unitR_mul]
    split_ifs <;> simp
  rw [hL, hR]
  by_cases h1 : ij.1 = kl.1
  · have h2 : ij.2 ≠ kl.2 := fun h2 => hne (Prod.ext h1 h2)
    rw [ite_eq_right h2]
    simp only [Matrix.mul_zero]
  · rw [ite_eq_right h1]
    simp only [Matrix.zero_mul]

/-- The block tags resolve the identity. -/
theorem blockTags_sum : ∑ ij, blockTags L R ij = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [blockTags, ← Finset.mul_sum, ← Finset.sum_mul, hU.sumL, hU.sumR, Matrix.one_mul]

/-- A block tag lies under the units of its two blocks. -/
theorem blockTags_under (ij : Blk × Blk) :
    blockTags L R ij * (∑ p, L (id ij).1 p p) = blockTags L R ij ∧
      blockTags L R ij * (∑ q, R (id ij).2 q q) = blockTags L R ij := by
  have hRL : ∀ (j : Blk) (i : Blk), (∑ r, R j r r) * (∑ r, L i r r) = (∑ r, L i r r) * ∑ r, R j r r :=
    fun j i => by simp only [Finset.sum_mul, Finset.mul_sum, ← hU.commLR]; exact Finset.sum_comm
  have hL : (∑ p, L ij.1 p p) * (∑ p, L ij.1 p p) = ∑ p, L ij.1 p p := by
    rw [Finset.mul_sum]; simp only [hU.unitL_mul, ite_true]
  have hR : (∑ q, R ij.2 q q) * (∑ q, R ij.2 q q) = ∑ q, R ij.2 q q := by
    rw [Finset.mul_sum]; simp only [hU.unitR_mul, ite_true]
  refine ⟨?_, ?_⟩
  · rw [blockTags, id, Matrix.mul_assoc, hRL, ← Matrix.mul_assoc, hL]
  · rw [blockTags, id, Matrix.mul_assoc, hR]

end BlockTags

section Corners

variable {α : Type} [Fintype α] [DecidableEq α] {G : Type} [Fintype G] [DecidableEq G]

/-- A sum over the elements of a subtype is the sum of the terms of the elements satisfying its predicate. -/
theorem sum_subtype_ite {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (g : ι → ℂ) :
    ∑ k : {c // p c}, g k.1 = ∑ c, if p c then g c else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun x => by simp)]

/-- **The corner vectors of a diagonalizing basis**: the vectors of the basis `W` (its conjugated rows) at the
coordinates whose index satisfies the corner predicate `Sc`. -/
def cornerVecs (W : Matrix α α ℂ) (fam : α → G) (Sc : G → Prop) : Matrix α {c : α // Sc (fam c)} ℂ :=
  fun x k => star (W k.1 x)

variable (W : Matrix α α ℂ) (fam : α → G) (Sc : G → Prop) [DecidablePred Sc]

/-- **The corner vectors are orthonormal.** -/
theorem cornerVecs_orth (hW : W * Wᴴ = 1) : (cornerVecs W fam Sc)ᴴ * cornerVecs W fam Sc = 1 := by
  ext k' k
  have e := congrFun (congrFun hW k'.1) k.1
  simp only [Matrix.mul_apply, conjTranspose_apply, cornerVecs, star_star] at e ⊢
  rw [e, Matrix.one_apply, Matrix.one_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- The family diagonalized by the basis, read through the basis. -/
theorem diag_mul_conjTranspose (T : G → Matrix α α ℂ) (hW : Wᴴ * W = 1)
    (hd : ∀ g, W * T g * Wᴴ = diagonal fun c => if fam c = g then 1 else 0) (g : G) :
    T g * Wᴴ = Wᴴ * diagonal fun c => if fam c = g then 1 else 0 := by
  rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- **A map acting by scalars on the corner members of the family acts diagonally on the corner vectors.** -/
theorem cornerVecs_mul_of (T : G → Matrix α α ℂ) (hW : Wᴴ * W = 1)
    (hd : ∀ g, W * T g * Wᴴ = diagonal fun c => if fam c = g then 1 else 0) (M : Matrix α α ℂ) (d : G → ℂ)
    (hM : ∀ g, Sc g → M * T g = d g • T g) :
    M * cornerVecs W fam Sc = cornerVecs W fam Sc * diagonal fun k => d (fam k.1) := by
  ext x k
  have hcol : ∀ y, cornerVecs W fam Sc y k = (T (fam k.1) * Wᴴ) y k.1 := fun y => by
    rw [diag_mul_conjTranspose W fam T hW hd, mul_diagonal, ite_eq_left rfl, mul_one]
    rfl
  have e1 : (M * cornerVecs W fam Sc) x k = (M * T (fam k.1) * Wᴴ) x k.1 := by
    rw [Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [hcol y]
  rw [e1, hM _ k.2, Matrix.smul_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul, mul_comm]
  congr 1
  exact (hcol x).symm

/-- **The corner vectors span the sum of the corner members of the family.** -/
theorem cornerVecs_span (T : G → Matrix α α ℂ) (hW : Wᴴ * W = 1)
    (hd : ∀ g, W * T g * Wᴴ = diagonal fun c => if fam c = g then 1 else 0) :
    cornerVecs W fam Sc * (cornerVecs W fam Sc)ᴴ = ∑ g, if Sc g then T g else 0 := by
  have hT : ∀ g, T g = Wᴴ * diagonal (fun c => if fam c = g then 1 else 0) * W := fun g => by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one]
  ext x y
  simp only [Matrix.sum_apply]
  rw [Matrix.mul_apply]
  simp only [cornerVecs, conjTranspose_apply, star_star]
  rw [sum_subtype_ite (fun c => Sc (fam c)) (fun c => star (W c x) * W c y)]
  have e : ∀ g, (if Sc g then T g else 0) x y = ∑ c, if fam c = g ∧ Sc g then star (W c x) * W c y else 0 :=
    fun g => by
      rw [hT g]
      by_cases hg : Sc g
      · rw [ite_eq_left hg, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_diagonal, conjTranspose_apply]
        by_cases hc : fam c = g
        · rw [ite_eq_left hc, ite_eq_left ⟨hc, hg⟩, mul_one]
        · rw [ite_eq_right hc, ite_eq_right fun h => hc h.1, mul_zero, zero_mul]
      · rw [ite_eq_right hg, Matrix.zero_apply]
        exact (Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hg h.2).symm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_eq_single (fam c) fun g hg => ite_eq_right fun h => hg h.1.symm]
  exact if_congr ⟨fun h => h, fun h => h⟩ rfl rfl |>.trans (by simp only [true_and])

/-- The corner vectors of an algebraic basis are algebraic. -/
theorem cornerVecs_alg (hW : ∀ a b, W a b ∈ algNum) (x : α) (k : {c : α // Sc (fam c)}) :
    cornerVecs W fam Sc x k ∈ algNum :=
  star_mem_algNum (hW _ _)

/-- **The pairing of two families of corner vectors** is the pairing of the two bases at the corner coordinates. -/
theorem cornerVecs_pair {β G₂ : Type} [Fintype β] [DecidableEq β] (W₂ : Matrix β β ℂ) (fam₂ : β → G₂)
    (Sc₂ : G₂ → Prop) (C : Matrix α β ℂ) (k' : {c : α // Sc (fam c)}) (k : {c : β // Sc₂ (fam₂ c)}) :
    ((cornerVecs W fam Sc)ᴴ * C * (cornerVecs W₂ fam₂ Sc₂).map star) k' k = (W * C * W₂ᵀ) k'.1 k.1 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, cornerVecs, star_star, transpose_apply]

end Corners

section BasisGauge

variable {α σ : Type} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]

/-- **The gauge of a basis**: the unitary whose rows are the conjugated vectors of the basis `E`, numbered by `e`. -/
def basisGauge (E : Matrix α σ ℂ) (e : α ≃ σ) : Matrix α α ℂ := Matrix.of fun c x => star (E x (e c))

variable (E : Matrix α σ ℂ) (e : α ≃ σ)

/-- **A map in the gauge of a basis** is the map in the basis, renumbered. -/
theorem basisGauge_conj (M : Matrix α α ℂ) :
    basisGauge E e * M * (basisGauge E e)ᴴ = (Eᴴ * M * E).submatrix e e := by
  ext c' c
  simp only [basisGauge, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_star, submatrix_apply]

/-- **The gauge of an orthonormal basis is unitary.** -/
theorem basisGauge_unitary (h1 : Eᴴ * E = 1) (h2 : E * Eᴴ = 1) :
    (basisGauge E e)ᴴ * basisGauge E e = 1 ∧ basisGauge E e * (basisGauge E e)ᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · ext x y
    have h := congrFun (congrFun h2 x) y
    simp only [Matrix.mul_apply, conjTranspose_apply, basisGauge, Matrix.of_apply, star_star] at h ⊢
    rw [← h]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · have h := basisGauge_conj E e 1
    rw [Matrix.mul_one] at h
    rw [h, Matrix.mul_one, h1, submatrix_one_equiv]

/-- **A pairing in the gauges of two bases** is the pairing of the bases, renumbered. -/
theorem basisGauge_pair {β σ' : Type} [Fintype β] [DecidableEq β] [Fintype σ'] [DecidableEq σ']
    (E' : Matrix β σ' ℂ) (e' : β ≃ σ') (C : Matrix α β ℂ) :
    basisGauge E e * C * (basisGauge E' e')ᵀ = (Eᴴ * C * E'.map star).submatrix e e' := by
  ext c' c
  simp only [basisGauge, Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.of_apply, Matrix.map_apply,
    submatrix_apply]

/-- The gauge of an algebraic basis is algebraic. -/
theorem basisGauge_alg (hE : ∀ x t, E x t ∈ algNum) (c x : α) : basisGauge E e c x ∈ algNum :=
  star_mem_algNum (hE _ _)

end BasisGauge

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
