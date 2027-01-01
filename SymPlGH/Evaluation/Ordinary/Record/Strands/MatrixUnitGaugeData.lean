module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupGauge
public import SymPlGH.Algebra.Super.Statements
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coherent matrix-unit gauge at the cut

Lemma 17.27 (a pure cup has entry $[c\in S][J(a)=\operatorname{rev}c]$), Section 17.

Let the blocks of the neutral algebra, all of one size `B`, act on the fibres of a letter at every pair of labels by
left and right matrix units (`MatrixUnitActs`): the left units multiply as matrix units, the right ones as matrix
units of the opposite algebra, both reversed by adjoints, each resolving the identity, the left ones commuting with
the right ones; on a letter read on its read projection they resolve the read projection instead (`MatrixUnitActsP`;
Lemma 17.27); `MatrixUnitAlg` asks their entries to be algebraic. A **coherent matrix-unit
gauge at the cut** (`CutGaugeM`) is an algebraic gauge of the letters in which:

* a coordinate of `A` is determined by a tag, a row index and a column index, and each row and each column index
  occurs together with the other two data of some coordinate; the tags are diagonal; the row index of the
  coordinates whose tag has its block on the left is moved by a left unit, and the column index of those whose
  tag has its block on the right by a right unit; the cup of `A` pairs a coordinate with the coordinate of the
  partner tag having the two indices swapped;
* a coordinate of a typed `X` is determined by a pair of blocks, a row index, a column index and a
  multiplicity number, and it is either live or not, the live ones spanning the read projection; on live
  coordinates, each row and each column index occurs together with the other data of a live coordinate; a left
  unit moves the row index of the live coordinates of its block on the left, and a right unit the column index
  of those of its block on the right; the cups of `X` and of its dual pair a coordinate with the coordinate
  having the blocks reversed, the indices swapped and the same multiplicity number, live with live;
* the cup of a line has the entry one.

`CutGaugeMStatement` states the existence of such a gauge when the tags of `A` are complete families of orthogonal
projections of rank at most `B * B` with algebraic entries, commuting with the units of `A` and lying under the block
units of their two blocks, carried by the cup of `A` to the transposed tags through an involution reversing the blocks;
the units on `A` are matrix units and those on the typed `X` and its dual matrix units resolving their read projections,
with algebraic entries; the cups are unitary with
algebraic entries, the caps their adjoints, and the cup of `A`, `X` or its dual carries the left (right) units of its
first leg to the transposed right (left) units of its second; the typed `X` has at most `K` coordinates at a pair of
labels and a line at most one.

A **graded** coherent matrix-unit gauge (`CutGaugeMPar`; Section 17) carries, for a grading `par` of the fibres of the
letters and parities `upar` of the matrix indices, the parity law of every letter in the gauge: the parity operator is
diagonal, on `A` of the parity of the row index plus that of the column index plus a parity `τA` of the corner of the
tag at the pair of labels, equal at partner tags and reversed labels; on the typed `X` and its dual of the parity of
the row index plus that of the column index plus a parity `multPar` of the key of the coordinate on the multiplicity
strand (`keyX`: the labels and blocks in the order of the upward `X` with the multiplicity number); on a line the
parity of its coordinate. `CutGaugeMParStatement` states its existence when, in addition, the tags of `A` and the read
projections are even, the units graded and the cups even.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix BigOperators

section Units

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)

/-- **Matrix units of the blocks acting on the fibres of a letter** at every pair of labels Section 17: the left
units multiply as matrix units and the right ones as matrix units of the opposite algebra, both reversed by adjoints,
each resolving the identity, the left ones commuting with the right ones. -/
structure MatrixUnitActs (y : L) : Prop where
  mulL : ∀ l m i p q i' p' q', ML y i p q l m * ML y i' p' q' l m = if i = i' ∧ q = p' then ML y i p q' l m else 0
  mulR : ∀ l m i p q i' p' q', MR y i p q l m * MR y i' p' q' l m = if i = i' ∧ q' = p then MR y i p' q l m else 0
  adjL : ∀ l m i p q, (ML y i p q l m)ᴴ = ML y i q p l m
  adjR : ∀ l m i p q, (MR y i p q l m)ᴴ = MR y i q p l m
  sumL : ∀ l m, ∑ i, ∑ p, ML y i p p l m = 1
  sumR : ∀ l m, ∑ i, ∑ p, MR y i p p l m = 1
  commLR : ∀ l m i p q i' p' q', ML y i p q l m * MR y i' p' q' l m = MR y i' p' q' l m * ML y i p q l m

/-- **Matrix units of the blocks acting on the fibres of a letter read on a projection** at every pair of labels
Lemma 17.27: the laws of `MatrixUnitActs`, the left and the right units resolving the projection `Pr`. -/
structure MatrixUnitActsP (y : L) (Pr : ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ) :
    Prop where
  mulL : ∀ l m i p q i' p' q', ML y i p q l m * ML y i' p' q' l m = if i = i' ∧ q = p' then ML y i p q' l m else 0
  mulR : ∀ l m i p q i' p' q', MR y i p q l m * MR y i' p' q' l m = if i = i' ∧ q' = p then MR y i p' q l m else 0
  adjL : ∀ l m i p q, (ML y i p q l m)ᴴ = ML y i q p l m
  adjR : ∀ l m i p q, (MR y i p q l m)ᴴ = MR y i q p l m
  sumL : ∀ l m, ∑ i, ∑ p, ML y i p p l m = Pr l m
  sumR : ∀ l m, ∑ i, ∑ p, MR y i p p l m = Pr l m
  commLR : ∀ l m i p q i' p' q', ML y i p q l m * MR y i' p' q' l m = MR y i' p' q' l m * ML y i p q l m

/-- Matrix units resolving the identity resolve the identity as a projection. -/
theorem MatrixUnitActs.toP {y : L} (h : MatrixUnitActs ML MR y) : MatrixUnitActsP ML MR y (fun _ _ => 1) :=
  ⟨h.mulL, h.mulR, h.adjL, h.adjR, h.sumL, h.sumR, h.commLR⟩

namespace MatrixUnitActsP

variable {ML MR} {y : L} {Pr : ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  (h : MatrixUnitActsP ML MR y Pr)
include h

/-- The support projection is absorbed on the left of each left unit. -/
theorem P_mulL (l m : J₀) (i : Blk) (p q : Fin B) : Pr l m * ML y i p q l m = ML y i p q l m := by
  rw [← h.sumL l m, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Finset.sum_mul, Finset.sum_eq_single p]
    · rw [h.mulL, ite_eq_left ⟨rfl, rfl⟩]
    · intro p' _ hp
      rw [h.mulL, ite_eq_right fun h' => hp h'.2]
    · simp
  · intro i' _ hi
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [h.mulL, ite_eq_right fun h' => hi h'.1]
  · simp

/-- The support projection is absorbed on the right of each left unit. -/
theorem mulL_P (l m : J₀) (i : Blk) (p q : Fin B) : ML y i p q l m * Pr l m = ML y i p q l m := by
  rw [← h.sumL l m, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, Finset.sum_eq_single q]
    · rw [h.mulL, ite_eq_left ⟨rfl, rfl⟩]
    · intro q' _ hq
      rw [h.mulL, ite_eq_right fun h' => hq h'.2.symm]
    · simp
  · intro i' _ hi
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [h.mulL, ite_eq_right fun h' => hi h'.1.symm]
  · simp

/-- The support projection is absorbed on the left of each right unit. -/
theorem P_mulR (l m : J₀) (i : Blk) (p q : Fin B) : Pr l m * MR y i p q l m = MR y i p q l m := by
  rw [← h.sumR l m, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Finset.sum_mul, Finset.sum_eq_single q]
    · rw [h.mulR, ite_eq_left ⟨rfl, rfl⟩]
    · intro q' _ hq
      rw [h.mulR, ite_eq_right fun h' => hq h'.2.symm]
    · simp
  · intro i' _ hi
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [h.mulR, ite_eq_right fun h' => hi h'.1]
  · simp

/-- The support projection is absorbed on the right of each right unit. -/
theorem mulR_P (l m : J₀) (i : Blk) (p q : Fin B) : MR y i p q l m * Pr l m = MR y i p q l m := by
  rw [← h.sumR l m, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, Finset.sum_eq_single p]
    · rw [h.mulR, ite_eq_left ⟨rfl, rfl⟩]
    · intro p' _ hp
      rw [h.mulR, ite_eq_right fun h' => hp h'.2]
    · simp
  · intro i' _ hi
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [h.mulR, ite_eq_right fun h' => hi h'.1.symm]
  · simp

/-- The projection resolved by matrix units is idempotent. -/
theorem P_idem (l m : J₀) : Pr l m * Pr l m = Pr l m := by
  calc Pr l m * Pr l m = Pr l m * ∑ i, ∑ p, ML y i p p l m := by rw [h.sumL l m]
    _ = ∑ i, ∑ p, Pr l m * ML y i p p l m := by simp only [Matrix.mul_sum]
    _ = ∑ i, ∑ p, ML y i p p l m := by simp only [h.P_mulL l m]
    _ = Pr l m := h.sumL l m

/-- The projection resolved by matrix units is self-adjoint. -/
theorem P_herm (l m : J₀) : (Pr l m)ᴴ = Pr l m := by
  rw [← h.sumL l m, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun p _ => h.adjL l m i p p

end MatrixUnitActsP

/-- **A bend carrying the left units of one letter to the transposed right units of another carries the read
projection of the first to the transposed read projection of the second** (Lemma 17.27), when the units of the two
letters resolve their read projections. -/
theorem MatrixUnitActsP.bend_readProj {y y' : L}
    {Pr : ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {Pr' : ∀ l m : J₀, Matrix (R.Idx (.letter y') l m) (R.Idx (.letter y') l m) ℂ} (h : MatrixUnitActsP ML MR y Pr)
    (h' : MatrixUnitActsP ML MR y' Pr') (c : ∀ l m : J₀, Matrix (R.Idx (.letter y') l m) (R.Idx (.letter y) m l) ℂ)
    (hc : ∀ i p q (l m : J₀), ML y' i p q l m * c l m = c l m * (MR y i p q m l)ᵀ) (l m : J₀) :
    Pr' l m * c l m = c l m * (Pr m l)ᵀ := by
  rw [← h'.sumL l m, ← h.sumR m l, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun p _ => hc i p p l m

/-- **The matrix units on a letter have algebraic entries.** -/
structure MatrixUnitAlg (y : L) : Prop where
  algL : ∀ l m i p q a b, ML y i p q l m a b ∈ algNum
  algR : ∀ l m i p q a b, MR y i p q l m a b ∈ algNum

end Units

/-- The compiled letters the blocks of the neutral algebra act on: `A` and the typed `X` and its dual. -/
def ActsOn {N : ℕ} (x : CompiledLetter N) : Prop := x = .even ∨ ∃ o, x = .odd o

section Gauge

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {G' : Type} [Fintype G'] [DecidableEq G']
  (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (ιg : G' → G') (blkOf : G' → Blk × Blk) {K : ℕ}

open scoped Notation.LA_strands

/-- The palette letter of the typed `X` or, at `true`, of its dual. -/
abbrev letterX (b : Bool) : Option ι := someL σ' (ρ.letter (.odd b))

variable (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
  (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)

/-- **A coherent matrix-unit gauge at the cut** Section 17 with the gauge `V` of the letters, the tags `famA`,
rows `rowA` and columns `colA` of the coordinates of `A`, the blocks `blkX`, rows `rowX`, columns `colX`,
multiplicity numbers `multX` and liveness `liveX` of the coordinates of the typed `X` and its dual, the live
coordinates spanning the read projections `PX` (Lemma 17.27), and the partner
bijection `πX` of the coordinates of `X` with those of its dual. -/
structure CutGaugeM (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l) :
    Prop where
  unitary : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1
  alg : ∀ y l m i j, V y l m i j ∈ algNum
  diag_a : ∀ g l m, V LA l m * TA g l m * (V LA l m)ᴴ = diagonal fun c => if famA l m c = g then 1 else 0
  injA : ∀ l m c c', famA l m c = famA l m c' → rowA l m c = rowA l m c' → colA l m c = colA l m c' → c = c'
  rowsA : ∀ l m c r, ∃ c', famA l m c' = famA l m c ∧ rowA l m c' = r ∧ colA l m c' = colA l m c
  colsA : ∀ l m c q, ∃ c', famA l m c' = famA l m c ∧ rowA l m c' = rowA l m c ∧ colA l m c' = q
  leftA : ∀ i r s l m, V LA l m * ML LA i r s l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if (blkOf (famA l m c)).1 = i ∧ rowA l m c = s ∧ famA l m c' = famA l m c ∧ rowA l m c' = r ∧
      colA l m c' = colA l m c then 1 else 0
  rightA : ∀ i r s l m, V LA l m * MR LA i r s l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if (blkOf (famA l m c)).2 = i ∧ colA l m c = r ∧ famA l m c' = famA l m c ∧ rowA l m c' = rowA l m c ∧
      colA l m c' = s then 1 else 0
  cupA : ∀ l m c' c, (V LA l m * cupKBA ρ P.fibre σ' LB l m * (V LA m l)ᵀ) c' c =
    if famA l m c' = ιg (famA m l c) ∧ rowA l m c' = colA m l c ∧ colA l m c' = rowA m l c then 1 else 0
  partnerA : ∀ l m c, ∃ c', famA l m c' = ιg (famA m l c) ∧ rowA l m c' = colA m l c ∧ colA l m c' = rowA m l c
  injX : ∀ b l m c c', blkX b l m c = blkX b l m c' → rowX b l m c = rowX b l m c' → colX b l m c = colX b l m c' →
    multX b l m c = multX b l m c' → c = c'
  rowsX : ∀ b l m c r, liveX b l m c = true → ∃ c', liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧
    rowX b l m c' = r ∧ colX b l m c' = colX b l m c ∧ multX b l m c' = multX b l m c
  colsX : ∀ b l m c q, liveX b l m c = true → ∃ c', liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧
    rowX b l m c' = rowX b l m c ∧ colX b l m c' = q ∧ multX b l m c' = multX b l m c
  leftX : ∀ b i r s l m, V (letterX ρ σ' b) l m * ML (letterX ρ σ' b) i r s l m * (V (letterX ρ σ' b) l m)ᴴ =
    Matrix.of fun c' c =>
    if liveX b l m c = true ∧ (blkX b l m c).1 = i ∧ rowX b l m c = s ∧ liveX b l m c' = true ∧
      blkX b l m c' = blkX b l m c ∧ rowX b l m c' = r ∧ colX b l m c' = colX b l m c ∧
      multX b l m c' = multX b l m c then 1 else 0
  rightX : ∀ b i r s l m, V (letterX ρ σ' b) l m * MR (letterX ρ σ' b) i r s l m * (V (letterX ρ σ' b) l m)ᴴ =
    Matrix.of fun c' c =>
    if liveX b l m c = true ∧ (blkX b l m c).2 = i ∧ colX b l m c = r ∧ liveX b l m c' = true ∧
      blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧ colX b l m c' = s ∧
      multX b l m c' = multX b l m c then 1 else 0
  projX : ∀ b l m, V (letterX ρ σ' b) l m * PX b l m * (V (letterX ρ σ' b) l m)ᴴ =
    Matrix.diagonal fun c => if liveX b l m c = true then 1 else 0
  partnerX : ∀ l m c, blkX false m l (πX l m c) = (blkX true l m c).swap ∧
    rowX false m l (πX l m c) = colX true l m c ∧ colX false m l (πX l m c) = rowX true l m c ∧
    multX false m l (πX l m c) = multX true l m c
  livePartnerX : ∀ l m c, liveX false m l (πX l m c) = liveX true l m c
  cupX1 : ∀ l m, V (letterX ρ σ' false) m l * cupKBX1 ρ P.fibre σ' LB m l * (V (letterX ρ σ' true) l m)ᵀ =
    (matchMat (πX l m).symm)ᵀ
  cupX0 : ∀ l m, V (letterX ρ σ' true) l m * cupKBX0 ρ P.fibre σ' LB l m * (V (letterX ρ σ' false) m l)ᵀ =
    matchMat (πX l m).symm
  lines : ∀ (r : Fin N) (o : Bool) (l m : J₀) j' j, (V (someL σ' (ρ.letter (.line (-r) (!o)))) l m *
    cupKBL ρ P.fibre σ' LB r o l m * (V (someL σ' (ρ.letter (.line r o))) m l)ᵀ) j' j = 1

/-- **The existence of a coherent matrix-unit gauge at the cut** (Lemma 17.27; the statement): the hypotheses of
`exists_cutGauge` with the tags of `A` of rank at most `B * B`, commuting with the units of `A` and lying under the
block units of their two blocks, the involution of the tags reversing the blocks; matrix units on `A`, and on `X` and
its dual matrix units resolving their read projections `PX`; the cups carrying the units of their first leg to the
transposed units of their second; at most `K` coordinates of the typed `X` at a pair of labels. -/
def CutGaugeMStatement [NeZero B] [Nonempty Blk] : Prop :=
  Function.Injective σ' →
  (∀ g l m, (TA g l m)ᴴ = TA g l m) → (∀ g l m, TA g l m * TA g l m = TA g l m) →
  (∀ g h l m, g ≠ h → TA g l m * TA h l m = 0) → (∀ l m, ∑ g, TA g l m = 1) →
  (∀ g l m, (TA g l m).rank ≤ B * B) → (∀ g l m i j, TA g l m i j ∈ algNum) →
  (∀ g l m i p q, TA g l m * ML LA i p q l m = ML LA i p q l m * TA g l m ∧
    TA g l m * MR LA i p q l m = MR LA i p q l m * TA g l m) →
  (∀ g l m, TA g l m * (∑ p, ML LA (blkOf g).1 p p l m) = TA g l m ∧
    TA g l m * (∑ q, MR LA (blkOf g).2 q q l m) = TA g l m) →
  Function.Involutive ιg → (∀ g, blkOf (ιg g) = (blkOf g).swap) →
  MatrixUnitActs ML MR LA → (∀ b, MatrixUnitActsP ML MR (letterX ρ σ' b) (PX b)) →
  (∀ x : CompiledLetter N, ActsOn x → MatrixUnitAlg ML MR (someL σ' (ρ.letter x))) →
  (∀ x l m, (cupKB ρ P.fibre σ' LB x l m)ᴴ * cupKB ρ P.fibre σ' LB x l m = 1 ∧
    cupKB ρ P.fibre σ' LB x l m * (cupKB ρ P.fibre σ' LB x l m)ᴴ = 1) →
  (∀ x l m, capKB ρ P.fibre σ' LB x m l = (cupKB ρ P.fibre σ' LB x l m)ᴴ) →
  (∀ g l m, TA g l m * cupKBA ρ P.fibre σ' LB l m = cupKBA ρ P.fibre σ' LB l m * (TA (ιg g) m l)ᵀ) →
  (∀ x l m i j, cupKB ρ P.fibre σ' LB x l m i j ∈ algNum) →
  (∀ x : CompiledLetter N, ActsOn x → ∀ i p q l m,
    ML (someL σ' (ρ.letter (CompiledLetter.dualL x))) i p q l m * cupKB ρ P.fibre σ' LB x l m =
        cupKB ρ P.fibre σ' LB x l m * (MR (someL σ' (ρ.letter x)) i p q m l)ᵀ ∧
      MR (someL σ' (ρ.letter (CompiledLetter.dualL x))) i p q l m * cupKB ρ P.fibre σ' LB x l m =
        cupKB ρ P.fibre σ' LB x l m * (ML (someL σ' (ρ.letter x)) i p q m l)ᵀ) →
  (∀ (b : Bool) (l m : J₀), Fintype.card (R.Idx (.letter (letterX ρ σ' b)) l m) ≤ K) →
  (∀ (ℓ : LineLetter N) (a c : J₀),
    Fintype.card (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) a c) ≤ 1) →
  ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃
      R.Idx (.letter (letterX ρ σ' false)) m l),
    CutGaugeM ρ P σ' LB ML MR TA ιg blkOf PX V famA rowA colA blkX rowX colX multX liveX πX

/-- **The key of a coordinate of the typed `X` or its dual on the multiplicity strand** (Lemma 17.27): its labels and
blocks in the order of the upward `X`, with its multiplicity number. -/
def keyX (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K) (b : Bool) (l m : J₀)
    (c : R.Idx (.letter (letterX ρ σ' b)) l m) : J₀ × J₀ × (Blk × Blk) × Fin K :=
  if b then (m, l, (blkX b l m c).swap, multX b l m c) else (l, m, blkX b l m c, multX b l m c)

/-- **A graded coherent matrix-unit gauge at the cut** (Section 17): for the grading `par` of the fibres of the
letters and the parities `upar` of the matrix indices at every block, the parity operator of every letter is diagonal
in the gauge; on `A` of the parity of the row index plus that of the column index, each at its block, plus the parity
`τA` of the corner of the tag, equal at partner tags and reversed labels; on the typed `X` and its dual of the parity
of the row index plus that of the column index, each at its block, plus the parity `multPar` of the key of the
coordinate (`keyX`); on a line of the parity of its coordinate. -/
structure CutGaugeMPar (par : ∀ (y : Option ι) (l m : J₀), R.Idx (.letter y) l m → ZMod 2)
    (upar : Blk → Fin B → ZMod 2)
    (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (τA : J₀ → J₀ → G' → ZMod 2) (multPar : J₀ × J₀ × (Blk × Blk) × Fin K → ZMod 2) : Prop where
  gradA : ∀ l m, V LA l m * gradingOp (par LA l m) * (V LA l m)ᴴ =
    gradingOp fun c => upar (blkOf (famA l m c)).1 (rowA l m c) + upar (blkOf (famA l m c)).2 (colA l m c) +
      τA l m (famA l m c)
  partnerA : ∀ l m g, τA m l (ιg g) = τA l m g
  gradX : ∀ b l m, V (letterX ρ σ' b) l m * gradingOp (par (letterX ρ σ' b) l m) * (V (letterX ρ σ' b) l m)ᴴ =
    gradingOp fun c => upar (blkX b l m c).1 (rowX b l m c) + upar (blkX b l m c).2 (colX b l m c) +
      multPar (keyX ρ σ' blkX multX b l m c)
  gradLine : ∀ (ℓ : LineLetter N) (l m : J₀),
    V (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ))) l m *
        gradingOp (par (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ))) l m) *
        (V (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ))) l m)ᴴ =
      gradingOp (par (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ))) l m)

/-- **The existence of a graded coherent matrix-unit gauge at the cut** (Lemma 17.27; the statement): the
hypotheses of `CutGaugeMStatement`, and for the grading `par` of the fibres and the parities `upar` of the matrix
indices the tags of `A` even, the units on `A`, the typed `X` and its dual graded (the unit `E_pq` homogeneous of the
degree `upar i p + upar i q` at its block `i`), the read projections even and the cups even. -/
def CutGaugeMParStatement [NeZero B] [Nonempty Blk] (par : ∀ (y : Option ι) (l m : J₀), R.Idx (.letter y) l m → ZMod 2)
    (upar : Blk → Fin B → ZMod 2) : Prop :=
  Function.Injective σ' →
  (∀ g l m, (TA g l m)ᴴ = TA g l m) → (∀ g l m, TA g l m * TA g l m = TA g l m) →
  (∀ g h l m, g ≠ h → TA g l m * TA h l m = 0) → (∀ l m, ∑ g, TA g l m = 1) →
  (∀ g l m, (TA g l m).rank ≤ B * B) → (∀ g l m i j, TA g l m i j ∈ algNum) →
  (∀ g l m i p q, TA g l m * ML LA i p q l m = ML LA i p q l m * TA g l m ∧
    TA g l m * MR LA i p q l m = MR LA i p q l m * TA g l m) →
  (∀ g l m, TA g l m * (∑ p, ML LA (blkOf g).1 p p l m) = TA g l m ∧
    TA g l m * (∑ q, MR LA (blkOf g).2 q q l m) = TA g l m) →
  Function.Involutive ιg → (∀ g, blkOf (ιg g) = (blkOf g).swap) →
  MatrixUnitActs ML MR LA → (∀ b, MatrixUnitActsP ML MR (letterX ρ σ' b) (PX b)) →
  (∀ x : CompiledLetter N, ActsOn x → MatrixUnitAlg ML MR (someL σ' (ρ.letter x))) →
  (∀ x l m, (cupKB ρ P.fibre σ' LB x l m)ᴴ * cupKB ρ P.fibre σ' LB x l m = 1 ∧
    cupKB ρ P.fibre σ' LB x l m * (cupKB ρ P.fibre σ' LB x l m)ᴴ = 1) →
  (∀ x l m, capKB ρ P.fibre σ' LB x m l = (cupKB ρ P.fibre σ' LB x l m)ᴴ) →
  (∀ g l m, TA g l m * cupKBA ρ P.fibre σ' LB l m = cupKBA ρ P.fibre σ' LB l m * (TA (ιg g) m l)ᵀ) →
  (∀ x l m i j, cupKB ρ P.fibre σ' LB x l m i j ∈ algNum) →
  (∀ x : CompiledLetter N, ActsOn x → ∀ i p q l m,
    ML (someL σ' (ρ.letter (CompiledLetter.dualL x))) i p q l m * cupKB ρ P.fibre σ' LB x l m =
        cupKB ρ P.fibre σ' LB x l m * (MR (someL σ' (ρ.letter x)) i p q m l)ᵀ ∧
      MR (someL σ' (ρ.letter (CompiledLetter.dualL x))) i p q l m * cupKB ρ P.fibre σ' LB x l m =
        cupKB ρ P.fibre σ' LB x l m * (ML (someL σ' (ρ.letter x)) i p q m l)ᵀ) →
  (∀ (b : Bool) (l m : J₀), Fintype.card (R.Idx (.letter (letterX ρ σ' b)) l m) ≤ K) →
  (∀ (ℓ : LineLetter N) (a c : J₀),
    Fintype.card (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) a c) ≤ 1) →
  (∀ g l m, TA g l m * gradingOp (par LA l m) = gradingOp (par LA l m) * TA g l m) →
  (∀ x : CompiledLetter N, ActsOn x → ∀ i p q l m,
    gradingOp (par (someL σ' (ρ.letter x)) l m) * ML (someL σ' (ρ.letter x)) i p q l m *
        gradingOp (par (someL σ' (ρ.letter x)) l m) =
          sgn (upar i p + upar i q) • ML (someL σ' (ρ.letter x)) i p q l m ∧
      gradingOp (par (someL σ' (ρ.letter x)) l m) * MR (someL σ' (ρ.letter x)) i p q l m *
        gradingOp (par (someL σ' (ρ.letter x)) l m) =
          sgn (upar i p + upar i q) • MR (someL σ' (ρ.letter x)) i p q l m) →
  (∀ b l m, PX b l m * gradingOp (par (letterX ρ σ' b) l m) = gradingOp (par (letterX ρ σ' b) l m) * PX b l m) →
  (∀ x l m, gradingOp (par (someL σ' (ρ.letter (CompiledLetter.dualL x))) l m) * cupKB ρ P.fibre σ' LB x l m *
    gradingOp (par (someL σ' (ρ.letter x)) m l) = cupKB ρ P.fibre σ' LB x l m) →
  ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃
      R.Idx (.letter (letterX ρ σ' false)) m l)
    (τA : J₀ → J₀ → G' → ZMod 2) (multPar : J₀ × J₀ × (Blk × Blk) × Fin K → ZMod 2),
    CutGaugeM ρ P σ' LB ML MR TA ιg blkOf PX V famA rowA colA blkX rowX colX multX liveX πX ∧
      CutGaugeMPar ρ σ' ιg blkOf par upar V famA rowA colA blkX rowX colX multX τA multPar

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
