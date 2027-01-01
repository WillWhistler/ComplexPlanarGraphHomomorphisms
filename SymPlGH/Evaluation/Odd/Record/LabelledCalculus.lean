module

public import SymPlGH.Evaluation.Odd.Record.NodeFactor
public import SymPlGH.Evaluation.Odd.Record.TermTest

/-!
# The record terms through a calculus of labelled maps

Section 13 (the slot readings of a list `g` on the reference edge and the readers
are placed gadgets whose anchors carry the labels), Section 12. The terms of the
record are labelled maps (`Expr.term`): their labels are read on anchors of one placed gadget, so
the predicate of realized maps applies to labelled maps as a whole (`LabelledCalculus.Holds`).
Labels have a syntactic shape (`LabShape`: none, a slot permutation, a reader slot, pairs), and the
labels of an expression have the shape `Expr.labelShape`. The predicate is closed under products
of labelled maps (the label shapes pair), under tensor products of a labelled map with the identity
of a word on its right and with an unlabelled map on its left (on code legs, the legs of a labelled
map cross only the letters of words), under the rearrangements of the factors of a label shape
(`LabShape.Rearr`: symmetry, associator, unit laws; on code legs these are crossings of blocks of
legs), and it contains the identities and the associators. The labelled generators are the resolutions `Π_g`
(labelled by the slot permutations) and the readers (labelled by the slots); the unit, the product,
the passages, the coupons and the concatenation of words carry no labels.

* `LabelledCalculus.holds_atUnit`, `holds_leftExtend`, `holds_compNode`, `holds_tensorConj`,
  `holds_tensorNode`, `holds_completion`: the node rules on labelled maps (`NodeFactor`).
* `LabelledCalculus.toTermGadgets`: the gadgets of the record terms, with the root reading of a
  closed labelled map as input; hence `TermGadgets.blockRecord_mem`.

The labels may be realized as anchors of one placed gadget read at the slot images of the frame,
or as free classical code legs of one diagram; in both readings a labelled map that holds is one
diagram, and the root input says that its closed reading at a label tuple is the reading of one
member of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker BigOperators

/-- The shapes of the coordinates of the reference tree: the reference, a word of letters, and
products. -/
inductive Shape (n : ℕ) : Type
  | ref : Shape n
  | word : List (Fin n) → Shape n
  | prod : Shape n → Shape n → Shape n

namespace Shape

variable {n : ℕ} (Λ : Type) [Fintype Λ] [DecidableEq Λ] (dim : Fin n → ℕ)

/-- The coordinates of a shape. -/
@[reducible] def Idx : Shape n → Type
  | ref => Λ
  | word w => WordIdx dim w
  | prod s t => Idx s × Idx t

/-- The coordinates of a shape are finite. -/
@[instance_reducible]
def idxFintype : ∀ s : Shape n, Fintype (Idx Λ dim s)
  | ref => inferInstanceAs (Fintype Λ)
  | word w => inferInstanceAs (Fintype (WordIdx dim w))
  | prod s t => @instFintypeProd _ _ (idxFintype s) (idxFintype t)

/-- The coordinates of a shape have decidable equality. -/
@[instance_reducible]
def idxDecEq : ∀ s : Shape n, DecidableEq (Idx Λ dim s)
  | ref => inferInstanceAs (DecidableEq Λ)
  | word w => inferInstanceAs (DecidableEq (WordIdx dim w))
  | prod s t => @instDecidableEqProd _ _ (idxDecEq s) (idxDecEq t)

instance (s : Shape n) : Fintype (Idx Λ dim s) := idxFintype Λ dim s

instance (s : Shape n) : DecidableEq (Idx Λ dim s) := idxDecEq Λ dim s

end Shape

open Shape

variable {𝕜 : Type} [CommRing 𝕜] {n : ℕ}

/-- Reindexing the rows of a matrix by an equivalence is left multiplication by the reindexed identity. -/
theorem submatrix_rows_eq {R R' K : Type} [Fintype R] [DecidableEq R] [DecidableEq R']
    (M : Matrix R K 𝕜) (e : R' ≃ R) :
    M.submatrix e id = (1 : Matrix R R 𝕜).submatrix e id * M := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Reindexing the rows of a matrix by an equivalence is left multiplication by the identity reindexed by the inverse.
-/
theorem submatrix_rows_eq' {R R' K : Type} [Fintype R] [DecidableEq R] [DecidableEq R']
    (M : Matrix R K 𝕜) (e : R' ≃ R) :
    M.submatrix e id = (1 : Matrix R' R' 𝕜).submatrix id e.symm * M := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.eq_symm_apply]

/-- Reindexing the columns of a matrix by an equivalence is right multiplication by the reindexed identity. -/
theorem submatrix_cols_eq {R K K' : Type} [Fintype K] [DecidableEq K] [DecidableEq K']
    (M : Matrix R K 𝕜) (e : K' ≃ K) :
    M.submatrix id e = M * (1 : Matrix K K 𝕜).submatrix id e := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Reindexing the columns of a matrix by an equivalence is right multiplication by the identity reindexed by the
inverse. -/
theorem submatrix_cols_eq' {R K K' : Type} [Fintype K] [DecidableEq K] [DecidableEq K']
    (M : Matrix R K 𝕜) (e : K' ≃ K) :
    M.submatrix id e = M * (1 : Matrix K' K' 𝕜).submatrix e.symm id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

/-- Reindexing a matrix along two maps is the product of the reindexed identities with the matrix. -/
theorem submatrix_eq_mul {R R' K K' : Type} [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
    (M : Matrix R K 𝕜) (e₁ : R' → R) (e₂ : K' → K) :
    M.submatrix e₁ e₂ = (1 : Matrix R R 𝕜).submatrix e₁ id * M * (1 : Matrix K K 𝕜).submatrix id e₂ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- **Syntactic shapes of labels**: no label, a slot permutation, a slot of a reader of a letter,
and pairs. -/
inductive LabShape (n : ℕ) : Type
  | unit : LabShape n
  | perm : LabShape n
  | reader : Fin n → LabShape n
  | prod : LabShape n → LabShape n → LabShape n

namespace LabShape

variable (G : Type) (readers : Fin n → ℕ)

/-- The labels of a shape. -/
@[reducible] def Idx : LabShape n → Type
  | unit => Unit
  | perm => G
  | reader a => Fin (readers a)
  | prod a b => Idx a × Idx b

/-- **Rearrangements of the factors of a label shape**: the symmetry, the associator and the unit
laws, closed under products, composition and inverses. -/
inductive Rearr : LabShape n → LabShape n → Type
  | refl (a : LabShape n) : Rearr a a
  | comm (a b : LabShape n) : Rearr (.prod a b) (.prod b a)
  | assoc (a b c : LabShape n) : Rearr (.prod (.prod a b) c) (.prod a (.prod b c))
  | unitL (a : LabShape n) : Rearr (.prod .unit a) a
  | unitR (a : LabShape n) : Rearr (.prod a .unit) a
  | congr {a a' b b' : LabShape n} : Rearr a a' → Rearr b b' → Rearr (.prod a b) (.prod a' b')
  | trans {a b c : LabShape n} : Rearr a b → Rearr b c → Rearr a c
  | symm {a b : LabShape n} : Rearr a b → Rearr b a

variable {G readers}

/-- The bijection of labels of a rearrangement. -/
def Rearr.equiv : {a b : LabShape n} → Rearr a b → (Idx G readers a ≃ Idx G readers b)
  | _, _, .refl _ => Equiv.refl _
  | _, _, .comm _ _ => Equiv.prodComm _ _
  | _, _, .assoc _ _ _ => Equiv.prodAssoc _ _ _
  | _, _, .unitL _ => Equiv.punitProd _
  | _, _, .unitR _ => Equiv.prodPUnit _
  | _, _, .congr r r' => Equiv.prodCongr (Rearr.equiv r) (Rearr.equiv r')
  | _, _, .trans r r' => (Rearr.equiv r).trans (Rearr.equiv r')
  | _, _, .symm r => (Rearr.equiv r).symm

end LabShape

open LabShape

/-- **A calculus of labelled node maps.** -/
structure LabelledCalculus (𝕜 : Type) [CommRing 𝕜] (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (dim : Fin n → ℕ) (G : Type) (readers : Fin n → ℕ) where
  Holds : ∀ {σ : LabShape n} {s t : Shape n},
    (LabShape.Idx G readers σ → Matrix (Idx Λ dim t) (Idx Λ dim s) 𝕜) → Prop
  one : ∀ {s : Shape n}, Holds (σ := .unit) (s := s) (t := s) fun _ => 1
  mul : ∀ {σ σ' : LabShape n} {s t r : Shape n}
    {M : LabShape.Idx G readers σ → Matrix (Idx Λ dim r) (Idx Λ dim t) 𝕜}
    {N : LabShape.Idx G readers σ' → Matrix (Idx Λ dim t) (Idx Λ dim s) 𝕜},
    Holds M → Holds N → Holds (σ := .prod σ σ') fun ℓ => M ℓ.1 * N ℓ.2
  kron_one : ∀ {σ : LabShape n} {s t : Shape n} {w : List (Fin n)}
    {M : LabShape.Idx G readers σ → Matrix (Idx Λ dim t) (Idx Λ dim s) 𝕜},
    Holds M → Holds (σ := σ) (s := .prod s (.word w)) (t := .prod t (.word w))
      fun ℓ => M ℓ ⊗ₖ (1 : Matrix (Idx Λ dim (.word w)) (Idx Λ dim (.word w)) 𝕜)
  const_kron : ∀ {σ : LabShape n} {s t s' t' : Shape n} {M : Matrix (Idx Λ dim t) (Idx Λ dim s) 𝕜}
    {N : LabShape.Idx G readers σ → Matrix (Idx Λ dim t') (Idx Λ dim s') 𝕜},
    Holds (σ := .unit) (fun _ => M) → Holds N →
      Holds (σ := σ) (s := .prod s s') (t := .prod t t') fun ℓ => M ⊗ₖ N ℓ
  relabel : ∀ {σ σ' : LabShape n} {s t : Shape n}
    {M : LabShape.Idx G readers σ → Matrix (Idx Λ dim t) (Idx Λ dim s) 𝕜} (r : Rearr σ' σ),
    Holds M → Holds (σ := σ') (M ∘ LabShape.Rearr.equiv (G := G) (readers := readers) r)
  assoc : ∀ {a b c : Shape n}, Holds (σ := .unit) (s := .prod a (.prod b c)) (t := .prod (.prod a b) c)
    fun _ => (1 : Matrix (Idx Λ dim (.prod (.prod a b) c)) (Idx Λ dim (.prod (.prod a b) c)) 𝕜).submatrix id
      (Equiv.prodAssoc (Idx Λ dim a) (Idx Λ dim b) (Idx Λ dim c)).symm
  assoc_symm : ∀ {a b c : Shape n}, Holds (σ := .unit) (s := .prod (.prod a b) c) (t := .prod a (.prod b c))
    fun _ => (1 : Matrix (Idx Λ dim (.prod (.prod a b) c)) (Idx Λ dim (.prod (.prod a b) c)) 𝕜).submatrix
      (Equiv.prodAssoc (Idx Λ dim a) (Idx Λ dim b) (Idx Λ dim c)).symm id

namespace LabelledCalculus

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {G : Type} {readers : Fin n → ℕ}
  (C : LabelledCalculus 𝕜 Λ dim G readers)

local notation "⟦" s "⟧" => Idx Λ dim s

local notation "⦃" σ "⦄" => LabShape.Idx G readers σ

variable {σ σ' : LabShape n}

/-- A labelled map times an unlabelled one. -/
theorem mul_const {s t r : Shape n} {M : ⦃σ⦄ → Matrix ⟦r⟧ ⟦t⟧ 𝕜} {N : Matrix ⟦t⟧ ⟦s⟧ 𝕜}
    (hM : C.Holds M) (hN : C.Holds (σ := .unit) fun _ => N) : C.Holds fun ℓ => M ℓ * N :=
  C.relabel (M := fun ℓ : ⦃.prod σ .unit⦄ => M ℓ.1 * N) (Rearr.unitR σ).symm (C.mul hM hN)

/-- An unlabelled map times a labelled one. -/
theorem const_mul {s t r : Shape n} {M : Matrix ⟦r⟧ ⟦t⟧ 𝕜} {N : ⦃σ⦄ → Matrix ⟦t⟧ ⟦s⟧ 𝕜}
    (hM : C.Holds (σ := .unit) fun _ => M) (hN : C.Holds N) : C.Holds fun ℓ => M * N ℓ :=
  C.relabel (M := fun ℓ : ⦃.prod .unit σ⦄ => M * N ℓ.2) (Rearr.unitL σ).symm (C.mul hM hN)

/-- Two unlabelled maps tensored. -/
theorem kron_const {s t s' t' : Shape n} {M : Matrix ⟦t⟧ ⟦s⟧ 𝕜} {N : Matrix ⟦t'⟧ ⟦s'⟧ 𝕜}
    (hM : C.Holds (σ := .unit) fun _ => M) (hN : C.Holds (σ := .unit) fun _ => N) :
    C.Holds (σ := .unit) (s := .prod s s') (t := .prod t t') fun _ => M ⊗ₖ N :=
  C.const_kron hM hN

/-- Reindexing the rows by the inverse associator. -/
theorem rows_assoc_symm {a b c s : Shape n} {M : ⦃σ⦄ → Matrix ⟦.prod (.prod a b) c⟧ ⟦s⟧ 𝕜}
    (h : C.Holds M) : C.Holds (s := s) (t := .prod a (.prod b c))
      fun ℓ => (M ℓ).submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id := by
  have e : (fun ℓ => (M ℓ).submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id) = fun ℓ =>
      (1 : Matrix ⟦.prod (.prod a b) c⟧ ⟦.prod (.prod a b) c⟧ 𝕜).submatrix
        (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id * M ℓ :=
    funext fun ℓ => submatrix_rows_eq (M ℓ) (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm
  rw [e]
  exact C.const_mul C.assoc_symm h

/-- Reindexing the rows by the associator. -/
theorem rows_assoc {a b c s : Shape n} {M : ⦃σ⦄ → Matrix ⟦.prod a (.prod b c)⟧ ⟦s⟧ 𝕜}
    (h : C.Holds M) : C.Holds (s := s) (t := .prod (.prod a b) c)
      fun ℓ => (M ℓ).submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧) id := by
  have e : (fun ℓ => (M ℓ).submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧) id) = fun ℓ =>
      (1 : Matrix ⟦.prod (.prod a b) c⟧ ⟦.prod (.prod a b) c⟧ 𝕜).submatrix id
        (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm * M ℓ :=
    funext fun ℓ => submatrix_rows_eq' (M ℓ) (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)
  rw [e]
  exact C.const_mul C.assoc h

/-- Reindexing the columns by the inverse associator. -/
theorem cols_assoc {a b c s : Shape n} {M : ⦃σ⦄ → Matrix ⟦s⟧ ⟦.prod (.prod a b) c⟧ 𝕜}
    (h : C.Holds M) : C.Holds (s := .prod a (.prod b c)) (t := s)
      fun ℓ => (M ℓ).submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm := by
  have e : (fun ℓ => (M ℓ).submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm) = fun ℓ =>
      M ℓ * (1 : Matrix ⟦.prod (.prod a b) c⟧ ⟦.prod (.prod a b) c⟧ 𝕜).submatrix id
        (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm :=
    funext fun ℓ => submatrix_cols_eq (M ℓ) (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm
  rw [e]
  exact C.mul_const h C.assoc

/-- Reindexing the columns by the associator. -/
theorem cols_assoc_symm {a b c s : Shape n} {M : ⦃σ⦄ → Matrix ⟦s⟧ ⟦.prod a (.prod b c)⟧ 𝕜}
    (h : C.Holds M) : C.Holds (s := .prod (.prod a b) c) (t := s)
      fun ℓ => (M ℓ).submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧) := by
  have e : (fun ℓ => (M ℓ).submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)) = fun ℓ =>
      M ℓ * (1 : Matrix ⟦.prod (.prod a b) c⟧ ⟦.prod (.prod a b) c⟧ 𝕜).submatrix
        (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id :=
    funext fun ℓ => submatrix_cols_eq' (M ℓ) (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)
  rw [e]
  exact C.mul_const h C.assoc_symm

variable {sV sW sY sY' : Shape n} {wV' : List (Fin n)}

/-- Placing a labelled map at the unit stays in the calculus when the left unit insertion does. -/
theorem holds_atUnit (A : RegAlgebra Λ 𝕜)
    (unit : C.Holds (σ := .unit) (s := .ref) (t := .prod .ref .ref) fun _ => insertUnitLeft A)
    {M : ⦃σ⦄ → Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ 𝕜} (h : C.Holds M) :
    C.Holds (s := .prod .ref sY) (t := .prod .ref sV) fun ℓ => atUnit A (M ℓ) := by
  have e : (fun ℓ => atUnit A (M ℓ)) = fun ℓ => M ℓ * (insertUnitLeft A ⊗ₖ (1 : Matrix ⟦sY⟧ ⟦sY⟧ 𝕜)) :=
    funext fun ℓ => atUnit_eq_mul A (M ℓ)
  rw [e]
  exact C.mul_const h (C.kron_const unit (C.one (s := sY)))

/-- Extending a labelled map on the left by the regular algebra stays in the calculus when its multiplication does. -/
theorem holds_leftExtend (A : RegAlgebra Λ 𝕜)
    (mul : C.Holds (σ := .unit) (s := .prod .ref .ref) (t := .ref) fun _ => A.mul)
    {M : ⦃σ⦄ → Matrix ⟦.prod .ref sV⟧ ⟦.prod .ref sY⟧ 𝕜} (h : C.Holds M) :
    C.Holds (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sV) fun ℓ => leftExtend A (M ℓ) := by
  have e : (fun ℓ => leftExtend A (M ℓ)) = fun ℓ => (A.mul ⊗ₖ (1 : Matrix ⟦sV⟧ ⟦sV⟧ 𝕜)) *
      (((1 : Matrix Λ Λ 𝕜) ⊗ₖ M ℓ).submatrix (Equiv.prodAssoc Λ Λ ⟦sV⟧) id).submatrix id
        (Equiv.prodAssoc Λ Λ ⟦sY⟧) := by
    funext ℓ
    rw [leftExtend_eq_mul, Matrix.submatrix_submatrix]
    rfl
  rw [e]
  refine C.const_mul (C.kron_const mul (C.one (s := sV))) ?_
  exact C.cols_assoc_symm (C.rows_assoc (C.const_kron (C.one (s := .ref)) h))

/-- The composition node of two labelled maps stays in the calculus when the left unit insertion does. -/
theorem holds_compNode (A : RegAlgebra Λ 𝕜)
    (unit : C.Holds (σ := .unit) (s := .ref) (t := .prod .ref .ref) fun _ => insertUnitLeft A)
    {Z : ⦃σ⦄ → Matrix ⟦.prod .ref sW⟧ ⟦.prod (.prod .ref .ref) sV⟧ 𝕜}
    {M : ⦃σ'⦄ → Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ 𝕜}
    (hZ : C.Holds Z) (hM : C.Holds M) :
    C.Holds (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sW)
      fun ℓ : ⦃.prod σ σ'⦄ => compNode A (Z ℓ.1) (M ℓ.2) := by
  have e : (fun ℓ : ⦃.prod σ σ'⦄ => compNode A (Z ℓ.1) (M ℓ.2)) = fun ℓ => Z ℓ.1 *
      (((1 : Matrix Λ Λ 𝕜) ⊗ₖ atUnit A (M ℓ.2)).submatrix (Equiv.prodAssoc Λ Λ ⟦sV⟧) id).submatrix id
        (Equiv.prodAssoc Λ Λ ⟦sY⟧) := by
    funext ℓ
    rw [compNode_eq_mul, Matrix.submatrix_submatrix]
    rfl
  rw [e]
  exact C.mul hZ (C.cols_assoc_symm (C.rows_assoc (C.const_kron (C.one (s := .ref)) (C.holds_atUnit A unit hM))))

/-- The conjugated tensor node of two labelled maps stays in the calculus when the unit insertion and the passage and
its inverse do. -/
theorem holds_tensorConj (A : RegAlgebra Λ 𝕜)
    (unit : C.Holds (σ := .unit) (s := .ref) (t := .prod .ref .ref) fun _ => insertUnitLeft A)
    (PY : RefPassage Λ ⟦sY⟧ 𝕜)
    (c : C.Holds (σ := .unit) (s := .prod .ref sY) (t := .prod sY .ref) fun _ => PY.c)
    (cinv : C.Holds (σ := .unit) (s := .prod sY .ref) (t := .prod .ref sY) fun _ => PY.cinv)
    {Z : ⦃σ⦄ → Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ 𝕜}
    {M : ⦃σ'⦄ → Matrix ⟦.prod .ref (.word wV')⟧ ⟦.prod (.prod .ref .ref) sY'⟧ 𝕜}
    (hZ : C.Holds Z) (hM : C.Holds M) :
    C.Holds (s := .prod .ref (.prod sY sY')) (t := .prod .ref (.prod sV (.word wV')))
      fun ℓ : ⦃.prod σ σ'⦄ => tensorConj A PY (Z ℓ.1) (M ℓ.2) := by
  have e : (fun ℓ : ⦃.prod σ σ'⦄ => tensorConj A PY (Z ℓ.1) (M ℓ.2)) = fun ℓ =>
      ((((atUnit A (Z ℓ.1) * PY.cinv) ⊗ₖ (1 : Matrix ⟦.word wV'⟧ ⟦.word wV'⟧ 𝕜)).submatrix
          (Equiv.prodAssoc Λ ⟦sV⟧ ⟦.word wV'⟧).symm id).submatrix id (Equiv.prodAssoc ⟦sY⟧ Λ ⟦.word wV'⟧).symm *
        ((1 : Matrix ⟦sY⟧ ⟦sY⟧ 𝕜) ⊗ₖ atUnit A (M ℓ.2))) *
        ((PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ 𝕜)).submatrix (Equiv.prodAssoc ⟦sY⟧ Λ ⟦sY'⟧).symm id).submatrix id
          (Equiv.prodAssoc Λ ⟦sY⟧ ⟦sY'⟧).symm := by
    funext ℓ
    exact tensorConj_eq_mul A PY (Z ℓ.1) (M ℓ.2)
  rw [e]
  have hA := C.cols_assoc (C.rows_assoc_symm (C.kron_one (w := wV')
    (C.mul_const (r := .prod .ref sV) (t := .prod .ref sY) (s := .prod sY .ref)
      (C.holds_atUnit A unit hZ) cinv)))
  have hB := C.const_kron (s := sY) (t := sY) (s' := .prod .ref sY') (t' := .prod .ref (.word wV')) C.one
    (C.holds_atUnit A unit hM)
  have hC := C.cols_assoc (C.rows_assoc_symm
    (C.kron_const (s := .prod .ref sY) (t := .prod sY .ref) c (C.one (s := sY'))))
  exact C.mul_const (r := .prod .ref (.prod sV (.word wV'))) (t := .prod sY (.prod .ref sY'))
    (s := .prod .ref (.prod sY sY'))
    (C.mul (r := .prod .ref (.prod sV (.word wV'))) (t := .prod sY (.prod .ref (.word wV'))) (s := .prod sY (.prod .ref sY'))
      hA hB) hC

/-- The tensor node of two labelled maps stays in the calculus when the unit insertion, the multiplication and the
passage and its inverse do. -/
theorem holds_tensorNode (A : RegAlgebra Λ 𝕜)
    (unit : C.Holds (σ := .unit) (s := .ref) (t := .prod .ref .ref) fun _ => insertUnitLeft A)
    (mul : C.Holds (σ := .unit) (s := .prod .ref .ref) (t := .ref) fun _ => A.mul)
    (PY : RefPassage Λ ⟦sY⟧ 𝕜)
    (c : C.Holds (σ := .unit) (s := .prod .ref sY) (t := .prod sY .ref) fun _ => PY.c)
    (cinv : C.Holds (σ := .unit) (s := .prod sY .ref) (t := .prod .ref sY) fun _ => PY.cinv)
    {Z : ⦃σ⦄ → Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ 𝕜}
    {M : ⦃σ'⦄ → Matrix ⟦.prod .ref (.word wV')⟧ ⟦.prod (.prod .ref .ref) sY'⟧ 𝕜}
    (hZ : C.Holds Z) (hM : C.Holds M) :
    C.Holds (s := .prod (.prod .ref .ref) (.prod sY sY')) (t := .prod .ref (.prod sV (.word wV')))
      fun ℓ : ⦃.prod σ σ'⦄ => tensorNode A PY (Z ℓ.1) (M ℓ.2) :=
  C.holds_leftExtend (sV := .prod sV (.word wV')) (sY := .prod sY sY') A mul
    (C.holds_tensorConj A unit PY c cinv hZ hM)

/-- The completion of a map in the calculus stays in the calculus when the multiplication, the passage of the target
and the inverse passage of the source do. -/
theorem holds_completion (A : RegAlgebra Λ 𝕜)
    (mul : C.Holds (σ := .unit) (s := .prod .ref .ref) (t := .ref) fun _ => A.mul)
    (PY : RefPassage Λ ⟦sY⟧ 𝕜) (PV : RefPassage Λ ⟦sV⟧ 𝕜)
    (cY : C.Holds (σ := .unit) (s := .prod .ref sY) (t := .prod sY .ref) fun _ => PY.c)
    (cinvV : C.Holds (σ := .unit) (s := .prod sV .ref) (t := .prod .ref sV) fun _ => PV.cinv)
    {f : Matrix ⟦sV⟧ ⟦sY⟧ 𝕜} (hf : C.Holds (σ := .unit) fun _ => f) :
    C.Holds (σ := .unit) (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sV)
      fun _ => completion A PY PV f := by
  have e : (fun _ : Unit => completion A PY PV f) =
      fun _ => leftExtend A (PV.cinv * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * PY.c) := rfl
  rw [e]
  refine C.holds_leftExtend A mul (C.mul_const (C.const_mul cinvV ?_) cY)
  exact C.kron_const hf (C.one (s := .ref))

end LabelledCalculus

open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : CouponSignature n} {G : Type} [Fintype G]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q d : ℕ}

namespace Expr

/-- The shape of the labels of an expression. -/
def labelShape : ∀ {u v : List (Fin n)}, Expr S u v → LabShape n
  | _, _, coupon _ => .perm
  | _, _, id _ => .perm
  | _, _, read a => .prod .perm (.reader a)
  | _, _, comp f g => .prod .perm (.prod (labelShape f) (labelShape g))
  | _, _, tensor f g => .prod .perm (.prod (labelShape f) (labelShape g))

/-- The labels of the shape of an expression are its labels. -/
def labelsEquiv (G : Type) (readers : Fin n → ℕ) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), LabShape.Idx G readers (labelShape e) ≃ Labels G readers e
  | _, _, coupon _ => Equiv.refl _
  | _, _, id _ => Equiv.refl _
  | _, _, read _ => Equiv.refl _
  | _, _, comp f g => Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (labelsEquiv G readers f)
      (labelsEquiv G readers g))
  | _, _, tensor f g => Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (labelsEquiv G readers f)
      (labelsEquiv G readers g))

end Expr

/-- **The gadgets of the record terms from a labelled calculus.** A labelled map is realized when
it holds as a whole. The inputs are the generators with their labels: `unit`, `mul` (the unit and the
product of the regular summand), `passage`, `passageInv` (the passage of the reference through every
word and its inverse), `coupon` (the coupons), `resolution` (the resolutions `Π_g`, labelled by `g`),
`reader` (the readers, labelled by the slot), `appendRows`, `appendCols` (the concatenation of words);
the slot images of the labels; and `root`: the term of a closed expression, which holds, is at
every label tuple the reading of one member of the family on the slot images of the labels, zero
off them. A labelled map is realized when it holds and is the term of its expression. -/
def LabelledCalculus.toTermGadgets {dim : Fin n → ℕ} {readers : Fin n → ℕ}
    (C : LabelledCalculus L.K Λ dim G readers)
    (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
    (A : RegAlgebra Λ L.K) (P : ∀ a, RefPassage Λ (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) L.K)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) L.K)
    (comul : Matrix (Λ × Λ) Λ L.K) (h ζ : Λ → L.K) (code : G ↪ Fin d)
    (unit : C.Holds (σ := .unit) (s := .ref) (t := .prod .ref .ref) fun _ => insertUnitLeft A)
    (mul : C.Holds (σ := .unit) (s := .prod .ref .ref) (t := .ref) fun _ => A.mul)
    (passage : ∀ w, C.Holds (σ := .unit) (s := .prod .ref (.word w)) (t := .prod (.word w) .ref)
      fun _ => (wordPassage P w).c)
    (passageInv : ∀ w, C.Holds (σ := .unit) (s := .prod (.word w) .ref) (t := .prod .ref (.word w))
      fun _ => (wordPassage P w).cinv)
    (coupon : ∀ k, C.Holds (σ := .unit) (s := .word (S.input k)) (t := .word (S.output k)) fun _ => mat k)
    (resolution : C.Holds (σ := .perm) (s := .prod .ref .ref) (t := .prod .ref .ref) Pi)
    (reader : ∀ a, C.Holds (σ := .reader a) (s := .prod .ref (.word [a])) (t := .prod .ref (.word [a]))
      (Θ a))
    (appendRows : ∀ v v' : List (Fin n), C.Holds (σ := .unit)
      (s := .prod .ref (.prod (.word v) (.word v'))) (t := .prod .ref (.word (v ++ v'))) fun _ =>
      (1 : Matrix (Λ × (WordIdx dim v × WordIdx dim v')) (Λ × (WordIdx dim v × WordIdx dim v')) L.K).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v')) id)
    (appendCols : ∀ u u' : List (Fin n), C.Holds (σ := .unit)
      (s := .prod (.prod .ref .ref) (.word (u ++ u'))) (t := .prod (.prod .ref .ref) (.prod (.word u) (.word u')))
      fun _ => (1 : Matrix ((Λ × Λ) × (WordIdx dim u × WordIdx dim u'))
        ((Λ × Λ) × (WordIdx dim u × WordIdx dim u')) L.K).submatrix id
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')))
    (width : ∀ e : Expr S [] [], Fin (Expr.arity e) → ℕ)
    (blocks : ∀ (e : Expr S [] []) j, Fin d → Option (Fin (width e j) → Fin q))
    (blocks_injective : ∀ e j a a' x, blocks e j a = some x → blocks e j a' = some x → a = a')
    (root : ∀ (e : Expr S [] []) (T : LabShape.Idx G readers (Expr.labelShape e) →
        Matrix (Λ × WordIdx dim []) ((Λ × Λ) × WordIdx dim []) L.K),
      C.Holds (s := .prod (.prod .ref .ref) (.word [])) (t := .prod .ref (.word [])) T →
      (∀ x, T x = Expr.term A dim P mat Pi readers Θ e (Expr.labelsEquiv G readers e x)) →
      ∃ f, RootReading family (width e) (blocks e)
        (Expr.tupleRecord code fun ℓ => Expr.readRoot comul h ζ (T ((Expr.labelsEquiv G readers e).symm ℓ)))
        f) :
    TermGadgets family A dim P mat Pi readers Θ comul h ζ code where
  Realized {u v} e T := C.Holds (σ := e.labelShape) (s := .prod (.prod .ref .ref) (.word u))
    (t := .prod .ref (.word v)) (T ∘ Expr.labelsEquiv G readers e) ∧
      T = Expr.term A dim P mat Pi readers Θ e
  coupon k := by
    refine ⟨?_, rfl⟩
    have hR := C.kron_one (w := S.input k) resolution
    exact C.const_mul (C.holds_completion (sY := .word (S.input k)) (sV := .word (S.output k)) A mul _ _
      (passage _) (passageInv _) (coupon k)) hR
  id w := by
    refine ⟨?_, rfl⟩
    have hR := C.kron_one (w := w) resolution
    exact C.const_mul (C.holds_completion (sY := .word w) (sV := .word w) A mul _ _
      (passage _) (passageInv _) C.one) hR
  read a := by
    refine ⟨?_, rfl⟩
    have hR := C.kron_one (w := [a]) resolution
    have hX := C.holds_leftExtend (sV := .word [a]) (sY := .word [a]) A mul (reader a)
    exact C.relabel (LabShape.Rearr.comm .perm (.reader a)) (C.mul hX hR)
  comp {u v w} f g Tf Tg hf hg := by
    obtain ⟨hf, hTf⟩ := hf
    obtain ⟨hg, hTg⟩ := hg
    refine ⟨?_, by subst hTf hTg; rfl⟩
    have hR := C.kron_one (w := u) resolution
    have hX := C.holds_compNode (sW := .word w) (sV := .word v) (sY := .word u) A unit hg hf
    exact C.relabel ((LabShape.Rearr.comm .perm (.prod f.labelShape g.labelShape)).trans
      (LabShape.Rearr.congr (LabShape.Rearr.comm f.labelShape g.labelShape) (LabShape.Rearr.refl .perm)))
      (C.mul hX hR)
  tensor {u v u' v'} f g Tf Tg hf hg := by
    obtain ⟨hf, hTf⟩ := hf
    obtain ⟨hg, hTg⟩ := hg
    refine ⟨?_, by subst hTf hTg; rfl⟩
    have hR := C.kron_one (w := u ++ u') resolution
    have hX := C.holds_tensorNode (sY := .word u) (sY' := .word u') (sV := .word v) (wV' := v')
      A unit mul _ (passage u) (passageInv u) hf hg
    have hS := C.mul_const (C.const_mul (appendRows v v') hX) (appendCols u u')
    have e : (fun ℓ : LabShape.Idx G readers (.prod f.labelShape g.labelShape) =>
        (tensorNode A (wordPassage P u) ((Tf ∘ Expr.labelsEquiv G readers f) ℓ.1)
            ((Tg ∘ Expr.labelsEquiv G readers g) ℓ.2)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))) = fun ℓ =>
        (1 : Matrix (Λ × (WordIdx dim v × WordIdx dim v')) (Λ × (WordIdx dim v × WordIdx dim v')) L.K).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v')) id *
        tensorNode A (wordPassage P u) ((Tf ∘ Expr.labelsEquiv G readers f) ℓ.1)
          ((Tg ∘ Expr.labelsEquiv G readers g) ℓ.2) *
        (1 : Matrix ((Λ × Λ) × (WordIdx dim u × WordIdx dim u'))
          ((Λ × Λ) × (WordIdx dim u × WordIdx dim u')) L.K).submatrix id
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')) :=
      funext fun ℓ => submatrix_eq_mul _ _ _
    rw [← e] at hS
    exact C.relabel (LabShape.Rearr.comm .perm (.prod f.labelShape g.labelShape)) (C.mul hS hR)
  width := width
  blocks := blocks
  blocks_injective := blocks_injective
  root e T hT := by
    obtain ⟨hT, rfl⟩ := hT
    obtain ⟨f, hf⟩ := root e _ hT fun _ => rfl
    refine ⟨f, ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hf

end SymPlGH.Evaluation.Odd.Record
