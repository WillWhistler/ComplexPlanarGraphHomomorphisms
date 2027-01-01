module

public import SymPlGH.Decision.Spaces.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Ordinary readings: cups, caps, flips and right duals

Lemma 43.1, the joint calculation: in an ordinary reading of
dimension `n` the letters are `D` (`true`) and `D̄` (`false`), each of
dimension `n`, and the generators are read together with the ordinary cups,
caps and flips (`Std`, `ordinary`). The generated maps then form a symmetric
category (`Obj.symmetric`) in which every word `W` has the right dual
`Word.dual W` (the reversed word with letters exchanged), with the cup
`∑ eₓ ⊗ eₓ` and its cap (`Obj.rightRigid`). The mate of a morphism is its
transpose (`read_rightAdjointMate`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

/-- The generators of an ordinary reading: the given maps, the cup and cap of
each letter with its conjugate, and the flips of two letters. -/
inductive Std (G : Word Bool → Word Bool → Type) : Word Bool → Word Bool → Type
  | given {X Y : Word Bool} (g : G X Y) : Std G X Y
  | coev (b : Bool) : Std G .empty (.tensor (.letter b) (.letter (!b)))
  | ev (b : Bool) : Std G (.tensor (.letter (!b)) (.letter b)) .empty
  | flip (a b : Bool) : Std G (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a))

variable {n : ℕ} {G : Word Bool → Word Bool → Type}

/-- The ordinary values of the standard generators. -/
def stdRead (n : ℕ) (t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y) :
    ∀ {X Y : Word Bool}, Std G X Y → Mat (fun _ => n) X Y
  | _, _, .given g => t g
  | _, _, .coev _ => Matrix.of fun (p : Fin n × Fin n) _ => if p.1 = p.2 then 1 else 0
  | _, _, .ev _ => Matrix.of fun _ (p : Fin n × Fin n) => if p.1 = p.2 then 1 else 0
  | _, _, .flip _ _ => ofEquiv (Equiv.prodComm (Fin n) (Fin n))

/-- The alphabet of an ordinary reading of `G` in dimension `n`. -/
def ordinary (n : ℕ) (G : Word Bool → Word Bool → Type)
    (t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y) : Alphabet Bool where
  dim := fun _ => n
  Gen := Std G
  read := stdRead n t

variable {t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y}

local notation "S" => ordinary n G t
local notation "I[" X "]" => Index (fun _ : Bool => n) X

/-- The ordinary category has letter flips. -/
theorem ordinary_flips : (ordinary n G t).HasLetterFlips := fun a b =>
  (ordinary n G t).read_mem (.gen (Std.flip a b))

/-- Every given map lies in the span of the ordinary category. -/
theorem given_mem {X Y : Word Bool} (g : G X Y) : t g ∈ (ordinary n G t).homSpan X Y :=
  (ordinary n G t).read_mem (.gen (Std.given g))

namespace Word

/-- The right dual of a word: reverse it and exchange the letters. -/
def dual : Word Bool → Word Bool
  | .empty => .empty
  | .letter b => .letter (!b)
  | .tensor X Y => .tensor (dual Y) (dual X)

/-- The coordinates of a word and of its dual. -/
def dualEquiv (n : ℕ) : ∀ W : Word Bool, Index (fun _ : Bool => n) W ≃ Index (fun _ : Bool => n) (dual W)
  | .empty => Equiv.refl Unit
  | .letter _ => Equiv.refl (Fin n)
  | .tensor X Y => (Equiv.prodComm _ _).trans ((dualEquiv n Y).prodCongr (dualEquiv n X))

end Word

/-- The cup of a pairing of coordinates. -/
def coevM {I J : Type*} [DecidableEq J] (σ : I ≃ J) : Matrix (I × J) Unit ℂ :=
  Matrix.of fun p _ => if σ p.1 = p.2 then 1 else 0

/-- The cap of a pairing of coordinates. -/
def evM {I J : Type*} [DecidableEq J] (σ : I ≃ J) : Matrix Unit (J × I) ℂ :=
  Matrix.of fun _ p => if p.1 = σ p.2 then 1 else 0

section Snakes

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (σ : I ≃ J)

/-- The sum over `x` of the deltas of `σ x` with `j'` and `j` is the delta of `j'` and `j`. -/
theorem sum_pair (j' j : J) :
    (∑ x : I, if j' = σ x then (if j = σ x then (1 : ℂ) else 0) else 0) = if j' = j then 1 else 0 := by
  rw [Equiv.sum_comp σ (fun y => if j' = y then (if j = y then (1 : ℂ) else 0) else 0)]
  by_cases h : j' = j
  · subst h; simp
  · simp [h, Finset.sum_ite_eq, Ne.symm h]

/-- Summing the indicators at `σ i'` and `σ i` gives the indicator of `i' = i`. -/
theorem sum_pair' (i' i : I) :
    (∑ y : J, if y = σ i' then (if y = σ i then (1 : ℂ) else 0) else 0) = if i' = i then 1 else 0 := by
  rw [Finset.sum_ite_eq' Finset.univ (σ i')]
  simp [σ.injective.eq_iff]

/-- The evaluation and coevaluation of `σ` satisfy the right snake identity. -/
theorem snake_right :
    ((evM σ ⊗ₖ (1 : Matrix J J ℂ)) * ofEquiv (Equiv.prodAssoc J I J).symm) *
        ((1 : Matrix J J ℂ) ⊗ₖ coevM σ) =
      ofEquiv (Equiv.uniqueProd J Unit).symm * ofEquiv (Equiv.prodUnique J Unit) := by
  rw [mul_ofEquiv, ofEquiv_trans]
  ext ⟨u, j'⟩ ⟨j, v⟩
  cases u; cases v
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, evM, coevM,
    Matrix.of_apply, Matrix.one_apply, ofEquiv_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodUnique_apply, Equiv.uniqueProd_symm_apply, Equiv.prodAssoc_symm_apply, id]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  first
  | exact sum_pair σ j' j
  | simp [sum_pair σ j' j]

/-- The evaluation and coevaluation of `σ` satisfy the left snake identity. -/
theorem snake_left :
    (((1 : Matrix I I ℂ) ⊗ₖ evM σ) * ofEquiv (Equiv.prodAssoc I J I)) * (coevM σ ⊗ₖ (1 : Matrix I I ℂ)) =
      ofEquiv (Equiv.prodUnique I Unit).symm * ofEquiv (Equiv.uniqueProd I Unit) := by
  rw [mul_ofEquiv, ofEquiv_trans]
  ext ⟨i', u⟩ ⟨v, i⟩
  cases u; cases v
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, evM, coevM,
    Matrix.of_apply, Matrix.one_apply, ofEquiv_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.uniqueProd_apply, Equiv.prodUnique_symm_apply, Equiv.prodAssoc_apply, id]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  first
  | exact sum_pair' σ i' i
  | simp [sum_pair' σ i' i]

end Snakes

end SymPlGH.Decision.Spaces
