module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXRouteRead

/-!
# The right action of the strand on an odd strand through the split

Lemmas 17.7, 17.9 and 17.19 and Theorem 17.23 (the balanced actions `A ⊗ X → X` and `X ⊗ A → X` and their
adjoints; the left and right even-centre readers on `X` are the two balanced actions of the centre code). In the
palette with field lines on states the split of an odd strand expands to COPY on its class strand between the charts
(`stateExp_splitDiagS`). The adjoint split is therefore a unital associative right action with the Frobenius law,
relative to the read projection of the strand: the unit of the strand acts as the read projection
(`splitUnit_route`), two actions are the action of the product (`splitTwice_route`), and the split is the adjoint split
after the cup of the strand (`splitFrob_route`), each checked in host coordinates from the COPY laws on the class strand
(`classCopy_assoc`, `classCopy_snake`).

At every reading the right action of a state through the split (`splitActX`, the reading of the split followed by the
state on its strand leg) inherits these laws: the unit acts as the read projection (`splitActX_unit`), actions compose
as the product of the states (`splitActX_comp`), and the adjoint of an action is the action of the involution of the
state through the right of the cup (`splitActX_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The split of an odd strand** as a generator between its right-nested words. -/
def splitGenS (o : Bool) :
    (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd o))) .empty)
      (.tensor (.letter (some (CompiledLetter.odd o))) (.tensor αA .empty)) :=
  statePaletteGen P words (PalGen.role (.split o) trivial)

/-- **The split of an odd strand** as a diagram of the palette from the strand to the strand and `A`. -/
def splitDiagS (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter (some (CompiledLetter.odd o))) αA) :=
  .comp (.adjoint (.unitR _)) (.comp (.gen (splitGenS P words o)) (.tensor (.id _) (.unitR αA)))

/-- A sandwich by identities. -/
theorem sandwich_one' {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e] [DecidableEq a]
    [DecidableEq c] (SY : Matrix a a ℂ) (SX : Matrix c c ℂ) (cY : Matrix a b ℂ) (cX : Matrix c e ℂ)
    (G : Matrix b e ℂ) (hSY : SY = 1) (hSX : SX = 1) : SY * (cY * G * cXᴴ) * SXᴴ = cY * G * cXᴴ := by
  subst hSY hSX
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- **The split between right-nested words, regrouped by the unitors**, is the compression of COPY on the class
strand. -/
theorem split_reshape {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin n) Unit) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          ((J ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
            (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
            (J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
    (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ := by
  have e1 : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
      (J ⊗ₖ (1 : Matrix (Fin n × Unit) (Fin n × Unit) ℂ)) =
      (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have e2 : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
      (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) =
      (classCopy (n := n)).submatrix id (Equiv.prodUnique (Fin n) Unit) := by
    ext ⟨a, b⟩ ⟨c, u⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  have e3 : (J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ =
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * Jᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul,
      SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker]
  have e4 : (classCopy (n := n)).submatrix id (Equiv.prodUnique (Fin n) Unit) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = classCopy (n := n) := by
    rw [ofEquiv_adj, mul_ofEquiv]
    ext p C
    simp
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  calc ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
        ((J ⊗ₖ (1 : Matrix (Fin n × Unit) (Fin n × Unit) ℂ)) *
          (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
          (J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ
      = (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
            (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit)) *
          ((J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ofEquiv (Equiv.prodUnique (Fin n) Unit)) (J ⊗ₖ (1 : Matrix (Fin n × Unit) (Fin n × Unit) ℂ)), e1]
        simp only [Matrix.mul_assoc]
    _ = (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ := by
        rw [e2, e3, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ, e4]

/-- The counit law of COPY on the class strand, against the unit vector, regrouped by the unitor. -/
theorem classCopy_counit {n : ℕ} :
    (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ unitMatrix (n := n)) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = 1 := by
  rw [ofEquiv_adj, mul_ofEquiv]
  ext C D
  simp [Matrix.mul_apply, Fintype.sum_prod_type, classCopy, unitMatrix, Matrix.one_apply, kroneckerMap_apply]
  by_cases h : C = D
  · subst h
    simp [Finset.filter_eq']
  · have h' : ¬ D = C := fun e => h e.symm
    simp [h, h']

/-- **The split followed by the unit vector is the read projection**, in host coordinates. -/
theorem splitUnit_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ))) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
    (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * (J * Jᴴ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (J * Jᴴ) *
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) := by
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  have e1 : (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
      unitMatrix (n := n)) = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ unitMatrix (n := n)) *
        (Jᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : (Jᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ =
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * Jᴴ := by
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker (α := Fin n)
        (α' := Fin n × Fin n) J)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
    exact h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), e1, Matrix.mul_assoc, e2,
    ← Matrix.mul_assoc ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ unitMatrix (n := n)),
    ← Matrix.mul_assoc (classCopy (n := n))ᴴ,
    ← Matrix.mul_assoc (classCopy (n := n))ᴴ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ unitMatrix (n := n)),
    classCopy_counit, Matrix.one_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- The associativity of the COPY product on the class strand. -/
theorem classCopy_assoc {n : ℕ} :
    (classCopy (n := n))ᴴ * ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) :=
  copy_assoc

/-- The snake law of COPY on the class strand with its unit. -/
theorem classCopy_snake {n : ℕ} :
    ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = classCopy (n := n) := by
  have hF : ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ classCopy (n := n)) = classCopy (n := n) * (classCopy (n := n))ᴴ :=
    copy_coassoc
  have hU : (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ unitMatrix (n := n)) =
      ofEquiv (Equiv.prodUnique (Fin n) Unit) :=
    copy_unit_right
  have hk : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ classCopy (n := n)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ unitMatrix (n := n)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [hk, ofEquiv_adj (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)), ← Matrix.mul_assoc, hF,
    Matrix.mul_assoc (classCopy (n := n)), hU, Matrix.mul_assoc, mul_ofEquiv_adj, Matrix.mul_one]

/-- The adjoint of the compressed COPY. -/
theorem splitHost_adj {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ =
      J * (classCopy (n := n))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, Matrix.mul_assoc]

/-- The adjoint of the compressed COPY, beside a strand. -/
theorem splitHost_adj_kron {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    (J * (classCopy (n := n))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- **Two right actions through the split are the action of the product**, in host coordinates. -/
theorem splitTwice_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
        (((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            ((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℂ))) := by
  have hJJ : ∀ {k : Type} (Y : Matrix (Fin n × Fin n) k ℂ),
      (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) = Y := by
    intro k Y
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, hJ, Matrix.one_mul, Matrix.one_kronecker_one]
  have hAs : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      (classCopy (n := n))ᴴ * (((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) =
        (classCopy (n := n))ᴴ * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * Y)) := by
    intro k Y
    have h := congrArg (· * Y) (classCopy_assoc (n := n))
    simp only [Matrix.mul_assoc] at h
    exact h
  have hA : ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
      ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) := by
    rw [SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker, Matrix.one_kronecker_one]
  have hk2 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          ((Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Y) =
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) * Y) := by
    intro k Y
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [splitHost_adj, splitHost_adj_kron]
  simp only [Matrix.mul_assoc]
  rw [hJJ, hAs, hA, hk2]

/-- **The split is the right action of the cup**, in host coordinates: the snake law of the compressed COPY. -/
theorem splitFrob_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ =
      (((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) *
            (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            (((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
                ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
        (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ := by
  have hA : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ * Y) =
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
          ((Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Y) := by
    intro k Y
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker J (1 : Matrix (Fin n) (Fin n) ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ))
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.one_kronecker_one] at h
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hk3 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Unit) k ℂ),
      (Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) * Y) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) *
          ((Jᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : (Jᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ =
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * Jᴴ := by
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker (α := Fin n)
        (α' := Fin n × Fin n) J)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
    exact h
  have hS : ∀ {k : Type} (Y : Matrix (Fin n) k ℂ),
      ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
            (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) *
              ((ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * Y))) = classCopy (n := n) * Y := by
    intro k Y
    have h := congrArg (· * Y) (classCopy_snake (n := n))
    simp only [Matrix.mul_assoc] at h
    exact h
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, conjTranspose_conjTranspose]
  rw [splitHost_adj, splitHost_adj_kron]
  simp only [Matrix.mul_assoc]
  rw [hA, hk3, e2, hS]

/-- The host chart of an odd strand is its odd chart. -/
theorem hostChartX_eq (o : Bool) : hostChartX P o = oddChartOf P o := by
  cases o <;> rfl

/-- The split generator through the odd chart and the class copy. -/
theorem splitGenS_val (o : Bool) :
    (splitGenS P words o).1 =
      (oddChartOf P o ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit) *
        (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
  change expandGen P words (PalGen.role (.split o) trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_split P words o trivial]
  cases o <;> rfl

/-- **The split expands to COPY on the class strand between the charts.** -/
theorem stateExp_splitDiagS (o : Bool) :
    stateExp P words ((statePalette P words).read' (splitDiagS P words o)) =
      (oddChartOf P o ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * classCopy (n := L.order) *
        (oddChartOf P o)ᴴ := by
  simp only [splitDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateRange_tensor, stateRange_even, stateRange_odd, stateRange_empty]
  rw [splitGenS_val]
  exact split_reshape (oddChartOf P o)

/-! ## The unit, the product and the read projection -/

/-- The product of the strand as a generator: the adjoint of COPY. -/
def mulAGen : (statePalette P words).Gen (.tensor αA αA) αA :=
  ⟨((copyMatrix (Fin L.order))ᴴ : Mat (lineExtAlph P words).dim (.tensor (.letter ()) (.letter ())) (.letter ())),
    (lineExtAlph P words).adjoint_mem (copy_mem_ext P words)⟩

/-- The unit of the strand as a generator: the vector of ones. -/
def unitAGen : (statePalette P words).Gen .empty αA :=
  ⟨(unitMatrix : Mat (lineExtAlph P words).dim .empty (.letter ())), structural_mem_ext P words (unit_mem_s P.tri)⟩

/-- The strand multiplication is the image of the multiplication generator. -/
theorem stateMulA_eq : stateMulA P words = stateGenH P words (mulAGen P words) := rfl

/-- The strand unit is the image of the unit generator. -/
theorem stateUnitA_eq : stateUnitA P words = stateGenH P words (unitAGen P words) := rfl

/-- The multiplication generator of the strand is the class copy formula. -/
theorem mulAGen_val : (mulAGen P words).1 = (classCopy (n := L.order))ᴴ := rfl

/-- The unit generator of the strand is the unit. -/
theorem unitAGen_val : (unitAGen P words).1 = unitMatrix (n := L.order) := rfl

/-- The pair opening generator is the range projection of the odd chart. -/
theorem pairOpenG_val' (o : Bool) : (pairOpenG P words o).1 = oddChartOf P o * (oddChartOf P o)ᴴ := by
  rw [pairOpenG_val, hostProjX, hostChartX_eq]

/-- The pair closing generator is the range projection of the odd chart. -/
theorem pairCloseG_val' (o : Bool) : (pairCloseG P words o).1 = oddChartOf P o * (oddChartOf P o)ᴴ := by
  rw [pairCloseG_val, hostProjX, hostChartX_eq]

/-- **The split followed by the unit of the strand**, from the odd strand to itself. -/
def splitUnitDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.adjoint (.unitR _)) (.comp (.tensor (.id _) (.gen (unitAGen P words))) (.adjoint (splitDiagS P words o)))

/-- **The read projection of an odd strand**: into the pair and back. -/
def projDiagX (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.gen (pairOpenG P words o)) (.gen (pairCloseG P words o))

/-- The split with the unit has the same reading as the projection diagram of the odd strand. -/
theorem splitUnit_route (o : Bool) :
    (statePalette P words).read' (splitUnitDiag P words o) = (statePalette P words).read' (projDiagX P words o) := by
  apply stateExp_injective
  simp only [splitUnitDiag, projDiagX, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_unitR, stateExp_read'_gen, stateExp_splitDiagS, stateRange_tensor,
    stateRange_even, stateRange_odd, stateRange_empty, pairOpenG_val', pairCloseG_val', unitAGen_val]
  exact splitUnit_host (oddChartOf P o) (oddChartOf_iso P o)

/-- **Two successive right actions through the split.** -/
def splitTwiceDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor (.tensor (.letter (some (CompiledLetter.odd o))) αA) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.tensor (.adjoint (splitDiagS P words o)) (.id αA)) (.adjoint (splitDiagS P words o))

/-- **The right action through the split of the product of two states.** -/
def splitMulDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor (.tensor (.letter (some (CompiledLetter.odd o))) αA) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.assoc _ αA αA) (.comp (.tensor (.id _) (.gen (mulAGen P words))) (.adjoint (splitDiagS P words o)))

/-- Splitting twice reads as splitting with the product. -/
theorem splitTwice_route (o : Bool) :
    (statePalette P words).read' (splitTwiceDiag P words o) =
      (statePalette P words).read' (splitMulDiag P words o) := by
  apply stateExp_injective
  simp only [splitTwiceDiag, splitMulDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_gen, stateExp_splitDiagS, stateRange_tensor,
    stateRange_even, stateRange_odd, mulAGen_val]
  exact splitTwice_host (oddChartOf P o) (oddChartOf_iso P o)

/-- **The split as the right action of the cup of the strand** (the Frobenius law of the split). -/
def splitFrobDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter (some (CompiledLetter.odd o))) αA) :=
  .comp (.adjoint (.unitR _))
    (.comp (.tensor (.id _) (.comp (.gen (unitAGen P words)) (.adjoint (.gen (mulAGen P words)))))
      (.comp (.adjoint (.assoc _ αA αA)) (.tensor (.adjoint (splitDiagS P words o)) (.id αA))))

/-- The split diagram reads as the Frobenius form of the right action. -/
theorem splitFrob_route (o : Bool) :
    (statePalette P words).read' (splitDiagS P words o) = (statePalette P words).read' (splitFrobDiag P words o) := by
  apply stateExp_injective
  simp only [splitFrobDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_unitR, stateExp_read'_gen, stateExp_splitDiagS, stateRange_tensor,
    stateRange_even, stateRange_odd, stateRange_empty, mulAGen_val, unitAGen_val]
  exact splitFrob_host (oddChartOf P o)

/-! ## The right action through the split at a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- Diagrams of the palette with one matrix have one reading. -/
theorem diag_eq_of_read' {X Y : Word (PLetter L.period)} {D₁ D₂ : Diagram (statePalette P words).Gen X Y}
    (h : (statePalette P words).read' D₁ = (statePalette P words).read' D₂) :
    R.diag (fun g => stateGenH P words g) D₁ = R.diag (fun g => stateGenH P words g) D₂ :=
  (R.G_read' _ D₁).symm.trans ((R.G_congr h).trans (R.G_read' _ D₂))

/-- **The split of an odd strand at a reading**, `X → X ⊗ A`. -/
def splitReadX (o : Bool) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) ⊗ R.w αA :=
  R.diag (fun g => stateGenH P words g) (splitDiagS P words o) ≫ (R.e (.letter (some (CompiledLetter.odd o))) αA).hom

/-- **The right action of a state of the strand on an odd strand through the split**: `x ↦ split* (1 ⊗ x)`. -/
def splitActX (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) ≫
    (R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫
      d.adjoint (R.diag (fun g => stateGenH P words g) (splitDiagS P words o))

/-- The split action of a state `x` on an odd strand is `x` whiskered on the right and followed by
    the adjoint split reader. -/
theorem splitActX_eq (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    splitActX P words R o x =
      (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) ≫ d.adjoint (splitReadX P words R o) := by
  rw [splitActX, splitReadX, d.adjoint_comp, R.e_unitary]

/-- **The right action of the unit of the strand is the read projection of the odd strand.** -/
theorem splitActX_unit (o : Bool) :
    splitActX P words R o (unitReadA P words R) = pairOpenR P words R o ≫ pairCloseR P words R o := by
  have h := diag_eq_of_read' P words R (splitUnit_route P words o)
  simp only [splitUnitDiag, projDiagX, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerLeft,
    R.e₀_unitary, d.adjoint_rightUnitor, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom] at h
  simp only [splitActX, unitReadA, pairOpenR, pairCloseR, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_comp]
  exact h

/-- **The split is a right action**: the adjoint split twice is the adjoint split after the product. -/
theorem splitReadX_assoc (o : Bool) :
    (d.adjoint (splitReadX P words R o) ▷ R.w αA) ≫ d.adjoint (splitReadX P words R o) =
      (α_ _ _ _).hom ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ mulReadA P words R) ≫
        d.adjoint (splitReadX P words R o) := by
  have h := diag_eq_of_read' P words R (splitTwice_route P words o)
  simp only [splitTwiceDiag, splitMulDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_id, id_tensorHom] at h
  have h' := (cancel_epi (R.e (.tensor (.letter (some (CompiledLetter.odd o))) αA) αA).hom).1 h
  rw [splitReadX, d.adjoint_comp, R.e_unitary, mulReadA, stateMulA_eq, comp_whiskerRight, Category.assoc, h',
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- **The Frobenius law of the split**: the split is the adjoint split after the cup of the strand. -/
theorem splitReadX_frob (o : Bool) :
    splitReadX P words R o =
      (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁
        (unitReadA P words R ≫ d.adjoint (mulReadA P words R))) ≫
        (α_ _ _ _).inv ≫ (d.adjoint (splitReadX P words R o) ▷ R.w αA) := by
  have h := diag_eq_of_read' P words R (splitFrob_route P words o)
  simp only [splitFrobDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, GeneratedReading.adjoint_e_inv,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, R.e₀_unitary, d.adjoint_rightUnitor,
    Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, tensorHom_id] at h
  rw [splitReadX]
  conv_lhs => rw [h]
  simp only [unitReadA, mulReadA, stateUnitA_eq, stateMulA_eq, d.adjoint_comp, R.e_unitary,
    GeneratedReading.adjoint_e_inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Right actions through the split compose as the product of the states.** -/
theorem splitActX_comp (o : Bool) (z z' : 𝟙_ Q ⟶ R.w αA) :
    splitActX P words R o z ≫ splitActX P words R o z' = splitActX P words R o (prodStates P words R z z') := by
  rw [splitActX_eq, splitActX_eq, splitActX_eq]
  unfold prodStates
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, splitReadX_assoc, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **The adjoint of a right action through the split is the right action of the involution of the state.** -/
theorem splitActX_adjoint (o : Bool) (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (splitActX P words R o z) = splitActX P words R o (starStateR P words R z) := by
  rw [splitActX_eq, splitActX_eq, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft,
    adjoint_rightUnitor_inv']
  conv_lhs => rw [splitReadX_frob]
  unfold starStateR
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
