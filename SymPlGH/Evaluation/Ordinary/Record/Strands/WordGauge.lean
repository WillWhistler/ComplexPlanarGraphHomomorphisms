module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreGauge
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# The word gauge: the tensor maps as permutation matrices

See Lemma 17.26. The tensor map of a regular fibre is unitary, so the coordinates of a tensor word and those of the
relative tensor product of its factors are in bijection (`RegularFibre.tensorEquiv`). The **word gauge**
(`RegularFibre.wordGauge`) is the identity on the empty word and on the letters, and on a tensor word the permutation
of this bijection after the gauges of the factors and the inverse tensor map. In this gauge every tensor map is the
permutation matrix of the bijection (`RegularFibre.wordGauge_J`), so the gauged fibre is read from the tables of its
letters and the fixed permutations. When every tensor map is a permutation matrix, every column of the reading of a
coherence map is a basis vector, and its entries are `0` and `1` (`RegularFibre.assoc_entry01`,
`RegularFibre.unitL_entry01`, `RegularFibre.unitR_entry01`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

/-- A permutation matrix on a basis vector is the basis vector of the image. -/
theorem ofEquiv_mulVec_single {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (x : X) :
    ofEquiv e *ᵥ Pi.single x (1 : ℂ) = Pi.single (e x) 1 := by
  funext y
  simp only [mulVec, dotProduct, ofEquiv_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **A matrix whose columns are basis vectors has entries `0` and `1`.** -/
theorem entry01_of_cols {m n : Type} [Fintype n] [DecidableEq n] [DecidableEq m] (M : Matrix m n ℂ)
    (h : ∀ q, ∃ p, M *ᵥ Pi.single q 1 = Pi.single p 1) (i : m) (j : n) : M i j = 0 ∨ M i j = 1 := by
  obtain ⟨p, hp⟩ := h j
  have e := congrFun hp i
  have hcol : (M *ᵥ Pi.single j 1) i = M i j := by
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hcol, Pi.single_apply] at e
  by_cases hi : i = p
  · subst hi
    right
    simpa using e
  · left
    simpa [hi] using e

namespace RegularFibre

variable (R : RegularFibre F Lab)

/-- **The coordinates of a tensor word are those of the relative tensor product** of its factors, by a chosen
bijection: the tensor map is unitary. -/
def tensorEquiv (X Y : Word L) (a c : Lab) : (Σ b, R.Idx X a b × R.Idx Y b c) ≃ R.Idx (.tensor X Y) a c :=
  Fintype.equivOfCardEq
    (RegularFermionFibre.card_eq_of_unitary (R.J X Y a c) (R.j_unitary X Y a c).1 (R.j_unitary X Y a c).2).symm

/-- The blockwise Kronecker product of unitaries is unitary. -/
theorem blockKron_unitary {X Y : Word L} {a c : Lab} (A : ∀ b, Matrix (R.Idx X a b) (R.Idx X a b) ℂ)
    (B : ∀ b, Matrix (R.Idx Y b c) (R.Idx Y b c) ℂ) (hA : ∀ b, (A b)ᴴ * A b = 1 ∧ A b * (A b)ᴴ = 1)
    (hB : ∀ b, (B b)ᴴ * B b = 1 ∧ B b * (B b)ᴴ = 1) :
    (blockDiagonal' fun b => A b ⊗ₖ B b)ᴴ * blockDiagonal' (fun b => A b ⊗ₖ B b) = 1 ∧
      blockDiagonal' (fun b => A b ⊗ₖ B b) * (blockDiagonal' fun b => A b ⊗ₖ B b)ᴴ = 1 := by
  rw [blockDiagonal'_conjTranspose]
  simp only [conjTranspose_kronecker]
  rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
  refine ⟨?_, ?_⟩
  · simp only [← mul_kronecker_mul, (hA _).1, (hB _).1, one_kronecker_one]
    exact blockDiagonal'_one
  · simp only [← mul_kronecker_mul, (hA _).2, (hB _).2, one_kronecker_one]
    exact blockDiagonal'_one

/-- **The unitaries of the word gauge**: the identity on the empty word and on the letters; on a tensor word the
permutation of `tensorEquiv` after the gauges of the factors and the inverse tensor map. -/
def wordU : ∀ (W : Word L) (a b : Lab), Matrix (R.Idx W a b) (R.Idx W a b) ℂ
  | .empty, _, _ => 1
  | .letter _, _, _ => 1
  | .tensor X Y, a, c =>
      ofEquiv (R.tensorEquiv X Y a c) * blockDiagonal' (fun b => wordU X a b ⊗ₖ wordU Y b c) * (R.J X Y a c)ᴴ

/-- The word gauge unitaries are unitary. -/
theorem wordU_unitary : ∀ (W : Word L) (a b : Lab),
    (R.wordU W a b)ᴴ * R.wordU W a b = 1 ∧ R.wordU W a b * (R.wordU W a b)ᴴ = 1
  | .empty, _, _ => by
    change (1 : Matrix _ _ ℂ)ᴴ * 1 = 1 ∧ (1 : Matrix _ _ ℂ) * (1 : Matrix _ _ ℂ)ᴴ = 1
    simp
  | .letter _, _, _ => by
    change (1 : Matrix _ _ ℂ)ᴴ * 1 = 1 ∧ (1 : Matrix _ _ ℂ) * (1 : Matrix _ _ ℂ)ᴴ = 1
    simp
  | .tensor X Y, a, c => by
    have hS := R.blockKron_unitary (fun b => R.wordU X a b) (fun b => R.wordU Y b c)
      (fun b => wordU_unitary X a b) (fun b => wordU_unitary Y b c)
    have hP := RegularFermionFibre.ofEquiv_unitary (R.tensorEquiv X Y a c)
    have hJ := R.j_unitary X Y a c
    change (ofEquiv (R.tensorEquiv X Y a c) * blockDiagonal' (fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) *
        (R.J X Y a c)ᴴ)ᴴ * (ofEquiv (R.tensorEquiv X Y a c) *
          blockDiagonal' (fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) * (R.J X Y a c)ᴴ) = 1 ∧
      (ofEquiv (R.tensorEquiv X Y a c) * blockDiagonal' (fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) *
        (R.J X Y a c)ᴴ) * (ofEquiv (R.tensorEquiv X Y a c) *
          blockDiagonal' (fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) * (R.J X Y a c)ᴴ)ᴴ = 1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mul_assoc (ofEquiv (R.tensorEquiv X Y a c))ᴴ, hP.1, Matrix.one_mul,
        ← Matrix.mul_assoc (blockDiagonal' fun b => R.wordU X a b ⊗ₖ R.wordU Y b c)ᴴ, hS.1, Matrix.one_mul, hJ.2]
    · rw [← Matrix.mul_assoc (R.J X Y a c)ᴴ, hJ.1, Matrix.one_mul,
        ← Matrix.mul_assoc (blockDiagonal' fun b => R.wordU X a b ⊗ₖ R.wordU Y b c), hS.2, Matrix.one_mul, hP.2]

/-- **The word gauge** (Lemma 17.26): the identity on the letters, the permutation of `tensorEquiv` on the tensor
words. -/
def wordGauge : FibreGauge R where
  U := R.wordU
  U_unitary := R.wordU_unitary
  U_empty _ _ := rfl

/-- The word gauge is the identity on letters. -/
theorem wordGauge_U_letter (y : L) (a b : Lab) : R.wordGauge.U (.letter y) a b = 1 := rfl

/-- **In the word gauge every tensor map is the permutation matrix of `tensorEquiv`.** -/
theorem wordGauge_J (X Y : Word L) (a c : Lab) :
    (R.gauge R.wordGauge).J X Y a c = ofEquiv (R.tensorEquiv X Y a c) := by
  have hS := R.wordGauge.sum_unitary X Y a c
  change (ofEquiv (R.tensorEquiv X Y a c) * R.wordGauge.sum X Y a c * (R.J X Y a c)ᴴ) * R.J X Y a c *
    (R.wordGauge.sum X Y a c)ᴴ = _
  rw [Matrix.mul_assoc (ofEquiv (R.tensorEquiv X Y a c) * R.wordGauge.sum X Y a c), (R.j_unitary X Y a c).1,
    Matrix.mul_one, Matrix.mul_assoc, hS.2, Matrix.mul_one]

/-! ## Coherence maps in a fibre with permutation tensor maps -/

section Coherence

variable {R} {eJ : ∀ (X Y : Word L) (a c : Lab), (Σ b, R.Idx X a b × R.Idx Y b c) ≃ R.Idx (.tensor X Y) a c}
  (hJ : ∀ X Y a c, R.J X Y a c = ofEquiv (eJ X Y a c))

include hJ in
/-- The tensor map on two basis vectors is the basis vector of their pair. -/
theorem J_single {X Y : Word L} {a c : Lab} (b : Lab) (i : R.Idx X a b) (j : R.Idx Y b c) :
    R.J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b
      (Pi.single i 1) (Pi.single j 1) = Pi.single (eJ X Y a c ⟨b, (i, j)⟩) 1 := by
  rw [regRelTensorVec_single R b i j, hJ, ofEquiv_mulVec_single]

/-- The unit fibre vanishes off the diagonal of the labels. -/
theorem eq_of_unitIdx {a b : Lab} (u : R.Idx .empty a b) : a = b := by
  by_contra h
  have hc : Fintype.card (R.Idx .empty a b) = 0 := by rw [R.unit_dim]; simp [h]
  exact (Fintype.card_eq_zero_iff.mp hc).false u

include hJ in
/-- **The left unit map reads with entries `0` and `1`** when the tensor maps are permutation matrices. -/
theorem unitL_entry01 (X : Word L) (a c : Lab) (i j) :
    R.map (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ : F.homSpan (.tensor .empty X) X)
        a c i j = 0 ∨
      R.map (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ : F.homSpan (.tensor .empty X) X)
        a c i j = 1 := by
  refine entry01_of_cols _ (fun q => ?_) i j
  have hq : q = eJ .empty X a c ((eJ .empty X a c).symm q) := ((eJ .empty X a c).apply_symm_apply q).symm
  obtain ⟨⟨b, u, k⟩, hbk⟩ : ∃ p, (eJ .empty X a c).symm q = p := ⟨_, rfl⟩
  rw [hbk] at hq
  have hab : a = b := eq_of_unitIdx u
  subst hab
  have hu : u = R.unitPt a := unitPt_eq a u
  subst hu
  refine ⟨k, ?_⟩
  have h := R.J_unitL X a c (Pi.single k 1)
  rw [J_single hJ a (R.unitPt a) k, ← hq] at h
  exact h

include hJ in
/-- **The right unit map reads with entries `0` and `1`** when the tensor maps are permutation matrices. -/
theorem unitR_entry01 (X : Word L) (a c : Lab) (i j) :
    R.map (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ : F.homSpan (.tensor X .empty) X)
        a c i j = 0 ∨
      R.map (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ : F.homSpan (.tensor X .empty) X)
        a c i j = 1 := by
  refine entry01_of_cols _ (fun q => ?_) i j
  have hq : q = eJ X .empty a c ((eJ X .empty a c).symm q) := ((eJ X .empty a c).apply_symm_apply q).symm
  obtain ⟨⟨b, k, u⟩, hbk⟩ : ∃ p, (eJ X .empty a c).symm q = p := ⟨_, rfl⟩
  rw [hbk] at hq
  have hbc : b = c := eq_of_unitIdx u
  subst hbc
  have hu : u = R.unitPt b := unitPt_eq b u
  subst hu
  refine ⟨k, ?_⟩
  have h := R.J_unitR X a b (Pi.single k 1)
  rw [J_single hJ b k (R.unitPt b), ← hq] at h
  exact h

include hJ in
/-- **The associativity map reads with entries `0` and `1`** when the tensor maps are permutation matrices. -/
theorem assoc_entry01 (X Y Z : Word L) (a d : Lab) (i j) :
    R.map (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ :
        F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) a d i j = 0 ∨
      R.map (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ :
        F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) a d i j = 1 := by
  refine entry01_of_cols _ (fun q => ?_) i j
  have hq : q = eJ (.tensor X Y) Z a d ((eJ (.tensor X Y) Z a d).symm q) :=
    ((eJ (.tensor X Y) Z a d).apply_symm_apply q).symm
  obtain ⟨⟨c, u, z⟩, hcu⟩ : ∃ p, (eJ (.tensor X Y) Z a d).symm q = p := ⟨_, rfl⟩
  rw [hcu] at hq
  have hu : u = eJ X Y a c ((eJ X Y a c).symm u) := ((eJ X Y a c).apply_symm_apply u).symm
  obtain ⟨⟨b, x, y⟩, hbx⟩ : ∃ p, (eJ X Y a c).symm u = p := ⟨_, rfl⟩
  rw [hbx] at hu
  refine ⟨eJ X (.tensor Y Z) a d ⟨b, (x, eJ Y Z b d ⟨c, (y, z)⟩)⟩, ?_⟩
  have h := R.J_assoc X Y Z a b c d (Pi.single x 1) (Pi.single y 1) (Pi.single z 1)
  rw [J_single hJ b x y, ← hu, J_single hJ c u z, ← hq, J_single hJ c y z, J_single hJ b x] at h
  exact h

end Coherence

/-- **The coherence maps of the word gauge read with entries `0` and `1`.** -/
theorem wordGauge_unitL_entry01 (X : Word L) (a c : Lab) (i j) :
    (R.gauge R.wordGauge).map
        (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ : F.homSpan (.tensor .empty X) X)
        a c i j = 0 ∨
      (R.gauge R.wordGauge).map
        (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ : F.homSpan (.tensor .empty X) X)
        a c i j = 1 :=
  unitL_entry01 (R := R.gauge R.wordGauge) (R.wordGauge_J) X a c i j

/-- In the word gauge, the entries of the right unitor are `0` or `1`. -/
theorem wordGauge_unitR_entry01 (X : Word L) (a c : Lab) (i j) :
    (R.gauge R.wordGauge).map
        (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ : F.homSpan (.tensor X .empty) X)
        a c i j = 0 ∨
      (R.gauge R.wordGauge).map
        (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ : F.homSpan (.tensor X .empty) X)
        a c i j = 1 :=
  unitR_entry01 (R := R.gauge R.wordGauge) (R.wordGauge_J) X a c i j

/-- In the word gauge, the entries of the associator are `0` or `1`. -/
theorem wordGauge_assoc_entry01 (X Y Z : Word L) (a d : Lab) (i j) :
    (R.gauge R.wordGauge).map
        (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ :
          F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) a d i j = 0 ∨
      (R.gauge R.wordGauge).map
        (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ :
          F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) a d i j = 1 :=
  assoc_entry01 (R := R.gauge R.wordGauge) (R.wordGauge_J) X Y Z a d i j

end RegularFibre

end SymPlGH.Evaluation.Ordinary
