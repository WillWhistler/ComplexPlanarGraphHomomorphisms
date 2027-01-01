module

public import SymPlGH.Evaluation.Frames.WordOpening

@[expose] public section

attribute [local simp] Function.swap

/-!
# Literal maps intertwined by the opening of words

See Lemma 13.19. A literal map `M` between two words is intertwined
with a physical map `g` (both in coordinates of the code) when the opening carries `g` on the
physical wires to `M` on the literal coordinates, with a projection `Q` of the regular summand as
the multiplicity: `(M ⊗ Q) U_X = U_Y (Q ⊗ g)` (`WordOpening.Intertwines`). Intertwined pairs are
closed under sums, scalars, composition and adjoints.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces
open scoped Matrix Kronecker
open OrderedCoordinateMatrix

namespace WordOpening

variable {n : ℕ} (R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n + 2) → Fin (n + 2))
local notation "I[" w "]" => Word.Index (fun _ : Bool => n + 2) w
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "U" => wordOpen R square braid self fix natural

/-- The literal map `M` and the physical map `g` are intertwined by the opening, with multiplicity
projection `Q`. -/
def Intertwines (Q : Matrix H H ℂ) {X Y : Word Bool} (M g : Matrix I[Y] I[X] ℂ) : Prop :=
  (M ⊗ₖ Q) * U X = U Y * (Q ⊗ₖ g)

variable {R square braid self fix natural}
variable {Q : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ}

/-- Intertwined pairs are closed under sums. -/
theorem Intertwines.add {X Y : Word Bool} {M g M' g' : Matrix I[Y] I[X] ℂ}
    (h : Intertwines R square braid self fix natural Q M g)
    (h' : Intertwines R square braid self fix natural Q M' g') :
    Intertwines R square braid self fix natural Q (M + M') (g + g') := by
  unfold Intertwines at *
  rw [Matrix.add_kronecker, Matrix.add_mul, h, h', Matrix.kronecker_add, Matrix.mul_add]

/-- Intertwined pairs are closed under scalar multiples. -/
theorem Intertwines.smul {X Y : Word Bool} {M g : Matrix I[Y] I[X] ℂ} (c : ℂ)
    (h : Intertwines R square braid self fix natural Q M g) :
    Intertwines R square braid self fix natural Q (c • M) (c • g) := by
  unfold Intertwines at *
  rw [Matrix.smul_kronecker, Matrix.smul_mul, h, Matrix.kronecker_smul, Matrix.mul_smul]

/-- The zero maps are intertwined. -/
theorem Intertwines.zero (X Y : Word Bool) :
    Intertwines R square braid self fix natural Q (0 : Matrix I[Y] I[X] ℂ) 0 := by
  unfold Intertwines
  rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.kronecker_zero, Matrix.mul_zero]

/-- For an idempotent `Q`, intertwined pairs are closed under composition. -/
theorem Intertwines.comp (idem : Q * Q = Q) {X Y Z : Word Bool} {M g : Matrix I[Y] I[X] ℂ}
    {M' g' : Matrix I[Z] I[Y] ℂ}
    (h : Intertwines R square braid self fix natural Q M g)
    (h' : Intertwines R square braid self fix natural Q M' g') :
    Intertwines R square braid self fix natural Q (M' * M) (g' * g) := by
  unfold Intertwines at *
  rw [show (M' * M) ⊗ₖ Q = (M' ⊗ₖ Q) * (M ⊗ₖ Q) by rw [← Matrix.mul_kronecker_mul, idem],
    Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, idem]

/-- For a self-adjoint `Q` absorbed by the opening projection, intertwined pairs are closed under
    adjoints. -/
theorem Intertwines.adjoint (adjQ : Qᴴ = Q) (left : O * Q = Q) (right : Q * O = Q)
    {X Y : Word Bool} {M g : Matrix I[Y] I[X] ℂ}
    (h : Intertwines R square braid self fix natural Q M g) :
    Intertwines R square braid self fix natural Q Mᴴ gᴴ := by
  unfold Intertwines at *
  obtain ⟨dX, rX⟩ := wordOpen_projections R square braid self fix natural X
  obtain ⟨dY, rY⟩ := wordOpen_projections R square braid self fix natural Y
  have lift : (Mᴴ ⊗ₖ Q) = U X * (U X)ᴴ * (Mᴴ ⊗ₖ Q) := by
    rw [rX, ← Matrix.mul_kronecker_mul, Matrix.one_mul, left]
  have adj := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, adjQ] at adj
  calc (Mᴴ ⊗ₖ Q) * U Y = U X * ((U X)ᴴ * (Mᴴ ⊗ₖ Q)) * U Y := by
        conv_lhs => rw [lift]
        simp only [Matrix.mul_assoc]
    _ = U X * ((Q ⊗ₖ gᴴ) * ((U Y)ᴴ * U Y)) := by
        rw [adj]; simp only [Matrix.mul_assoc]
    _ = U X * (Q ⊗ₖ gᴴ) := by
        rw [dY, ← Matrix.mul_kronecker_mul, right, Matrix.mul_one]

/-- Intertwined pairs are closed under tensor products. -/
theorem Intertwines.tensor {X Y Z W : Word Bool} {M g : Matrix I[Y] I[X] ℂ}
    {N h : Matrix I[W] I[Z] ℂ}
    (hM : Intertwines R square braid self fix natural Q M g)
    (hN : Intertwines R square braid self fix natural Q N h) :
    Intertwines R square braid self fix natural Q (X := .tensor X Z) (Y := .tensor Y W)
      (M ⊗ₖ N) (g ⊗ₖ h) := by
  unfold Intertwines at *
  simp only [wordOpen]
  have s1 : ((M ⊗ₖ N) ⊗ₖ Q : Matrix ((I[Y] × I[W]) × H) ((I[X] × I[Z]) × H) ℂ) =
      (M ⊗ₖ (N ⊗ₖ Q)).submatrix (Equiv.prodAssoc I[Y] I[W] H) (Equiv.prodAssoc I[X] I[Z] H) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [mul_assoc]
  have s2 : (M ⊗ₖ (Q ⊗ₖ h) : Matrix (I[Y] × (H × I[W])) (I[X] × (H × I[Z])) ℂ) =
      ((M ⊗ₖ Q) ⊗ₖ h).submatrix (Equiv.prodAssoc I[Y] H I[W]).symm
        (Equiv.prodAssoc I[X] H I[Z]).symm := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [mul_assoc]
  have s3 : (Q ⊗ₖ (g ⊗ₖ h) : Matrix (H × (I[Y] × I[W])) (H × (I[X] × I[Z])) ℂ) =
      ((Q ⊗ₖ g) ⊗ₖ h).submatrix (Equiv.prodAssoc H I[Y] I[W]).symm
        (Equiv.prodAssoc H I[X] I[Z]).symm := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [mul_assoc]
  have firstStep : (M ⊗ₖ (N ⊗ₖ Q)).submatrix (Equiv.prodAssoc I[Y] I[W] H)
        (Equiv.prodAssoc I[X] I[Z] H) *
      (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ U Z).submatrix (Equiv.prodAssoc I[X] I[Z] H) id) =
      (((1 : Matrix I[Y] I[Y] ℂ) ⊗ₖ U W).submatrix (Equiv.prodAssoc I[Y] I[W] H) id) *
        (M ⊗ₖ (Q ⊗ₖ h)) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hN]
    change (_ : Matrix _ _ ℂ) = (((1 : Matrix I[Y] I[Y] ℂ) ⊗ₖ U W) * (M ⊗ₖ (Q ⊗ₖ h))).submatrix
      (Equiv.prodAssoc I[Y] I[W] H) id
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have secondStep : (M ⊗ₖ (Q ⊗ₖ h)) *
      ((U X ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)).submatrix (Equiv.prodAssoc I[X] H I[Z]).symm
        (Equiv.prodAssoc H I[X] I[Z]).symm) =
      ((U Y ⊗ₖ (1 : Matrix I[W] I[W] ℂ)).submatrix (Equiv.prodAssoc I[Y] H I[W]).symm
        (Equiv.prodAssoc H I[Y] I[W]).symm) * (Q ⊗ₖ (g ⊗ₖ h)) := by
    rw [s2, s3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hM, Matrix.mul_one, Matrix.one_mul]
  rw [s1, ← Matrix.mul_assoc, firstStep, Matrix.mul_assoc, secondStep, Matrix.mul_assoc]

/-- Entrywise formula for the opening of a tensor word as a contracted product of the openings of
    the two words. -/
theorem wordOpen_tensor_apply (X Z : Word Bool) (i : I[X]) (k : I[Z]) (x y : H) (a : I[X]) (c : I[Z]) :
    U (.tensor X Z) ((i, k), x) (y, (a, c)) = ∑ x₁, U X (i, x₁) (y, a) * U Z (k, x) (x₁, c) := by
  simp only [wordOpen, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, one_mul, mul_one]
  ring

/-- Entrywise formula for the opening of a triple tensor word, contracted along the middle colours. -/
theorem wordOpen_assoc_apply (X Y Z : Word Bool) (i : I[X]) (j : I[Y]) (k : I[Z]) (x y : H)
    (a : I[X]) (b : I[Y]) (c : I[Z]) :
    U (.tensor (.tensor X Y) Z) (((i, j), k), x) (y, ((a, b), c)) =
      U (.tensor X (.tensor Y Z)) ((i, (j, k)), x) (y, (a, (b, c))) := by
  rw [wordOpen_tensor_apply (.tensor X Y) Z (i, j) k x y (a, b) c,
    wordOpen_tensor_apply X (.tensor Y Z) i (j, k) x y a (b, c)]
  calc ∑ x₁, U (.tensor X Y) ((i, j), x₁) (y, (a, b)) * U Z (k, x) (x₁, c)
      = ∑ x₁, ∑ x₂, U X (i, x₂) (y, a) * U Y (j, x₁) (x₂, b) * U Z (k, x) (x₁, c) :=
        Finset.sum_congr rfl fun x₁ _ => by rw [wordOpen_tensor_apply X Y i j x₁ y a b, Finset.sum_mul]
    _ = ∑ x₂, ∑ x₁, U X (i, x₂) (y, a) * U Y (j, x₁) (x₂, b) * U Z (k, x) (x₁, c) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x₂ _ => by
        rw [wordOpen_tensor_apply Y Z j k x x₂ b c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- The matrix of an equivalence tensored with an identity is the matrix of the product
    equivalence. -/
theorem ofEquiv_kronecker_one {A B C : Type} [Fintype A] [DecidableEq B] [Fintype C] [DecidableEq C]
    (e : A ≃ B) :
    (ofEquiv e ⊗ₖ (1 : Matrix C C ℂ)) = ofEquiv (e.prodCongr (Equiv.refl C)) := by
  ext ⟨b, c⟩ ⟨a, c'⟩
  simp only [ofEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- An identity tensored with the matrix of an equivalence is the matrix of the product
    equivalence. -/
theorem one_kronecker_ofEquiv {A B C : Type} [Fintype A] [DecidableEq B] [Fintype C] [DecidableEq C]
    (e : A ≃ B) :
    ((1 : Matrix C C ℂ) ⊗ₖ ofEquiv e) = ofEquiv ((Equiv.refl C).prodCongr e) := by
  ext ⟨c, b⟩ ⟨c', a⟩
  simp only [ofEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id, Prod.mk.injEq]
  split_ifs <;> simp_all

variable (R square braid self fix natural) in
/-- The multiplicity projection commutes with every opening. -/
def QComm (Q : Matrix H H ℂ) : Prop :=
  ∀ w : Word Bool, U w * (Q ⊗ₖ (1 : Matrix I[w] I[w] ℂ)) = ((1 : Matrix I[w] I[w] ℂ) ⊗ₖ Q) * U w

/-- The opening intertwines the identity of every word. -/
theorem intertwines_one (hQ : QComm R square braid self fix natural Q) (X : Word Bool) :
    Intertwines R square braid self fix natural Q (1 : Matrix I[X] I[X] ℂ) 1 :=
  (hQ X).symm

/-- A permutation intertwined with itself on the openings, without multiplicity, is intertwined with
any commuting multiplicity. -/
theorem intertwines_of_pure (hQ : QComm R square braid self fix natural Q) {X Y : Word Bool}
    (M : Matrix I[Y] I[X] ℂ)
    (pure : (M ⊗ₖ (1 : Matrix H H ℂ)) * U X = U Y * ((1 : Matrix H H ℂ) ⊗ₖ M)) :
    Intertwines R square braid self fix natural Q M M := by
  unfold Intertwines
  calc (M ⊗ₖ Q) * U X = (M ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ Q) * U X) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = U Y * (Q ⊗ₖ M) := by
        rw [← hQ X, ← Matrix.mul_assoc, pure, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]

/-- The opening intertwines the associators of words. -/
theorem intertwines_assoc (hQ : QComm R square braid self fix natural Q) (X Y Z : Word Bool) :
    Intertwines R square braid self fix natural Q (X := .tensor (.tensor X Y) Z)
      (Y := .tensor X (.tensor Y Z)) (ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]))
      (ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])) := by
  refine intertwines_of_pure hQ _ ?_
  rw [ofEquiv_kronecker_one, one_kronecker_ofEquiv, ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨i, j, k⟩, x⟩ ⟨y, ⟨a, b⟩, c⟩
  exact wordOpen_assoc_apply X Y Z i j k x y a b c

/-- An intertwined pair with the regular summand as multiplicity stays intertwined with a smaller
commuting multiplicity. -/
theorem Intertwines.restrict (hQ : QComm R square braid self fix natural Q) (le : Q * O = Q)
    {X Y : Word Bool} {M g : Matrix I[Y] I[X] ℂ}
    (h : Intertwines R square braid self fix natural O M g) :
    Intertwines R square braid self fix natural Q M g := by
  unfold Intertwines at *
  calc (M ⊗ₖ Q) * U X = ((1 : Matrix I[Y] I[Y] ℂ) ⊗ₖ Q) * ((M ⊗ₖ O) * U X) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, le]
    _ = U Y * (Q ⊗ₖ g) := by
        rw [h, ← Matrix.mul_assoc, ← hQ Y, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, le,
          Matrix.one_mul]

/-- Being intertwined is invariant under equality of the two maps. -/
theorem Intertwines.congr {X Y : Word Bool} {M M' g g' : Matrix I[Y] I[X] ℂ} (hM : M = M') (hg : g = g')
    (h : Intertwines R square braid self fix natural Q M g) :
    Intertwines R square braid self fix natural Q M' g' := by
  subst hM hg; exact h

end WordOpening

end SymPlGH.Evaluation.Frames
