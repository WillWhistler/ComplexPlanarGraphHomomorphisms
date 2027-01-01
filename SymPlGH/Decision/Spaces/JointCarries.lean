module

public import SymPlGH.Decision.Spaces.Rigid
public import SymPlGH.Decision.Spaces.Equivariance

/-!
# Unitaries between two ordinary readings

Lemma 43.1, the joint calculation: necessity of the carrying condition for a pair of
tuples. Two ordinary readings `t` in dimension `m` and `t'` in dimension `n`
are compared by a unitary `u : ℂ^m → ℂ^n`, written as a rectangular matrix
with `uᴴ u = 1` and `u uᴴ = 1` (`IsUnitaryR`), so that no transport between
the two dimensions is needed. It acts on positive letters by `u`, on negative
letters by `ū`, and on words by Kronecker products (`actR`). If `u` carries
the generators of `t` to those of `t'` (`CarriesR`), it carries the ordinary
cups, caps and flips (`carriesR_std`) and hence every diagram
(`read_carriesR`) and every generated map.

At equal dimensions `actR` is `act id` (`actR_eq_act`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open scoped Matrix Kronecker
open Word OrderedCoordinateMatrix

/-- An ordinary reading of the generator family `G` in dimension `n`. -/
abbrev Reading (G : Word Bool → Word Bool → Type) (n : ℕ) : Type :=
  ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y

/-- A unitary from `ℂ^m` to `ℂ^n`, as a rectangular matrix. -/
def IsUnitaryR {m n : ℕ} (u : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  uᴴ * u = 1 ∧ u * uᴴ = 1

/-- The action of `u : ℂ^m → ℂ^n` on the coordinates of a word: `u` on a
positive letter, `ū` on a negative letter, Kronecker products on products. -/
def actR {m n : ℕ} (u : Matrix (Fin n) (Fin m) ℂ) : (W : Word Bool) →
    Matrix (Index (fun _ => n) W) (Index (fun _ => m) W) ℂ
  | .empty => 1
  | .letter b => if b then u else u.map star
  | .tensor X Y => actR u X ⊗ₖ actR u Y

/-- `u` carries the reading `t` to the reading `t'`. -/
def CarriesR {m n : ℕ} (u : Matrix (Fin n) (Fin m) ℂ) {G : Word Bool → Word Bool → Type}
    (t : Reading G m) (t' : Reading G n) : Prop :=
  ∀ {X Y : Word Bool} (g : G X Y), actR u Y * t g = t' g * actR u X

/-- The right action of `u` on a Boolean word is its action with the identity position map. -/
theorem actR_eq_act {n : ℕ} (u : Matrix (Fin n) (Fin n) ℂ) :
    ∀ W : Word Bool, actR u W = act id u W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    show actR u X ⊗ₖ actR u Y = act id u X ⊗ₖ act id u Y
    rw [actR_eq_act u X, actR_eq_act u Y]

/-- Carrying a pair of readings on the right is carrying it. -/
theorem carriesR_iff_carries {n : ℕ} (u : Matrix (Fin n) (Fin n) ℂ)
    {G : Word Bool → Word Bool → Type} (t t' : Reading G n) :
    CarriesR u t t' ↔ Carries (pos := id) u G t t' := by
  constructor
  · intro h X Y g
    have := h g
    rwa [actR_eq_act, actR_eq_act] at this
  · intro h X Y g
    rw [actR_eq_act, actR_eq_act]
    exact h g

/-- The right unitarity condition is unitarity. -/
theorem isUnitaryR_iff {n : ℕ} (u : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitaryR u ↔ u ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  constructor
  · intro h
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact h.2
  · intro h
    have h₁ := Matrix.mem_unitaryGroup_iff'.mp h
    have h₂ := Matrix.mem_unitaryGroup_iff.mp h
    rw [Matrix.star_eq_conjTranspose] at h₁ h₂
    exact ⟨h₁, h₂⟩

section Rect

variable {m n : ℕ}

/-- The conjugate transpose of the entrywise conjugate is the transpose. -/
theorem map_star_conjTranspose (u : Matrix (Fin n) (Fin m) ℂ) :
    (u.map star)ᴴ = uᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- For a unitary `u`, its action on every Boolean word is unitary. -/
theorem actR_unitary {u : Matrix (Fin n) (Fin m) ℂ} (hu : IsUnitaryR u) :
    ∀ W : Word Bool, (actR u W)ᴴ * actR u W = 1 ∧ actR u W * (actR u W)ᴴ = 1
  | .empty => by simp [actR]
  | .letter b => by
    cases b
    · show (u.map star)ᴴ * u.map star = 1 ∧ u.map star * (u.map star)ᴴ = 1
      rw [map_star_conjTranspose]
      have hc : uᴴ.map (starRingEnd ℂ) = uᵀ := by
        ext i j
        simp [Matrix.conjTranspose_apply]
      have e₁ : (uᴴ * u).map (starRingEnd ℂ) = 1 := by rw [hu.1]; simp
      have e₂ : (u * uᴴ).map (starRingEnd ℂ) = 1 := by rw [hu.2]; simp
      rw [Matrix.map_mul, hc] at e₁ e₂
      exact ⟨e₁, e₂⟩
    · exact hu
  | .tensor X Y => by
    obtain ⟨hX₁, hX₂⟩ := actR_unitary hu X
    obtain ⟨hY₁, hY₂⟩ := actR_unitary hu Y
    show (actR u X ⊗ₖ actR u Y)ᴴ * (actR u X ⊗ₖ actR u Y) = 1 ∧
      (actR u X ⊗ₖ actR u Y) * (actR u X ⊗ₖ actR u Y)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hX₁, hX₂, hY₁, hY₂]
    exact ⟨Matrix.one_kronecker_one, Matrix.one_kronecker_one⟩

/-- When `A Bᵀ = 1`, `A ⊗ B` sends the cup of size `m` to the cup of size `n`. -/
theorem cup_fixedR (A B : Matrix (Fin n) (Fin m) ℂ) (h : A * Bᵀ = 1) :
    (A ⊗ₖ B) * coevM (Equiv.refl (Fin m)) = coevM (Equiv.refl (Fin n)) := by
  ext ⟨a, c⟩ ⟨⟩
  have e := congrFun (congrFun h a) c
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [Matrix.transpose_apply] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, coevM, Matrix.of_apply, Equiv.refl_apply]
  have inner : ∀ x, (∑ y, A a x * B c y * (if x = y then (1 : ℂ) else 0)) = A a x * B c x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have : ¬ x = y := fun h => hy h.symm
      simp [this]
    · simp
  exact (Finset.sum_congr rfl fun x _ => inner x).trans e

/-- When `Aᵀ B = 1`, the cap of size `n` after `A ⊗ B` is the cap of size `m`. -/
theorem cap_fixedR (A B : Matrix (Fin n) (Fin m) ℂ) (h : Aᵀ * B = 1) :
    evM (Equiv.refl (Fin n)) * (A ⊗ₖ B) = evM (Equiv.refl (Fin m)) := by
  ext ⟨⟩ ⟨c, d⟩
  have e := congrFun (congrFun h c) d
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [Matrix.transpose_apply] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, evM, Matrix.of_apply, Equiv.refl_apply]
  have inner : ∀ x, (∑ y, (if x = y then (1 : ℂ) else 0) * (A x c * B y d)) = A x c * B x d := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have : ¬ x = y := fun h => hy h.symm
      simp [this]
    · simp
  exact (Finset.sum_congr rfl fun x _ => inner x).trans e

/-- The flip is natural for Kronecker products. -/
theorem flip_naturalR {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A B : Matrix β α ℂ) :
    (B ⊗ₖ A) * ofEquiv (Equiv.prodComm α α) = ofEquiv (Equiv.prodComm β β) * (A ⊗ₖ B) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id]
  exact mul_comm _ _

variable {G : Word Bool → Word Bool → Type}

/-- A unitary carrying the given generators carries the standard generators. -/
theorem carriesR_std {u : Matrix (Fin n) (Fin m) ℂ} (hu : IsUnitaryR u)
    {t : Reading G m} {t' : Reading G n} (h : CarriesR u t t') :
    CarriesR (G := Std G) u (stdRead m t) (stdRead n t') := by
  have h₁ : u * (u.map star)ᵀ = 1 := by
    have := hu.2
    rwa [Matrix.conjTranspose] at this
  have h₂ : u.map star * uᵀ = 1 := by
    have := congrArg Matrix.transpose h₁
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have h₃ : (u.map star)ᵀ * u = 1 := by
    have := hu.1
    rwa [Matrix.conjTranspose] at this
  have h₄ : uᵀ * u.map star = 1 := by
    have := congrArg Matrix.transpose h₃
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  intro X Y g
  cases g with
  | given g => exact h g
  | coev b =>
    cases b
    · show (u.map star ⊗ₖ u) * coevM (Equiv.refl (Fin m)) = coevM (Equiv.refl (Fin n)) * 1
      rw [Matrix.mul_one]; exact cup_fixedR _ _ h₂
    · show (u ⊗ₖ u.map star) * coevM (Equiv.refl (Fin m)) = coevM (Equiv.refl (Fin n)) * 1
      rw [Matrix.mul_one]; exact cup_fixedR _ _ h₁
  | ev b =>
    cases b
    · show (1 : Matrix Unit Unit ℂ) * evM (Equiv.refl (Fin m)) =
        evM (Equiv.refl (Fin n)) * (u ⊗ₖ u.map star)
      rw [Matrix.one_mul, cap_fixedR _ _ h₄]
    · show (1 : Matrix Unit Unit ℂ) * evM (Equiv.refl (Fin m)) =
        evM (Equiv.refl (Fin n)) * (u.map star ⊗ₖ u)
      rw [Matrix.one_mul, cap_fixedR _ _ h₃]
  | flip a b =>
    cases a <;> cases b <;> exact flip_naturalR _ _

/-- The action of a matrix commutes with the associativity identification. -/
theorem actR_assoc (u : Matrix (Fin n) (Fin m) ℂ) (X Y Z : Word Bool) :
    actR u (.tensor X (.tensor Y Z)) * ofEquiv (Equiv.prodAssoc (Index (fun _ => m) X)
        (Index (fun _ => m) Y) (Index (fun _ => m) Z)) =
      ofEquiv (Equiv.prodAssoc (Index (fun _ => n) X) (Index (fun _ => n) Y)
        (Index (fun _ => n) Z)) * actR u (.tensor (.tensor X Y) Z) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [actR, Matrix.kroneckerMap_apply, mul_assoc]

/-- The action of a matrix commutes with the left unit identification. -/
theorem actR_unitL (u : Matrix (Fin n) (Fin m) ℂ) (X : Word Bool) :
    actR u X * ofEquiv (Equiv.uniqueProd (Index (fun _ => m) X) Unit) =
      ofEquiv (Equiv.uniqueProd (Index (fun _ => n) X) Unit) * actR u (.tensor .empty X) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext x ⟨⟨⟩, x'⟩
  simp [actR, Matrix.kroneckerMap_apply]

/-- The action of a matrix commutes with the right unit identification. -/
theorem actR_unitR (u : Matrix (Fin n) (Fin m) ℂ) (X : Word Bool) :
    actR u X * ofEquiv (Equiv.prodUnique (Index (fun _ => m) X) Unit) =
      ofEquiv (Equiv.prodUnique (Index (fun _ => n) X) Unit) * actR u (.tensor X .empty) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext x ⟨x', ⟨⟩⟩
  simp [actR, Matrix.kroneckerMap_apply]

/-- Adjoints of maps intertwined by rectangular unitaries. -/
theorem adjoint_intertwineR {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    {A : Matrix α' α ℂ} {B : Matrix β' β ℂ} {g : Matrix β α ℂ} {g' : Matrix β' α' ℂ}
    (hA : A * Aᴴ = 1) (hB : Bᴴ * B = 1)
    (h : B * g = g' * A) : A * gᴴ = g'ᴴ * B := by
  have e : g = Bᴴ * (g' * A) := by rw [← h, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  rw [e, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul]

/-- **Necessity of the carrying condition** for two readings (Lemma 43.1): a unitary carrying
the generators carries every diagram. -/
theorem read_carriesR {u : Matrix (Fin n) (Fin m) ℂ} (hu : IsUnitaryR u)
    {t : Reading G m} {t' : Reading G n} (h : CarriesR u t t') {X Y : Word Bool}
    (D : Diagram (Std G) X Y) :
    actR u Y * (reading (Std G) (stdRead m t)).read' D =
      (reading (Std G) (stdRead n t')).read' D * actR u X := by
  have hs : CarriesR (G := Std G) u (stdRead m t) (stdRead n t') := carriesR_std hu h
  induction D with
  | gen g => exact hs g
  | id X => simp [Alphabet.read']
  | assoc X Y Z => exact actR_assoc u X Y Z
  | unitL X => exact actR_unitL u X
  | unitR X => exact actR_unitR u X
  | comp g k ihg ihk =>
    simp only [Alphabet.read']
    rw [← Matrix.mul_assoc, ihk, Matrix.mul_assoc, ihg, Matrix.mul_assoc]
  | tensor g k ihg ihk =>
    simp only [Alphabet.read', actR]
    rw [← Matrix.mul_kronecker_mul, ihg, ihk, Matrix.mul_kronecker_mul]
  | @adjoint X Y g ih =>
    simp only [Alphabet.read']
    exact adjoint_intertwineR (actR_unitary hu X).2 (actR_unitary hu Y).1 ih

end Rect

end SymPlGH.Decision.Spaces
