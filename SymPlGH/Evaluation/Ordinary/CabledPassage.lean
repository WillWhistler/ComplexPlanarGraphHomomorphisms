module

public import SymPlGH.Decision.Spaces.Diagram

/-!
# The cabled passage of a probe through typed words

Lemmas 17.7 and 17.16 and
Lemma 17.3 (the cabled host passages). A probe of
dimension `m` passes each letter `ℓ` of a typed alphabet by a matrix
`c ℓ : ℓ ⊗ E ← E ⊗ ℓ` (for the parity palette: `c_A` with the blocks `P_{yx}`
and `c_X` with the blocks `M_{yx}`). The passage through a word is the cabled
passage (`cable`): through `X ⊗ Y` the probe first passes `X`, then `Y`,
which is the hexagon identity, here the definition; through the empty word
it is the identity.

`passageNatural_of_mem`: if every letter passage is unitary and the passage
is natural for every specified map, then it is natural for every generated
map (composites, tensor products, adjoints, the coherence maps and linear
combinations). So naturality of the passage on the generated category is
checked on the generators of the palette Lemma 17.7. `cable_unitary`:
the cabled passage is unitary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

set_option linter.unusedSimpArgs false

variable {L : Type} (F : Alphabet L) (m : ℕ)
  (c : ∀ ℓ : L, Matrix (Fin (F.dim ℓ) × Fin m) (Fin m × Fin (F.dim ℓ)) ℂ)

/-- **The cabled passage** of the probe through a word Lemma 17.3: the
hexagon identity is its definition on a tensor word. -/
def cable : ∀ W : Word L, Matrix (Index F.dim W × Fin m) (Fin m × Index F.dim W) ℂ
  | .empty => Matrix.of fun p q => if p.2 = q.1 then 1 else 0
  | .letter ℓ => c ℓ
  | .tensor X Y => Matrix.of fun p q =>
      ∑ e₁, cable X (p.1.1, e₁) (q.1, q.2.1) * cable Y (p.1.2, p.2) (e₁, q.2.2)

/-- Entrywise formula for the cable of a tensor word: the cable of `X` and of `Y` contracted along
    the middle colour. -/
theorem cable_tensor_apply (X Y : Word L) (x : Index F.dim X) (y : Index F.dim Y) (e' e : Fin m)
    (x₀ : Index F.dim X) (y₀ : Index F.dim Y) :
    cable F m c (.tensor X Y) ((x, y), e') (e, (x₀, y₀)) =
      ∑ e₁, cable F m c X (x, e₁) (e, x₀) * cable F m c Y (y, e') (e₁, y₀) := rfl

/-- Naturality of the passage for a map `g : X → Y`:
`(g ⊗ I) c_X = c_Y (I ⊗ g)`. -/
def PassageNatural {X Y : Word L} (g : Mat F.dim X Y) : Prop :=
  (g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * cable F m c X =
    cable F m c Y * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ g)

/-- Entrywise formula for `(g ⊗ₖ 1) * cable X`. -/
theorem kron_one_mul_apply {X Y : Word L} (g : Mat F.dim X Y) (y : Index F.dim Y) (e' : Fin m)
    (q : Fin m × Index F.dim X) :
    ((g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * cable F m c X) (y, e') q =
      ∑ x', g y x' * cable F m c X (x', e') q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single e']
  · simp [kroneckerMap_apply]
  · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- Entrywise formula for `cable Y * (1 ⊗ₖ g)`. -/
theorem mul_one_kron_apply {X Y : Word L} (g : Mat F.dim X Y) (p : Index F.dim Y × Fin m)
    (e : Fin m) (x : Index F.dim X) :
    (cable F m c Y * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ g)) p (e, x) =
      ∑ y', cable F m c Y p (e, y') * g y' x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp [kroneckerMap_apply]
  · intro b _ hb
    exact Finset.sum_eq_zero fun y' _ => by simp [kroneckerMap_apply, Matrix.one_apply, hb]
  · simp

/-- Naturality in coordinates. -/
theorem passageNatural_iff {X Y : Word L} (g : Mat F.dim X Y) :
    PassageNatural F m c g ↔ ∀ y e' e x,
      ∑ x', g y x' * cable F m c X (x', e') (e, x) = ∑ y', cable F m c Y (y, e') (e, y') * g y' x := by
  unfold PassageNatural
  constructor
  · intro h y e' e x
    have := congrFun (congrFun h (y, e')) (e, x)
    rwa [kron_one_mul_apply, mul_one_kron_apply] at this
  · intro h
    ext ⟨y, e'⟩ ⟨e, x⟩
    rw [kron_one_mul_apply, mul_one_kron_apply]
    exact h y e' e x

variable {F m c}

/-- Maps natural for the cabled passage are closed under composition. -/
theorem PassageNatural.comp {X Y Z : Word L} {g : Mat F.dim X Y} {h : Mat F.dim Y Z}
    (hg : PassageNatural F m c g) (hh : PassageNatural F m c h) : PassageNatural F m c (h * g) := by
  unfold PassageNatural at *
  rw [show (h * g) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) =
        (h ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * (g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.mul_one],
    show (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (h * g) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ h) * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ g) by
      rw [← mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hh, Matrix.mul_assoc]

/-- Identities are natural for the cabled passage. -/
theorem passageNatural_one (X : Word L) : PassageNatural F m c (1 : Mat F.dim X X) := by
  unfold PassageNatural
  rw [one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- Maps natural for the cabled passage are closed under sums. -/
theorem PassageNatural.add {X Y : Word L} {g h : Mat F.dim X Y} (hg : PassageNatural F m c g)
    (hh : PassageNatural F m c h) : PassageNatural F m c (g + h) := by
  unfold PassageNatural at *
  rw [add_kronecker, kronecker_add, Matrix.add_mul, Matrix.mul_add, hg, hh]

/-- Maps natural for the cabled passage are closed under scalar multiples. -/
theorem PassageNatural.smul {X Y : Word L} (r : ℂ) {g : Mat F.dim X Y}
    (hg : PassageNatural F m c g) : PassageNatural F m c (r • g) := by
  unfold PassageNatural at *
  rw [smul_kronecker, kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, hg]

/-- The zero map is natural for the cabled passage. -/
theorem passageNatural_zero {X Y : Word L} : PassageNatural F m c (0 : Mat F.dim X Y) := by
  unfold PassageNatural
  rw [zero_kronecker, kronecker_zero, Matrix.zero_mul, Matrix.mul_zero]

/-- Maps natural for the cabled passage are closed under tensor products. -/
theorem PassageNatural.tensor {X Y Z W : Word L} {g : Mat F.dim X Y} {h : Mat F.dim Z W}
    (hg : PassageNatural F m c g) (hh : PassageNatural F m c h) :
    PassageNatural F m c (X := .tensor X Z) (Y := .tensor Y W) (g ⊗ₖ h) := by
  rw [passageNatural_iff] at *
  rintro ⟨y, w⟩ e' e ⟨x, z⟩
  have l : ∑ p : Index F.dim X × Index F.dim Z,
      (g ⊗ₖ h) (y, w) p * cable F m c (.tensor X Z) (p, e') (e, (x, z)) =
      ∑ p : Index F.dim X × Index F.dim Z × Fin m, g y p.1 * h w p.2.1 *
        (cable F m c X (p.1, p.2.2) (e, x) * cable F m c Z (p.2.1, e') (p.2.2, z)) := by
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, cable, Matrix.of_apply, Finset.mul_sum]
  have l' : (∑ e₁, (∑ x', g y x' * cable F m c X (x', e₁) (e, x)) *
      (∑ z', h w z' * cable F m c Z (z', e') (e₁, z))) =
      ∑ q : Fin m × Index F.dim X × Index F.dim Z, g y q.2.1 * cable F m c X (q.2.1, q.1) (e, x) *
        (h w q.2.2 * cable F m c Z (q.2.2, e') (q.1, z)) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have r : ∑ q : Index F.dim Y × Index F.dim W,
      cable F m c (.tensor Y W) ((y, w), e') (e, q) * (g ⊗ₖ h) q (x, z) =
      ∑ p : Index F.dim Y × Index F.dim W × Fin m,
        cable F m c Y (y, p.2.2) (e, p.1) * cable F m c W (w, e') (p.2.2, p.2.1) *
          (g p.1 x * h p.2.1 z) := by
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, cable, Matrix.of_apply, Finset.sum_mul]
  have r' : (∑ e₁, (∑ y', cable F m c Y (y, e₁) (e, y') * g y' x) *
      (∑ w', cable F m c W (w, e') (e₁, w') * h w' z)) =
      ∑ q : Fin m × Index F.dim Y × Index F.dim W, cable F m c Y (y, q.1) (e, q.2.1) * g q.2.1 x *
        (cable F m c W (w, e') (q.1, q.2.2) * h q.2.2 z) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have mid : (∑ e₁, (∑ x', g y x' * cable F m c X (x', e₁) (e, x)) *
      (∑ z', h w z' * cable F m c Z (z', e') (e₁, z))) =
      ∑ e₁, (∑ y', cable F m c Y (y, e₁) (e, y') * g y' x) *
        (∑ w', cable F m c W (w, e') (e₁, w') * h w' z) := by
    simp only [hg, hh]
  rw [l, r]
  rw [l', r'] at mid
  calc _ = ∑ q : Fin m × Index F.dim X × Index F.dim Z, g y q.2.1 * cable F m c X (q.2.1, q.1) (e, x) *
        (h w q.2.2 * cable F m c Z (q.2.2, e') (q.1, z)) :=
        Fintype.sum_equiv
          { toFun := fun p => (p.2.2, p.1, p.2.1)
            invFun := fun q => (q.2.1, q.2.2, q.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun p => by simp only [Equiv.coe_fn_mk]; ring
    _ = _ := mid
    _ = _ := Fintype.sum_equiv
          { toFun := fun q => (q.2.1, q.2.2, q.1)
            invFun := fun p => (p.2.2, p.1, p.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun q => by simp only [Equiv.coe_fn_mk]; ring

/-- The associator is natural for the cabled passage. -/
theorem passageNatural_assoc (X Y Z : Word L) :
    PassageNatural F m c (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z))) := by
  rw [passageNatural_iff]
  rintro ⟨x, y, z⟩ e' e ⟨⟨x₀, y₀⟩, z₀⟩
  rw [Fintype.sum_eq_single ((x, y), z), Fintype.sum_eq_single (x₀, (y₀, z₀))]
  · simp only [ofEquiv_apply, Equiv.prodAssoc_apply, ↓reduceIte, one_mul, mul_one]
    change (∑ e₁, cable F m c (.tensor X Y) ((x, y), e₁) (e, (x₀, y₀)) *
        cable F m c Z (z, e') (e₁, z₀)) =
      ∑ e₂, cable F m c X (x, e₂) (e, x₀) * cable F m c (.tensor Y Z) ((y, z), e') (e₂, (y₀, z₀))
    have l : (∑ e₁, cable F m c (.tensor X Y) ((x, y), e₁) (e, (x₀, y₀)) *
        cable F m c Z (z, e') (e₁, z₀)) = ∑ p : Fin m × Fin m,
          cable F m c X (x, p.2) (e, x₀) * cable F m c Y (y, p.1) (p.2, y₀) *
            cable F m c Z (z, e') (p.1, z₀) := by
      simp only [cable, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    have r : (∑ e₂, cable F m c X (x, e₂) (e, x₀) *
        cable F m c (.tensor Y Z) ((y, z), e') (e₂, (y₀, z₀))) = ∑ p : Fin m × Fin m,
          cable F m c X (x, p.1) (e, x₀) * (cable F m c Y (y, p.2) (p.1, y₀) *
            cable F m c Z (z, e') (p.2, z₀)) := by
      simp only [cable, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
    rw [l, r]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  · rintro ⟨x', y', z'⟩ hne
    simp only [ofEquiv_apply, Equiv.prodAssoc_apply]
    rw [ite_eq_right_iff.mpr]
    · simp
    · intro h; exfalso; apply hne
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rintro ⟨⟨x', y'⟩, z'⟩ hne
    simp only [ofEquiv_apply, Equiv.prodAssoc_apply]
    rw [ite_eq_right_iff.mpr]
    · simp
    · intro h; exfalso; apply hne
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- The left unitor is natural for the cabled passage. -/
theorem passageNatural_unitL (X : Word L) :
    PassageNatural F m c (X := .tensor .empty X) (Y := X)
      (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit)) := by
  rw [passageNatural_iff]
  rintro x e' e ⟨u, x₀⟩
  rw [Fintype.sum_eq_single ((), x), Finset.sum_eq_single x₀]
  · simp [cable_tensor_apply, cable]
  · intro x' _ hne; simp [hne, Ne.symm hne]
  · simp
  · rintro ⟨u', x'⟩ hne
    have : x' ≠ x := fun h => hne (by subst h; rfl)
    simp [this, Ne.symm this]

/-- The right unitor is natural for the cabled passage. -/
theorem passageNatural_unitR (X : Word L) :
    PassageNatural F m c (X := .tensor X .empty) (Y := X)
      (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit)) := by
  rw [passageNatural_iff]
  rintro x e' e ⟨x₀, u⟩
  rw [Fintype.sum_eq_single (x, ()), Finset.sum_eq_single x₀]
  · simp [cable_tensor_apply, cable]
  · intro x' _ hne; simp [hne, Ne.symm hne]
  · simp
  · rintro ⟨x', u'⟩ hne
    have : x' ≠ x := fun h => hne (by subst h; rfl)
    simp [this, Ne.symm this]

/-- The cabled passage is unitary when every letter passage is. -/
theorem cable_unitary (unitary : ∀ ℓ, (c ℓ)ᴴ * c ℓ = 1) :
    ∀ W : Word L, (cable F m c W)ᴴ * cable F m c W = 1
  | .empty => by
    ext ⟨e, u⟩ ⟨e', u'⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, cable, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h : e = e'
    · simp [h]
    · simp [h, Ne.symm h]
  | .letter ℓ => unitary ℓ
  | .tensor X Y => by
    have hX := cable_unitary unitary X
    have hY := cable_unitary unitary Y
    ext ⟨e, x, y⟩ ⟨e₀, x₀, y₀⟩
    have gX : ∑ e₁, ∑ x', star (cable F m c X (x', e₁) (e, x)) * cable F m c X (x', e₁) (e₀, x₀) =
        if e = e₀ ∧ x = x₀ then 1 else 0 := by
      have := congrFun (congrFun hX (e, x)) (e₀, x₀)
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
        Prod.mk.injEq] at this
      rw [Finset.sum_comm, this]
    have gY : ∀ e₁ e₂, ∑ y', ∑ e', star (cable F m c Y (y', e') (e₁, y)) * cable F m c Y (y', e') (e₂, y₀) =
        if e₁ = e₂ ∧ y = y₀ then 1 else 0 := by
      intro e₁ e₂
      have := congrFun (congrFun hY (e₁, y)) (e₂, y₀)
      simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
        Prod.mk.injEq] using this
    have expand : ((cable F m c (.tensor X Y))ᴴ * cable F m c (.tensor X Y)) (e, x, y) (e₀, x₀, y₀) =
        ∑ e₁, ∑ e₂, (∑ x', star (cable F m c X (x', e₁) (e, x)) * cable F m c X (x', e₂) (e₀, x₀)) *
          ∑ y', ∑ e', star (cable F m c Y (y', e') (e₁, y)) * cable F m c Y (y', e') (e₂, y₀) := by
      have lhs : ((cable F m c (.tensor X Y))ᴴ * cable F m c (.tensor X Y)) (e, x, y) (e₀, x₀, y₀) =
          ∑ p : Index F.dim X × Index F.dim Y × Fin m × Fin m × Fin m,
            star (cable F m c X (p.1, p.2.2.2.1) (e, x)) * star (cable F m c Y (p.2.1, p.2.2.1) (p.2.2.2.1, y)) *
              (cable F m c X (p.1, p.2.2.2.2) (e₀, x₀) * cable F m c Y (p.2.1, p.2.2.1) (p.2.2.2.2, y₀)) := by
        rw [show cable F m c (.tensor X Y) = Matrix.of fun p q =>
            ∑ e₁, cable F m c X (p.1.1, e₁) (q.1, q.2.1) * cable F m c Y (p.1.2, p.2) (e₁, q.2.2)
            from rfl]
        simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.of_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have rhs : (∑ e₁, ∑ e₂, (∑ x', star (cable F m c X (x', e₁) (e, x)) * cable F m c X (x', e₂) (e₀, x₀)) *
          ∑ y', ∑ e', star (cable F m c Y (y', e') (e₁, y)) * cable F m c Y (y', e') (e₂, y₀)) =
          ∑ q : Fin m × Fin m × Index F.dim Y × Fin m × Index F.dim X,
            star (cable F m c X (q.2.2.2.2, q.1) (e, x)) * cable F m c X (q.2.2.2.2, q.2.1) (e₀, x₀) *
              (star (cable F m c Y (q.2.2.1, q.2.2.2.1) (q.1, y)) * cable F m c Y (q.2.2.1, q.2.2.2.1) (q.2.1, y₀)) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [lhs, rhs]
      refine Fintype.sum_equiv
        { toFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.2.1, p.2.2.1, p.1)
          invFun := fun q => (q.2.2.2.2, q.2.2.1, q.2.2.2.1, q.1, q.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun p => ?_
      simp only [Equiv.coe_fn_mk]
      ring
    rw [expand]
    simp only [gY, mul_ite, mul_one, mul_zero]
    by_cases hy : y = y₀
    · subst hy
      simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [gX, Matrix.one_apply]
      by_cases h : e = e₀ ∧ x = x₀
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [ite_eq_right_iff.mpr (fun h'' => absurd h'' h), ite_eq_right_iff.mpr]
        intro h'
        simp only [Prod.mk.injEq] at h'
        exact absurd ⟨h'.1, h'.2.1⟩ h
    · simp only [hy, and_false, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply]
      rw [ite_eq_right_iff.mpr]
      intro h'
      simp only [Prod.mk.injEq] at h'
      exact absurd h'.2.2 hy

/-- If every letter passage is unitary, the cable of every word is a coisometry. -/
theorem cable_unitary' (unitary : ∀ ℓ, (c ℓ)ᴴ * c ℓ = 1) (W : Word L) :
    cable F m c W * (cable F m c W)ᴴ = 1 :=
  (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp (cable_unitary unitary W)

/-- If every letter passage is unitary, maps natural for the cabled passage are closed under
    adjoints. -/
theorem PassageNatural.adjoint (unitary : ∀ ℓ, (c ℓ)ᴴ * c ℓ = 1) {X Y : Word L}
    {g : Mat F.dim X Y} (hg : PassageNatural F m c g) : PassageNatural F m c gᴴ := by
  unfold PassageNatural at *
  have h := congrArg conjTranspose hg
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
  calc gᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) * cable F m c Y
      = cable F m c X * ((cable F m c X)ᴴ * (gᴴ ⊗ₖ 1)) * cable F m c Y := by
        rw [← Matrix.mul_assoc, cable_unitary' unitary, Matrix.one_mul]
    _ = cable F m c X * ((1 ⊗ₖ gᴴ) * (cable F m c Y)ᴴ) * cable F m c Y := by rw [h]
    _ = cable F m c X * (1 ⊗ₖ gᴴ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, cable_unitary unitary, Matrix.mul_one]

/-- Naturality on every diagram from naturality on the specified maps. -/
theorem passageNatural_read (unitary : ∀ ℓ, (c ℓ)ᴴ * c ℓ = 1)
    (gens : ∀ {X Y : Word L} (g : F.Gen X Y), PassageNatural F m c (F.read g)) :
    ∀ {X Y : Word L} (D : Diagram F.Gen X Y), PassageNatural F m c (F.read' D)
  | _, _, .gen g => gens g
  | _, _, .id X => passageNatural_one X
  | _, _, .assoc X Y Z => passageNatural_assoc X Y Z
  | _, _, .unitL X => passageNatural_unitL X
  | _, _, .unitR X => passageNatural_unitR X
  | _, _, .comp D D' =>
      (passageNatural_read unitary gens D).comp (passageNatural_read unitary gens D')
  | _, _, .tensor D D' =>
      (passageNatural_read unitary gens D).tensor (passageNatural_read unitary gens D')
  | _, _, .adjoint D => (passageNatural_read unitary gens D).adjoint unitary

/-- **Naturality on the generated category** (for Lemma 17.4): a passage with
unitary letter passages that is natural for the specified maps is natural for
every generated map. -/
theorem passageNatural_of_mem (unitary : ∀ ℓ, (c ℓ)ᴴ * c ℓ = 1)
    (gens : ∀ {X Y : Word L} (g : F.Gen X Y), PassageNatural F m c (F.read g))
    {X Y : Word L} {g : Mat F.dim X Y} (hg : g ∈ F.homSpan X Y) : PassageNatural F m c g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    exact passageNatural_read unitary gens D
  | zero => exact passageNatural_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact hx.smul r

end SymPlGH.Evaluation.Ordinary
