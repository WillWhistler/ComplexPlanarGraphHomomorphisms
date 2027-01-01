module

public import SymPlGH.Evaluation.Ordinary.CabledPassage
public import SymPlGH.Evaluation.Symmetric.Passage
public import SymPlGH.Core.Matrix.MatrixUnitaries

/-!
# The crossing of words cabled from letter crossings

Lemma 17.16 and Section 17: on the
generated maps of a typed alphabet, a unitary crossing `χ ℓ ℓ'` of every pair
of letters (for the parity palette the four-cycle `R` on `A ⊗ A`) is cabled
to every pair of words: `X₁ ⊗ X₂` crosses `Y` by `X₂` crossing first, then
`X₁` (`crossing`); a letter crosses a word by the cabled passage of
`CabledPassage`. `crossing_tensor_right` is the cabling in the second
variable for every first word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {L : Type} (F : Alphabet L)
  (χ : ∀ ℓ ℓ' : L, Mat F.dim (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)))

/-- **The crossing of two words** cabled from the letter crossings. -/
def crossing : ∀ X Y : Word L, Mat F.dim (.tensor X Y) (.tensor Y X)
  | .empty, _ => Matrix.of fun p q => if p.1 = q.2 then 1 else 0
  | .letter ℓ, Y => cable F (F.dim ℓ) (fun ℓ' => χ ℓ ℓ') Y
  | .tensor X₁ X₂, Y => Matrix.of fun p q =>
      ∑ y'' : Index F.dim Y, crossing X₁ Y (p.1, p.2.1) (q.1.1, y'') *
        crossing X₂ Y (y'', p.2.2) (q.1.2, q.2)

/-- The crossing with the empty word is the identity, entrywise. -/
theorem crossing_empty_apply (Y : Word L) (y : Index F.dim Y) (u u' : Unit) (y' : Index F.dim Y) :
    crossing F χ .empty Y (y, u) (u', y') = if y = y' then 1 else 0 := rfl

/-- The crossing of a tensor word on the left, entrywise, as the crossings of the two factors
    contracted. -/
theorem crossing_tensor_left_apply (X₁ X₂ Y : Word L) (y : Index F.dim Y) (x₁' : Index F.dim X₁)
    (x₂' : Index F.dim X₂) (x₁ : Index F.dim X₁) (x₂ : Index F.dim X₂) (y' : Index F.dim Y) :
    crossing F χ (.tensor X₁ X₂) Y (y, (x₁', x₂')) ((x₁, x₂), y') =
      ∑ y'', crossing F χ X₁ Y (y, x₁') (x₁, y'') * crossing F χ X₂ Y (y'', x₂') (x₂, y') := rfl

/-- **The cabling in the second variable** for every first word. -/
theorem crossing_tensor_right (Y₁ Y₂ : Word L) :
    ∀ (X : Word L) (y₁ : Index F.dim Y₁) (y₂ : Index F.dim Y₂) (x' x : Index F.dim X)
      (y₁' : Index F.dim Y₁) (y₂' : Index F.dim Y₂),
      crossing F χ X (.tensor Y₁ Y₂) ((y₁, y₂), x') (x, (y₁', y₂')) =
        ∑ x'', crossing F χ X Y₁ (y₁, x'') (x, y₁') * crossing F χ X Y₂ (y₂, x') (x'', y₂')
  | .empty, y₁, y₂, u, u', y₁', y₂' => by
    show (if (y₁, y₂) = (y₁', y₂') then (1 : ℂ) else 0) =
      ∑ x'' : Unit, (if y₁ = y₁' then (1 : ℂ) else 0) * (if y₂ = y₂' then 1 else 0)
    by_cases h1 : y₁ = y₁' <;> by_cases h2 : y₂ = y₂' <;> simp [h1, h2]
  | .letter ℓ, y₁, y₂, x', x, y₁', y₂' => rfl
  | .tensor X₁ X₂, y₁, y₂, ⟨x₁', x₂'⟩, ⟨x₁, x₂⟩, y₁', y₂' => by
    have ih₁ := crossing_tensor_right Y₁ Y₂ X₁
    have ih₂ := crossing_tensor_right Y₁ Y₂ X₂
    rw [crossing_tensor_left_apply]
    have l : (∑ m : Index F.dim (.tensor Y₁ Y₂),
        crossing F χ X₁ (.tensor Y₁ Y₂) ((y₁, y₂), x₁') (x₁, m) *
          crossing F χ X₂ (.tensor Y₁ Y₂) (m, x₂') (x₂, (y₁', y₂'))) =
        ∑ p : Index F.dim Y₁ × Index F.dim Y₂ × Index F.dim X₂ × Index F.dim X₁,
          crossing F χ X₁ Y₁ (y₁, p.2.2.2) (x₁, p.1) * crossing F χ X₁ Y₂ (y₂, x₁') (p.2.2.2, p.2.1) *
            (crossing F χ X₂ Y₁ (p.1, p.2.2.1) (x₂, y₁') *
              crossing F χ X₂ Y₂ (p.2.1, x₂') (p.2.2.1, y₂')) := by
      simp only [Fintype.sum_prod_type, ih₁, ih₂, Finset.sum_mul, Finset.mul_sum]
    have r : (∑ x'' : Index F.dim (.tensor X₁ X₂),
        crossing F χ (.tensor X₁ X₂) Y₁ (y₁, x'') ((x₁, x₂), y₁') *
          crossing F χ (.tensor X₁ X₂) Y₂ (y₂, (x₁', x₂')) (x'', y₂')) =
        ∑ q : Index F.dim X₁ × Index F.dim X₂ × Index F.dim Y₁ × Index F.dim Y₂,
          crossing F χ X₁ Y₁ (y₁, q.1) (x₁, q.2.2.1) * crossing F χ X₂ Y₁ (q.2.2.1, q.2.1) (x₂, y₁') *
            (crossing F χ X₁ Y₂ (y₂, x₁') (q.1, q.2.2.2) *
              crossing F χ X₂ Y₂ (q.2.2.2, x₂') (q.2.1, y₂')) := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [crossing_tensor_left_apply, crossing_tensor_left_apply, Finset.sum_mul_sum]
    rw [l, r]
    refine Fintype.sum_equiv
      { toFun := fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)
        invFun := fun q => (q.2.2.1, q.2.2.2, q.2.1, q.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun p => ?_
    simp only [Equiv.coe_fn_mk]
    ring

/-- Naturality of the crossing of `X` in the second variable for `g : Y → Z`,
in coordinates. -/
def NaturalRight (X : Word L) {Y Z : Word L} (g : Mat F.dim Y Z) : Prop :=
  ∀ (z : Index F.dim Z) (x' x : Index F.dim X) (y₀ : Index F.dim Y),
    ∑ y, g z y * crossing F χ X Y (y, x') (x, y₀) = ∑ z', crossing F χ X Z (z, x') (x, z') * g z' y₀

/-- Naturality in the second variable passes from letters to every word. -/
theorem naturalRight_of_letters {Y Z : Word L} (g : Mat F.dim Y Z)
    (letters : ∀ ℓ, PassageNatural F (F.dim ℓ) (fun ℓ' => χ ℓ ℓ') g) :
    ∀ X : Word L, NaturalRight F χ X g
  | .empty => by
    intro z u u' y₀
    show ∑ y, g z y * (if y = y₀ then (1 : ℂ) else 0) = ∑ z', (if z = z' then (1 : ℂ) else 0) * g z' y₀
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | .letter ℓ => by
    intro z e' e y₀
    exact (passageNatural_iff F (F.dim ℓ) (fun ℓ' => χ ℓ ℓ') g).mp (letters ℓ) z e' e y₀
  | .tensor X₁ X₂ => by
    have h₁ := naturalRight_of_letters g letters X₁
    have h₂ := naturalRight_of_letters g letters X₂
    rintro z ⟨x₁', x₂'⟩ ⟨x₁, x₂⟩ y₀
    show ∑ y, g z y * (∑ m, crossing F χ X₁ Y (y, x₁') (x₁, m) * crossing F χ X₂ Y (m, x₂') (x₂, y₀)) =
      ∑ z', (∑ m, crossing F χ X₁ Z (z, x₁') (x₁, m) * crossing F χ X₂ Z (m, x₂') (x₂, z')) * g z' y₀
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc ∑ y, ∑ m, g z y * (crossing F χ X₁ Y (y, x₁') (x₁, m) * crossing F χ X₂ Y (m, x₂') (x₂, y₀))
        = ∑ m, (∑ y, g z y * crossing F χ X₁ Y (y, x₁') (x₁, m)) * crossing F χ X₂ Y (m, x₂') (x₂, y₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ m, (∑ z'', crossing F χ X₁ Z (z, x₁') (x₁, z'') * g z'' m) *
            crossing F χ X₂ Y (m, x₂') (x₂, y₀) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [h₁]
      _ = ∑ z'', crossing F χ X₁ Z (z, x₁') (x₁, z'') *
            ∑ m, g z'' m * crossing F χ X₂ Y (m, x₂') (x₂, y₀) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ z'', crossing F χ X₁ Z (z, x₁') (x₁, z'') *
            ∑ z', crossing F χ X₂ Z (z'', x₂') (x₂, z') * g z' y₀ := by
          refine Finset.sum_congr rfl fun z'' _ => ?_
          rw [h₂]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `NaturalRight` is the matrix identity `c_{X,Z} (1 ⊗ g) = (g ⊗ 1) c_{X,Y}`. -/
theorem naturalRight_iff (X : Word L) {Y Z : Word L} (g : Mat F.dim Y Z) :
    NaturalRight F χ X g ↔
      crossing F χ X Z * ((1 : Matrix (Index F.dim X) (Index F.dim X) ℂ) ⊗ₖ g) =
        (g ⊗ₖ (1 : Matrix (Index F.dim X) (Index F.dim X) ℂ)) * crossing F χ X Y := by
  have lhs : ∀ (z : Index F.dim Z) (x' x : Index F.dim X) (y₀ : Index F.dim Y),
      (crossing F χ X Z * ((1 : Matrix (Index F.dim X) (Index F.dim X) ℂ) ⊗ₖ g)) (z, x') (x, y₀) =
        ∑ z', crossing F χ X Z (z, x') (x, z') * g z' y₀ := by
    intro z x' x y₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [kroneckerMap_apply]
    · intro b _ hb
      exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb, hb]
    · simp
  have rhs : ∀ (z : Index F.dim Z) (x' x : Index F.dim X) (y₀ : Index F.dim Y),
      ((g ⊗ₖ (1 : Matrix (Index F.dim X) (Index F.dim X) ℂ)) * crossing F χ X Y) (z, x') (x, y₀) =
        ∑ y, g z y * crossing F χ X Y (y, x') (x, y₀) := by
    intro z x' x y₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x']
    · simp [kroneckerMap_apply]
    · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · simp
  constructor
  · intro h
    ext ⟨z, x'⟩ ⟨x, y₀⟩
    rw [lhs, rhs, h]
  · intro h z x' x y₀
    have := congrFun (congrFun h (z, x')) (x, y₀)
    rw [lhs, rhs] at this
    exact this.symm

section Composite

variable {X₁ X₂ Y : Word L}

/-- **The crossing of a tensor word as a composite** (the reverse hexagon):
`X₂` crosses `Y`, then `X₁`. -/
theorem crossing_tensor_left_eq (X₁ X₂ Y : Word L) :
    crossing F χ (.tensor X₁ X₂) Y =
      ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim X₁) (Index F.dim X₂)) *
        (crossing F χ X₁ Y ⊗ₖ (1 : Matrix (Index F.dim X₂) (Index F.dim X₂) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Index F.dim X₁) (Index F.dim Y) (Index F.dim X₂)).symm *
        ((1 : Matrix (Index F.dim X₁) (Index F.dim X₁) ℂ) ⊗ₖ crossing F χ X₂ Y) *
        ofEquiv (Equiv.prodAssoc (Index F.dim X₁) (Index F.dim X₂) (Index F.dim Y)) := by
  ext ⟨y, x₁', x₂'⟩ ⟨⟨x₁, x₂⟩, y'⟩
  show (∑ y'', crossing F χ X₁ Y (y, x₁') (x₁, y'') * crossing F χ X₂ Y (y'', x₂') (x₂, y')) = _
  simp [Matrix.mul_apply, ofEquiv_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [ite_and]
  have inner : ∀ (x : Index F.dim Y) (x₃ : Index F.dim X₂),
      (∑ a : Index F.dim Y, ∑ b : Index F.dim X₁,
        if y = a then (if x₁' = b then (if x₂' = x₃ then crossing F χ X₁ Y (a, b) (x₁, x) else 0)
          else 0) else 0) =
        if x₂' = x₃ then crossing F χ X₁ Y (y, x₁') (x₁, x) else 0 := by
    intro x x₃
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x₁']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · simp
  simp only [inner, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x₂']
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **The forward hexagon**: `X` crosses `Y ⊗ Z` by crossing `Y`, then `Z`. -/
theorem crossing_hexagon_forward (X Y Z : Word L) :
    ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim Z) (Index F.dim X)) *
        crossing F χ X (.tensor Y Z) * ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)) =
      ((1 : Matrix (Index F.dim Y) (Index F.dim Y) ℂ) ⊗ₖ crossing F χ X Z) *
        ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim X) (Index F.dim Z)) *
        (crossing F χ X Y ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ)) := by
  ext ⟨y, z, x'⟩ ⟨⟨x, y'⟩, z'⟩
  simp [Matrix.mul_apply, ofEquiv_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have e : (∑ a : Index F.dim Y, ∑ b : Index F.dim Z, ∑ c : Index F.dim X,
      if y = a ∧ z = b ∧ x' = c then crossing F χ X (.tensor Y Z) ((a, b), c) (x, (y', z')) else 0) =
      crossing F χ X (.tensor Y Z) ((y, z), x') (x, (y', z')) := by
    rw [Finset.sum_eq_single y, Finset.sum_eq_single z, Finset.sum_eq_single x']
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
    · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [Ne.symm ha]
    · simp
  rw [e, crossing_tensor_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The crossing of the empty word is the composite of the unitors. -/
theorem crossing_empty_eq (Y : Word L) :
    crossing F χ .empty Y = (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))ᴴ *
      ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit) := by
  ext ⟨y, u⟩ ⟨u', y'⟩
  rw [crossing_empty_apply]
  simp only [Matrix.mul_apply, ofEquiv_apply, conjTranspose_apply, Equiv.prodUnique_apply,
    Equiv.uniqueProd_apply, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

/-- The crossing of a letter over the empty word is the composite of the
unitors. -/
theorem crossing_letter_empty (ℓ : L) :
    crossing F χ (.letter ℓ) .empty = (ofEquiv (Equiv.uniqueProd (Fin (F.dim ℓ)) Unit))ᴴ *
      ofEquiv (Equiv.prodUnique (Fin (F.dim ℓ)) Unit) := by
  ext ⟨u, e⟩ ⟨e', u'⟩
  show (if e = e' then (1 : ℂ) else 0) = _
  simp [Matrix.mul_apply, ofEquiv_apply, conjTranspose_apply, eq_comm]

/-- The forward hexagon solved for the crossing of a tensor word. -/
theorem crossing_tensor_right_eq (X Y Z : Word L) :
    crossing F χ X (.tensor Y Z) =
      (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim Z) (Index F.dim X)))ᴴ *
        (((1 : Matrix (Index F.dim Y) (Index F.dim Y) ℂ) ⊗ₖ crossing F χ X Z) *
          ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim X) (Index F.dim Z)) *
          (crossing F χ X Y ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ))) *
        (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)))ᴴ := by
  rw [← crossing_hexagon_forward]
  simp only [← Matrix.mul_assoc, ofEquiv_adj_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, mul_ofEquiv_adj, Matrix.mul_one]

variable (mem : ∀ ℓ ℓ', χ ℓ ℓ' ∈ F.homSpan (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)))
include mem

/-- The associator lies in the span. -/
theorem assoc_mem (X Y Z : Word L) :
    ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)) ∈
      F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  F.read_mem (.assoc X Y Z)

/-- The crossing of a letter over a word is generated. -/
theorem crossing_letter_mem (ℓ : L) :
    ∀ Y : Word L, crossing F χ (.letter ℓ) Y ∈ F.homSpan (.tensor (.letter ℓ) Y) (.tensor Y (.letter ℓ))
  | .empty => by
    rw [crossing_letter_empty]
    exact F.comp_mem (F.read_mem (.unitR (.letter ℓ))) (F.adjoint_mem (F.read_mem (.unitL (.letter ℓ))))
  | .letter ℓ' => mem ℓ ℓ'
  | .tensor Y Z => by
    rw [crossing_tensor_right_eq]
    refine F.comp_mem (F.adjoint_mem (assoc_mem F χ mem _ _ _))
      (F.comp_mem ?_ (F.adjoint_mem (assoc_mem F χ mem _ _ _)))
    exact F.comp_mem (F.tensor_mem (crossing_letter_mem ℓ Y) (F.one_mem Z))
      (F.comp_mem (assoc_mem F χ mem _ _ _) (F.tensor_mem (F.one_mem Y) (crossing_letter_mem ℓ Z)))

/-- **The crossing of words is generated.** -/
theorem crossing_mem : ∀ X Y : Word L, crossing F χ X Y ∈ F.homSpan (.tensor X Y) (.tensor Y X)
  | .empty, Y => by
    rw [crossing_empty_eq]
    exact F.comp_mem (F.read_mem (.unitL Y)) (F.adjoint_mem (F.read_mem (.unitR Y)))
  | .letter ℓ, Y => crossing_letter_mem F χ mem ℓ Y
  | .tensor X₁ X₂, Y => by
    have h1 := crossing_mem X₁ Y
    have h2 := crossing_mem X₂ Y
    have a0 := assoc_mem F χ mem X₁ X₂ Y
    have a1 := F.adjoint_mem (assoc_mem F χ mem X₁ Y X₂)
    have a2 := assoc_mem F χ mem Y X₁ X₂
    have k2 := F.tensor_mem (F.one_mem X₁) h2
    have k1 := F.tensor_mem h1 (F.one_mem X₂)
    have s1 := F.comp_mem a0 k2
    have s2 := F.comp_mem s1 a1
    have s3 := F.comp_mem s2 k1
    have s4 := F.comp_mem s3 a2
    rw [crossing_tensor_left_eq, ← ofEquiv_adj]
    simpa only [Matrix.mul_assoc] using s4

end Composite

section Unitary

variable (unitary : ∀ ℓ ℓ', (χ ℓ ℓ')ᴴ * χ ℓ ℓ' = 1)
include unitary

/-- **The crossing of words is unitary.** -/
theorem crossing_isometry : ∀ X Y : Word L, (crossing F χ X Y)ᴴ * crossing F χ X Y = 1
  | .empty, Y => by
    rw [crossing_empty_eq, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ofEquiv _), mul_ofEquiv_adj, Matrix.one_mul, ofEquiv_adj_mul]
  | .letter ℓ, Y => cable_unitary (c := fun ℓ' => χ ℓ ℓ') (fun ℓ' => unitary ℓ ℓ') Y
  | .tensor X₁ X₂, Y => by
    have h1 := crossing_isometry X₁ Y
    have h2 := crossing_isometry X₂ Y
    have k1 : (crossing F χ X₁ Y ⊗ₖ (1 : Matrix (Index F.dim X₂) (Index F.dim X₂) ℂ))ᴴ *
        (crossing F χ X₁ Y ⊗ₖ (1 : Matrix (Index F.dim X₂) (Index F.dim X₂) ℂ)) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h1, Matrix.one_mul,
        one_kronecker_one]
    have k2 : ((1 : Matrix (Index F.dim X₁) (Index F.dim X₁) ℂ) ⊗ₖ crossing F χ X₂ Y)ᴴ *
        ((1 : Matrix (Index F.dim X₁) (Index F.dim X₁) ℂ) ⊗ₖ crossing F χ X₂ Y) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h2, Matrix.one_mul,
        one_kronecker_one]
    rw [crossing_tensor_left_eq, ← ofEquiv_adj]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (ofEquiv _)ᴴ (ofEquiv _), ofEquiv_adj_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (crossing F χ X₁ Y ⊗ₖ _)ᴴ, k1, Matrix.one_mul,
      ← Matrix.mul_assoc (ofEquiv _), mul_ofEquiv_adj, Matrix.one_mul,
      ← Matrix.mul_assoc ((1 : Matrix (Index F.dim X₁) (Index F.dim X₁) ℂ) ⊗ₖ _)ᴴ, k2,
      Matrix.one_mul, ofEquiv_adj_mul]

/-- The cabled crossing of two words is a coisometry. -/
theorem crossing_coisometry (X Y : Word L) : crossing F χ X Y * (crossing F χ X Y)ᴴ = 1 :=
  (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp (crossing_isometry F χ unitary X Y)

end Unitary

/-- Crossing the empty word is the identity on the first word. -/
theorem crossing_right_empty_apply :
    ∀ (X : Word L) (u : Index F.dim (.empty : Word L)) (x' x : Index F.dim X)
      (u' : Index F.dim (.empty : Word L)),
      crossing F χ X .empty (u, x') (x, u') = if x' = x then 1 else 0
  | .empty, u, x', x, u' => by
    show (if u = u' then (1 : ℂ) else 0) = if x' = x then 1 else 0
    simp
  | .letter ℓ, u, x', x, u' => rfl
  | .tensor X₁ X₂, u, ⟨x₁', x₂'⟩, ⟨x₁, x₂⟩, u' => by
    rw [crossing_tensor_left_apply, Fintype.sum_unique, crossing_right_empty_apply X₁,
      crossing_right_empty_apply X₂]
    by_cases h1 : x₁' = x₁ <;> by_cases h2 : x₂' = x₂ <;> simp [h1, h2]

/-- Naturality of the crossing over `Z` in the first variable for
`f : X → X'`, in coordinates. -/
def NaturalLeft {X X' : Word L} (f : Mat F.dim X X') (Z : Word L) : Prop :=
  ∀ (z : Index F.dim Z) (x' : Index F.dim X') (x₀ : Index F.dim X) (z₀ : Index F.dim Z),
    ∑ x, crossing F χ X' Z (z, x') (x, z₀) * f x x₀ = ∑ x, f x' x * crossing F χ X Z (z, x) (x₀, z₀)

/-- Naturality in the first variable passes from letters to every word. -/
theorem naturalLeft_of_letters {X X' : Word L} (f : Mat F.dim X X')
    (letters : ∀ ℓ, NaturalLeft F χ f (.letter ℓ)) : ∀ Z : Word L, NaturalLeft F χ f Z
  | .empty => by
    intro u x' x₀ u'
    have L1 : (∑ x, crossing F χ X' .empty (u, x') (x, u') * f x x₀) = f x' x₀ := by
      rw [Finset.sum_eq_single x']
      · rw [crossing_right_empty_apply]; simp
      · intro b _ hb; rw [crossing_right_empty_apply]; simp [Ne.symm hb]
      · simp
    have R1 : (∑ x, f x' x * crossing F χ X .empty (u, x) (x₀, u')) = f x' x₀ := by
      rw [Finset.sum_eq_single x₀]
      · rw [crossing_right_empty_apply]; simp
      · intro b _ hb; rw [crossing_right_empty_apply]; simp [hb]
      · simp
    rw [L1, R1]
  | .letter ℓ => letters ℓ
  | .tensor Z₁ Z₂ => by
    have h₁ := naturalLeft_of_letters f letters Z₁
    have h₂ := naturalLeft_of_letters f letters Z₂
    rintro ⟨z₁, z₂⟩ x' x₀ ⟨z₁', z₂'⟩
    have L1 : (∑ x, crossing F χ X' (.tensor Z₁ Z₂) ((z₁, z₂), x') (x, (z₁', z₂')) * f x x₀) =
        ∑ x, ∑ m, crossing F χ X' Z₁ (z₁, m) (x, z₁') * crossing F χ X' Z₂ (z₂, x') (m, z₂') * f x x₀ :=
      Finset.sum_congr rfl fun x _ => by rw [crossing_tensor_right, Finset.sum_mul]
    have R1 : (∑ x, f x' x * crossing F χ X (.tensor Z₁ Z₂) ((z₁, z₂), x) (x₀, (z₁', z₂'))) =
        ∑ x, ∑ m, f x' x * (crossing F χ X Z₁ (z₁, m) (x₀, z₁') * crossing F χ X Z₂ (z₂, x) (m, z₂')) :=
      Finset.sum_congr rfl fun x _ => by rw [crossing_tensor_right, Finset.mul_sum]
    rw [L1, R1]
    calc ∑ x, ∑ m, crossing F χ X' Z₁ (z₁, m) (x, z₁') * crossing F χ X' Z₂ (z₂, x') (m, z₂') * f x x₀
        = ∑ m, crossing F χ X' Z₂ (z₂, x') (m, z₂') * ∑ x, crossing F χ X' Z₁ (z₁, m) (x, z₁') * f x x₀ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ m, crossing F χ X' Z₂ (z₂, x') (m, z₂') * ∑ x, f m x * crossing F χ X Z₁ (z₁, x) (x₀, z₁') := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [h₁]
      _ = ∑ x, (∑ m, crossing F χ X' Z₂ (z₂, x') (m, z₂') * f m x) * crossing F χ X Z₁ (z₁, x) (x₀, z₁') := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x, (∑ m, f x' m * crossing F χ X Z₂ (z₂, m) (x, z₂')) * crossing F χ X Z₁ (z₁, x) (x₀, z₁') := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [h₂]
      _ = ∑ x, ∑ m, f x' x * (crossing F χ X Z₁ (z₁, m) (x₀, z₁') *
            crossing F χ X Z₂ (z₂, x) (m, z₂')) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `NaturalLeft` is the matrix identity `c_{X',Z} (f ⊗ 1) = (1 ⊗ f) c_{X,Z}`. -/
theorem naturalLeft_iff {X X' : Word L} (f : Mat F.dim X X') (Z : Word L) :
    NaturalLeft F χ f Z ↔
      crossing F χ X' Z * (f ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ)) =
        ((1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ) ⊗ₖ f) * crossing F χ X Z := by
  have lhs : ∀ (z : Index F.dim Z) (x' : Index F.dim X') (x₀ : Index F.dim X) (z₀ : Index F.dim Z),
      (crossing F χ X' Z * (f ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ))) (z, x') (x₀, z₀) =
        ∑ x, crossing F χ X' Z (z, x') (x, z₀) * f x x₀ := by
    intro z x' x₀ z₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single z₀]
    · simp [kroneckerMap_apply]
    · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, hb]
    · simp
  have rhs : ∀ (z : Index F.dim Z) (x' : Index F.dim X') (x₀ : Index F.dim X) (z₀ : Index F.dim Z),
      (((1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ) ⊗ₖ f) * crossing F χ X Z) (z, x') (x₀, z₀) =
        ∑ x, f x' x * crossing F χ X Z (z, x) (x₀, z₀) := by
    intro z x' x₀ z₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp [kroneckerMap_apply]
    · intro b _ hb
      exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb, hb]
    · simp
  constructor
  · intro h
    ext ⟨z, x'⟩ ⟨x₀, z₀⟩
    rw [lhs, rhs, h]
  · intro h z x' x₀ z₀
    have := congrFun (congrFun h (z, x')) (x₀, z₀)
    rw [lhs, rhs] at this
    exact this

section Left

/-- Maps natural for the crossing are closed under composition. -/
theorem NaturalLeft.comp {X Y W : Word L} {g : Mat F.dim X Y} {h : Mat F.dim Y W} {Z : Word L}
    (hg : NaturalLeft F χ g Z) (hh : NaturalLeft F χ h Z) : NaturalLeft F χ (h * g) Z := by
  rw [naturalLeft_iff] at *
  rw [show (h * g) ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ) =
      (h ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ)) * (g ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.mul_one],
    show (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ) ⊗ₖ (h * g) =
      ((1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ) ⊗ₖ h) * ((1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ) ⊗ₖ g) by
      rw [← mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hg, Matrix.mul_assoc]

/-- Identities are natural for the crossing. -/
theorem naturalLeft_one (X Z : Word L) : NaturalLeft F χ (1 : Mat F.dim X X) Z := by
  rw [naturalLeft_iff, one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- Maps natural for the crossing are closed under sums. -/
theorem NaturalLeft.add {X X' : Word L} {f g : Mat F.dim X X'} {Z : Word L}
    (hf : NaturalLeft F χ f Z) (hg : NaturalLeft F χ g Z) : NaturalLeft F χ (f + g) Z := by
  rw [naturalLeft_iff] at *
  rw [add_kronecker, kronecker_add, Matrix.mul_add, Matrix.add_mul, hf, hg]

/-- Maps natural for the crossing are closed under scalar multiples. -/
theorem NaturalLeft.smul {X X' : Word L} (r : ℂ) {f : Mat F.dim X X'} {Z : Word L}
    (hf : NaturalLeft F χ f Z) : NaturalLeft F χ (r • f) Z := by
  rw [naturalLeft_iff] at *
  rw [smul_kronecker, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, hf]

/-- The zero map is natural for the crossing. -/
theorem naturalLeft_zero {X X' : Word L} (Z : Word L) : NaturalLeft F χ (0 : Mat F.dim X X') Z := by
  rw [naturalLeft_iff, zero_kronecker, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- For unitary letter crossings, maps natural for the crossing are closed under adjoints. -/
theorem NaturalLeft.adjoint (unitary : ∀ ℓ ℓ', (χ ℓ ℓ')ᴴ * χ ℓ ℓ' = 1) {X X' : Word L}
    {f : Mat F.dim X X'} {Z : Word L} (hf : NaturalLeft F χ f Z) : NaturalLeft F χ fᴴ Z := by
  rw [naturalLeft_iff] at *
  have h := congrArg conjTranspose hf
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
  calc crossing F χ X Z * (fᴴ ⊗ₖ (1 : Matrix (Index F.dim Z) (Index F.dim Z) ℂ))
      = crossing F χ X Z * ((fᴴ ⊗ₖ 1) * (crossing F χ X' Z)ᴴ) * crossing F χ X' Z := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, crossing_isometry F χ unitary, Matrix.mul_one]
    _ = crossing F χ X Z * ((crossing F χ X Z)ᴴ * (1 ⊗ₖ fᴴ)) * crossing F χ X' Z := by rw [h]
    _ = (1 ⊗ₖ fᴴ) * crossing F χ X' Z := by
        rw [← Matrix.mul_assoc, crossing_coisometry F χ unitary, Matrix.one_mul]

/-- Maps natural for the crossing are closed under tensor products. -/
theorem NaturalLeft.tensor {X₁ X₁' X₂ X₂' : Word L} {g : Mat F.dim X₁ X₁'} {h : Mat F.dim X₂ X₂'}
    {Z : Word L} (hg : NaturalLeft F χ g Z) (hh : NaturalLeft F χ h Z) :
    NaturalLeft F χ (X := .tensor X₁ X₂) (X' := .tensor X₁' X₂') (g ⊗ₖ h) Z := by
  rintro z ⟨a, b⟩ ⟨x₁₀, x₂₀⟩ z₀
  show (∑ x : Index F.dim X₁' × Index F.dim X₂',
      (∑ m, crossing F χ X₁' Z (z, a) (x.1, m) * crossing F χ X₂' Z (m, b) (x.2, z₀)) *
        (g x.1 x₁₀ * h x.2 x₂₀)) =
    ∑ x : Index F.dim X₁ × Index F.dim X₂, (g a x.1 * h b x.2) *
      ∑ m, crossing F χ X₁ Z (z, x.1) (x₁₀, m) * crossing F χ X₂ Z (m, x.2) (x₂₀, z₀)
  calc _ = ∑ m, (∑ x₁, crossing F χ X₁' Z (z, a) (x₁, m) * g x₁ x₁₀) *
        (∑ x₂, crossing F χ X₂' Z (m, b) (x₂, z₀) * h x₂ x₂₀) := by
        have l : (∑ x : Index F.dim X₁' × Index F.dim X₂',
            (∑ m, crossing F χ X₁' Z (z, a) (x.1, m) * crossing F χ X₂' Z (m, b) (x.2, z₀)) *
              (g x.1 x₁₀ * h x.2 x₂₀)) =
            ∑ p : Index F.dim X₁' × Index F.dim X₂' × Index F.dim Z,
              crossing F χ X₁' Z (z, a) (p.1, p.2.2) * crossing F χ X₂' Z (p.2.2, b) (p.2.1, z₀) *
                (g p.1 x₁₀ * h p.2.1 x₂₀) := by
          simp only [Fintype.sum_prod_type, Finset.sum_mul]
        have r : (∑ m, (∑ x₁, crossing F χ X₁' Z (z, a) (x₁, m) * g x₁ x₁₀) *
            (∑ x₂, crossing F χ X₂' Z (m, b) (x₂, z₀) * h x₂ x₂₀)) =
            ∑ q : Index F.dim Z × Index F.dim X₁' × Index F.dim X₂',
              crossing F χ X₁' Z (z, a) (q.2.1, q.1) * g q.2.1 x₁₀ *
                (crossing F χ X₂' Z (q.1, b) (q.2.2, z₀) * h q.2.2 x₂₀) := by
          simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
        rw [l, r]
        exact Fintype.sum_equiv
          { toFun := fun p => (p.2.2, p.1, p.2.1)
            invFun := fun q => (q.2.1, q.2.2, q.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun p => by simp only [Equiv.coe_fn_mk]; ring
    _ = ∑ m, (∑ u, g a u * crossing F χ X₁ Z (z, u) (x₁₀, m)) *
        (∑ v, h b v * crossing F χ X₂ Z (m, v) (x₂₀, z₀)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hg, hh]
    _ = _ := by
        have l : (∑ m, (∑ u, g a u * crossing F χ X₁ Z (z, u) (x₁₀, m)) *
            (∑ v, h b v * crossing F χ X₂ Z (m, v) (x₂₀, z₀))) =
            ∑ q : Index F.dim Z × Index F.dim X₁ × Index F.dim X₂,
              g a q.2.1 * crossing F χ X₁ Z (z, q.2.1) (x₁₀, q.1) *
                (h b q.2.2 * crossing F χ X₂ Z (q.1, q.2.2) (x₂₀, z₀)) := by
          simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
        have r : (∑ x : Index F.dim X₁ × Index F.dim X₂, (g a x.1 * h b x.2) *
            ∑ m, crossing F χ X₁ Z (z, x.1) (x₁₀, m) * crossing F χ X₂ Z (m, x.2) (x₂₀, z₀)) =
            ∑ p : Index F.dim X₁ × Index F.dim X₂ × Index F.dim Z,
              g a p.1 * h b p.2.1 * (crossing F χ X₁ Z (z, p.1) (x₁₀, p.2.2) *
                crossing F χ X₂ Z (p.2.2, p.2.1) (x₂₀, z₀)) := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
        rw [l, r]
        exact Fintype.sum_equiv
          { toFun := fun q => (q.2.1, q.2.2, q.1)
            invFun := fun p => (p.2.2, p.1, p.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun q => by simp only [Equiv.coe_fn_mk]; ring

end Left

/-- The associator is natural for the crossing. -/
theorem naturalLeft_assoc (X₁ X₂ X₃ Z : Word L) :
    NaturalLeft F χ (X := .tensor (.tensor X₁ X₂) X₃) (X' := .tensor X₁ (.tensor X₂ X₃))
      (ofEquiv (Equiv.prodAssoc (Index F.dim X₁) (Index F.dim X₂) (Index F.dim X₃))) Z := by
  rintro z ⟨a, b, c⟩ ⟨⟨p, q⟩, r⟩ z₀
  rw [Fintype.sum_eq_single (p, (q, r)), Fintype.sum_eq_single ((a, b), c)]
  · simp only [ofEquiv_apply, Equiv.prodAssoc_apply, ite_true, mul_one, one_mul]
    show (∑ m, crossing F χ X₁ Z (z, a) (p, m) *
        ∑ n, crossing F χ X₂ Z (m, b) (q, n) * crossing F χ X₃ Z (n, c) (r, z₀)) =
      ∑ n, (∑ m, crossing F χ X₁ Z (z, a) (p, m) * crossing F χ X₂ Z (m, b) (q, n)) *
        crossing F χ X₃ Z (n, c) (r, z₀)
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨⟨a', b'⟩, c'⟩ hne
    simp only [ofEquiv_apply, Equiv.prodAssoc_apply]
    rw [ite_eq_right_iff.mpr]
    · simp
    · intro h; exfalso; apply hne
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rintro ⟨a', b', c'⟩ hne
    simp only [ofEquiv_apply, Equiv.prodAssoc_apply]
    rw [ite_eq_right_iff.mpr]
    · simp
    · intro h; exfalso; apply hne
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- The left unitor is natural for the crossing. -/
theorem naturalLeft_unitL (X Z : Word L) :
    NaturalLeft F χ (X := .tensor .empty X) (X' := X)
      (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit)) Z := by
  rintro z x' ⟨u, x₀⟩ z₀
  rw [Finset.sum_eq_single x₀, Fintype.sum_eq_single ((), x')]
  · simp only [ofEquiv_apply, Equiv.uniqueProd_apply, ite_true, mul_one, one_mul]
    show crossing F χ X Z (z, x') (x₀, z₀) =
      ∑ m, (if z = m then (1 : ℂ) else 0) * crossing F χ X Z (m, x') (x₀, z₀)
    simp
  · rintro ⟨u', x⟩ hne
    have : x ≠ x' := fun h => hne (by subst h; rfl)
    simp [ofEquiv_apply, Ne.symm this]
  · intro x _ hx
    simp [ofEquiv_apply, hx]
  · simp

/-- The right unitor is natural for the crossing. -/
theorem naturalLeft_unitR (X Z : Word L) :
    NaturalLeft F χ (X := .tensor X .empty) (X' := X)
      (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit)) Z := by
  rintro z x' ⟨x₀, u⟩ z₀
  rw [Finset.sum_eq_single x₀, Fintype.sum_eq_single (x', ())]
  · simp only [ofEquiv_apply, Equiv.prodUnique_apply, ite_true, mul_one, one_mul]
    show crossing F χ X Z (z, x') (x₀, z₀) =
      ∑ m, crossing F χ X Z (z, x') (x₀, m) * (if m = z₀ then (1 : ℂ) else 0)
    simp
  · rintro ⟨x, u'⟩ hne
    have : x ≠ x' := fun h => hne (by subst h; rfl)
    simp [ofEquiv_apply, Ne.symm this]
  · intro x _ hx
    simp [ofEquiv_apply, hx]
  · simp

/-- Naturality in the first variable on every diagram. -/
theorem naturalLeft_read (unitary : ∀ ℓ ℓ', (χ ℓ ℓ')ᴴ * χ ℓ ℓ' = 1)
    (gens : ∀ {W W' : Word L} (g : F.Gen W W') (ℓ : L), NaturalLeft F χ (F.read g) (.letter ℓ)) :
    ∀ {X X' : Word L} (D : Diagram F.Gen X X') (Z : Word L), NaturalLeft F χ (F.read' D) Z
  | _, _, .gen g, Z => naturalLeft_of_letters F χ (F.read g) (gens g) Z
  | _, _, .id X, Z => naturalLeft_one F χ X Z
  | _, _, .assoc X Y W, Z => naturalLeft_assoc F χ X Y W Z
  | _, _, .unitL X, Z => naturalLeft_unitL F χ X Z
  | _, _, .unitR X, Z => naturalLeft_unitR F χ X Z
  | _, _, .comp D E, Z =>
      (naturalLeft_read unitary gens D Z).comp F χ (naturalLeft_read unitary gens E Z)
  | _, _, .tensor D E, Z =>
      (naturalLeft_read unitary gens D Z).tensor F χ (naturalLeft_read unitary gens E Z)
  | _, _, .adjoint D, Z => (naturalLeft_read unitary gens D Z).adjoint F χ unitary

/-- **Naturality in the first variable for every generated map.** -/
theorem naturalLeft_of_mem (unitary : ∀ ℓ ℓ', (χ ℓ ℓ')ᴴ * χ ℓ ℓ' = 1)
    (gens : ∀ {W W' : Word L} (g : F.Gen W W') (ℓ : L), NaturalLeft F χ (F.read g) (.letter ℓ))
    {X X' : Word L} {f : Mat F.dim X X'} (hf : f ∈ F.homSpan X X') (Z : Word L) :
    NaturalLeft F χ f Z := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    exact naturalLeft_read F χ unitary gens D Z
  | zero => exact naturalLeft_zero F χ Z
  | add x y _ _ hx hy => exact hx.add F χ hy
  | smul r x _ hx => exact hx.smul F χ r

/-- The reverse hexagon in the form of `Passage`. -/
theorem crossing_hexagon_reverse (X Y Z : Word L) :
    ofEquiv (Equiv.prodAssoc (Index F.dim Z) (Index F.dim X) (Index F.dim Y)).symm *
        crossing F χ (.tensor X Y) Z *
        ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)).symm =
      (crossing F χ X Z ⊗ₖ (1 : Matrix (Index F.dim Y) (Index F.dim Y) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Z) (Index F.dim Y)).symm *
        ((1 : Matrix (Index F.dim X) (Index F.dim X) ℂ) ⊗ₖ crossing F χ Y Z) := by
  rw [crossing_tensor_left_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ofEquiv _) (ofEquiv _), ofEquiv_trans, Equiv.self_trans_symm,
    ofEquiv_refl, Matrix.one_mul, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]

/-- **The passage cabled from letter crossings** (Lemma 17.16 and Section 17): a
braiding of the generated maps, from unitary generated letter crossings
natural for every specified map on each side. -/
def passageOfLetters
    (mem : ∀ ℓ ℓ', χ ℓ ℓ' ∈ F.homSpan (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)))
    (unitary : ∀ ℓ ℓ', (χ ℓ ℓ')ᴴ * χ ℓ ℓ' = 1)
    (genRight : ∀ ℓ {W W' : Word L} (g : F.Gen W W'),
      PassageNatural F (F.dim ℓ) (fun ℓ' => χ ℓ ℓ') (F.read g))
    (genLeft : ∀ {W W' : Word L} (g : F.Gen W W') (ℓ : L), NaturalLeft F χ (F.read g) (.letter ℓ)) :
    Passage F where
  c := crossing F χ
  mem := crossing_mem F χ mem
  unitary_left := crossing_isometry F χ unitary
  unitary_right := crossing_coisometry F χ unitary
  natural_right X _ _ f hf := (naturalRight_iff F χ X f).mp
    (naturalRight_of_letters F χ f (fun ℓ => passageNatural_of_mem (F := F) (m := F.dim ℓ)
      (c := fun ℓ' => χ ℓ ℓ') (fun ℓ' => unitary ℓ ℓ') (genRight ℓ) hf) X)
  natural_left {_ _ f} hf Z := (naturalLeft_iff F χ f Z).mp (naturalLeft_of_mem F χ unitary genLeft hf Z)
  hexagon_forward := crossing_hexagon_forward F χ
  hexagon_reverse := crossing_hexagon_reverse F χ

end SymPlGH.Evaluation.Ordinary
