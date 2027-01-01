module

public import SymPlGH.Decision.Even.CertModel
public import SymPlGH.Decision.Spaces.Words.Encode

/-!
# Readings of the coherence maps with the reference `ℂ`

Section 43 (the identity between two different presentations must itself pass the map
test if used; with `K = ℂ` the balanced products are ordinary tensor products) and Section 42
(Lemma 43.2 with scalar coefficients and no symmetric letters). In a flat reading whose flat
projections are identities and whose reference is `ℂ`, acting trivially (`TrivFlat`), every coherence
map (associators, unitors and their inverses) reads as an identity, compositions read as products and
whiskerings as Kronecker products with identities (`read_assoc_hom` .. `read_whiskerLeft'`). Without
symmetric letters every passage of a symmetric word through a letter is a coherence map, so it reads as
an identity (`read_passLetter`). The slot model of an even certificate is such a reading
(`Shape.slotModel_trivFlat`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A flat reading with trivial reference**: identity flat projections, a one-dimensional unit
letter, and the unit acting by identities on every object. -/
structure TrivFlat (r : FlatCat d) : Prop where
  fP : ∀ l, r.fP l = fid (szL r.dim l)
  du : r.dim r.u = 1
  lact : ∀ X : C, r.lact (r.ol X) 0 = fid (r.osz X)
  ract : ∀ X : C, r.ract (r.ol X) 0 = fid (r.osz X)

variable {r : FlatCat d} (h : TrivFlat r)
include h

/-- The reading of a composite is the flat product of the readings in reverse order. -/
theorem read_comp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.read (f ≫ g) = fmul (r.osz Z) (r.osz Y) (r.osz X) (r.read g) (r.read f) := by
  rw [r.read_comp]; rfl

/-- The reading of a map is boxed at the object sizes. -/
theorem read_boxed {X Y : C} (f : X ⟶ Y) : Boxed (r.osz Y) (r.osz X) (r.read f) := r.boxed f

/-- The reading of an identity is the flat identity. -/
theorem read_id' (X : C) : r.read (𝟙 X) = fid (r.osz X) := by rw [r.read_id, h.fP]

/-- The unit object has size one. -/
theorem osz_unit' : r.osz (𝟙_ C) = 1 := by
  simp only [FlatCat.osz, r.ol_unit, szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, h.du]

/-- The reading of a tensor of maps is the flat Kronecker product of the readings. -/
theorem read_tensor' {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    r.read (f ⊗ₘ g) = fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g) := by
  first | rw [r.read_tensor, h.fP, mL, kL] | (rw [r.read_tensor, h.fP]; dsimp only; rw [mL, kL])
  have hb := boxed_fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)
  rw [← szL_append, ← szL_append] at hb
  rw [fmul_fid_left hb]

/-- The reading of `f ▷ Z` is the reading of `f` Kronecker the identity of `Z`. -/
theorem read_whiskerRight' {X Y : C} (f : X ⟶ Y) (Z : C) :
    r.read (f ▷ Z) = fkron (r.osz Y) (r.osz X) (r.osz Z) (r.osz Z) (r.read f) (fid (r.osz Z)) := by
  rw [← MonoidalCategory.tensorHom_id, read_tensor' h, read_id' h]

/-- The reading of `Z ◁ f` is the identity of `Z` Kronecker the reading of `f`. -/
theorem read_whiskerLeft' (Z : C) {X Y : C} (f : X ⟶ Y) :
    r.read (Z ◁ f) = fkron (r.osz Z) (r.osz Z) (r.osz Y) (r.osz X) (fid (r.osz Z)) (r.read f) := by
  rw [← MonoidalCategory.id_tensorHom, read_tensor' h, read_id' h]

/-- The size of a tensor of objects is the product of the sizes. -/
theorem osz_tensor' (X Y : C) : r.osz (X ⊗ Y) = r.osz X * r.osz Y := by
  simp only [FlatCat.osz, r.ol_tensor, szL_append]

/-- The reading of the associator is the flat identity. -/
theorem read_assoc_hom (X Y Z : C) : r.read (α_ X Y Z).hom = fid (r.osz ((X ⊗ Y) ⊗ Z)) := by
  rw [r.read_assoc, h.fP]
  simp only [FlatCat.osz, r.ol_tensor, List.append_assoc]

/-- If an isomorphism reads as the identity between equal sizes, so does its inverse. -/
theorem read_of_inv {X Y : C} (e : X ≅ Y) (he : r.read e.hom = fid (r.osz X)) (hs : r.osz X = r.osz Y) :
    r.read e.inv = fid (r.osz X) := by
  have := congrArg r.read e.inv_hom_id
  rw [read_comp' h, he, read_id' h, ← hs] at this
  rw [fmul_fid_left ((read_boxed h e.inv).mono rfl hs.symm)] at this
  exact this

/-- The reading of the inverse associator is the flat identity. -/
theorem read_assoc_inv (X Y Z : C) : r.read (α_ X Y Z).inv = fid (r.osz (X ⊗ (Y ⊗ Z))) := by
  have hs : r.osz ((X ⊗ Y) ⊗ Z) = r.osz (X ⊗ (Y ⊗ Z)) := by simp [osz_tensor' h, Nat.mul_assoc]
  rw [← hs]
  exact read_of_inv h (α_ X Y Z) (read_assoc_hom h X Y Z) hs

omit h in
/-- With a one-dimensional reference whose basis acts as the identity, the flat left action map is
    the identity. -/
theorem fActL_one (n : ℕ) (L : ℕ → FM) (hL : L 0 = fid n) : fActL 1 n L = fid n := by
  funext m j
  simp only [fActL, one_mul]
  by_cases hm : m < n ∧ j < n
  · simp only [hm.1, hm.2, and_self, ↓reduceIte]
    rw [Nat.div_eq_of_lt hm.2, Nat.mod_eq_of_lt hm.2, hL]
  · simp only [hm, ↓reduceIte]
    simp only [fid]
    split_ifs with h' <;> [exact absurd ⟨h'.2, h'.1 ▸ h'.2⟩ hm; rfl]

omit h in
/-- With a one-dimensional reference whose basis acts as the identity, the flat right action map is
    the identity. -/
theorem fActR_one (n : ℕ) (L : ℕ → FM) (hL : L 0 = fid n) : fActR 1 n L = fid n := by
  funext m j
  simp only [fActR, mul_one]
  by_cases hm : m < n ∧ j < n
  · simp only [hm.1, hm.2, and_self, ↓reduceIte]
    rw [Nat.mod_one, Nat.div_one, hL]
  · simp only [hm, ↓reduceIte]
    simp only [fid]
    split_ifs with h' <;> [exact absurd ⟨h'.2, h'.1 ▸ h'.2⟩ hm; rfl]

/-- The reading of the left unitor is the flat identity. -/
theorem read_leftUnitor_hom (X : C) : r.read (λ_ X).hom = fid (r.osz X) := by
  rw [r.read_leftUnitor, h.du]
  have hA : fActL 1 (szL r.dim (r.ol X)) (fun i => mL r.dim (r.ol X) (r.ol X) (r.ol X) (r.lact (r.ol X) i)
      (r.fP (r.ol X))) = fid (szL r.dim (r.ol X)) :=
    fActL_one _ _ (by first | rw [h.lact, mL, h.fP, fmul_fid_left (boxed_fid _)] | (rw [h.lact, mL, h.fP]; dsimp only; rw [fmul_fid_left (boxed_fid _)]))
  rw [hA, mL, h.fP]
  simp only [szL, List.map_cons, List.prod_cons, h.du, one_mul]
  exact fmul_fid_left (boxed_fid _)

/-- The reading of the right unitor is the flat identity. -/
theorem read_rightUnitor_hom (X : C) : r.read (ρ_ X).hom = fid (r.osz X) := by
  rw [r.read_rightUnitor, h.du]
  have hA : fActR 1 (szL r.dim (r.ol X)) (fun i => mL r.dim (r.ol X) (r.ol X) (r.ol X) (r.ract (r.ol X) i)
      (r.fP (r.ol X))) = fid (szL r.dim (r.ol X)) :=
    fActR_one _ _ (by first | rw [h.ract, mL, h.fP, fmul_fid_left (boxed_fid _)] | (rw [h.ract, mL, h.fP]; dsimp only; rw [fmul_fid_left (boxed_fid _)]))
  rw [hA, mL, h.fP]
  simp only [szL, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, h.du, mul_one]
  exact fmul_fid_left (boxed_fid _)

/-- Tensoring with the unit on the left keeps the size. -/
theorem osz_lu (X : C) : r.osz (𝟙_ C ⊗ X) = r.osz X := by rw [osz_tensor' h, osz_unit' h, one_mul]

/-- Tensoring with the unit on the right keeps the size. -/
theorem osz_ru (X : C) : r.osz (X ⊗ 𝟙_ C) = r.osz X := by rw [osz_tensor' h, osz_unit' h, mul_one]

/-- The reading of the inverse left unitor is the flat identity. -/
theorem read_leftUnitor_inv (X : C) : r.read (λ_ X).inv = fid (r.osz X) := by
  rw [← osz_lu h X]
  exact read_of_inv h (λ_ X) (by rw [read_leftUnitor_hom h, osz_lu h]) (osz_lu h X)

/-- The reading of the inverse right unitor is the flat identity. -/
theorem read_rightUnitor_inv (X : C) : r.read (ρ_ X).inv = fid (r.osz X) := by
  rw [← osz_ru h X]
  exact read_of_inv h (ρ_ X) (by rw [read_rightUnitor_hom h, osz_ru h]) (osz_ru h X)

/-- Composition with a map reading as an identity on either side. -/
theorem read_comp_fid_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hg : r.read g = fid (r.osz Y))
    (hs : r.osz Z = r.osz Y) : r.read (f ≫ g) = r.read f := by
  rw [read_comp' h, hg, hs, fmul_fid_left (read_boxed h f)]

/-- Precomposing with a map that reads as the identity between objects of the same size does not
    change the reading. -/
theorem read_comp_fid_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : r.read f = fid (r.osz X))
    (hs : r.osz Y = r.osz X) : r.read (f ≫ g) = r.read g := by
  rw [read_comp' h, hf, ← hs, fmul_fid_right (read_boxed h g)]

variable {κ Λ : Type} [IsEmpty Λ] {R : κ → C} {D : Λ → C}

/-- Every realized symmetric word has size one. -/
theorem osz_real (V : Word Λ) : r.osz (real D V) = 1 := by
  induction V with
  | empty => exact osz_unit' h
  | letter a => exact isEmptyElim a
  | tensor U V hU hV => rw [real_tensor, osz_tensor' h, hU, hV]

/-- Without symmetric letters, a cabled passage reads as an identity. -/
theorem read_cable {X : C} (c : ∀ a : Λ, D a ⊗ X ⟶ X ⊗ D a) :
    ∀ U : Word Λ, r.read (LetterPassages.cable c U) = fid (r.osz (real D U ⊗ X))
  | .empty => by
    show r.read ((λ_ X).hom ≫ (ρ_ X).inv) = _
    rw [read_comp_fid_left h _ _ (read_rightUnitor_inv h X) (osz_ru h X), read_leftUnitor_hom h,
      real_empty, osz_lu h]
  | .letter a => isEmptyElim a
  | .tensor U₁ U₂ => by
    show r.read ((α_ _ _ _).hom ≫ real D U₁ ◁ LetterPassages.cable c U₂ ≫ (α_ _ _ _).inv ≫
      LetterPassages.cable c U₁ ▷ real D U₂ ≫ (α_ _ _ _).hom) = _
    have h1 := read_cable c U₁
    have h2 := read_cable c U₂
    have s1 := osz_real h (D := D) U₁
    have s2 := osz_real h (D := D) U₂
    simp only [read_comp' h, read_whiskerLeft' h, read_whiskerRight' h, read_assoc_hom h, read_assoc_inv h,
      h1, h2, osz_tensor' h, s1, s2, real_tensor, one_mul, mul_one, fkron_fid]
    simp only [fmul_fid_left (boxed_fid _)]

/-- The passage of a symmetric word past a letter reads as the identity. -/
theorem read_passLetter (P : LetterPassages κ Λ R D) (U : Word Λ) (L : Λ ⊕ κ) :
    r.read (P.passLetter U L) = fid (r.osz (gl R D L)) := by
  rw [LetterPassages.passLetter, read_cable h, osz_tensor' h, osz_real h, one_mul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
omit h in
/-- In a full model with scalar reference, the right action on every nonempty list is the identity. -/
theorem ract_scalar_list {s : Shape} {A : ℕ → FM} (M : Model s A)
    (hs : ScalarRef s A) (hF : M.Full) : ∀ l : List ℕ, l ≠ [] → M.r.ract l 0 = fid (szL M.r.dim l)
  | [], h => absurd rfl h
  | [c], _ => by rw [Model.ract_scalar M hs hF c]; simp [szL]
  | c :: d :: l, _ => by
    rw [M.ract_cons c (d :: l) (by simp) 0, ract_scalar_list M hs hF (d :: l)
      (by simp), fkron_fid, Model.szL_cons' M hs c (d :: l)]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
omit h in
/-- **The slot model of an even certificate has a trivial reference.** -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.slotModel_trivFlat {s : Shape} {A : ℕ → FM}
    (ha : s.ActionChecks A) (hs : ScalarRef s A) (hn : s.nsym = 0) : TrivFlat (Shape.slotModel ha).r where
  fP := (Shape.slotModel_evenFlat ha hs hn).fP
  du := by rw [(Shape.slotModel ha).u_eq, (Shape.slotModel ha).dim_zero, hs.kdim]
  lact X := Model.lact_scalar (Shape.slotModel ha) hs (Shape.slotModel_full ha) _ (wflatU_ne_nil X.word)
  ract X := ract_scalar_list (Shape.slotModel ha) hs (Shape.slotModel_full ha) _ (wflatU_ne_nil X.word)

end SymPlGH.Decision.Even.Cert
