module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColInputs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Readings of maps between words of the shape in the balanced data with outer letters

Section 43: the flat reading of a map of the balanced word category depends only
on the letters of its two words. Two letter families with sizes that agree below `n` give the same bracketings of
the words whose letters are below `n` (`balTree_congr`), the same numbering of their coordinates (`bnum_congr`),
and a map between such words carried along the identified bracketings (`balCarry`) has the same flat reading
(`bread_balCarry`); the flat projections and actions of such words agree (`flatP_congr`, `flatL_congr`,
`flatR_congr`).

At a realization of the letters of a shape with outer letters (Section 44: the outer letters have codes
after those of the shape), the realization of the words of the shape carried into the balanced data with the outer
letters is a word functor (`extΦ`), and its flat readings are the readings of the realization of the shape
(`bimRead_eq_extRead`): a map between words of the shape has one flat reading, with or without the outer letters.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal

/-- The letters of a word are below `n`. -/
def Below (n : ℕ) : Word ℕ → Prop
  | .empty => True
  | .letter a => a < n
  | .tensor X Y => Below n X ∧ Below n Y

/-! ### Flat matrices of reindexed matrices -/

section Flat

variable {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
  [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]

/-- **Numbered matrices agreeing under maps of coordinates preserving the numbers have equal flat
matrices.** -/
theorem matE_congr {r c r₂ c₂ : ℕ} (eY₁ : β₁ ≃ Fin r) (eX₁ : α₁ ≃ Fin c) (eY₂ : β₂ ≃ Fin r₂)
    (eX₂ : α₂ ≃ Fin c₂) (hr : r₂ = r) (hc : c₂ = c) (cY : β₂ → β₁) (cX : α₂ → α₁)
    (hY : ∀ y, (eY₂ y : ℕ) = eY₁ (cY y)) (hX : ∀ x, (eX₂ x : ℕ) = eX₁ (cX x))
    (M₁ : Matrix β₁ α₁ ℂ) (M₂ : Matrix β₂ α₂ ℂ) (hM : ∀ y x, M₂ y x = M₁ (cY y) (cX x)) :
    matE eY₂ eX₂ M₂ = matE eY₁ eX₁ M₁ := by
  funext i j
  by_cases h : i < r ∧ j < c
  · have h2 : i < r₂ ∧ j < c₂ := by rw [hr, hc]; exact h
    obtain ⟨y, rfl⟩ : ∃ y, (eY₂ y : ℕ) = i := ⟨eY₂.symm ⟨i, h2.1⟩, by simp⟩
    obtain ⟨x, rfl⟩ : ∃ x, (eX₂ x : ℕ) = j := ⟨eX₂.symm ⟨j, h2.2⟩, by simp⟩
    rw [matE_e, hM, hY, hX, matE_e]
  · have h2 : ¬(i < r₂ ∧ j < c₂) := by rw [hr, hc]; exact h
    simp [matE, h, h2]

end Flat

/-! ### Bracketings and coordinates -/

section Trees

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Letters agreeing below `n` give the same bracketing** of a word with letters below `n`. -/
theorem balTree_congr {A₁ A₂ : ℕ → BimCat F} {n : ℕ} (hA : ∀ a < n, A₂ a = A₁ a) :
    ∀ W : Word ℕ, Below n W → balTree A₂ W = balTree A₁ W
  | .empty, _ => rfl
  | .letter a, ha => by
    show BimTree.leaf (A₂ a) = BimTree.leaf (A₁ a)
    rw [hA a ha]
  | .tensor X Y, h => by
    show BimTree.node (balTree A₂ X) (balTree A₂ Y) = BimTree.node (balTree A₁ X) (balTree A₁ Y)
    rw [balTree_congr hA X h.1, balTree_congr hA Y h.2]

/-- **The flat coordinates of a map carried along identified bracketings.** -/
theorem tree_carry {T₁ T₁' T₂ T₂' : BimTree F} (h₁ : T₁' = T₁) (h₂ : T₂' = T₂)
    (f : BimTree.obj T₁ ⟶ BimTree.obj T₂) (y : BimTree.Ix T₂') (x : BimTree.Ix T₁') :
    (BimTree.Q T₂' * mat (eqToHom (congrArg BimTree.obj h₁) ≫ f ≫ eqToHom (congrArg BimTree.obj h₂).symm) *
        (BimTree.Q T₁')ᴴ) y x =
      (BimTree.Q T₂ * mat f * (BimTree.Q T₁)ᴴ) (cast (congrArg BimTree.Ix h₂) y)
        (cast (congrArg BimTree.Ix h₁) x) := by
  subst h₁ h₂
  simp

/-- Casting an index of a node tree is casting its two components. -/
theorem cast_pair {u u' v v' : BimTree F} (eu : u' = u) (ev : v' = v)
    (h : BimTree.Ix (.node u' v') = BimTree.Ix (.node u v)) (x : BimTree.Ix (.node u' v')) :
    cast h x = (cast (congrArg BimTree.Ix eu) x.1, cast (congrArg BimTree.Ix ev) x.2) := by
  subst eu ev
  rfl

/-- The enumeration of a bimodule commutes with casting along an equality of bimodules. -/
theorem equivFin_cast {M₁ M₂ : BimCat F} (e : M₂ = M₁) {n₁ n₂ : ℕ} (h₁ : Fintype.card M₁.bim.ι = n₁)
    (h₂ : Fintype.card M₂.bim.ι = n₂) (h : M₂.bim.ι = M₁.bim.ι) (x : M₂.bim.ι) :
    (Fintype.equivFinOfCardEq h₂ x : ℕ) = Fintype.equivFinOfCardEq h₁ (cast h x) := by
  subst e
  obtain rfl : n₂ = n₁ := h₂.symm.trans h₁
  rfl

/-- A map of balanced products as a map of the balanced word category. -/
abbrev boHom {L : Type} {A : L → BimCat F} {X Y : BalObj A} (f : X.bo ⟶ Y.bo) : X ⟶ Y := f

/-- A map of the balanced word category carried to letters agreeing on its words. -/
def balCarry {A₁ A₂ : ℕ → BimCat F} {W₁ W₂ : Word ℕ} (h₁ : balTree A₂ W₁ = balTree A₁ W₁)
    (h₂ : balTree A₂ W₂ = balTree A₁ W₂) (f : (⟨W₁⟩ : BalObj A₁) ⟶ ⟨W₂⟩) : (⟨W₁⟩ : BalObj A₂) ⟶ ⟨W₂⟩ :=
  boHom (eqToHom (congrArg BimTree.obj h₁) ≫ BalObj.hom f ≫ eqToHom (congrArg BimTree.obj h₂).symm)

/-- The flat entries of a carried map are the entries of the original map at the cast indices. -/
theorem bflat_balCarry {A₁ A₂ : ℕ → BimCat F} {W₁ W₂ : Word ℕ} (h₁ : balTree A₂ W₁ = balTree A₁ W₁)
    (h₂ : balTree A₂ W₂ = balTree A₁ W₂) (f : (⟨W₁⟩ : BalObj A₁) ⟶ ⟨W₂⟩)
    (y : BalObj.balIx A₂ W₂) (x : BalObj.balIx A₂ W₁) :
    BalObj.bflat (balCarry h₁ h₂ f) y x =
      BalObj.bflat f (cast (congrArg BimTree.Ix h₂) y) (cast (congrArg BimTree.Ix h₁) x) :=
  tree_carry h₁ h₂ (BalObj.hom f) y x

end Trees

/-! ### The numbering of the coordinates -/

section Numbers

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {A₁ A₂ : ℕ → BimCat F}
  {dims₁ dims₂ : List ℕ} (hc₁ : ∀ g, Fintype.card (A₁ g).bim.ι = dims₁.getD g 0)
  (hc₂ : ∀ g, Fintype.card (A₂ g).bim.ι = dims₂.getD g 0) {n : ℕ} (hA : ∀ a < n, A₂ a = A₁ a)
  (hd : ∀ a < n, dims₂.getD a 0 = dims₁.getD a 0)

include hd in
/-- Two balanced data with the same dimensions below `n` give the same size to every word below
    `n`. -/
theorem szL_dimU_congr : ∀ W : Word ℕ, Below n W →
    szL (balDataOf A₂ dims₂ hc₂).dimU (wflatU W) = szL (balDataOf A₁ dims₁ hc₁).dimU (wflatU W)
  | .empty, _ => rfl
  | .letter a, ha => by
    simp only [wflatU_letter, szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      BalData.dimU_succ]
    exact hd a ha
  | .tensor X Y, h => by
    rw [wflatU_tensor, szL_append, szL_append, szL_dimU_congr X h.1, szL_dimU_congr Y h.2]

include hA hd in
/-- **The numbers of the coordinates agree** along the identified bracketings. -/
theorem bnum_congr : ∀ (W : Word ℕ) (hW : Below n W) (x : BimTree.Ix (balTree A₂ W)),
    ((balDataOf A₂ dims₂ hc₂).bnum W x : ℕ) =
      (balDataOf A₁ dims₁ hc₁).bnum W (cast (congrArg BimTree.Ix (balTree_congr hA W hW)) x)
  | .empty, _, x => rfl
  | .letter a, ha, x => by
    show (Fintype.equivFinOfCardEq (hc₂ a) x : ℕ) = Fintype.equivFinOfCardEq (hc₁ a) (cast _ x)
    exact equivFin_cast (hA a ha) (hc₁ a) (hc₂ a) _ x
  | .tensor U V, hW, x => by
    obtain ⟨x₁, x₂⟩ := x
    have hcast : cast (congrArg BimTree.Ix (balTree_congr hA (.tensor U V) hW)) (x₁, x₂) =
        ((cast (congrArg BimTree.Ix (balTree_congr hA U hW.1)) x₁,
          cast (congrArg BimTree.Ix (balTree_congr hA V hW.2)) x₂) : BimTree.Ix (balTree A₁ (.tensor U V))) :=
      cast_pair (balTree_congr hA U hW.1) (balTree_congr hA V hW.2) _ (x₁, x₂)
    rw [hcast, BalData.bnum_tensor, BalData.bnum_tensor, bnum_congr U hW.1 x₁, bnum_congr V hW.2 x₂,
      szL_dimU_congr hc₁ hc₂ hd V hW.2]

include hA hd in
/-- **The flat reading of a carried map** is the flat reading of the map. -/
theorem bread_balCarry {W₁ W₂ : Word ℕ} (hW₁ : Below n W₁) (hW₂ : Below n W₂)
    (f : (⟨W₁⟩ : BalObj A₁) ⟶ ⟨W₂⟩) :
    (balDataOf A₂ dims₂ hc₂).bread (X := ⟨W₁⟩) (Y := ⟨W₂⟩)
        (balCarry (balTree_congr hA W₁ hW₁) (balTree_congr hA W₂ hW₂) f) =
      (balDataOf A₁ dims₁ hc₁).bread f := by
  unfold BalData.bread
  exact matE_congr _ _ _ _ (szL_dimU_congr hc₁ hc₂ hd W₂ hW₂) (szL_dimU_congr hc₁ hc₂ hd W₁ hW₁) _ _
    (bnum_congr hc₁ hc₂ hA hd W₂ hW₂) (bnum_congr hc₁ hc₂ hA hd W₁ hW₁) _ _
    (bflat_balCarry (balTree_congr hA W₁ hW₁) (balTree_congr hA W₂ hW₂) f)

include hA hd in
/-- **The flat reading of a map carried between objects with the same words.** -/
theorem bread_carry {X Y : BalObj A₁} {X' Y' : BalObj A₂} (hX : X'.word = X.word) (hY : Y'.word = Y.word)
    (hX₁ : Below n X.word) (hY₁ : Below n Y.word) (pX : X'.bo = X.bo) (pY : Y'.bo = Y.bo) (f : X ⟶ Y) :
    (balDataOf A₂ dims₂ hc₂).bread (X := X') (Y := Y') (boHom (eqToHom pX ≫ BalObj.hom f ≫ eqToHom pY.symm)) =
      (balDataOf A₁ dims₁ hc₁).bread f := by
  obtain ⟨W₁⟩ := X
  obtain ⟨W₂⟩ := Y
  obtain ⟨W₁'⟩ := X'
  obtain ⟨W₂'⟩ := Y'
  simp only at hX hY hX₁ hY₁
  subst hX hY
  exact bread_balCarry hc₁ hc₂ hA hd hX₁ hY₁ f

end Numbers

/-! ### The words of the shape with outer letters -/

section Words

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {κ : Type} [Fintype κ] {n : ℕ}

/-- The codes of a word of the shape are below `2 + n`. -/
theorem below_wmap_lcode (e : κ ≃ Fin n) : ∀ X : Word (Bool ⊕ κ), Below (2 + n) (wmap (lcode e) X)
  | .empty => trivial
  | .letter (.inl a) => by
    cases a
    · show 0 < 2 + n
      omega
    · show 1 < 2 + n
      omega
  | .letter (.inr l) => by
    show 2 + (e l).val < 2 + n
    have := (e l).isLt
    omega
  | .tensor X Y => ⟨below_wmap_lcode e X, below_wmap_lcode e Y⟩

/-- **The balanced products of a word of the shape agree** for letters agreeing below the codes of the shape. -/
theorem bo_real_balW {A₁ A₂ : ℕ → BimCat F} (e : κ ≃ Fin n) (hA : ∀ a < 2 + n, A₂ a = A₁ a)
    (X : Word (Bool ⊕ κ)) : (real (balW A₂ e) X).bo = (real (balW A₁ e) X).bo := by
  show BimTree.obj (balTree A₂ (real (balW A₂ e) X).word) = BimTree.obj (balTree A₁ (real (balW A₁ e) X).word)
  rw [word_real_balW, word_real_balW, balTree_congr hA _ (below_wmap_lcode e X)]

end Words

/-! ### The realization of the shape carried to the outer letters -/

section Ext

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) (O : List (BimCat F))

/-- The dimension list of the corner has at least two entries. -/
theorem length_bimDims_ge : 2 ≤ (bimDims G R D z).length := by simp [bimDims]

/-- The number of letters is two plus the number of remainder letters. -/
theorem two_add_bimE : 2 + ((bimDims G R D z).length - 2) = (bimDims G R D z).length := by
  have := length_bimDims_ge G R D z
  omega

/-- The extended letters below the number of letters are the letters of the bimodule data. -/
theorem extA_below : ∀ a < 2 + ((bimDims G R D z).length - 2), extA G R D z O a = bimA G R D z a :=
  fun a ha => extA_lt O (by rw [two_add_bimE] at ha; exact ha)

/-- The extended dimensions below the number of letters are the dimensions of the bimodule data. -/
theorem extDims_below : ∀ a < 2 + ((bimDims G R D z).length - 2),
    (extDims G R D z O).getD a 0 = (bimDims G R D z).getD a 0 := fun a ha => by
  rw [two_add_bimE] at ha
  rw [extDims, List.getD_append _ _ _ _ ha]

/-- The balanced product of a word of the shape with the outer letters is the one without them. -/
theorem bo_ext (X : Word (Bool ⊕ κ)) :
    (real (balW (extA G R D z O) (bimE G R D z)) X).bo = (real (balW (bimA G R D z) (bimE G R D z)) X).bo :=
  bo_real_balW (bimE G R D z) (extA_below G R D z O) X

/-- **A map between words of the shape carried to the balanced word category with the outer letters.** -/
def extCarry {X Y : Word (Bool ⊕ κ)} :
    (real (balW (bimA G R D z) (bimE G R D z)) X ⟶ real (balW (bimA G R D z) (bimE G R D z)) Y) →ₗ[ℂ]
      (real (balW (extA G R D z O) (bimE G R D z)) X ⟶ real (balW (extA G R D z O) (bimE G R D z)) Y) where
  toFun f := boHom (eqToHom (bo_ext G R D z O X) ≫ BalObj.hom f ≫ eqToHom (bo_ext G R D z O Y).symm)
  map_add' f g := by
    show eqToHom _ ≫ (BalObj.hom f + BalObj.hom g) ≫ eqToHom _ = _
    rw [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    show eqToHom _ ≫ (c • BalObj.hom f) ≫ eqToHom _ = _
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl

/-- Conjugating by transports commutes with composition. -/
theorem eqToHom_conj_comp {A A' B B' E E' : BimCat F} (pA : A' = A) (pB : B' = B) (pE : E' = E) (f : A ⟶ B)
    (g : B ⟶ E) : eqToHom pA ≫ (f ≫ g) ≫ eqToHom pE.symm =
      (eqToHom pA ≫ f ≫ eqToHom pB.symm) ≫ (eqToHom pB ≫ g ≫ eqToHom pE.symm) := by
  subst pA pB pE
  simp

/-- Conjugating by transports commutes with tensor products of maps. -/
theorem eqToHom_conj_tensor {A A' B B' E E' H H' : BimCat F} (pA : A' = A) (pB : B' = B) (pE : E' = E)
    (pH : H' = H) (p : A' ⊗ E' = A ⊗ E) (q : B' ⊗ H' = B ⊗ H) (f : A ⟶ B) (g : E ⟶ H) :
    eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q.symm =
      (eqToHom pA ≫ f ≫ eqToHom pB.symm) ⊗ₘ (eqToHom pE ≫ g ≫ eqToHom pH.symm) := by
  subst pA pB pE pH
  simp

/-- Conjugating by transports commutes with adjoints. -/
theorem eqToHom_conj_adj {A A' B B' : BimCat F} (pA : A' = A) (pB : B' = B) (f : A ⟶ B) :
    eqToHom pB ≫ adj f ≫ eqToHom pA.symm = adj (eqToHom pA ≫ f ≫ eqToHom pB.symm) := by
  subst pA pB
  simp

/-- Conjugating an associator by transports gives the associator. -/
theorem eqToHom_conj_assoc {A A' B B' E E' : BimCat F} (pA : A' = A) (pB : B' = B) (pE : E' = E)
    (p : (A' ⊗ B') ⊗ E' = (A ⊗ B) ⊗ E) (q : A' ⊗ (B' ⊗ E') = A ⊗ (B ⊗ E)) :
    eqToHom p ≫ (α_ A B E).hom ≫ eqToHom q.symm = (α_ A' B' E').hom := by
  subst pA pB pE
  simp

/-- Conjugating a left unitor by transports gives the left unitor. -/
theorem eqToHom_conj_leftUnitor {A A' : BimCat F} (pA : A' = A) (p : 𝟙_ (BimCat F) ⊗ A' = 𝟙_ (BimCat F) ⊗ A) :
    eqToHom p ≫ (λ_ A).hom ≫ eqToHom pA.symm = (λ_ A').hom := by
  subst pA
  simp

/-- Conjugating a right unitor by transports gives the right unitor. -/
theorem eqToHom_conj_rightUnitor {A A' : BimCat F} (pA : A' = A) (p : A' ⊗ 𝟙_ (BimCat F) = A ⊗ 𝟙_ (BimCat F)) :
    eqToHom p ≫ (ρ_ A).hom ≫ eqToHom pA.symm = (ρ_ A').hom := by
  subst pA
  simp

/-- Conjugating an identity by transports gives the identity. -/
theorem eqToHom_conj_id {A A' : BimCat F} (pA : A' = A) : eqToHom pA ≫ 𝟙 A ≫ eqToHom pA.symm = 𝟙 A' := by
  subst pA
  simp

/-- Conjugating by transports is injective. -/
theorem eqToHom_conj_injective {A A' B B' : BimCat F} (pA : A' = A) (pB : B' = B) :
    Function.Injective fun f : A ⟶ B => eqToHom pA ≫ f ≫ eqToHom pB.symm := by
  subst pA pB
  intro f g h
  simpa using h

/-- **The realization of the words of the shape in the balanced data with the outer letters**: the word functor of
the shape carried along the identified balanced products. -/
def extΦ : WordFunctor d (BalObj.monoidalDagger (extA G R D z O)) (gl R D)
    (balW (extA G R D z O) (bimE G R D z)) where
  map := (extCarry G R D z O).comp (bimΦ G R D z).map
  injective {X Y} f g h :=
    (bimΦ G R D z).injective (eqToHom_conj_injective (bo_ext G R D z O X) (bo_ext G R D z O Y) h)
  map_id X := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (𝟙 _)) ≫ eqToHom _ = _
    rw [(bimΦ G R D z).map_id]
    exact eqToHom_conj_id _
  map_comp {X Y Z} f g := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (f ≫ g)) ≫ eqToHom _ = _
    rw [(bimΦ G R D z).map_comp]
    exact eqToHom_conj_comp (bo_ext G R D z O X) (bo_ext G R D z O Y) (bo_ext G R D z O Z) _ _
  map_adjoint {X Y} f := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (d.adjoint f)) ≫ eqToHom _ = _
    rw [(bimΦ G R D z).map_adjoint]
    exact eqToHom_conj_adj (bo_ext G R D z O X) (bo_ext G R D z O Y) _
  map_tensor {X Y X' Y'} f g := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g)) ≫
      eqToHom _ = _
    rw [(bimΦ G R D z).map_tensor]
    exact eqToHom_conj_tensor (bo_ext G R D z O X) (bo_ext G R D z O Y) (bo_ext G R D z O X')
      (bo_ext G R D z O Y') (bo_ext G R D z O (.tensor X X')) (bo_ext G R D z O (.tensor Y Y')) _ _
  map_associator X Y Z := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ (real (gl R D) X) (real (gl R D) Y) (real (gl R D) Z)).hom) ≫ eqToHom _ = _
    rw [(bimΦ G R D z).map_associator]
    exact eqToHom_conj_assoc (bo_ext G R D z O X) (bo_ext G R D z O Y) (bo_ext G R D z O Z)
      (bo_ext G R D z O (.tensor (.tensor X Y) Z)) (bo_ext G R D z O (.tensor X (.tensor Y Z)))
  map_leftUnitor X := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (X := .tensor .empty X) (Y := X)
      (λ_ (real (gl R D) X)).hom) ≫ eqToHom _ = _
    rw [(bimΦ G R D z).map_leftUnitor]
    exact eqToHom_conj_leftUnitor (bo_ext G R D z O X) (bo_ext G R D z O (.tensor .empty X))
  map_rightUnitor X := by
    show eqToHom _ ≫ BalObj.hom ((bimΦ G R D z).map (X := .tensor X .empty) (Y := X)
      (ρ_ (real (gl R D) X)).hom) ≫ eqToHom _ = _
    rw [(bimΦ G R D z).map_rightUnitor]
    exact eqToHom_conj_rightUnitor (bo_ext G R D z O X) (bo_ext G R D z O (.tensor X .empty))

variable {G R D z} (hz : 𝟙 z = 0)

/-- The bimodule reading of a map is the balanced reading of its realization. -/
theorem bimRead_eq_bread {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    bimRead G hz f = (balDataOf (bimA G R D z) (bimDims G R D z) (bim_hcard G hz)).bread ((bimΦ G R D z).map f) :=
  rfl

/-- The reading of the extended realization of a map is the balanced reading of its carried
    realization. -/
theorem extRead_eq_bread {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    (extData G R D hz O).bread ((extΦ G R D z O).map f) =
      (balDataOf (extA G R D z O) (extDims G R D z O) (ext_hcard hz O)).bread
        (X := real (balW (extA G R D z O) (bimE G R D z)) X) (Y := real (balW (extA G R D z O) (bimE G R D z)) Y)
        (boHom (eqToHom (bo_ext G R D z O X) ≫ BalObj.hom ((bimΦ G R D z).map f) ≫
          eqToHom (bo_ext G R D z O Y).symm)) :=
  rfl

/-- Every realized word uses only codes below the number of letters. -/
theorem below_real_balW (X : Word (Bool ⊕ κ)) :
    Below (2 + ((bimDims G R D z).length - 2)) (real (balW (bimA G R D z) (bimE G R D z)) X).word := by
  rw [word_real_balW]
  exact below_wmap_lcode _ X

/-- **A map between words of the shape has one flat reading**, with or without the outer letters. -/
theorem bimRead_eq_extRead {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    bimRead G hz f = (extData G R D hz O).bread ((extΦ G R D z O).map f) := by
  rw [bimRead_eq_bread, extRead_eq_bread]
  exact (bread_carry (bim_hcard G hz) (ext_hcard hz O) (extA_below G R D z O) (extDims_below G R D z O)
    ((word_real_balW (A₀ := extA G R D z O) (bimE G R D z) X).trans
      (word_real_balW (A₀ := bimA G R D z) (bimE G R D z) X).symm)
    ((word_real_balW (A₀ := extA G R D z O) (bimE G R D z) Y).trans
      (word_real_balW (A₀ := bimA G R D z) (bimE G R D z) Y).symm) (below_real_balW X) (below_real_balW Y)
    (bo_ext G R D z O X) (bo_ext G R D z O Y) ((bimΦ G R D z).map f)).symm

end Ext

end SymPlGH.Decision.Compile.Bal.OddCol
