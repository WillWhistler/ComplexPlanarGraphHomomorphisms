module

public import SymPlGH.Tensor.Symmetry.Bending

/-!
# The faithful functor from ordinary matching diagrams

Theorem 13.32: sending the diagrams to the same expressions in `𝒯` is well defined and faithful, since the
squared norm of any bent linear combination agrees by the closed calculation and bending is injective.

A linear combination of matching diagrams vanishes in the matching category exactly when its bent
squared norm does (`readLin_eq_zero_iff`), and the same holds in any symmetric dagger category
`C` with exchanged duals of loop values `n i` in which states of zero norm vanish
(`evalLin_eq_zero_iff`). Hence the value in `C` factors through the generated matrices
(`matchMap`), injectively (`matchMap_injective`), and gives a faithful linear functor
(`matchFunctor`) sending each diagram to its value (`matchFunctor_map_diagram`) and compatible with
tensor products (`matchFunctor_map_tensorHom`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces
open scoped Matrix Kronecker ComplexOrder

universe u v

variable {I : Type} (n : I → ℕ)

/-! ## The matching category side -/

/-- Casting the zero matrix gives zero. -/
theorem castMat_zero {a b X Y : Word (I × Bool)} (ha : a = X) (hb : b = Y) :
    castMat n ha hb 0 = 0 := by
  subst ha; subst hb; rfl

/-- Casting matrices is additive. -/
theorem castMat_add {a b X Y : Word (I × Bool)} (ha : a = X) (hb : b = Y)
    (f g : Word.Mat (matchAlphabet n).dim a b) :
    castMat n ha hb (f + g) = castMat n ha hb f + castMat n ha hb g := by
  subst ha; subst hb; rfl

/-- Casting matrices commutes with scalars. -/
theorem castMat_smul {a b X Y : Word (I × Bool)} (ha : a = X) (hb : b = Y) (c : ℂ)
    (f : Word.Mat (matchAlphabet n).dim a b) :
    castMat n ha hb (c • f) = c • castMat n ha hb f := by
  subst ha; subst hb; rfl

/-- A cast matrix is zero exactly when the matrix is. -/
theorem castMat_eq_zero {a b X Y : Word (I × Bool)} (ha : a = X) (hb : b = Y)
    (f : Word.Mat (matchAlphabet n).dim a b) : castMat n ha hb f = 0 ↔ f = 0 := by
  subst ha; subst hb; rfl

/-- The matrix of a linear combination of matching diagrams. -/
def readLin (X Y : Word (I × Bool)) :
    (Diagram (MatchGen I) X Y →₀ ℂ) →ₗ[ℂ] Word.Mat (matchAlphabet n).dim X Y :=
  Finsupp.linearCombination ℂ (fun E : Diagram (MatchGen I) X Y => (matchAlphabet n).read' E)

/-- The linear read is the cast of the evaluated read. -/
theorem readLin_eq (X Y : Word (I × Bool)) (x : Diagram (MatchGen I) X Y →₀ ℂ) :
    readLin n X Y x = castMat n (word_eq n X) (word_eq n Y)
      (Obj.read (evalLin (matchDuals n) (Obj.monoidalDagger (matchAlphabet n)) X Y x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [castMat_zero]
  | add x y hx hy => rw [map_add, map_add, Obj.read_add, castMat_add, hx, hy]
  | single E c =>
    simp only [readLin, evalLin, Finsupp.linearCombination_single, Obj.read_smul, castMat_smul]
    rw [read_evalD]

/-- In the matching alphabet, a morphism `t` out of the unit with `t ≫ t† = 0` is zero. -/
theorem obj_hpos {Z : Obj (matchAlphabet n)} (t : 𝟙_ (Obj (matchAlphabet n)) ⟶ Z)
    (h : t ≫ (Obj.monoidalDagger (matchAlphabet n)).adjoint t = 0) : t = 0 := by
  apply Obj.read_injective
  have h' := congrArg Obj.read h
  rw [Obj.read_comp, Obj.read_dagger, Obj.read_zero] at h'
  rw [Obj.read_zero]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h'

/-- The unit is nonzero in the matching alphabet. -/
theorem obj_hone : 𝟙 (𝟙_ (Obj (matchAlphabet n))) ≠ 0 := by
  intro h
  have h' := congrArg Obj.read h
  rw [Obj.read_id, Obj.read_zero] at h'
  have e : (1 : Matrix Unit Unit ℂ) () () = (0 : Matrix Unit Unit ℂ) () () :=
    congrFun (congrFun h' ()) ()
  rw [Matrix.one_apply_eq, Matrix.zero_apply] at e
  exact one_ne_zero e

/-- **The matrix of a linear combination vanishes exactly when its bent squared norm does.** -/
theorem readLin_eq_zero_iff {X Y : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ) :
    readLin n X Y x = 0 ↔ gramNorm n x = 0 := by
  rw [readLin_eq, castMat_eq_zero]
  rw [← evalLin_eq_zero_iff (matchDuals n) (Obj.monoidalDagger (matchAlphabet n)) n
    (fun _ => rfl) (match_adjoint_braid n) (match_adjoint_cup n) (obj_hpos n) (obj_hone n)]
  exact ⟨fun h => Obj.read_injective h, fun h => by rw [h]; rfl⟩

/-- The range of the linear read is the hom span. -/
theorem range_readLin (X Y : Word (I × Bool)) :
    LinearMap.range (readLin n X Y) = (matchAlphabet n).homSpan X Y := by
  rw [readLin, Finsupp.range_linearCombination]
  rfl

/-! ## The functor -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} (D : ExchangedDuals V) (d : MonoidalDagger C)

/-- The hypotheses of the matching calculation in a category: loop values `n i`, unitary swaps of
letters, adjoint cups the crossed caps, states of zero norm vanish, nonzero unit. -/
structure MatchHyp : Prop where
  loop : ∀ i, D.loop i = n i
  braid : ∀ a b : I × Bool, d.adjoint (β_ (V a) (V b)).hom = (β_ (V b) (V a)).hom
  cup : ∀ a : I × Bool, d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a
  pos : ∀ {Z : C} (t : 𝟙_ C ⟶ Z), t ≫ d.adjoint t = 0 → t = 0
  one : 𝟙 (𝟙_ C) ≠ 0

variable {D d n}

/-- The linear read and the evaluation have the same kernel. -/
theorem ker_readLin_eq (h : MatchHyp n D d) (X Y : Word (I × Bool)) :
    LinearMap.ker (readLin n X Y) = LinearMap.ker (evalLin D d X Y) := by
  ext x
  simp only [LinearMap.mem_ker]
  rw [readLin_eq_zero_iff, evalLin_eq_zero_iff D d n h.loop h.braid h.cup h.pos h.one]

variable (n D d) in
/-- **The value in `C` of a generated matrix.** -/
def matchMap (h : MatchHyp n D d) (X Y : Word (I × Bool)) :
    (matchAlphabet n).homSpan X Y →ₗ[ℂ] (wordObj V X ⟶ wordObj V Y) :=
  ((LinearMap.ker (readLin n X Y)).liftQ (evalLin D d X Y) (ker_readLin_eq h X Y).le).comp
    ((readLin n X Y).quotKerEquivRange.symm.toLinearMap.comp
      (LinearEquiv.ofEq _ _ (range_readLin n X Y).symm).toLinearMap)

/-- The matching map sends a read to the evaluation. -/
theorem matchMap_readLin (h : MatchHyp n D d) {X Y : Word (I × Bool)}
    (x : Diagram (MatchGen I) X Y →₀ ℂ) (hx : readLin n X Y x ∈ (matchAlphabet n).homSpan X Y) :
    matchMap n D d h X Y ⟨readLin n X Y x, hx⟩ = evalLin D d X Y x := by
  simp only [matchMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  have e : LinearEquiv.ofEq _ _ (range_readLin n X Y).symm ⟨readLin n X Y x, hx⟩ =
      ⟨readLin n X Y x, LinearMap.mem_range_self _ x⟩ := rfl
  rw [e, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- Every element of the hom span is a read. -/
theorem exists_readLin {X Y : Word (I × Bool)} (m : (matchAlphabet n).homSpan X Y) :
    ∃ x : Diagram (MatchGen I) X Y →₀ ℂ, readLin n X Y x = m.1 := by
  have hm : m.1 ∈ LinearMap.range (readLin n X Y) := (range_readLin n X Y).symm ▸ m.2
  exact hm

/-- **The value of a generated matrix is zero only for the zero matrix.** -/
theorem matchMap_injective (h : MatchHyp n D d) (X Y : Word (I × Bool)) :
    Function.Injective (matchMap n D d h X Y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  obtain ⟨x, hx⟩ := exists_readLin m
  have e : m = ⟨readLin n X Y x, by rw [hx]; exact m.2⟩ := Subtype.ext hx.symm
  rw [e, matchMap_readLin] at hm
  rw [e]
  apply Subtype.ext
  change readLin n X Y x = 0
  rw [← LinearMap.mem_ker, ker_readLin_eq h, LinearMap.mem_ker]
  exact hm

/-- The matching map sends a diagram to its evaluation. -/
theorem matchMap_diagram (h : MatchHyp n D d) {X Y : Word (I × Bool)}
    (E : Diagram (MatchGen I) X Y) :
    matchMap n D d h X Y ⟨(matchAlphabet n).read' E, (matchAlphabet n).read_mem E⟩ =
      evalD D d E := by
  have := matchMap_readLin h (Finsupp.single E 1)
    (by simp only [readLin, Finsupp.linearCombination_single, one_smul]
        exact (matchAlphabet n).read_mem E)
  simp only [readLin, evalLin, Finsupp.linearCombination_single, one_smul] at this
  exact this

/-- The matching map is computed by any witness. -/
theorem matchMap_eq (h : MatchHyp n D d) {X Y : Word (I × Bool)}
    (m : (matchAlphabet n).homSpan X Y) (x : Diagram (MatchGen I) X Y →₀ ℂ)
    (hx : readLin n X Y x = m.1) : matchMap n D d h X Y m = evalLin D d X Y x := by
  have e : m = ⟨readLin n X Y x, by rw [hx]; exact m.2⟩ := Subtype.ext hx.symm
  rw [e, matchMap_readLin]

/-- Compositions have witnesses in both reads. -/
theorem comp_witness {X Y Z : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ)
    (y : Diagram (MatchGen I) Y Z →₀ ℂ) :
    ∃ z : Diagram (MatchGen I) X Z →₀ ℂ, readLin n X Z z = readLin n Y Z y * readLin n X Y x ∧
      evalLin D d X Z z = evalLin D d X Y x ≫ evalLin D d Y Z y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, r₁, e₁⟩ := h₁
    obtain ⟨z₂, r₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.mul_add],
      by rw [map_add, e₁, e₂, map_add, Preadditive.add_comp]⟩
  | single E c =>
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨z₁, r₁, e₁⟩ := h₁
      obtain ⟨z₂, r₂, e₂⟩ := h₂
      exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.add_mul],
        by rw [map_add, e₁, e₂, map_add, Preadditive.comp_add]⟩
    | single E' c' =>
      refine ⟨Finsupp.single (.comp E E') (c * c'), ?_, ?_⟩
      · simp only [readLin, Finsupp.linearCombination_single]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c' c]
        rfl
      · simp only [evalLin, Finsupp.linearCombination_single, Linear.smul_comp,
          Linear.comp_smul, smul_smul, mul_comm c' c]
        rfl

/-- Tensor products have witnesses in both reads. -/
theorem tensor_witness {X Y X' Y' : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ)
    (y : Diagram (MatchGen I) X' Y' →₀ ℂ) :
    ∃ z : Diagram (MatchGen I) (.tensor X X') (.tensor Y Y') →₀ ℂ,
      readLin n _ _ z = readLin n X Y x ⊗ₖ readLin n X' Y' y ∧
      evalLin D d (.tensor X X') (.tensor Y Y') z = evalLin D d X Y x ⊗ₘ evalLin D d X' Y' y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp [MonoidalPreadditive.zero_tensor]⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, r₁, e₁⟩ := h₁
    obtain ⟨z₂, r₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.add_kronecker],
      by rw [map_add, e₁, e₂, map_add, MonoidalPreadditive.add_tensor]⟩
  | single E c =>
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp [MonoidalPreadditive.tensor_zero]⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨z₁, r₁, e₁⟩ := h₁
      obtain ⟨z₂, r₂, e₂⟩ := h₂
      exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.kronecker_add],
        by rw [map_add, e₁, e₂, map_add, MonoidalPreadditive.tensor_add]⟩
    | single E' c' =>
      refine ⟨Finsupp.single (.tensor E E') (c * c'), ?_, ?_⟩
      · simp only [readLin, Finsupp.linearCombination_single]
        rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
        rfl
      · simp only [evalLin, Finsupp.linearCombination_single, smul_tensorHom, tensorHom_smul,
          smul_smul]
        rw [mul_comm c' c]
        rfl

variable (n D d) in
/-- **The faithful functor from ordinary matching diagrams** (for Lemma 43.8): each word goes to its
object, each generated matrix to the value of any diagram combination with that matrix. -/
def matchFunctor (h : MatchHyp n D d) : Obj (matchAlphabet n) ⥤ C where
  obj X := wordObj V X.word
  map {X Y} f := matchMap n D d h X.word Y.word f
  map_id X := by
    rw [matchMap_eq h _ (Finsupp.single (.id X.word) 1)
      (by simp only [readLin, Finsupp.linearCombination_single, one_smul]; rfl)]
    simp only [evalLin, Finsupp.linearCombination_single, one_smul]
    rfl
  map_comp {X Y Z} f g := by
    obtain ⟨x, hx⟩ := exists_readLin f
    obtain ⟨y, hy⟩ := exists_readLin g
    obtain ⟨z, rz, ez⟩ := comp_witness (n := n) (D := D) (d := d) x y
    rw [matchMap_eq h f x hx, matchMap_eq h g y hy, matchMap_eq h _ z
      (by rw [rz, hx, hy]; rfl), ez]

/-- The matching functor sends the reading of a diagram to the evaluation of that diagram. -/
theorem matchFunctor_map_diagram (h : MatchHyp n D d) {X Y : Word (I × Bool)}
    (E : Diagram (MatchGen I) X Y) :
    (matchFunctor n D d h).map (X := ⟨X⟩) (Y := ⟨Y⟩)
      ⟨(matchAlphabet n).read' E, (matchAlphabet n).read_mem E⟩ = evalD D d E :=
  matchMap_diagram h E

instance (h : MatchHyp n D d) : (matchFunctor n D d h).Faithful where
  map_injective {X Y} _ _ e := matchMap_injective h X.word Y.word e

instance (h : MatchHyp n D d) : (matchFunctor n D d h).Additive where
  map_add {X Y} {f g} := map_add (matchMap n D d h X.word Y.word) f g

instance (h : MatchHyp n D d) : (matchFunctor n D d h).Linear ℂ where
  map_smul {X Y} f c := map_smul (matchMap n D d h X.word Y.word) c f

/-- The matching functor preserves tensor products of morphisms. -/
theorem matchFunctor_map_tensorHom (h : MatchHyp n D d) {X Y X' Y' : Obj (matchAlphabet n)}
    (f : X ⟶ Y) (g : X' ⟶ Y') :
    (matchFunctor n D d h).map (f ⊗ₘ g) =
      (matchFunctor n D d h).map f ⊗ₘ (matchFunctor n D d h).map g := by
  obtain ⟨x, hx⟩ := exists_readLin f
  obtain ⟨y, hy⟩ := exists_readLin g
  obtain ⟨z, rz, ez⟩ := tensor_witness (n := n) (D := D) (d := d) x y
  change matchMap n D d h (X.word.tensor X'.word) (Y.word.tensor Y'.word) (f ⊗ₘ g) =
    matchMap n D d h _ _ f ⊗ₘ matchMap n D d h _ _ g
  rw [matchMap_eq h f x hx, matchMap_eq h g y hy, ← ez]
  exact matchMap_eq h (f ⊗ₘ g) z (rz.trans (by rw [hx, hy]; rfl))

/-! ### Coherence maps and swaps -/

section Coherence

variable (h : MatchHyp n D d)

/-- The matching functor sends associators to associators. -/
theorem mf_assoc (X Y Z : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (α_ X Y Z).hom = (α_ ((matchFunctor n D d h).obj X) ((matchFunctor n D d h).obj Y) ((matchFunctor n D d h).obj Z)).hom :=
  matchMap_diagram h (.assoc X.word Y.word Z.word)

/-- The matching functor preserves inverse associators. -/
theorem mf_assoc_inv (X Y Z : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (α_ X Y Z).inv = (α_ ((matchFunctor n D d h).obj X) ((matchFunctor n D d h).obj Y) ((matchFunctor n D d h).obj Z)).inv := by
  have := matchMap_diagram h (.adjoint (.assoc X.word Y.word Z.word))
  simp only [evalD, d.adjoint_associator] at this
  exact this

/-- The matching functor sends left unitors to left unitors. -/
theorem mf_unitL (X : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (λ_ X).hom = (λ_ ((matchFunctor n D d h).obj X)).hom :=
  matchMap_diagram h (.unitL X.word)

/-- The matching functor preserves inverse left unitors. -/
theorem mf_unitL_inv (X : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (λ_ X).inv = (λ_ ((matchFunctor n D d h).obj X)).inv := by
  have := matchMap_diagram h (.adjoint (.unitL X.word))
  simp only [evalD, d.adjoint_leftUnitor] at this
  exact this

/-- The matching functor sends right unitors to right unitors. -/
theorem mf_unitR (X : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (ρ_ X).hom = (ρ_ ((matchFunctor n D d h).obj X)).hom :=
  matchMap_diagram h (.unitR X.word)

/-- The matching functor preserves inverse right unitors. -/
theorem mf_unitR_inv (X : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (ρ_ X).inv = (ρ_ ((matchFunctor n D d h).obj X)).inv := by
  have := matchMap_diagram h (.adjoint (.unitR X.word))
  simp only [evalD, d.adjoint_rightUnitor] at this
  exact this

/-- The matching functor preserves left whiskering. -/
theorem mf_whiskerLeft (X : Obj (matchAlphabet n)) {Y Z : Obj (matchAlphabet n)} (f : Y ⟶ Z) :
    (matchFunctor n D d h).map (X ◁ f) = (matchFunctor n D d h).obj X ◁ (matchFunctor n D d h).map f := by
  rw [← id_tensorHom, matchFunctor_map_tensorHom, (matchFunctor n D d h).map_id, id_tensorHom]

/-- The matching functor preserves right whiskering. -/
theorem mf_whiskerRight {X Y : Obj (matchAlphabet n)} (f : X ⟶ Y) (Z : Obj (matchAlphabet n)) :
    (matchFunctor n D d h).map (f ▷ Z) = (matchFunctor n D d h).map f ▷ (matchFunctor n D d h).obj Z := by
  rw [← tensorHom_id, matchFunctor_map_tensorHom, (matchFunctor n D d h).map_id, tensorHom_id]

/-- The matching functor preserves braidings of letters. -/
theorem mf_braid_letter (a b : I × Bool) :
    (matchFunctor n D d h).map (β_ (letterObj n a) (letterObj n b)).hom = (β_ (V a) (V b)).hom :=
  matchMap_diagram h (.gen (.flip a b))

/-- The matching functor preserves braidings of a letter with a word. -/
theorem mf_braid_letter_left (a : I × Bool) : ∀ Y : Word (I × Bool),
    (matchFunctor n D d h).map (β_ (letterObj n a) (⟨Y⟩ : Obj (matchAlphabet n))).hom =
      (β_ (V a) (wordObj V Y)).hom
  | .empty => by
    change (matchFunctor n D d h).map (β_ (letterObj n a) (𝟙_ (Obj (matchAlphabet n)))).hom =
      (β_ (V a) (𝟙_ C)).hom
    rw [braiding_tensorUnit_right, braiding_tensorUnit_right, (matchFunctor n D d h).map_comp, mf_unitR, mf_unitL_inv]
    rfl
  | .letter b => mf_braid_letter h a b
  | .tensor Y Z => by
    change (matchFunctor n D d h).map (β_ (letterObj n a) ((⟨Y⟩ : Obj (matchAlphabet n)) ⊗ ⟨Z⟩)).hom =
      (β_ (V a) (wordObj V Y ⊗ wordObj V Z)).hom
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom]
    simp only [(matchFunctor n D d h).map_comp, mf_assoc, mf_assoc_inv, mf_whiskerLeft, mf_whiskerRight,
      mf_braid_letter_left a Y, mf_braid_letter_left a Z]
    rfl

/-- **The functor carries the swaps of words to the symmetry.** -/
theorem mf_braid : ∀ X Y : Word (I × Bool),
    (matchFunctor n D d h).map (β_ (⟨X⟩ : Obj (matchAlphabet n)) (⟨Y⟩ : Obj (matchAlphabet n))).hom =
      (β_ (wordObj V X) (wordObj V Y)).hom
  | .empty, Y => by
    change (matchFunctor n D d h).map (β_ (𝟙_ (Obj (matchAlphabet n))) (⟨Y⟩ : Obj (matchAlphabet n))).hom =
      (β_ (𝟙_ C) (wordObj V Y)).hom
    rw [braiding_tensorUnit_left, braiding_tensorUnit_left, (matchFunctor n D d h).map_comp, mf_unitL, mf_unitR_inv]
    rfl
  | .letter a, Y => mf_braid_letter_left h a Y
  | .tensor A B, Y => by
    change (matchFunctor n D d h).map (β_ ((⟨A⟩ : Obj (matchAlphabet n)) ⊗ ⟨B⟩) (⟨Y⟩ : Obj (matchAlphabet n))).hom =
      (β_ (wordObj V A ⊗ wordObj V B) (wordObj V Y)).hom
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom]
    simp only [(matchFunctor n D d h).map_comp, mf_assoc, mf_assoc_inv, mf_whiskerLeft, mf_whiskerRight,
      mf_braid A Y, mf_braid B Y]
    rfl

/-- Adjoints have witnesses in both reads. -/
theorem adjoint_witness {X Y : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ) :
    ∃ z : Diagram (MatchGen I) Y X →₀ ℂ, readLin n Y X z = (readLin n X Y x)ᴴ ∧
      evalLin D d Y X z = d.adjoint (evalLin D d X Y x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, r₁, e₁⟩ := h₁
    obtain ⟨z₂, r₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.conjTranspose_add],
      by rw [map_add, e₁, e₂, map_add, map_add]⟩
  | single E c =>
    refine ⟨Finsupp.single (.adjoint E) (starRingEnd ℂ c), ?_, ?_⟩
    · simp only [readLin, Finsupp.linearCombination_single, Matrix.conjTranspose_smul]
      rfl
    · simp only [evalLin, Finsupp.linearCombination_single, map_smulₛₗ]
      rfl

/-- **The functor commutes with the adjoint.** -/
theorem mf_adjoint {X Y : Obj (matchAlphabet n)} (f : X ⟶ Y) :
    (matchFunctor n D d h).map ((Obj.monoidalDagger (matchAlphabet n)).adjoint f) =
      d.adjoint ((matchFunctor n D d h).map f) := by
  obtain ⟨x, hx⟩ := exists_readLin f
  obtain ⟨z, rz, ez⟩ := adjoint_witness (n := n) (D := D) (d := d) x
  change matchMap n D d h Y.word X.word _ = d.adjoint (matchMap n D d h X.word Y.word f)
  rw [matchMap_eq h f x hx, ← ez]
  exact matchMap_eq h _ z (rz.trans (by rw [hx]; rfl))

end Coherence

end SymPlGH.Tensor.Symmetry
