module

public import SymPlGH.Paper.Section15StepsLiftsCalculusWords
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

@[expose] public section

/-!
# Section 15.11, Lemma 15.49: the calculus of the strings of lifts

The data of the calculus (`LiftCalc`): an alphabet of lifts, a set of maps between any two of them (the lifted maps),
and for any two lifts `a`, `b` a passage `c_{a,b} : L_a ⊗ L_b → L_b ⊗ L_a`, which commutes with the two actions, is a
unitary from `L_a ⊗_𝒩 L_b` onto `L_b ⊗_𝒩 L_a` with `c_{b,a} c_{a,b} = 1`, is natural for the lifted maps, and
satisfies the Yang–Baxter relation with any third lift.

The maps of the calculus (`LiftCalc.IsMor`) are generated from the lifted maps, the passages and the identities by
composition, the product over `𝒩`, adjoints and linear combinations. They are maps of bimodules absorbing the
identities (`LiftCalc.isMor_lwMap`). The strings with these maps form a `ℂ`-linear monoidal dagger category
(`LiftCalc.Obj`, `LiftCalc.Obj.monoidalDagger`): composition is the matrix product, the identity of a string is the
projection onto the product over `𝒩` of its letters, the tensor product is the concatenation with the product over
`𝒩` of maps, the associator and the unitors are the identifications of equal strings, the adjoint is the conjugate
transpose; the trace is a faithful positive functional on every string and the spaces of maps are finite-dimensional.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps.LiftCalculus

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Frames
  SymPlGH.Paper.Section15Steps
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

/-- **The data of the calculus of lifts**: the lifts, the lifted maps between any two of them, and the passages of one
lift through another, with the laws of Lemmas 15.47 to 15.49 on two and three lifts. -/
structure LiftCalc (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool) where
  A : LiftAlphabet F sort
  gen : ∀ a b : A.ι, Set (Matrix (A.L b) (A.L a) ℂ)
  gen_bimod : ∀ {a b : A.ι} {f : Matrix (A.L b) (A.L a) ℂ}, f ∈ gen a b → ∀ η,
    (f * (A.bim a).l η = (A.bim b).l η * f ∧ f * (A.bim a).r η = (A.bim b).r η * f) ∧
      (fᴴ * (A.bim b).l η = (A.bim a).l η * fᴴ ∧ fᴴ * (A.bim b).r η = (A.bim a).r η * fᴴ)
  cross : ∀ a b : A.ι, Matrix (A.L b × A.L a) (A.L a × A.L b) ℂ
  cross_left : ∀ a b η, cross a b * ((A.bim a).l η ⊗ₖ (1 : Matrix (A.L b) (A.L b) ℂ)) =
    ((A.bim b).l η ⊗ₖ (1 : Matrix (A.L a) (A.L a) ℂ)) * cross a b
  cross_right : ∀ a b η, cross a b * ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ (A.bim b).r η) =
    ((1 : Matrix (A.L b) (A.L b) ℂ) ⊗ₖ (A.bim a).r η) * cross a b
  cross_iso : ∀ a b, (cross a b)ᴴ * cross a b = balanceWith sort (A.bim a).r (A.bim b).l
  cross_coiso : ∀ a b, cross a b * (cross a b)ᴴ = balanceWith sort (A.bim b).r (A.bim a).l
  cross_inv : ∀ a b, cross b a * cross a b = balanceWith sort (A.bim a).r (A.bim b).l
  cross_natural : ∀ (a : A.ι) {b b' : A.ι} {f : Matrix (A.L b') (A.L b) ℂ}, f ∈ gen b b' →
    cross a b' * ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (A.L a) (A.L a) ℂ)) * cross a b
  cross_yb : ∀ a b c : A.ι,
    (cross b c ⊗ₖ (1 : Matrix (A.L a) (A.L a) ℂ)).submatrix (Equiv.prodAssoc (A.L c) (A.L b) (A.L a)).symm id *
        ((1 : Matrix (A.L b) (A.L b) ℂ) ⊗ₖ cross a c).submatrix
          (Equiv.prodAssoc (A.L b) (A.L c) (A.L a)) (Equiv.prodAssoc (A.L b) (A.L a) (A.L c)) *
        (cross a b ⊗ₖ (1 : Matrix (A.L c) (A.L c) ℂ)).submatrix id (Equiv.prodAssoc (A.L a) (A.L b) (A.L c)).symm *
        ((balanceWith sort (A.bim a).r (A.bim b).l ⊗ₖ (1 : Matrix (A.L c) (A.L c) ℂ)).submatrix
            (Equiv.prodAssoc (A.L a) (A.L b) (A.L c)).symm (Equiv.prodAssoc (A.L a) (A.L b) (A.L c)).symm *
          ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ balanceWith sort (A.bim b).r (A.bim c).l)) =
      ((1 : Matrix (A.L c) (A.L c) ℂ) ⊗ₖ cross a b) *
        (cross a c ⊗ₖ (1 : Matrix (A.L b) (A.L b) ℂ)).submatrix
          (Equiv.prodAssoc (A.L c) (A.L a) (A.L b)).symm (Equiv.prodAssoc (A.L a) (A.L c) (A.L b)).symm *
        ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ cross b c) *
        ((balanceWith sort (A.bim a).r (A.bim b).l ⊗ₖ (1 : Matrix (A.L c) (A.L c) ℂ)).submatrix
            (Equiv.prodAssoc (A.L a) (A.L b) (A.L c)).symm (Equiv.prodAssoc (A.L a) (A.L b) (A.L c)).symm *
          ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ balanceWith sort (A.bim b).r (A.bim c).l))

namespace LiftCalc

variable (C : LiftCalc F sort)

/-! ### The passages of two lifts -/

theorem bal_idem (a b : C.A.ι) :
    balanceWith sort (C.A.bim a).r (C.A.bim b).l * balanceWith sort (C.A.bim a).r (C.A.bim b).l =
      balanceWith sort (C.A.bim a).r (C.A.bim b).l :=
  balanceWith_idem (C.A.bim a).isRightActionOf (C.A.bim b).isLeftActionOf

/-- The passage vanishes off the product over `𝒩`: `c_{a,b} B_{a,b} = c_{a,b}`. -/
theorem cross_cut_right (a b : C.A.ι) :
    C.cross a b * balanceWith sort (C.A.bim a).r (C.A.bim b).l = C.cross a b := by
  have hB := C.A.bal_herm a b
  have hBB := C.bal_idem a b
  have h0 : (C.cross a b * (1 - balanceWith sort (C.A.bim a).r (C.A.bim b).l))ᴴ *
      (C.cross a b * (1 - balanceWith sort (C.A.bim a).r (C.A.bim b).l)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc (C.cross a b)ᴴ, C.cross_iso]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hBB, sub_self, Matrix.mul_zero]
  have h1 := Matrix.conjTranspose_mul_self_eq_zero.mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

/-- The passage lands in the product over `𝒩`: `B_{b,a} c_{a,b} = c_{a,b}`. -/
theorem cross_cut_left (a b : C.A.ι) :
    balanceWith sort (C.A.bim b).r (C.A.bim a).l * C.cross a b = C.cross a b := by
  rw [← C.cross_coiso, Matrix.mul_assoc, C.cross_iso, C.cross_cut_right]

/-- **The opposite passage is the adjoint**: `c_{b,a} = c_{a,b}^*`. -/
theorem lcCross_adj (a b : C.A.ι) : (C.cross a b)ᴴ = C.cross b a := by
  have e : C.cross b a = C.cross b a * (C.cross a b * (C.cross a b)ᴴ) := by
    rw [C.cross_coiso, C.cross_cut_right]
  rw [e, ← Matrix.mul_assoc, C.cross_inv, ← C.A.bal_herm a b, ← Matrix.conjTranspose_mul, C.cross_cut_right]

/-! ### The generators as maps of strings -/

variable (A : LiftAlphabet F sort)

theorem kron_unit_one {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (M : Matrix X Y ℂ) :
    (M ⊗ₖ (1 : Matrix (LW A []) (LW A []) ℂ)) = M.submatrix Prod.fst Prod.fst := by
  ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
  simp

/-- The identity of a two-lcLetter string is the product over `𝒩` of its letters. -/
theorem lwId_pair (a b : A.ι) :
    lwId A [a, b] = (balanceWith sort (A.bim a).r (A.bim b).l).submatrix (wordTwo A.L a b) (wordTwo A.L a b) := by
  have e : lwId A [a, b] = lwJunc A [a] [b] * wordKron (v := [a]) (w := [a]) 1 (lwId A [b]) := rfl
  rw [e, lwId_single, lwKron_one_one, Matrix.mul_one, lwJunc_single_cons', wordKron_one_right]
  ext ⟨x, y, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  rfl

theorem lwLeft_pair (a b : A.ι) (η : F.Tup sort → ℂ) :
    lwLeft A [a, b] η = ((A.bim a).l η ⊗ₖ (1 : Matrix (A.L b) (A.L b) ℂ)).submatrix (wordTwo A.L a b)
      (wordTwo A.L a b) := by
  ext ⟨x, y, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  show (A.bim a).l η x x' * (1 : Matrix (LW A [b]) (LW A [b]) ℂ) (y, ()) (y', ()) =
    (A.bim a).l η x x' * (1 : Matrix (A.L b) (A.L b) ℂ) y y'
  by_cases h : y = y' <;> simp [Matrix.one_apply, h]

theorem lwRight_pair (a b : A.ι) (η : F.Tup sort → ℂ) :
    lwRight A [a, b] η = ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ (A.bim b).r η).submatrix (wordTwo A.L a b)
      (wordTwo A.L a b) := by
  ext ⟨x, y, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  show (1 : Matrix (A.L a) (A.L a) ℂ) x x' * ((A.bim b).r η y y' * (1 : Matrix (LW A []) (LW A []) ℂ) () ()) =
    (1 : Matrix (A.L a) (A.L a) ℂ) x x' * (A.bim b).r η y y'
  simp

/-- A lifted map, as a map of one-lcLetter strings. -/
def genW {a b : C.A.ι} (f : Matrix (C.A.L b) (C.A.L a) ℂ) : Matrix (LW C.A [b]) (LW C.A [a]) ℂ :=
  f ⊗ₖ (1 : Matrix (LW C.A []) (LW C.A []) ℂ)

/-- The passage of two lifts, as a map of two-lcLetter strings. -/
def crossW (a b : C.A.ι) : Matrix (LW C.A [b, a]) (LW C.A [a, b]) ℂ :=
  (C.cross a b).submatrix (wordTwo C.A.L b a) (wordTwo C.A.L a b)

theorem lwMap_genW {a b : C.A.ι} {f : Matrix (C.A.L b) (C.A.L a) ℂ} (hf : f ∈ C.gen a b) : LwMap C.A (C.genW f) := by
  refine ⟨fun η => ?_, ?_, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := C.gen_bimod hf η
    have k : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
        [DecidableEq Z] (P : Matrix Y X ℂ) (Q : Matrix X X ℂ) (P' : Matrix Y Y ℂ),
        P * Q = P' * P → (P ⊗ₖ (1 : Matrix Z Z ℂ)) * (Q ⊗ₖ (1 : Matrix Z Z ℂ)) =
          (P' ⊗ₖ (1 : Matrix Z Z ℂ)) * (P ⊗ₖ (1 : Matrix Z Z ℂ)) := by
      intro X Y Z _ _ _ _ _ _ P Q P' h
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h]
    have ea : (C.genW f)ᴴ = fᴴ ⊗ₖ (1 : Matrix (LW C.A []) (LW C.A []) ℂ) := by
      rw [genW, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact ⟨⟨k _ _ _ h1, k _ _ _ h2⟩, by rw [ea]; exact k _ _ _ h3, by rw [ea]; exact k _ _ _ h4⟩
  · rw [lwId_single, Matrix.one_mul]
  · rw [lwId_single, Matrix.mul_one]

theorem lwMap_crossW (a b : C.A.ι) : LwMap C.A (C.crossW a b) := by
  have hL : ∀ a b η, C.crossW a b * lwLeft C.A [a, b] η = lwLeft C.A [b, a] η * C.crossW a b := by
    intro a b η
    rw [lwLeft_pair, lwLeft_pair, crossW, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, C.cross_left]
  have hR : ∀ a b η, C.crossW a b * lwRight C.A [a, b] η = lwRight C.A [b, a] η * C.crossW a b := by
    intro a b η
    rw [lwRight_pair, lwRight_pair, crossW, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, C.cross_right]
  have hadj : ∀ a b, (C.crossW a b)ᴴ = C.crossW b a := by
    intro a b
    rw [crossW, Matrix.conjTranspose_submatrix, C.lcCross_adj]
    rfl
  refine ⟨fun η => ⟨⟨hL a b η, hR a b η⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [hadj]; exact hL b a η
  · rw [hadj]; exact hR b a η
  · rw [lwId_pair, crossW, Matrix.submatrix_mul_equiv, C.cross_cut_left]
  · rw [lwId_pair, crossW, Matrix.submatrix_mul_equiv, C.cross_cut_right]

/-! ### The maps of the calculus -/

/-- **The maps of the calculus**: generated from the lifted maps, the passages of two lifts and the identities by
composition, the product over `𝒩`, adjoints and linear combinations. -/
inductive LcIsMor : {U V : List C.A.ι} → Matrix (LW C.A V) (LW C.A U) ℂ → Prop
  | gen {a b : C.A.ι} {f : Matrix (C.A.L b) (C.A.L a) ℂ} : f ∈ C.gen a b → LcIsMor (C.genW f)
  | cross (a b : C.A.ι) : LcIsMor (C.crossW a b)
  | id (U : List C.A.ι) : LcIsMor (lwId C.A U)
  | comp {U V W : List C.A.ι} {f : Matrix (LW C.A V) (LW C.A U) ℂ} {g : Matrix (LW C.A W) (LW C.A V) ℂ} :
      LcIsMor f → LcIsMor g → LcIsMor (g * f)
  | tens {U U' V V' : List C.A.ι} {f : Matrix (LW C.A V) (LW C.A U) ℂ} {g : Matrix (LW C.A V') (LW C.A U') ℂ} :
      LcIsMor f → LcIsMor g → LcIsMor (lwTens f g)
  | adj {U V : List C.A.ι} {f : Matrix (LW C.A V) (LW C.A U) ℂ} : LcIsMor f → LcIsMor fᴴ
  | add {U V : List C.A.ι} {f g : Matrix (LW C.A V) (LW C.A U) ℂ} : LcIsMor f → LcIsMor g → LcIsMor (f + g)
  | smul {U V : List C.A.ι} (c : ℂ) {f : Matrix (LW C.A V) (LW C.A U) ℂ} : LcIsMor f → LcIsMor (c • f)
  | zero {U V : List C.A.ι} : LcIsMor (0 : Matrix (LW C.A V) (LW C.A U) ℂ)

variable {C}

/-- **The maps of the calculus are maps of bimodules absorbing the identities.** -/
theorem isMor_lwMap {U V : List C.A.ι} {f : Matrix (LW C.A V) (LW C.A U) ℂ} (hf : C.LcIsMor f) : LwMap C.A f := by
  induction hf with
  | gen h => exact C.lwMap_genW h
  | cross a b => exact C.lwMap_crossW a b
  | id U => exact LwMap.id U
  | comp _ _ ihf ihg => exact ihf.comp ihg
  | tens _ _ ihf ihg => exact ihf.tens ihg
  | adj _ ih => exact ih.adj
  | add _ _ ihf ihg => exact ihf.add ihg
  | smul c _ ih => exact ih.smul c
  | zero => exact LwMap.zero

variable (C) in
/-- **The space of the maps of the calculus** between two strings. -/
def lcMors (U V : List C.A.ι) : Submodule ℂ (Matrix (LW C.A V) (LW C.A U) ℂ) where
  carrier := {f | C.LcIsMor f}
  add_mem' := LcIsMor.add
  zero_mem' := LcIsMor.zero
  smul_mem' c _ h := LcIsMor.smul c h

/-! ### The category -/

variable (C) in
/-- **The strings of lifts**, the objects of the calculus. -/
@[ext]
structure LcObj where
  word : List C.A.ι

namespace LcObj

instance : SmallCategory (LcObj C) where
  Hom X Y := lcMors C X.word Y.word
  id X := ⟨lwId C.A X.word, LcIsMor.id _⟩
  comp f g := ⟨g.1 * f.1, LcIsMor.comp f.2 g.2⟩
  id_comp f := Subtype.ext (isMor_lwMap f.2).2.2
  comp_id f := Subtype.ext (isMor_lwMap f.2).2.1
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive (LcObj C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (lcMors C X.word Y.word))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.add_mul g.1 g'.1 f.1)

instance : Linear ℂ (LcObj C) where
  homModule X Y := inferInstanceAs (Module ℂ (lcMors C X.word Y.word))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul g.1 c f.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c g.1 f.1)

theorem hom_ext {X Y : LcObj C} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] theorem lcId_val (X : LcObj C) : (𝟙 X : X ⟶ X).1 = lwId C.A X.word := rfl

@[simp] theorem lcComp_val {X Y Z : LcObj C} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = g.1 * f.1 := rfl

@[simp] theorem add_val {X Y : LcObj C} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem smul_val {X Y : LcObj C} (c : ℂ) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

@[simp] theorem zero_val {X Y : LcObj C} : (0 : X ⟶ Y).1 = 0 := rfl

/-- The arrow of a map of the calculus. -/
def ofMor {X Y : LcObj C} (f : Matrix (LW C.A Y.word) (LW C.A X.word) ℂ) (hf : C.LcIsMor f) : X ⟶ Y := ⟨f, hf⟩

@[simp] theorem ofMor_val {X Y : LcObj C} (f : Matrix (LW C.A Y.word) (LW C.A X.word) ℂ) (hf : C.LcIsMor f) :
    (ofMor f hf).1 = f := rfl

/-! ### The tensor product -/

/-- The concatenation of two strings. -/
abbrev lcTensorObj (X Y : LcObj C) : LcObj C := ⟨X.word ++ Y.word⟩

/-- **The product over `𝒩` of two maps**, on the concatenated strings. -/
def lcTensorHom {X Y Z W : LcObj C} (f : X ⟶ Y) (g : Z ⟶ W) : lcTensorObj X Z ⟶ lcTensorObj Y W :=
  ⟨lwTens f.1 g.1, LcIsMor.tens f.2 g.2⟩

theorem lcTensorHom_id (X Y : LcObj C) : lcTensorHom (𝟙 X) (𝟙 Y) = 𝟙 (lcTensorObj X Y) :=
  Subtype.ext (lwTens_id X.word Y.word)

theorem lcTensorHom_comp {X Y Z U V W : LcObj C} (f : X ⟶ Y) (g : Y ⟶ Z) (p : U ⟶ V) (q : V ⟶ W) :
    lcTensorHom (f ≫ g) (p ≫ q) = lcTensorHom f p ≫ lcTensorHom g q :=
  Subtype.ext (lwTens_mul (isMor_lwMap f.2) (isMor_lwMap p.2) (isMor_lwMap g.2) (isMor_lwMap q.2)).symm

/-- The associator: the identification of the two concatenations of three strings. -/
def lcAssocIso (X Y Z : LcObj C) : lcTensorObj (lcTensorObj X Y) Z ≅ lcTensorObj X (lcTensorObj Y Z) :=
  eqToIso (LcObj.ext (List.append_assoc X.word Y.word Z.word))

/-- The left unitor. -/
def lcLeftUnitIso (X : LcObj C) : lcTensorObj ⟨[]⟩ X ≅ X :=
  eqToIso (LcObj.ext (List.nil_append X.word))

/-- The right unitor. -/
def lcRightUnitIso (X : LcObj C) : lcTensorObj X ⟨[]⟩ ≅ X :=
  eqToIso (LcObj.ext (List.append_nil X.word))

theorem lcComp_eqToHom_apply {X Y Z : LcObj C} (f : X ⟶ Y) (h : Y = Z) (z : LW C.A Z.word) (x : LW C.A X.word) :
    (f ≫ eqToHom h).1 z x = f.1 (cast (congrArg (fun W : LcObj C => LW C.A W.word) h.symm) z) x := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

theorem lcEqToHom_comp_apply {X Y Z : LcObj C} (h : X = Y) (f : Y ⟶ Z) (z : LW C.A Z.word) (x : LW C.A X.word) :
    (eqToHom h ≫ f).1 z x = f.1 z (cast (congrArg (fun W : LcObj C => LW C.A W.word) h) x) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

theorem lcAssocIso_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : LcObj C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    lcTensorHom (lcTensorHom f₁ f₂) f₃ ≫ (lcAssocIso Y₁ Y₂ Y₃).hom =
      (lcAssocIso X₁ X₂ X₃).hom ≫ lcTensorHom f₁ (lcTensorHom f₂ f₃) := by
  apply Subtype.ext
  ext y x
  simp only [lcAssocIso, eqToIso.hom]
  rw [lcComp_eqToHom_apply, lcEqToHom_comp_apply]
  change lwTens (lwTens f₁.1 f₂.1) f₃.1 _ x = lwTens f₁.1 (lwTens f₂.1 f₃.1) y _
  rw [lwTens_assoc, ← equivCast_assoc, ← equivCast_assoc]
  simp only [Matrix.submatrix_apply, Equiv.cast_apply, cast_cast]
  rfl

theorem lcLeftUnitIso_natural {X Y : LcObj C} (f : X ⟶ Y) :
    lcTensorHom (𝟙 (⟨[]⟩ : LcObj C)) f ≫ (lcLeftUnitIso Y).hom = (lcLeftUnitIso X).hom ≫ f := by
  apply Subtype.ext
  ext y x
  simp only [lcLeftUnitIso, eqToIso.hom]
  rw [lcComp_eqToHom_apply, lcEqToHom_comp_apply]
  change lwTens (lwId C.A []) f.1 _ x = f.1 y _
  rw [lwTens_nil_left (isMor_lwMap f.2)]
  rfl

theorem lcRightUnitIso_natural {X Y : LcObj C} (f : X ⟶ Y) :
    lcTensorHom f (𝟙 (⟨[]⟩ : LcObj C)) ≫ (lcRightUnitIso Y).hom = (lcRightUnitIso X).hom ≫ f := by
  apply Subtype.ext
  ext y x
  simp only [lcRightUnitIso, eqToIso.hom]
  rw [lcComp_eqToHom_apply, lcEqToHom_comp_apply]
  change lwTens f.1 (lwId C.A []) _ x = f.1 y _
  rw [lwTens_nil_right (isMor_lwMap f.2), ← equivCast_nil, ← equivCast_nil]
  simp only [Matrix.submatrix_apply, Equiv.cast_apply, cast_cast]
  rfl

theorem lcTensorHom_eqToHom {X X' Y Y' : LcObj C} (h : X = X') (k : Y = Y') :
    lcTensorHom (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ lcTensorObj h k) := by
  subst h k
  simpa only [eqToHom_refl] using lcTensorHom_id X Y

instance : MonoidalCategoryStruct (LcObj C) where
  tensorObj := lcTensorObj
  whiskerLeft := fun X {_ _} f => lcTensorHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => lcTensorHom f (𝟙 Y)
  tensorHom := lcTensorHom
  tensorUnit := ⟨[]⟩
  associator := lcAssocIso
  leftUnitor := lcLeftUnitIso
  rightUnitor := lcRightUnitIso

/-- **The strings of lifts form a monoidal category**: the tensor product concatenates strings and takes products
over `𝒩` of maps, the coherence maps are the identifications of equal strings. -/
instance : MonoidalCategory (LcObj C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := lcTensorHom_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (lcTensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := lcAssocIso_natural)
    (leftUnitor_naturality := lcLeftUnitIso_natural)
    (rightUnitor_naturality := lcRightUnitIso_natural)
    (pentagon := fun W X Y Z => by
      change lcTensorHom (lcAssocIso W X Y).hom (𝟙 Z) ≫ (lcAssocIso W (lcTensorObj X Y) Z).hom ≫
        lcTensorHom (𝟙 W) (lcAssocIso X Y Z).hom =
        (lcAssocIso (lcTensorObj W X) Y Z).hom ≫ (lcAssocIso W X (lcTensorObj Y Z)).hom
      simp only [lcAssocIso, eqToIso.hom, ← eqToHom_refl, lcTensorHom_eqToHom, eqToHom_trans])
    (triangle := fun X Y => by
      change (lcAssocIso X ⟨[]⟩ Y).hom ≫ lcTensorHom (𝟙 X) (lcLeftUnitIso Y).hom = lcTensorHom (lcRightUnitIso X).hom (𝟙 Y)
      simp only [lcAssocIso, lcLeftUnitIso, lcRightUnitIso, eqToIso.hom, ← eqToHom_refl, lcTensorHom_eqToHom,
        eqToHom_trans])

@[simp] theorem lcTensorObj_word (X Y : LcObj C) : (X ⊗ Y).word = X.word ++ Y.word := rfl

theorem lcTensorUnit_eq : 𝟙_ (LcObj C) = ⟨[]⟩ := rfl

@[simp] theorem lcTensorHom_val {X Y Z W : LcObj C} (f : X ⟶ Y) (g : Z ⟶ W) : (f ⊗ₘ g).1 = lwTens f.1 g.1 := rfl

@[simp] theorem lcWhiskerLeft_val (X : LcObj C) {Y Z : LcObj C} (f : Y ⟶ Z) :
    (X ◁ f).1 = lwTens (lwId C.A X.word) f.1 := rfl

@[simp] theorem lcWhiskerRight_val {X Y : LcObj C} (f : X ⟶ Y) (Z : LcObj C) :
    (f ▷ Z).1 = lwTens f.1 (lwId C.A Z.word) := rfl

theorem lcAssociator_hom (X Y Z : LcObj C) :
    (α_ X Y Z).hom = eqToHom (LcObj.ext (List.append_assoc X.word Y.word Z.word)) := rfl

theorem lcAssociator_inv (X Y Z : LcObj C) :
    (α_ X Y Z).inv = eqToHom (LcObj.ext (List.append_assoc X.word Y.word Z.word)).symm := rfl

theorem lcLeftUnitor_hom (X : LcObj C) : (λ_ X).hom = eqToHom (LcObj.ext (List.nil_append X.word)) := rfl

theorem lcLeftUnitor_inv (X : LcObj C) : (λ_ X).inv = eqToHom (LcObj.ext (List.nil_append X.word)).symm := rfl

theorem lcRightUnitor_hom (X : LcObj C) : (ρ_ X).hom = eqToHom (LcObj.ext (List.append_nil X.word)) := rfl

theorem lcRightUnitor_inv (X : LcObj C) : (ρ_ X).inv = eqToHom (LcObj.ext (List.append_nil X.word)).symm := rfl

theorem lwTens_zero_right {U U' V V' : List C.A.ι} (f : Matrix (LW C.A V) (LW C.A U) ℂ) :
    lwTens f (0 : Matrix (LW C.A V') (LW C.A U') ℂ) = 0 := by
  rw [lwTens, wordKron_zero_right, Matrix.mul_zero]

theorem lwTens_zero_left {U U' V V' : List C.A.ι} (g : Matrix (LW C.A V') (LW C.A U') ℂ) :
    lwTens (0 : Matrix (LW C.A V) (LW C.A U) ℂ) g = 0 := by
  rw [lwTens, wordKron_zero_left, Matrix.mul_zero]

instance : MonoidalPreadditive (LcObj C) where
  whiskerLeft_zero := fun {X _ _} => Subtype.ext (lwTens_zero_right _)
  zero_whiskerRight := fun {X _ _} => Subtype.ext (lwTens_zero_left _)
  whiskerLeft_add := fun {X _ _} f g => Subtype.ext (by
    change lwTens _ (f.1 + g.1) = lwTens _ f.1 + lwTens _ g.1
    rw [lwTens, lwTens, lwTens, wordKron_add_right, Matrix.mul_add])
  add_whiskerRight := fun {X _ _} f g => Subtype.ext (by
    change lwTens (f.1 + g.1) _ = lwTens f.1 _ + lwTens g.1 _
    rw [lwTens, lwTens, lwTens, wordKron_add_left, Matrix.mul_add])

instance : MonoidalLinear ℂ (LcObj C) where
  whiskerLeft_smul := fun X {_ _} c f => Subtype.ext (by
    change lwTens _ (c • f.1) = c • lwTens _ f.1
    rw [lwTens, lwTens, wordKron_smul_right, Matrix.mul_smul])
  smul_whiskerRight := fun c {_ _} f Z => Subtype.ext (by
    change lwTens (c • f.1) _ = c • lwTens f.1 _
    rw [lwTens, lwTens, wordKron_smul_left, Matrix.mul_smul])

/-! ### The adjoint -/

/-- The conjugate transpose of the maps of the calculus. -/
def lcAdjointMap (X Y : LcObj C) : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := ⟨f.1ᴴ, LcIsMor.adj f.2⟩
  map_add' f g := Subtype.ext (Matrix.conjTranspose_add f.1 g.1)
  map_smul' c f := Subtype.ext (Matrix.conjTranspose_smul c f.1)

@[simp] theorem adjointMap_val {X Y : LcObj C} (f : X ⟶ Y) : (lcAdjointMap X Y f).1 = f.1ᴴ := rfl

theorem lcAdjointMap_eqToHom {X Y : LcObj C} (h : X = Y) : lcAdjointMap X Y (eqToHom h) = eqToHom h.symm := by
  subst h
  exact Subtype.ext (lwId_herm C.A X.word)

variable (C) in
/-- **The calculus of lifts is a monoidal dagger category** with the conjugate transpose. -/
def lcMonoidalDagger : SymPlGH.MonoidalDagger (LcObj C) where
  adjoint := lcAdjointMap _ _
  adjoint_adjoint f := Subtype.ext (Matrix.conjTranspose_conjTranspose f.1)
  adjoint_comp f g := Subtype.ext (Matrix.conjTranspose_mul g.1 f.1)
  adjoint_id X := Subtype.ext (lwId_herm C.A X.word)
  adjoint_whiskerLeft X _ _ f := Subtype.ext (by
    change (lwTens (lwId C.A X.word) f.1)ᴴ = lwTens (lwId C.A X.word) f.1ᴴ
    rw [lwTens_adj (LwMap.id X.word) (isMor_lwMap f.2), lwId_herm])
  adjoint_whiskerRight f Z := Subtype.ext (by
    change (lwTens f.1 (lwId C.A Z.word))ᴴ = lwTens f.1ᴴ (lwId C.A Z.word)
    rw [lwTens_adj (isMor_lwMap f.2) (LwMap.id Z.word), lwId_herm])
  adjoint_associator X Y Z := lcAdjointMap_eqToHom (LcObj.ext (List.append_assoc X.word Y.word Z.word))
  adjoint_leftUnitor X := lcAdjointMap_eqToHom (LcObj.ext (List.nil_append X.word))
  adjoint_rightUnitor X := lcAdjointMap_eqToHom (LcObj.ext (List.append_nil X.word))

@[simp] theorem lcMonoidalDagger_adjoint_val {X Y : LcObj C} (f : X ⟶ Y) :
    ((lcMonoidalDagger C).adjoint f).1 = f.1ᴴ := rfl

/-! ### Positivity and finiteness -/

variable (C) in
/-- **The trace is a faithful positive functional** on the maps of a string to itself. -/
def lcRowState (X : LcObj C) : (lcMonoidalDagger C).toComplexDagger.RowState X where
  functional :=
    { toFun := fun f => Matrix.trace f.1
      map_add' := fun f g => Matrix.trace_add f.1 g.1
      map_smul' := fun c f => Matrix.trace_smul c f.1 }
  hermitian a := Matrix.trace_conjTranspose a.1
  positive Y f := by
    change 0 ≤ (Matrix.trace (f.1ᴴ * f.1)).re
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  faithful Y f hf := Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hf)

/-- **The maps between two strings form a finite-dimensional space.** -/
theorem lcFiniteDimensional (X Y : LcObj C) : FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (lcMors C X.word Y.word))

end LcObj

end LiftCalc

end SymPlGH.Paper.Section15Steps.LiftCalculus
