module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSeparable
public import SymPlGH.Decision.Spaces.Pair.ListAlgebra
public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre

/-!
# The letter algebras on the ranges of the neutral category at an atom

Lemma 15.17 (the words of pieces, their maps and tensor products; `H_Y` is
graded-simple), Lemma 15.16 (the symmetry by cabling), Lemma 15.21 (the
separability tensor), Lemma 15.24 (the loop of a letter).

A map `f : U → V` of words of pieces lifts to the ranges of the words (`AtomWord.lift`, the lift of the realization
of the lists of letters by the words of pieces); the tensor product of lifts is the lift of the tensor product between
the identifications `cT` (`AtomWord.lift_tensorHom`), and the symmetry of two letters lifts to the symmetry of the
ranges (`AtomWord.lift_sym`).

The product and the unit of the letter algebra of a piece on the range of its letter, `rMul = cT ≫ lift m` and
`rUnit = lift u`, satisfy associativity, the unit laws, the Frobenius law and the loops `m m^† = b`, `u^† u = b`
(`AtomWord.rMul_assoc`, ..., `AtomWord.rUnit_norm`). Their separability morphism (the cup on the left, the symmetry
of its second leg with the input, two products) is `u^† u` (`AtomWord.sepMor_rMul`), the lift of the separability
law of the whole lifts; and their cup closed through the symmetry is the lift of the loop (`AtomWord.lift_loopW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-! ### The lift of the words of pieces to their ranges -/

variable (D) in
/-- The range of the word of a list of pieces. -/
abbrev XR (U : List (Fin D.p)) : Ranges D := wordRange (centralLetters (D := D)) (treeOf U)

/-- **The lift of a map of words of pieces** to the ranges of the words. -/
def lift {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) : XR D U ⟶ XR D V :=
  (listRealization D).lift (centralLetters (D := D)) f

/-- The lift to the ranges respects composition. -/
theorem lift_comp {U V X : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) (g : (⟨V⟩ : AtomWord laws D) ⟶ ⟨X⟩) :
    lift (f ≫ g) = lift f ≫ lift g :=
  (listRealization D).lift_comp _ f g

/-- The lift to the ranges sends identities to identities. -/
theorem lift_id (U : List (Fin D.p)) : lift (𝟙 (⟨U⟩ : AtomWord laws D)) = 𝟙 _ :=
  (listRealization D).lift_id _ U

/-- The lift to the ranges respects the dagger. -/
theorem lift_adjoint {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    lift (monoidalDagger.adjoint f) = (rangesDagger D).adjoint (lift f) :=
  (listRealization D).lift_adjoint _ f

/-- The lift to the ranges is injective. -/
theorem lift_injective {U V : List (Fin D.p)} {f g : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩} (h : lift f = lift g) :
    f = g :=
  (listRealization D).lift_injective _ h

/-- The lift to the ranges is homogeneous. -/
theorem lift_smul {U V : List (Fin D.p)} (c : ℂ) (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    lift (c • f) = c • lift f :=
  ((listRealization D).liftL (centralLetters (D := D)) U V).map_smul c f

variable (D) in
/-- The identification of the tensor product of the ranges of two words with the range of the joined word. -/
def cT (U U' : List (Fin D.p)) : XR D U ⊗ XR D U' ⟶ XR D (U ++ U') :=
  (listRealization D).cT (centralLetters (D := D)) U U'

variable (D) in
/-- Its inverse. -/
def cTinv (U U' : List (Fin D.p)) : XR D (U ++ U') ⟶ XR D U ⊗ XR D U' :=
  (listRealization D).cTinv (centralLetters (D := D)) U U'

/-- The tensor comparison of ranges followed by its inverse is the identity. -/
theorem cT_cTinv (U U' : List (Fin D.p)) : cT D U U' ≫ cTinv D U U' = 𝟙 _ :=
  (listRealization D).cT_cTinv _ U U'

/-- The inverse tensor comparison of ranges followed by the comparison is the identity. -/
theorem cTinv_cT (U U' : List (Fin D.p)) : cTinv D U U' ≫ cT D U U' = 𝟙 _ :=
  (listRealization D).cTinv_cT _ U U'

/-- The adjoint of the tensor comparison of ranges is its inverse. -/
theorem adjoint_cT (U U' : List (Fin D.p)) : (rangesDagger D).adjoint (cT D U U') = cTinv D U U' :=
  (listRealization D).adjoint_cT _ U U'

/-- The inverse tensor comparison with the empty word on the left is the inverse left unitor. -/
theorem cTinv_nil_left (U : List (Fin D.p)) : cTinv D [] U = (λ_ (XR D U)).inv := by
  have h : cT D [] U = (λ_ (XR D U)).hom := (listRealization D).cT_nil_left _ U
  have h2 : (λ_ (XR D U)).hom ≫ cTinv D [] U = 𝟙 _ := by
    rw [← h]
    exact cT_cTinv [] U
  exact (Iso.hom_comp_eq_id _).mp h2

/-- **The identifications are associative** on three letters. -/
theorem assoc_cT (a : Fin D.p) :
    (α_ (XR D [a]) (XR D [a]) (XR D [a])).hom ≫ (XR D [a] ◁ cT D [a] [a]) ≫ cT D [a] [a, a] =
      (cT D [a] [a] ▷ XR D [a]) ≫ cT D [a, a] [a] :=
  (listRealization D).assoc_cT _ a [a] [a]

/-- The tensor product of the list realization is the tensor product of atom words. -/
theorem tens_eq {U V U' V' : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : AtomWord laws D) ⟶ ⟨V'⟩) : (listRealization D).tens f g = f ⊗ₘ g := by
  show 𝟙 _ ≫ (f ⊗ₘ g) ≫ 𝟙 _ = f ⊗ₘ g
  rw [Category.id_comp, Category.comp_id]

/-- **The tensor product of lifts is the lift of the tensor product.** -/
theorem lift_tensorHom {U V U' V' : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : AtomWord laws D) ⟶ ⟨V'⟩) :
    lift (U := U ++ U') (V := V ++ V') (f ⊗ₘ g) = cTinv D U U' ≫ (lift f ⊗ₘ lift g) ≫ cT D V V' :=
  (congrArg (lift (U := U ++ U') (V := V ++ V')) (tens_eq f g).symm).trans
    ((listRealization D).lift_tens (centralLetters (D := D)) f g)

/-- **The crossing of two one-letter lists is the symmetry of the letters.** -/
theorem cross_sym (a c : Fin D.p) : (listRealization D).cross (centralLetters (D := D)) [a] [c] = sym a c := by
  have hY : (centralLetters (D := D)).hb a
      (real (fun b : Fin D.p => letter (D := D) b) ((Word.letter c).tensor Word.empty)) = sym a c :=
    ofAt_congr (hbMap_single a c) _ _
  simp only [ListRealization.cross, CentralLetters.crossing, Pair.treeOf, MonoidalCategory.whiskerRight_id,
    associator_hom', associator_inv', leftUnitor_hom', rightUnitor_hom', rightUnitor_inv',
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, hY]
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]

/-! ### The identifications for one repeated letter -/

variable (D) in
/-- `[a] ⊗ [a] → [a, a]`. -/
def c11 (a : Fin D.p) : XR D [a] ⊗ XR D [a] ⟶ XR D [a, a] := cT D [a] [a]

variable (D) in
/-- `[a, a] → [a] ⊗ [a]`. -/
def i11 (a : Fin D.p) : XR D [a, a] ⟶ XR D [a] ⊗ XR D [a] := cTinv D [a] [a]

variable (D) in
/-- `[a, a] ⊗ [a] → [a, a, a]`. -/
def c21 (a : Fin D.p) : XR D [a, a] ⊗ XR D [a] ⟶ XR D [a, a, a] := cT D [a, a] [a]

variable (D) in
/-- `[a] ⊗ [a, a] → [a, a, a]`. -/
def c12 (a : Fin D.p) : XR D [a] ⊗ XR D [a, a] ⟶ XR D [a, a, a] := cT D [a] [a, a]

variable (D) in
/-- `[a, a, a] → [a] ⊗ [a, a]`. -/
def i12 (a : Fin D.p) : XR D [a, a, a] ⟶ XR D [a] ⊗ XR D [a, a] := cTinv D [a] [a, a]

/-- The comparison `c11` followed by `i11` is the identity. -/
theorem c11_i11 (a : Fin D.p) : c11 D a ≫ i11 D a = 𝟙 _ := cT_cTinv [a] [a]

/-- The comparison `i11` followed by `c11` is the identity. -/
theorem i11_c11 (a : Fin D.p) : i11 D a ≫ c11 D a = 𝟙 _ := cTinv_cT [a] [a]

/-- `c11 ≫ i11 ≫ h = h`. -/
theorem c11_i11_assoc (a : Fin D.p) {Z : Ranges D} (h : XR D [a] ⊗ XR D [a] ⟶ Z) : c11 D a ≫ i11 D a ≫ h = h := by
  rw [← Category.assoc, c11_i11, Category.id_comp]

/-- `i11 ≫ c11 ≫ h = h`. -/
theorem i11_c11_assoc (a : Fin D.p) {Z : Ranges D} (h : XR D [a, a] ⟶ Z) : i11 D a ≫ c11 D a ≫ h = h := by
  rw [← Category.assoc, i11_c11, Category.id_comp]

/-- `c12 ≫ i12 ≫ h = h`. -/
theorem c12_i12_assoc (a : Fin D.p) {Z : Ranges D} (h : XR D [a] ⊗ XR D [a, a] ⟶ Z) :
    c12 D a ≫ i12 D a ≫ h = h := by
  rw [← Category.assoc, show c12 D a ≫ i12 D a = 𝟙 _ from cT_cTinv [a] [a, a], Category.id_comp]

/-- The adjoint of `c11` is `i11`. -/
theorem adjoint_c11 (a : Fin D.p) : (rangesDagger D).adjoint (c11 D a) = i11 D a := adjoint_cT [a] [a]

/-- The adjoint of `i11` is `c11`. -/
theorem adjoint_i11 (a : Fin D.p) : (rangesDagger D).adjoint (i11 D a) = c11 D a := by
  rw [← adjoint_c11, (rangesDagger D).adjoint_adjoint]

/-- The comparisons of the ranges of `[a, a, a]` are compatible with the associator. -/
theorem assoc_c (a : Fin D.p) :
    (α_ (XR D [a]) (XR D [a]) (XR D [a])).hom ≫ (XR D [a] ◁ c11 D a) ≫ c12 D a = (c11 D a ▷ XR D [a]) ≫ c21 D a :=
  assoc_cT a

/-- **The lift of the symmetry of two letters is the symmetry of their ranges.** -/
theorem lift_sym (a : Fin D.p) :
    lift (U := [a, a]) (V := [a, a]) (sym a a) = i11 D a ≫ (β_ (XR D [a]) (XR D [a])).hom ≫ c11 D a :=
  (congrArg (lift (U := [a, a]) (V := [a, a])) (cross_sym a a).symm).trans
    ((listRealization D).lift_cross (centralLetters (D := D)) [a] [a])

/-! ### The letter algebra of a piece on the range of its letter -/

variable (D) in
/-- **The product of the letter algebra of a piece** on the range of its letter. -/
def rMul (a : Fin D.p) : XR D [a] ⊗ XR D [a] ⟶ XR D [a] := c11 D a ≫ lift (U := [a, a]) (V := [a]) (mul a)

variable (D) in
/-- **The unit of the letter algebra of a piece** on the range of its letter. -/
def rUnit (a : Fin D.p) : 𝟙_ (Ranges D) ⟶ XR D [a] := lift (U := []) (V := [a]) (unit a)

variable (D) in
/-- The unit of the letter algebra from the range of the empty word. -/
def rUnit₀ (a : Fin D.p) : XR D [] ⟶ XR D [a] := lift (U := []) (V := [a]) (unit a)

variable (D) in
/-- **The cup `m^† u` of the letter algebra** on its range, from the range of the empty word. -/
def cupR (a : Fin D.p) : XR D [] ⟶ XR D [a] ⊗ XR D [a] := rUnit₀ D a ≫ (rangesDagger D).adjoint (rMul D a)

variable (D) in
/-- `[a] → [] ⊗ [a]`. -/
def i01 (a : Fin D.p) : XR D [a] ⟶ XR D [] ⊗ XR D [a] := cTinv D [] [a]

/-- The comparison `i01` is the inverse left unitor. -/
theorem i01_eq (a : Fin D.p) : i01 D a = (λ_ (XR D [a])).inv := cTinv_nil_left [a]

/-- The lift of the multiplication of a letter is the inclusion `i11` followed by the range
    multiplication. -/
theorem lift_mul (a : Fin D.p) : lift (U := [a, a]) (V := [a]) (mul a) = i11 D a ≫ rMul D a := by
  rw [rMul, i11_c11_assoc]

/-- The lift of the symmetry followed by the multiplication of a letter is the inclusion `i11`, the
    braiding and the range multiplication. -/
theorem lift_sym_mul (a : Fin D.p) :
    lift (U := [a, a]) (V := [a]) (sym a a ≫ mul a) = i11 D a ≫ (β_ (XR D [a]) (XR D [a])).hom ≫ rMul D a := by
  refine (lift_comp (U := [a, a]) (V := [a, a]) (X := [a]) (sym a a) (mul a)).trans ?_
  rw [lift_sym, lift_mul]
  simp only [Category.assoc]
  rw [c11_i11_assoc]

/-- The multiplication of a letter is associative. -/
theorem mul_tensorHom_assoc (a : Fin D.p) :
    ((mul a ⊗ₘ 𝟙 (letter a)) ≫ mul a : (⟨[a, a, a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩) =
      (𝟙 (letter a) ⊗ₘ mul a) ≫ mul a := by
  have h := letter_assoc (D := D) a
  have h0 : (α_ (letter (D := D) a) (letter a) (letter a)).hom = 𝟙 _ := rfl
  rw [h0, Category.id_comp] at h
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  exact h

/-- **Associativity of the letter algebra on its range.** -/
theorem rMul_assoc (a : Fin D.p) :
    (rMul D a ▷ XR D [a]) ≫ rMul D a = (α_ (XR D [a]) (XR D [a]) (XR D [a])).hom ≫ (XR D [a] ◁ rMul D a) ≫ rMul D a :=
  (listRealization D).rangeMul_assoc (centralLetters (D := D))
    (mul := (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩))
    ((congrArg (· ≫ (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (tens_eq _ _)).trans
      ((mul_tensorHom_assoc a).trans
        (congrArg (· ≫ (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (tens_eq _ _)).symm))

/-- **The left unit law on the range.** -/
theorem rUnit_left (a : Fin D.p) :
    (λ_ (XR D [a])).inv ≫ (rUnit D a ▷ XR D [a]) ≫ rMul D a = 𝟙 _ :=
  (listRealization D).rangeUnit_left (centralLetters (D := D))
    (mul := (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (unit := unit a)
    ((congrArg (· ≫ (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (tens_eq _ _)).trans (by
      have h := letter_unitL (D := D) a
      have h0 : (λ_ (letter (D := D) a)).inv = 𝟙 _ := rfl
      rw [h0, Category.id_comp] at h
      rw [MonoidalCategory.tensorHom_id]
      exact h))

/-- **The right unit law on the range.** -/
theorem rUnit_right (a : Fin D.p) :
    (ρ_ (XR D [a])).inv ≫ (XR D [a] ◁ rUnit D a) ≫ rMul D a = 𝟙 _ :=
  (listRealization D).rangeUnit_right (centralLetters (D := D)) rightUnitor_eqToHom
    (mul := (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (unit := unit a)
    ((congrArg (· ≫ (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (tens_eq _ _)).trans (by
      have h := letter_unitR (D := D) a
      have h0 : (ρ_ (letter (D := D) a)).inv = 𝟙 _ := rfl
      rw [h0, Category.id_comp] at h
      rw [MonoidalCategory.id_tensorHom]
      exact h))

/-- **The Frobenius law on the range.** -/
theorem rMul_frob (a : Fin D.p) :
    (XR D [a] ◁ (rangesDagger D).adjoint (rMul D a)) ≫ (α_ (XR D [a]) (XR D [a]) (XR D [a])).inv ≫
        (rMul D a ▷ XR D [a]) = rMul D a ≫ (rangesDagger D).adjoint (rMul D a) :=
  (listRealization D).rangeMul_frob (centralLetters (D := D))
    (mul := (mul a : (⟨[a] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a]⟩)) (by
      rw [tens_eq, tens_eq, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
      have h := letter_frob (D := D) a
      have h0 : (α_ (letter (D := D) a) (letter a) (letter a)).inv = 𝟙 _ := rfl
      rw [h0, Category.id_comp] at h
      exact h)

/-- **The loop of the product on the range**: `m m^† = b`. -/
theorem rMul_loop (a : Fin D.p) :
    (rangesDagger D).adjoint (rMul D a) ≫ rMul D a = ((D.W.dim (D.ty a) : ℕ) : ℂ) • 𝟙 (XR D [a]) := by
  rw [rMul, (rangesDagger D).adjoint_comp, adjoint_c11, Category.assoc, i11_c11_assoc, ← lift_adjoint]
  refine (lift_comp (U := [a]) (V := [a, a]) (X := [a]) _ _).symm.trans ?_
  refine (congrArg (lift (U := [a]) (V := [a])) (letter_loop a)).trans ?_
  exact (lift_smul (U := [a]) (V := [a]) _ _).trans (congrArg (_ • ·) (lift_id [a]))

/-- **The norm of the unit on the range**: `u^† u = b`, when the atom lies in the incidence of the type. -/
theorem rUnit_norm (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    rUnit D a ≫ (rangesDagger D).adjoint (rUnit D a) = ((D.W.dim (D.ty a) : ℕ) : ℂ) • 𝟙 (𝟙_ (Ranges D)) := by
  refine (congrArg (rUnit D a ≫ ·) (lift_adjoint (U := []) (V := [a]) (unit a)).symm).trans ?_
  refine (lift_comp (U := []) (V := [a]) (X := []) (unit a) (monoidalDagger.adjoint (unit a))).symm.trans ?_
  refine (congrArg (lift (U := []) (V := [])) (letter_unitNorm a hinc)).trans ?_
  exact (lift_smul (U := []) (V := []) _ _).trans (congrArg (_ • ·) (lift_id []))

/-! ### The separability law and the loop on the range -/

/-- The lift of the coevaluation of a letter is the range cup followed by the comparison `c11`. -/
theorem lift_coev (a : Fin D.p) : lift (U := []) (V := [a, a]) (coev (D := D) a) = cupR D a ≫ c11 D a := by
  refine (lift_comp (U := []) (V := [a]) (X := [a, a]) (unit a) (monoidalDagger.adjoint (mul a))).trans ?_
  rw [lift_adjoint, lift_mul, (rangesDagger D).adjoint_comp, adjoint_i11, cupR, rUnit₀, Category.assoc]

/-- The lift of the first auxiliary map `A` of a letter. -/
theorem lift_A (a : Fin D.p) :
    lift (U := [a]) (V := [a, a, a]) (coev a ⊗ₘ 𝟙 (letter a)) =
      i01 D a ≫ (cupR D a ▷ XR D [a]) ≫ (c11 D a ▷ XR D [a]) ≫ c21 D a := by
  refine (lift_tensorHom (U := []) (V := [a, a]) (U' := [a]) (V' := [a]) (coev (D := D) a) (𝟙 (letter a))).trans ?_
  rw [lift_coev, lift_id, MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rfl

/-- The lift of the second auxiliary map `B` of a letter. -/
theorem lift_B (a : Fin D.p) :
    lift (U := [a, a, a]) (V := [a, a]) (𝟙 (letter a) ⊗ₘ (sym a a ≫ mul a)) =
      i12 D a ≫ (XR D [a] ◁ i11 D a) ≫ (XR D [a] ◁ ((β_ (XR D [a]) (XR D [a])).hom ≫ rMul D a)) ≫ c11 D a := by
  refine (lift_tensorHom (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (𝟙 (letter (D := D) a))
    (sym a a ≫ mul a)).trans ?_
  rw [lift_id, lift_sym_mul, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rfl

/-- The comparisons of the ranges of `[a, a, a]` in front of a map `h` reduce to the associator
    followed by `h`. -/
theorem hmid_assoc (a : Fin D.p) {Z : Ranges D} (h : XR D [a] ⊗ (XR D [a] ⊗ XR D [a]) ⟶ Z) :
    (c11 D a ▷ XR D [a]) ≫ c21 D a ≫ i12 D a ≫ (XR D [a] ◁ i11 D a) ≫ h =
      (α_ (XR D [a]) (XR D [a]) (XR D [a])).hom ≫ h := by
  rw [← Category.assoc (c11 D a ▷ XR D [a]), ← assoc_c]
  simp only [Category.assoc]
  rw [c12_i12_assoc, ← Category.assoc (XR D [a] ◁ c11 D a), ← MonoidalCategory.whiskerLeft_comp, c11_i11,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **The lift of the separability composite is the separability morphism of the letter algebra on its range.** -/
theorem lift_sepW (a : Fin D.p) :
    lift (sepW (D := D) a) = sepMor (rangesDagger D) (rMul D a) (rUnit D a) := by
  have hA : lift (sepW (D := D) a) = lift (U := [a]) (V := [a, a, a]) (coev a ⊗ₘ 𝟙 (letter a)) ≫
      lift (U := [a, a, a]) (V := [a, a]) (𝟙 (letter a) ⊗ₘ (sym a a ≫ mul a)) ≫
        lift (U := [a, a]) (V := [a]) (mul a) :=
    (lift_comp _ _).trans (congrArg (lift (U := [a]) (V := [a, a, a]) (coev a ⊗ₘ 𝟙 (letter a)) ≫ ·)
      (lift_comp _ _))
  rw [hA, lift_A, lift_B, lift_mul]
  simp only [Category.assoc]
  rw [hmid_assoc, c11_i11_assoc]
  exact congrArg (· ≫ _) (i01_eq a)

/-- **The separability law of the letter algebra on its range** (Lemmas 15.21 and 15.17): its separability morphism
is `u^† u`. -/
theorem sepMor_rMul (a : Fin D.p) :
    sepMor (rangesDagger D) (rMul D a) (rUnit D a) = (rangesDagger D).adjoint (rUnit D a) ≫ rUnit D a := by
  rw [← lift_sepW]
  refine (congrArg lift (sepW_eq a)).trans ?_
  exact (lift_comp (U := [a]) (V := []) (X := [a]) _ _).trans
    (congrArg (· ≫ lift (U := []) (V := [a]) (unit a)) (lift_adjoint (U := []) (V := [a]) (unit a)))

/-- **The lift of the loop is the cup of the letter algebra closed through the symmetry.** -/
theorem lift_loopW (a : Fin D.p) :
    lift (U := []) (V := []) (loopW (D := D) a) =
      frobeniusCup (rangesDagger D) (rMul D a) (rUnit D a) ≫ (β_ (XR D [a]) (XR D [a])).hom ≫
        (rangesDagger D).adjoint (frobeniusCup (rangesDagger D) (rMul D a) (rUnit D a)) := by
  have hev : lift (U := [a, a]) (V := []) (ev (D := D) a) = i11 D a ≫ (rangesDagger D).adjoint (cupR D a) := by
    refine (lift_adjoint (U := []) (V := [a, a]) (coev a)).trans ?_
    rw [lift_coev, (rangesDagger D).adjoint_comp, adjoint_c11]
  have hl : lift (U := []) (V := []) (loopW (D := D) a) = lift (U := []) (V := [a, a]) (coev a) ≫
      lift (U := [a, a]) (V := [a, a]) (sym a a) ≫ lift (U := [a, a]) (V := []) (ev a) :=
    (lift_comp _ _).trans (congrArg (lift (U := []) (V := [a, a]) (coev a) ≫ ·) (lift_comp _ _))
  rw [hl, lift_coev, lift_sym, hev]
  simp only [Category.assoc]
  rw [c11_i11_assoc, c11_i11_assoc]
  rfl

end AtomWord

end SymPlGH.Evaluation.Odd.Record
