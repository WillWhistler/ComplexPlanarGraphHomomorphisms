module

public import SymPlGH.Evaluation.Odd.Codes.FrobDiagFibre
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeFamily
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids
public import SymPlGH.Decision.Spaces.Pair.ListAlgebraEven
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard
public import SymPlGH.Tensor.Symmetry.SuperBraiding

/-!
# The coordinate rule for the code diagrams (Section 13)

See Section 15.

The code diagrams have coordinates (`FrobCodeFamily.Coords`, `FrobCodeFamily.nonempty_coords`): finite sets `X_s`
with `|X_s| = ‖η_s‖²`, and a faithful linear reading of the code diagrams as matrices between the words in these
sets, functorial and compatible with the Kronecker product of words and with the adjoint, which reads every product
as COPY, every unit as the constant column and every crossing as the literal exchange. The route:

* in the code diagrams each code is associative, special and braided commutative (`mul_assoc'`, `mul_special`,
  `sym_mul`); with the unit laws and the Frobenius law of `FrobDiagFibre` these are the laws of a letter algebra on
  the lists of letters (`comm_letter_laws`), the crossing of two one-letter lists being the crossing of the codes
  (`cross_letter`);
* the unitary super fibre of the code diagrams has trivial parity on the ranges with cups exchanged by the symmetry
  (`exists_parityFibre`); the Frobenius cup of a code is such a pair, so the fibre of every code is even, and the
  reading of the code is a commutative special dagger Frobenius algebra supported on the whole fibre (`fibreCode`,
  from `ListRealization.readMul_comm`);
* its copyable orthonormal basis (`MatrixCode.Coordinates`, from `Frames.exists_copyBasis`) gives the coordinate set
  of the code (`coordSet`) and unitary coordinates of its fibre (`coordMat`), in which the product is COPY and the
  unit the constant column (`coordMat_mul`, `coordMat_unit`), and the size of the set is the squared norm of the unit
  (`coordSet_card`);
* the coordinate reading `ListRealization.Phi` in these coordinates (`coordRead`) is functorial, compatible with the
  Kronecker product of words and the adjoint, and faithful; it reads the product as COPY (`coordRead_mul`), the unit as
  the constant column (`coordRead_unit`) and the crossing, the super flip of two even spaces, as the literal exchange
  (`coordRead_sym`).

The coordinate family (`FrobCodeFamily.Coords.family`) is the family of COPY codes of the coordinate sets crossing
literally (`literalCodeFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Tensor.Symmetry (mul_submatrix_id ConjugatePair)
open SymPlGH.Algebra.SuperStar (colOf)
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Symmetric
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-! ### The literal family of COPY codes -/

/-- The literal exchange of two factors is the coordinate exchange of codes. -/
theorem literal_eq_ofEquiv {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    ofEquiv (Equiv.prodComm A B) = coordinateCodeExchange (D := A) (X := B) := by
  ext ⟨x, d⟩ ⟨d', x'⟩
  simp [coordinateCodeExchange, ofEquiv_apply, Matrix.one_apply, Prod.ext_iff, and_comm]

/-- **The literal family of COPY codes** of finite sets `X s`, crossing by the literal exchanges. -/
def literalCodeFamily {σ : Type} [Fintype σ] [DecidableEq σ] (X : σ → Type) [∀ s, Fintype (X s)]
    [∀ s, DecidableEq (X s)] : Frames.CodeFamily σ where
  X := X
  cross s t := coordinateCodeExchange (D := X s) (X := X t)
  unitary _ _ := literal_unitary
  magic _ _ := literal_magic
  unitFlip _ _ a b := literal_unitFlip a b
  opposite _ _ := literal_adjoint.symm
  braid _ _ _ := probeHalfBraid_self_literal_literal _
  fixesCopy s := by
    ext ⟨a, b⟩ c
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, coordinateCodeExchange, Frames.copyMatrix,
      Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq, id]
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb, ite_and]

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-! ### Associativity, specialness and braided commutativity in the code diagrams -/

/-- The code multiplication is associative on its support. -/
theorem assoc_H (s : σ) :
    (F.code s).m * ((F.code s).m ⊗ₖ (F.code s).P).submatrix id (Equiv.prodAssoc _ _ _).symm =
      (F.code s).m * ((F.code s).P ⊗ₖ (F.code s).m) := by
  have hL : (F.code s).m * ((F.code s).m ⊗ₖ (F.code s).P) =
      (F.code s).m * ((F.code s).m ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) := by
    rw [show (F.code s).m ⊗ₖ (F.code s).P = ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code s).P) *
        ((F.code s).m ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one], ← Matrix.mul_assoc,
      (F.code s).supp.right_input]
  have hR : (F.code s).m * ((F.code s).P ⊗ₖ (F.code s).m) =
      (F.code s).m * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code s).m) := by
    rw [show (F.code s).P ⊗ₖ (F.code s).m = ((F.code s).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
        ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code s).m) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
      (F.code s).supp.left_input]
  rw [mul_submatrix_id, hL, ← mul_submatrix_id, hR]
  exact (F.code s).supp.assoc

/-- **Associativity of a code** in the code diagrams. -/
theorem mul_assoc' (s : σ) : (F.mul s ▷ F.letter s) ≫ F.mul s = (F.letter s ◁ F.mul s) ≫ F.mul s := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, F.mul_whiskerRight_val, F.whiskerLeft_mul_val, F.mul_val]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ((congrArg (fun M => Matrix.submatrix M
    (wordOne (fun u => (F.code u).H) s) (wordThree (fun u => (F.code u).H) s s s)) (F.assoc_H s)).trans
      (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)

/-- **Specialness of a code** in the code diagrams. -/
theorem mul_special (s : σ) : (Diag.monoidalDagger F).adjoint (F.mul s) ≫ F.mul s = 𝟙 _ := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.monoidalDagger_adjoint_val, F.mul_val, Matrix.conjTranspose_submatrix, Diag.id_val,
    F.wordProj_letter, projGen]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    (congrArg (fun M => Matrix.submatrix M (wordOne (fun u => (F.code u).H) s) (wordOne (fun u => (F.code u).H) s))
      (F.code s).frob.special)

/-- **Braided commutativity of a code** in the code diagrams: the self-crossing fixes the product. -/
theorem sym_mul (s : σ) : F.sym s s ≫ F.mul s = F.mul s := by
  apply Subtype.ext
  rw [Diag.comp_val, F.sym_val, F.mul_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans (congrArg (fun M => Matrix.submatrix M
    (wordOne (fun u => (F.code u).H) s) (wordTwo (fun u => (F.code u).H) s s)) ?_)
  rw [← Matrix.mul_assoc, F.mul_cross_self, (F.code s).mul_input]

/-- The squared norm of the unit of a code, as a closed diagram. -/
theorem unit_norm (a : σ) :
    F.unit a ≫ (Diag.monoidalDagger F).adjoint (F.unit a) = ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 (𝟙_ F.Diag) := by
  have e : ((F.unitGen a)ᴴ * F.unitGen a) () () = ((F.code a).ηᴴ * (F.code a).η) () () := by
    show ∑ x : F.word [a], star (F.unitGen a x ()) * F.unitGen a x () =
      ∑ h : (F.code a).H, star ((F.code a).η h ()) * (F.code a).η h ()
    refine Fintype.sum_equiv (wordOne (fun t => (F.code t).H) a) _ _ (fun x => ?_)
    show star (((F.code a).P * (F.code a).η) (wordOne (fun t => (F.code t).H) a x) ()) *
        ((F.code a).P * (F.code a).η) (wordOne (fun t => (F.code t).H) a x) () = _
    rw [(F.code a).supp.unitSupport]
  rw [Diag.eq_closedValue_smul (F.unit a ≫ _)]
  exact congrArg (fun z : ℂ => z • 𝟙 (𝟙_ F.Diag)) e

/-! ### The laws of the codes on the lists of letters -/

/-- The tensor of the list realization is the tensor product of code diagrams. -/
theorem tens_eq {U V U' V' : List σ} (f : (⟨U⟩ : F.Diag) ⟶ ⟨V⟩) (g : (⟨U'⟩ : F.Diag) ⟶ ⟨V'⟩) :
    F.listRealization.tens f g = f ⊗ₘ g := by
  show 𝟙 _ ≫ (f ⊗ₘ g) ≫ 𝟙 _ = f ⊗ₘ g
  rw [Category.id_comp, Category.comp_id]

/-- The product of a code, as a map of lists of letters. -/
def lmul (a : σ) : F.listRealization.obj ([a] ++ [a]) ⟶ F.listRealization.obj [a] := F.mul a

/-- The unit of a code, as a map of lists of letters. -/
def lunit (a : σ) : F.listRealization.obj [] ⟶ F.listRealization.obj [a] := F.unit a

/-- **The crossing of two one-letter lists is the crossing of the two codes.** -/
theorem cross_letter (a c : σ) : F.listRealization.cross F.centralLetters [a] [c] = F.sym a c := by
  rw [← F.hb_letter]
  simp only [ListRealization.cross, treeOf, CentralLetters.crossing, Diag.associator_hom, Diag.associator_inv,
    Diag.leftUnitor_hom, Diag.rightUnitor_inv, whiskerLeft_eqToHom, MonoidalCategory.whiskerRight_id,
    Diag.rightUnitor_hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [eqToHom_refl, eqToHom_refl]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

/-- The list realization of the tensor of `mul` with the identity is `mul` whiskered on the right
    by the letter. -/
theorem tens_mul_id (a : σ) :
    F.listRealization.tens (U := [a] ++ [a]) (U' := [a]) (F.mul a) (𝟙 (F.letter a)) = F.mul a ▷ F.letter a :=
  (F.tens_eq _ _).trans (MonoidalCategory.tensorHom_id _ _)

/-- The list realization of the tensor of the identity with `mul` is `mul` whiskered on the left by
    the letter. -/
theorem tens_id_mul (a : σ) :
    F.listRealization.tens (U := [a]) (U' := [a] ++ [a]) (𝟙 (F.letter a)) (F.mul a) = F.letter a ◁ F.mul a :=
  (F.tens_eq _ _).trans (MonoidalCategory.id_tensorHom _ _)

/-- The list realization of the tensor of `unit` with the identity is `unit` whiskered on the right
    by the letter. -/
theorem tens_unit_id (a : σ) :
    F.listRealization.tens (U := []) (U' := [a]) (F.unit a) (𝟙 (F.letter a)) = F.unit a ▷ F.letter a :=
  (F.tens_eq _ _).trans (MonoidalCategory.tensorHom_id _ _)

/-- The list realization of the tensor of the identity with `unit` is `unit` whiskered on the left
    by the letter. -/
theorem tens_id_unit (a : σ) :
    F.listRealization.tens (U := [a]) (U' := []) (𝟙 (F.letter a)) (F.unit a) = F.letter a ◁ F.unit a :=
  (F.tens_eq _ _).trans (MonoidalCategory.id_tensorHom _ _)

/-- The list realization of `id ⊗ mul†`. -/
theorem tens_id_adjMul (a : σ) :
    F.listRealization.tens (U := [a]) (U' := [a]) (𝟙 (F.letter a)) ((Diag.monoidalDagger F).adjoint (F.mul a)) =
      F.letter a ◁ (Diag.monoidalDagger F).adjoint (F.mul a) :=
  (F.tens_eq _ _).trans (MonoidalCategory.id_tensorHom _ _)

/-- The code diagrams satisfy the Frobenius law. -/
theorem frob' (a : σ) :
    (F.letter a ◁ (Diag.monoidalDagger F).adjoint (F.mul a)) ≫ (F.mul a ▷ F.letter a) =
      F.mul a ≫ (Diag.monoidalDagger F).adjoint (F.mul a) := by
  have h := F.frob a
  rwa [show (α_ (F.letter a) (F.letter a) (F.letter a)).inv = 𝟙 _ from rfl, Category.id_comp] at h

/-- **The laws of each code on the lists of letters**: associativity, the unit laws, specialness, the Frobenius
law and braided commutativity. -/
theorem comm_letter_laws (a : σ) : F.listRealization.CommLetterLaws F.centralLetters (F.lmul a) (F.lunit a) where
  assoc := (congrArg (· ≫ F.mul a) (F.tens_mul_id a)).trans
    ((F.mul_assoc' a).trans (congrArg (· ≫ F.mul a) (F.tens_id_mul a)).symm)
  unitL := (congrArg (· ≫ F.mul a) (F.tens_unit_id a)).trans (F.unit_mul a)
  unitR := (congrArg (· ≫ F.mul a) (F.tens_id_unit a)).trans (F.mul_unit a)
  special := F.mul_special a
  frob := (congrArg₂ (fun f g => f ≫ g) (F.tens_id_adjMul a) (F.tens_mul_id a)).trans (F.frob' a)
  comm := (congrArg (· ≫ F.mul a) (F.cross_letter a a)).trans (F.sym_mul a)

/-! ### The super fibre with its parity -/

/-- The right unitor of code diagrams is a transport along an equality of words. -/
theorem rightUnitor_eqToHom (X : F.Diag) : ∃ h : X ⊗ 𝟙_ F.Diag = X, (ρ_ X).hom = eqToHom h :=
  ⟨_, Diag.rightUnitor_hom X⟩

/-- **The coordinates of the words** in the coordinate sets of the codes. -/
abbrev wordCoords (S : σ → Type) [∀ s, Fintype (S s)] [∀ s, DecidableEq (S s)] : WordCoordinates S where
  W := wordOf S
  nil := Equiv.refl _
  cons _ _ := Equiv.refl _

/-- The append equivalence of word coordinates is the word append. -/
theorem appendEquiv_wordCoords (S : σ → Type) [∀ s, Fintype (S s)] [∀ s, DecidableEq (S s)] :
    ∀ u u' : List σ, (wordCoords S).appendEquiv u u' = wordAppend S u u'
  | [], _ => Equiv.ext fun _ => rfl
  | a :: u, u' => Equiv.ext fun x => by
    obtain ⟨y, z⟩ := x
    have ih : (wordCoords S).appendEquiv u u' z = wordAppend S u u' z :=
      congrArg (fun e : wordOf S (u ++ u') ≃ wordOf S u × wordOf S u' => e z) (appendEquiv_wordCoords S u u')
    show ((y, ((wordCoords S).appendEquiv u u' z).1), ((wordCoords S).appendEquiv u u' z).2) =
      ((y, (wordAppend S u u' z).1), (wordAppend S u u' z).2)
    rw [ih]

/-! ### The coordinates of the codes in the fibre -/

section Fibre

variable (ω : UnitarySuperFibre (CentralRanges F.centralLetters)
    (DaggerKaroubi.monoidalDagger (centralDagger F.centralLetters)))
  (hω : ∀ (X : CentralRanges F.centralLetters)
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger F.centralLetters)) X),
      P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1)
include hω

/-- **The algebra of the fibre of a code**: the reading of its product and unit, a commutative special dagger
Frobenius algebra supported on the whole fibre. -/
abbrev fibreCode (a : σ) : MatrixCode where
  H := Fin (ListRealization.nn ω [a])
  P := 1
  m := F.listRealization.readMul ω (F.lmul a)
  η := colOf (F.listRealization.readUnit ω (F.lunit a))
  idem := Matrix.one_mul 1
  adj := Matrix.conjTranspose_one
  supp :=
    { output := Matrix.one_mul _
      left_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      right_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      unitSupport := Matrix.one_mul _
      leftUnit := (ListRealization.readMul_laws F.rightUnitor_eqToHom (F.comm_letter_laws a) ω).leftUnit
      rightUnit := (ListRealization.readMul_laws F.rightUnitor_eqToHom (F.comm_letter_laws a) ω).rightUnit
      assoc := (ListRealization.readMul_laws F.rightUnitor_eqToHom (F.comm_letter_laws a) ω).assoc }
  frob := ListRealization.readMul_laws F.rightUnitor_eqToHom (F.comm_letter_laws a) ω
  comm := ListRealization.readMul_comm F.rightUnitor_eqToHom (F.comm_letter_laws a) ω hω

/-- The copyable orthonormal basis of the fibre of a code. -/
abbrev fibreCoords (a : σ) : (F.fibreCode ω hω a).Coordinates := (F.fibreCode ω hω a).coords

/-- **The coordinate set of a code**: the copyable idempotents of the algebra of its fibre. -/
abbrev coordSet (a : σ) : Type := Fin (F.fibreCoords ω hω a).k

/-- The unitary coordinates of the fibre of a code. -/
def coordMat (a : σ) : Matrix (F.coordSet ω hω a) (Fin (ListRealization.nn ω [a])) ℂ :=
  ((F.fibreCoords ω hω a).iota)ᴴ

/-- The coordinate matrices are unitary. -/
theorem coordMat_unitary (a : σ) :
    (F.coordMat ω hω a)ᴴ * F.coordMat ω hω a = 1 ∧ F.coordMat ω hω a * (F.coordMat ω hω a)ᴴ = 1 := by
  rw [coordMat, Matrix.conjTranspose_conjTranspose]
  exact ⟨(F.fibreCoords ω hω a).iota_range, (F.fibreCoords ω hω a).iota_isometry⟩

/-- **The fibre of a code reads its product as COPY** in the coordinates of the code. -/
theorem coordMat_mul (a : σ) : F.coordMat ω hω a * F.listRealization.readMul ω (F.lmul a) *
    ((F.coordMat ω hω a)ᴴ ⊗ₖ (F.coordMat ω hω a)ᴴ) = copyProduct (F.coordSet ω hω a) := by
  rw [copyProduct_eq_coordinateCopy, ← (F.fibreCoords ω hω a).coordMul_eq, coordMat,
    Matrix.conjTranspose_conjTranspose]
  rfl

/-- **The fibre of a code reads its unit as the constant column** in the coordinates of the code. -/
theorem coordMat_unit (a : σ) : F.coordMat ω hω a * colOf (F.listRealization.readUnit ω (F.lunit a)) =
    unitColumn (F.coordSet ω hω a) := by
  have h : colOf (F.listRealization.readUnit ω (F.lunit a)) =
      (F.fibreCoords ω hω a).iota * (F.fibreCoords ω hω a).coordUnit :=
    (F.fibreCoords ω hω a).unit_eq_iota
  rw [h, coordMat, ← Matrix.mul_assoc, (F.fibreCoords ω hω a).iota_isometry, Matrix.one_mul]
  rfl

/-- **The coordinate set of a code has the squared norm of the unit as size.** -/
theorem coordSet_card (a : σ) :
    (Fintype.card (F.coordSet ω hω a) : ℂ) = ((F.code a).ηᴴ * (F.code a).η) () () := by
  have hn : F.lunit a ≫ (Diag.monoidalDagger F).adjoint (F.lunit a) =
      ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 (F.listRealization.obj []) := F.unit_norm a
  have hl : F.listRealization.lift F.centralLetters (F.lunit a) ≫
      F.listRealization.lift F.centralLetters ((Diag.monoidalDagger F).adjoint (F.lunit a)) =
        ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 _ := by
    rw [← F.listRealization.lift_comp, hn, ← ListRealization.liftL_apply, map_smul,
      ListRealization.liftL_apply, F.listRealization.lift_id]
  have hnorm : F.listRealization.rangeUnit F.centralLetters (F.lunit a) ≫
      (DaggerKaroubi.monoidalDagger (centralDagger F.centralLetters)).adjoint
        (F.listRealization.rangeUnit F.centralLetters (F.lunit a)) =
          ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 (𝟙_ (CentralRanges F.centralLetters)) :=
    (congrArg (F.listRealization.lift F.centralLetters (F.lunit a) ≫ ·)
      (F.listRealization.lift_adjoint F.centralLetters (F.lunit a))).symm.trans hl
  rw [← ω.unitNorm_reading _ hnorm]
  have h2 : (colOf (F.listRealization.readUnit ω (F.lunit a)))ᴴ * colOf (F.listRealization.readUnit ω (F.lunit a)) =
      ((F.fibreCoords ω hω a).coordUnit)ᴴ * (F.fibreCoords ω hω a).coordUnit := by
    rw [show colOf (F.listRealization.readUnit ω (F.lunit a)) =
        (F.fibreCoords ω hω a).iota * (F.fibreCoords ω hω a).coordUnit from (F.fibreCoords ω hω a).unit_eq_iota,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.fibreCoords ω hω a).iotaᴴ,
      (F.fibreCoords ω hω a).iota_isometry, Matrix.one_mul]
  have h3 := congrFun (congrFun h2 ()) ()
  simp only [Matrix.mul_apply, conjTranspose_apply, colOf, Matrix.of_apply, MatrixCode.Coordinates.coordUnit,
    star_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at h3
  rw [Fintype.card_fin]
  simpa only [dotProduct, Pi.star_apply] using h3.symm

/-- **The coordinate reading of the code diagrams**: the fibre in the coordinates of the codes. -/
def coordRead (w w' : List σ) :
    ((⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) →ₗ[ℂ] Matrix (wordOf (F.coordSet ω hω) w') (wordOf (F.coordSet ω hω) w) ℂ :=
  F.listRealization.PhiL ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) w w'

/-- The coordinate reading of a composite is the product. -/
theorem coordRead_comp {w w' w'' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) (g : (⟨w'⟩ : F.Diag) ⟶ ⟨w''⟩) :
    F.coordRead ω hω w w'' (f ≫ g) = F.coordRead ω hω w' w'' g * F.coordRead ω hω w w' f :=
  F.listRealization.Phi_comp ω (wordCoords _) (F.coordMat_unitary ω hω) f g

/-- The coordinate reading of an identity is the identity. -/
theorem coordRead_id (w : List σ) : F.coordRead ω hω w w (𝟙 _) = 1 :=
  F.listRealization.Phi_id ω (wordCoords _) (F.coordMat_unitary ω hω) w

/-- The coordinate reading of an adjoint is the conjugate transpose. -/
theorem coordRead_adjoint {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) :
    F.coordRead ω hω w' w ((Diag.monoidalDagger F).adjoint f) = (F.coordRead ω hω w w' f)ᴴ :=
  F.listRealization.Phi_adjoint ω (wordCoords _) f

/-- The coordinate reading is injective. -/
theorem coordRead_injective (w w' : List σ) : Function.Injective (F.coordRead ω hω w w') := fun _ _ h =>
  F.listRealization.Phi_injective ω (wordCoords _) (F.coordMat_unitary ω hω) h

/-- The coordinate reading of a tensor product is the reindexed Kronecker product. -/
theorem coordRead_kron {v w v' w' : List σ} (f : (⟨v⟩ : F.Diag) ⟶ ⟨w⟩) (g : (⟨v'⟩ : F.Diag) ⟶ ⟨w'⟩) :
    F.coordRead ω hω (v ++ v') (w ++ w') (f ⊗ₘ g) =
      (F.coordRead ω hω v w f ⊗ₖ F.coordRead ω hω v' w' g).submatrix (wordAppend (F.coordSet ω hω) w w')
        (wordAppend (F.coordSet ω hω) v v') := by
  have h := F.listRealization.Phi_tensor ω (wordCoords (F.coordSet ω hω)) (Wa := F.coordMat ω hω) f g
  rw [appendEquiv_wordCoords, appendEquiv_wordCoords] at h
  exact (congrArg (F.listRealization.Phi ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω))
    (F.tens_eq f g).symm).trans h

/-- The word coordinate matrix of a one-letter word `[a]` is the coordinate matrix of `a`,
    reindexed by one-letter coordinates. -/
theorem Wword_one (a : σ) :
    F.listRealization.Wword ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) [a] =
      (F.coordMat ω hω a).submatrix (wordOne (F.coordSet ω hω) a) id :=
  F.listRealization.Wword_single ω (wordCoords _) F.rightUnitor_eqToHom a

/-- The Kronecker product of the coordinate matrix of `a` with the word coordinate matrix of `[c]`,
    reindexed by the cons coordinates, is the Kronecker product of the coordinate matrices of `a`
    and `c`, reindexed by two-letter coordinates. -/
theorem cons_kron (a c : σ) :
    (F.coordMat ω hω a ⊗ₖ F.listRealization.Wword ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) [c]).submatrix
        ((wordCoords (F.coordSet ω hω)).cons a [c]) id =
      (F.coordMat ω hω a ⊗ₖ F.coordMat ω hω c).submatrix (wordTwo (F.coordSet ω hω) a c) id := by
  rw [F.Wword_one ω hω c]
  ext ⟨x, y, u⟩ ⟨i, j⟩
  rfl

/-- The word coordinate matrix of a two-letter word `[a, c]` is the reindexed Kronecker product of
    the coordinate matrices of `a` and `c` times the adjoint of the comparison `Kmat`. -/
theorem Wword_two (a c : σ) :
    F.listRealization.Wword ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) ([a] ++ [c]) =
      (F.coordMat ω hω a ⊗ₖ F.coordMat ω hω c).submatrix (wordTwo (F.coordSet ω hω) a c) id *
        (F.listRealization.Kmat ω [a] [c])ᴴ := by
  rw [← F.cons_kron ω hω a c]
  rfl

/-- **The coordinate reading of the product of a code is COPY.** -/
theorem coordRead_mul (a : σ) :
    F.coordRead ω hω [a, a] [a] (F.mul a) =
      (copyProduct (F.coordSet ω hω a)).submatrix (wordOne (F.coordSet ω hω) a) (wordTwo (F.coordSet ω hω) a a) := by
  have hk : F.listRealization.psi ω (F.lmul a) * F.listRealization.Kmat ω [a] [a] =
      F.listRealization.readMul ω (F.lmul a) := by
    show ω.map (F.listRealization.lift F.centralLetters (F.lmul a)) *
        (ω.map (F.listRealization.cT F.centralLetters [a] [a]) * ω.J _ _) =
      ω.map (F.listRealization.cT F.centralLetters [a] [a] ≫ F.listRealization.lift F.centralLetters (F.lmul a)) *
        ω.J _ _
    rw [ω.map_comp, Matrix.mul_assoc]
  show F.listRealization.Phi ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) (F.lmul a) = _
  unfold ListRealization.Phi
  rw [F.Wword_two ω hω a a, F.Wword_one ω hω a, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_submatrix, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (F.listRealization.psi ω (F.lmul a)), hk, ListRealization.submatrix_mul_mul_submatrix,
    conjTranspose_kronecker, F.coordMat_mul]

/-- **The coordinate reading of the unit of a code is the constant column.** -/
theorem coordRead_unit (a : σ) :
    F.coordRead ω hω [] [a] (F.unit a) =
      (unitColumn (F.coordSet ω hω a)).submatrix (wordOne (F.coordSet ω hω) a) id := by
  have hs : ∀ k, ∑ j : Fin (ListRealization.nn ω ([] : List σ)), F.listRealization.psi ω (F.lunit a) k j =
      F.listRealization.readUnit ω (F.lunit a) k := fun k => by
    rw [Finset.sum_eq_single (ι := Fin (ListRealization.nn ω ([] : List σ))) ω.unitIdx
      (fun j _ hj => absurd (ω.eq_unitIdx j) hj) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  have hu : F.coordMat ω hω a * (F.listRealization.psi ω (F.lunit a) *
      (F.listRealization.Wword ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) [])ᴴ) =
        (unitColumn (F.coordSet ω hω a)).submatrix id (fun _ => ()) := by
    ext x u
    have h1 := congrFun (congrFun (F.coordMat_unit ω hω a) x) ()
    simp only [Matrix.mul_apply, colOf, Matrix.of_apply] at h1
    simp only [Matrix.mul_apply, ListRealization.Wword, ListRealization.Wnil, conjTranspose_apply, Matrix.of_apply,
      star_one, mul_one, hs]
    exact h1
  show F.listRealization.Phi ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω) (F.lunit a) = _
  unfold ListRealization.Phi
  rw [F.Wword_one ω hω a, Matrix.mul_assoc, ← submatrix_mul_id, hu]
  rfl

/-- **The coordinate reading of the crossing of two codes is the literal exchange.** -/
theorem coordRead_sym (s t : σ) :
    F.coordRead ω hω [s, t] [t, s] (F.sym s t) =
      (coordinateCodeExchange (D := F.coordSet ω hω s) (X := F.coordSet ω hω t)).submatrix
        (wordTwo (F.coordSet ω hω) t s) (wordTwo (F.coordSet ω hω) s t) := by
  have hγ : ∀ b, ω.γ (wordRange F.centralLetters (treeOf [b])) = 1 := fun b =>
    ListRealization.parity_eq_one F.rightUnitor_eqToHom (F.comm_letter_laws b) ω hω
  have h := F.listRealization.Phi_cross ω (wordCoords (F.coordSet ω hω)) (Wa := F.coordMat ω hω) s t
  rw [hγ, hγ, UnitarySuperFibre.superFlipFin_one, F.cons_kron ω hω t s, F.cons_kron ω hω s t,
    conjTranspose_submatrix, ListRealization.submatrix_mul_mul_submatrix, Tensor.Symmetry.kron_comm_ofEquiv,
    Matrix.mul_assoc,
    conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (F.coordMat_unitary ω hω s).2,
    (F.coordMat_unitary ω hω t).2, Matrix.one_kronecker_one, Matrix.mul_one, literal_eq_ofEquiv] at h
  exact (congrArg (F.listRealization.Phi ω (wordCoords (F.coordSet ω hω)) (F.coordMat ω hω))
    (F.cross_letter s t).symm).trans h

end Fibre

/-! ### The coordinate rule -/

/-- **Coordinates of the code diagrams** (Theorem 13.16, the coordinate rule): finite sets for the codes, of sizes the
squared norms of the units, and a faithful linear reading of the code diagrams as matrices between the words in these
sets, functorial and compatible with the Kronecker product of words and with the adjoint, which reads the product of
every code as COPY, its unit as the constant column and every crossing as the literal exchange. -/
structure Coords where
  /-- The coordinate set of a code. -/
  X : σ → Type
  [fintype : ∀ s, Fintype (X s)]
  [decEq : ∀ s, DecidableEq (X s)]
  /-- The size of the coordinate set of a code is the squared norm of its unit. -/
  card_eq : ∀ s, (Fintype.card (X s) : ℂ) = ((F.code s).ηᴴ * (F.code s).η) () ()
  /-- The reading of the code diagrams. -/
  read : ∀ w w' : List σ, ((⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) →ₗ[ℂ] Matrix (wordOf X w') (wordOf X w) ℂ
  read_comp : ∀ {w w' w'' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) (g : (⟨w'⟩ : F.Diag) ⟶ ⟨w''⟩),
    read w w'' (f ≫ g) = read w' w'' g * read w w' f
  read_id : ∀ w : List σ, read w w (𝟙 _) = 1
  read_kron : ∀ {v w v' w' : List σ} (f : (⟨v⟩ : F.Diag) ⟶ ⟨w⟩) (g : (⟨v'⟩ : F.Diag) ⟶ ⟨w'⟩),
    read (v ++ v') (w ++ w') (f ⊗ₘ g) = (read v w f ⊗ₖ read v' w' g).submatrix (wordAppend X w w') (wordAppend X v v')
  read_adjoint : ∀ {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩),
    read w' w ((Diag.monoidalDagger F).adjoint f) = (read w w' f)ᴴ
  read_injective : ∀ w w' : List σ, Function.Injective (read w w')
  /-- The product of a code is read as COPY. -/
  read_mul : ∀ s, read [s, s] [s] (F.mul s) = (copyProduct (X s)).submatrix (wordOne X s) (wordTwo X s s)
  /-- The unit of a code is read as the constant column. -/
  read_unit : ∀ s, read [] [s] (F.unit s) = (unitColumn (X s)).submatrix (wordOne X s) id
  /-- The crossing of two codes is read as the literal exchange. -/
  read_sym : ∀ s t, read [s, t] [t, s] (F.sym s t) =
    (coordinateCodeExchange (D := X s) (X := X t)).submatrix (wordTwo X t s) (wordTwo X s t)
  /-- A rank of the codes: among the points of the new codes of a family on a sum, those of codes of rank `0` are
  numbered first (`Coords.newEnum`). -/
  rank : σ → ℕ := fun _ => 0

attribute [instance] Coords.fintype Coords.decEq

/-- **The coordinates of the code diagrams** in a fibre whose parity is trivial on the ranges with cups exchanged by
the symmetry. -/
def coordsOfFibre (ω : UnitarySuperFibre (CentralRanges F.centralLetters)
    (DaggerKaroubi.monoidalDagger (centralDagger F.centralLetters)))
    (hω : ∀ (X : CentralRanges F.centralLetters)
      (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger F.centralLetters)) X),
        P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) : F.Coords where
  X := F.coordSet ω hω
  card_eq := F.coordSet_card ω hω
  read := F.coordRead ω hω
  read_comp := F.coordRead_comp ω hω
  read_id := F.coordRead_id ω hω
  read_kron := F.coordRead_kron ω hω
  read_adjoint := F.coordRead_adjoint ω hω
  read_injective := F.coordRead_injective ω hω
  read_mul := F.coordRead_mul ω hω
  read_unit := F.coordRead_unit ω hω
  read_sym := F.coordRead_sym ω hω

/-- **The coordinate rule** (Theorem 15.11): the code diagrams have coordinates. -/
theorem nonempty_coords : Nonempty F.Coords := by
  obtain ⟨ω, hω⟩ := F.exists_parityFibre
  exact ⟨F.coordsOfFibre ω hω⟩

variable {F}

/-- **The coordinate family**: the COPY codes of the coordinate sets, crossing literally. -/
abbrev Coords.family (C : F.Coords) : Frames.CodeFamily σ := literalCodeFamily C.X

section NewEnum

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ] {K : FrobCodeFamily (α ⊕ τ)}

/-- The points of the new codes whose code has rank `0`. -/
abbrev Coords.RankZero (C : K.Coords) (a : Σ t, C.X (Sum.inr t)) : Prop := C.rank (Sum.inr a.1) = 0

/-- The new slots split into those of rank zero and the rest. -/
theorem Coords.card_rankZero_add (C : K.Coords) :
    Fintype.card {a // C.RankZero a} + Fintype.card {a // ¬ C.RankZero a} = Fintype.card (Σ t, C.X (Sum.inr t)) := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl _)

/-- **The numbering of the points of the new codes**: the points of the codes of rank `0` first, then the others. -/
def Coords.newEnum (C : K.Coords) : (Σ t, C.X (Sum.inr t)) ≃ Fin (Fintype.card (Σ t, C.X (Sum.inr t))) :=
  (Equiv.sumCompl C.RankZero).symm.trans (((Fintype.equivFin _).sumCongr (Fintype.equivFin _)).trans
    (finSumFinEquiv.trans (finCongr C.card_rankZero_add)))

/-- **A point is numbered among the first ones exactly when its code has rank `0`.** -/
theorem Coords.newEnum_lt_iff (C : K.Coords) (a : Σ t, C.X (Sum.inr t)) :
    (C.newEnum a).val < Fintype.card {a // C.RankZero a} ↔ C.RankZero a := by
  by_cases h : C.RankZero a
  · refine iff_of_true ?_ h
    simp [Coords.newEnum, Equiv.sumCompl_symm_apply_of_pos h]
  · refine iff_of_false ?_ h
    simp [Coords.newEnum, Equiv.sumCompl_symm_apply_of_neg h]

end NewEnum

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
