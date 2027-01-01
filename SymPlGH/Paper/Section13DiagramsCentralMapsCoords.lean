module

public import SymPlGH.Paper.Section13DiagramsCentralMapsFibre
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates

/-!
# The coordinate rule for the diagrams with central maps (Section 13)

Exactly as for the code diagrams (`FrobCodeFamily.nonempty_coords`, Theorem 15.11), the diagrams of a family of codes
with central maps have coordinates (`CentralMaps.Coords`, `CentralMaps.nonempty_coords`): finite sets `X_s` with
`|X_s| = ‖η_s‖²` and a faithful linear reading of the diagrams with central maps as matrices between the words in these
sets, functorial and compatible with the Kronecker product of words and with the adjoint, which reads every product as
COPY, every unit as the constant column and every crossing as the literal exchange. Restricted to the code diagrams
these are coordinates of the family (`CentralMaps.Coords.toCoords`); the central maps are read as well.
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

namespace FrobCodeFamily.CentralMaps

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (E : F.CentralMaps)



/-! ### Associativity, specialness and braided commutativity in the code diagrams -/

/-- **Associativity of a code** in the code diagrams. -/
theorem mul_assoc' (s : σ) : (E.mul s ▷ E.letter s) ≫ E.mul s = (E.letter s ◁ E.mul s) ≫ E.mul s := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, E.mul_whiskerRight_val, E.whiskerLeft_mul_val, E.mul_val]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ((congrArg (fun M => Matrix.submatrix M
    (wordOne (fun u => (F.code u).H) s) (wordThree (fun u => (F.code u).H) s s s)) (F.assoc_H s)).trans
      (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)

/-- **Specialness of a code** in the code diagrams. -/
theorem mul_special (s : σ) : (Diag.monoidalDagger E).adjoint (E.mul s) ≫ E.mul s = 𝟙 _ := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.monoidalDagger_adjoint_val, E.mul_val, Matrix.conjTranspose_submatrix, Diag.id_val,
    E.wordProj_letter, projGen]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    (congrArg (fun M => Matrix.submatrix M (wordOne (fun u => (F.code u).H) s) (wordOne (fun u => (F.code u).H) s))
      (F.code s).frob.special)

/-- **Braided commutativity of a code** in the code diagrams: the self-crossing fixes the product. -/
theorem sym_mul (s : σ) : E.sym s s ≫ E.mul s = E.mul s := by
  apply Subtype.ext
  rw [Diag.comp_val, E.sym_val, E.mul_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans (congrArg (fun M => Matrix.submatrix M
    (wordOne (fun u => (F.code u).H) s) (wordTwo (fun u => (F.code u).H) s s)) ?_)
  rw [← Matrix.mul_assoc, F.mul_cross_self, (F.code s).mul_input]

/-- The squared norm of the unit of a code, as a closed diagram. -/
theorem unit_norm (a : σ) :
    E.unit a ≫ (Diag.monoidalDagger E).adjoint (E.unit a) = ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 (𝟙_ E.Diag) := by
  have e : ((F.unitGen a)ᴴ * F.unitGen a) () () = ((F.code a).ηᴴ * (F.code a).η) () () := by
    show ∑ x : F.word [a], star (F.unitGen a x ()) * F.unitGen a x () =
      ∑ h : (F.code a).H, star ((F.code a).η h ()) * (F.code a).η h ()
    refine Fintype.sum_equiv (wordOne (fun t => (F.code t).H) a) _ _ (fun x => ?_)
    show star (((F.code a).P * (F.code a).η) (wordOne (fun t => (F.code t).H) a x) ()) *
        ((F.code a).P * (F.code a).η) (wordOne (fun t => (F.code t).H) a x) () = _
    rw [(F.code a).supp.unitSupport]
  rw [Diag.eq_closedValue_smul (E.unit a ≫ _)]
  exact congrArg (fun z : ℂ => z • 𝟙 (𝟙_ E.Diag)) e

/-! ### The laws of the codes on the lists of letters -/

/-- The tensor of the list realization is the tensor product of code diagrams. -/
theorem tens_eq {U V U' V' : List σ} (f : (⟨U⟩ : E.Diag) ⟶ ⟨V⟩) (g : (⟨U'⟩ : E.Diag) ⟶ ⟨V'⟩) :
    E.listRealization.tens f g = f ⊗ₘ g := by
  show 𝟙 _ ≫ (f ⊗ₘ g) ≫ 𝟙 _ = f ⊗ₘ g
  rw [Category.id_comp, Category.comp_id]

/-- The product of a code, as a map of lists of letters. -/
def lmul (a : σ) : E.listRealization.obj ([a] ++ [a]) ⟶ E.listRealization.obj [a] := E.mul a

/-- The unit of a code, as a map of lists of letters. -/
def lunit (a : σ) : E.listRealization.obj [] ⟶ E.listRealization.obj [a] := E.unit a

/-- **The crossing of two one-letter lists is the crossing of the two codes.** -/
theorem cross_letter (a c : σ) : E.listRealization.cross E.centralLetters [a] [c] = E.sym a c := by
  rw [← E.hb_letter]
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
    E.listRealization.tens (U := [a] ++ [a]) (U' := [a]) (E.mul a) (𝟙 (E.letter a)) = E.mul a ▷ E.letter a :=
  (E.tens_eq _ _).trans (MonoidalCategory.tensorHom_id _ _)

/-- The list realization of the tensor of the identity with `mul` is `mul` whiskered on the left by
    the letter. -/
theorem tens_id_mul (a : σ) :
    E.listRealization.tens (U := [a]) (U' := [a] ++ [a]) (𝟙 (E.letter a)) (E.mul a) = E.letter a ◁ E.mul a :=
  (E.tens_eq _ _).trans (MonoidalCategory.id_tensorHom _ _)

/-- The list realization of the tensor of `unit` with the identity is `unit` whiskered on the right
    by the letter. -/
theorem tens_unit_id (a : σ) :
    E.listRealization.tens (U := []) (U' := [a]) (E.unit a) (𝟙 (E.letter a)) = E.unit a ▷ E.letter a :=
  (E.tens_eq _ _).trans (MonoidalCategory.tensorHom_id _ _)

/-- The list realization of the tensor of the identity with `unit` is `unit` whiskered on the left
    by the letter. -/
theorem tens_id_unit (a : σ) :
    E.listRealization.tens (U := [a]) (U' := []) (𝟙 (E.letter a)) (E.unit a) = E.letter a ◁ E.unit a :=
  (E.tens_eq _ _).trans (MonoidalCategory.id_tensorHom _ _)

/-- The list realization of `id ⊗ mul†`. -/
theorem tens_id_adjMul (a : σ) :
    E.listRealization.tens (U := [a]) (U' := [a]) (𝟙 (E.letter a)) ((Diag.monoidalDagger E).adjoint (E.mul a)) =
      E.letter a ◁ (Diag.monoidalDagger E).adjoint (E.mul a) :=
  (E.tens_eq _ _).trans (MonoidalCategory.id_tensorHom _ _)

/-- The code diagrams satisfy the Frobenius law. -/
theorem frob' (a : σ) :
    (E.letter a ◁ (Diag.monoidalDagger E).adjoint (E.mul a)) ≫ (E.mul a ▷ E.letter a) =
      E.mul a ≫ (Diag.monoidalDagger E).adjoint (E.mul a) := by
  have h := E.frob a
  rwa [show (α_ (E.letter a) (E.letter a) (E.letter a)).inv = 𝟙 _ from rfl, Category.id_comp] at h

/-- **The laws of each code on the lists of letters**: associativity, the unit laws, specialness, the Frobenius
law and braided commutativity. -/
theorem comm_letter_laws (a : σ) : E.listRealization.CommLetterLaws E.centralLetters (E.lmul a) (E.lunit a) where
  assoc := (congrArg (· ≫ E.mul a) (E.tens_mul_id a)).trans
    ((E.mul_assoc' a).trans (congrArg (· ≫ E.mul a) (E.tens_id_mul a)).symm)
  unitL := (congrArg (· ≫ E.mul a) (E.tens_unit_id a)).trans (E.unit_mul a)
  unitR := (congrArg (· ≫ E.mul a) (E.tens_id_unit a)).trans (E.mul_unit a)
  special := E.mul_special a
  frob := (congrArg₂ (fun f g => f ≫ g) (E.tens_id_adjMul a) (E.tens_mul_id a)).trans (E.frob' a)
  comm := (congrArg (· ≫ E.mul a) (E.cross_letter a a)).trans (E.sym_mul a)

/-! ### The super fibre with its parity -/

/-- The right unitor of code diagrams is a transport along an equality of words. -/
theorem rightUnitor_eqToHom (X : E.Diag) : ∃ h : X ⊗ 𝟙_ E.Diag = X, (ρ_ X).hom = eqToHom h :=
  ⟨_, Diag.rightUnitor_hom X⟩

/-! ### The coordinates of the codes in the fibre -/

section Fibre

variable (ω : UnitarySuperFibre (CentralRanges E.centralLetters)
    (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)))
  (hω : ∀ (X : CentralRanges E.centralLetters)
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)) X),
      P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1)
include hω

/-- **The algebra of the fibre of a code**: the reading of its product and unit, a commutative special dagger
Frobenius algebra supported on the whole fibre. -/
abbrev fibreCode (a : σ) : MatrixCode where
  H := Fin (ListRealization.nn ω [a])
  P := 1
  m := E.listRealization.readMul ω (E.lmul a)
  η := colOf (E.listRealization.readUnit ω (E.lunit a))
  idem := Matrix.one_mul 1
  adj := Matrix.conjTranspose_one
  supp :=
    { output := Matrix.one_mul _
      left_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      right_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      unitSupport := Matrix.one_mul _
      leftUnit := (ListRealization.readMul_laws E.rightUnitor_eqToHom (E.comm_letter_laws a) ω).leftUnit
      rightUnit := (ListRealization.readMul_laws E.rightUnitor_eqToHom (E.comm_letter_laws a) ω).rightUnit
      assoc := (ListRealization.readMul_laws E.rightUnitor_eqToHom (E.comm_letter_laws a) ω).assoc }
  frob := ListRealization.readMul_laws E.rightUnitor_eqToHom (E.comm_letter_laws a) ω
  comm := ListRealization.readMul_comm E.rightUnitor_eqToHom (E.comm_letter_laws a) ω hω

/-- The copyable orthonormal basis of the fibre of a code. -/
abbrev fibreCoords (a : σ) : (E.fibreCode ω hω a).Coordinates := (E.fibreCode ω hω a).coords

/-- **The coordinate set of a code**: the copyable idempotents of the algebra of its fibre. -/
abbrev coordSet (a : σ) : Type := Fin (E.fibreCoords ω hω a).k

/-- The unitary coordinates of the fibre of a code. -/
def coordMat (a : σ) : Matrix (E.coordSet ω hω a) (Fin (ListRealization.nn ω [a])) ℂ :=
  ((E.fibreCoords ω hω a).iota)ᴴ

/-- The coordinate matrices are unitary. -/
theorem coordMat_unitary (a : σ) :
    (E.coordMat ω hω a)ᴴ * E.coordMat ω hω a = 1 ∧ E.coordMat ω hω a * (E.coordMat ω hω a)ᴴ = 1 := by
  rw [coordMat, Matrix.conjTranspose_conjTranspose]
  exact ⟨(E.fibreCoords ω hω a).iota_range, (E.fibreCoords ω hω a).iota_isometry⟩

/-- **The fibre of a code reads its product as COPY** in the coordinates of the code. -/
theorem coordMat_mul (a : σ) : E.coordMat ω hω a * E.listRealization.readMul ω (E.lmul a) *
    ((E.coordMat ω hω a)ᴴ ⊗ₖ (E.coordMat ω hω a)ᴴ) = copyProduct (E.coordSet ω hω a) := by
  rw [copyProduct_eq_coordinateCopy, ← (E.fibreCoords ω hω a).coordMul_eq, coordMat,
    Matrix.conjTranspose_conjTranspose]
  rfl

/-- **The fibre of a code reads its unit as the constant column** in the coordinates of the code. -/
theorem coordMat_unit (a : σ) : E.coordMat ω hω a * colOf (E.listRealization.readUnit ω (E.lunit a)) =
    unitColumn (E.coordSet ω hω a) := by
  have h : colOf (E.listRealization.readUnit ω (E.lunit a)) =
      (E.fibreCoords ω hω a).iota * (E.fibreCoords ω hω a).coordUnit :=
    (E.fibreCoords ω hω a).unit_eq_iota
  rw [h, coordMat, ← Matrix.mul_assoc, (E.fibreCoords ω hω a).iota_isometry, Matrix.one_mul]
  rfl

/-- **The coordinate set of a code has the squared norm of the unit as size.** -/
theorem coordSet_card (a : σ) :
    (Fintype.card (E.coordSet ω hω a) : ℂ) = ((F.code a).ηᴴ * (F.code a).η) () () := by
  have hn : E.lunit a ≫ (Diag.monoidalDagger E).adjoint (E.lunit a) =
      ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 (E.listRealization.obj []) := E.unit_norm a
  have hl : E.listRealization.lift E.centralLetters (E.lunit a) ≫
      E.listRealization.lift E.centralLetters ((Diag.monoidalDagger E).adjoint (E.lunit a)) =
        ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 _ := by
    rw [← E.listRealization.lift_comp, hn, ← ListRealization.liftL_apply, map_smul,
      ListRealization.liftL_apply, E.listRealization.lift_id]
  have hnorm : E.listRealization.rangeUnit E.centralLetters (E.lunit a) ≫
      (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)).adjoint
        (E.listRealization.rangeUnit E.centralLetters (E.lunit a)) =
          ((F.code a).ηᴴ * (F.code a).η) () () • 𝟙 (𝟙_ (CentralRanges E.centralLetters)) :=
    (congrArg (E.listRealization.lift E.centralLetters (E.lunit a) ≫ ·)
      (E.listRealization.lift_adjoint E.centralLetters (E.lunit a))).symm.trans hl
  rw [← ω.unitNorm_reading _ hnorm]
  have h2 : (colOf (E.listRealization.readUnit ω (E.lunit a)))ᴴ * colOf (E.listRealization.readUnit ω (E.lunit a)) =
      ((E.fibreCoords ω hω a).coordUnit)ᴴ * (E.fibreCoords ω hω a).coordUnit := by
    rw [show colOf (E.listRealization.readUnit ω (E.lunit a)) =
        (E.fibreCoords ω hω a).iota * (E.fibreCoords ω hω a).coordUnit from (E.fibreCoords ω hω a).unit_eq_iota,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E.fibreCoords ω hω a).iotaᴴ,
      (E.fibreCoords ω hω a).iota_isometry, Matrix.one_mul]
  have h3 := congrFun (congrFun h2 ()) ()
  simp only [Matrix.mul_apply, conjTranspose_apply, colOf, Matrix.of_apply, MatrixCode.Coordinates.coordUnit,
    star_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at h3
  rw [Fintype.card_fin]
  simpa only [dotProduct, Pi.star_apply] using h3.symm

/-- **The coordinate reading of the code diagrams**: the fibre in the coordinates of the codes. -/
def coordRead (w w' : List σ) :
    ((⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) →ₗ[ℂ] Matrix (wordOf (E.coordSet ω hω) w') (wordOf (E.coordSet ω hω) w) ℂ :=
  E.listRealization.PhiL ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) w w'

/-- The coordinate reading of a composite is the product. -/
theorem coordRead_comp {w w' w'' : List σ} (f : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) (g : (⟨w'⟩ : E.Diag) ⟶ ⟨w''⟩) :
    E.coordRead ω hω w w'' (f ≫ g) = E.coordRead ω hω w' w'' g * E.coordRead ω hω w w' f :=
  E.listRealization.Phi_comp ω (wordCoords _) (E.coordMat_unitary ω hω) f g

/-- The coordinate reading of an identity is the identity. -/
theorem coordRead_id (w : List σ) : E.coordRead ω hω w w (𝟙 _) = 1 :=
  E.listRealization.Phi_id ω (wordCoords _) (E.coordMat_unitary ω hω) w

/-- The coordinate reading of an adjoint is the conjugate transpose. -/
theorem coordRead_adjoint {w w' : List σ} (f : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) :
    E.coordRead ω hω w' w ((Diag.monoidalDagger E).adjoint f) = (E.coordRead ω hω w w' f)ᴴ :=
  E.listRealization.Phi_adjoint ω (wordCoords _) f

/-- The coordinate reading is injective. -/
theorem coordRead_injective (w w' : List σ) : Function.Injective (E.coordRead ω hω w w') := fun _ _ h =>
  E.listRealization.Phi_injective ω (wordCoords _) (E.coordMat_unitary ω hω) h

/-- The coordinate reading of a tensor product is the reindexed Kronecker product. -/
theorem coordRead_kron {v w v' w' : List σ} (f : (⟨v⟩ : E.Diag) ⟶ ⟨w⟩) (g : (⟨v'⟩ : E.Diag) ⟶ ⟨w'⟩) :
    E.coordRead ω hω (v ++ v') (w ++ w') (f ⊗ₘ g) =
      (E.coordRead ω hω v w f ⊗ₖ E.coordRead ω hω v' w' g).submatrix (wordAppend (E.coordSet ω hω) w w')
        (wordAppend (E.coordSet ω hω) v v') := by
  have h := E.listRealization.Phi_tensor ω (wordCoords (E.coordSet ω hω)) (Wa := E.coordMat ω hω) f g
  rw [appendEquiv_wordCoords, appendEquiv_wordCoords] at h
  exact (congrArg (E.listRealization.Phi ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω))
    (E.tens_eq f g).symm).trans h

/-- The word coordinate matrix of a one-letter word `[a]` is the coordinate matrix of `a`,
    reindexed by one-letter coordinates. -/
theorem Wword_one (a : σ) :
    E.listRealization.Wword ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) [a] =
      (E.coordMat ω hω a).submatrix (wordOne (E.coordSet ω hω) a) id :=
  E.listRealization.Wword_single ω (wordCoords _) E.rightUnitor_eqToHom a

/-- The Kronecker product of the coordinate matrix of `a` with the word coordinate matrix of `[c]`,
    reindexed by the cons coordinates, is the Kronecker product of the coordinate matrices of `a`
    and `c`, reindexed by two-letter coordinates. -/
theorem cons_kron (a c : σ) :
    (E.coordMat ω hω a ⊗ₖ E.listRealization.Wword ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) [c]).submatrix
        ((wordCoords (E.coordSet ω hω)).cons a [c]) id =
      (E.coordMat ω hω a ⊗ₖ E.coordMat ω hω c).submatrix (wordTwo (E.coordSet ω hω) a c) id := by
  rw [E.Wword_one ω hω c]
  ext ⟨x, y, u⟩ ⟨i, j⟩
  rfl

/-- The word coordinate matrix of a two-letter word `[a, c]` is the reindexed Kronecker product of
    the coordinate matrices of `a` and `c` times the adjoint of the comparison `Kmat`. -/
theorem Wword_two (a c : σ) :
    E.listRealization.Wword ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) ([a] ++ [c]) =
      (E.coordMat ω hω a ⊗ₖ E.coordMat ω hω c).submatrix (wordTwo (E.coordSet ω hω) a c) id *
        (E.listRealization.Kmat ω [a] [c])ᴴ := by
  rw [← E.cons_kron ω hω a c]
  rfl

/-- **The coordinate reading of the product of a code is COPY.** -/
theorem coordRead_mul (a : σ) :
    E.coordRead ω hω [a, a] [a] (E.mul a) =
      (copyProduct (E.coordSet ω hω a)).submatrix (wordOne (E.coordSet ω hω) a) (wordTwo (E.coordSet ω hω) a a) := by
  have hk : E.listRealization.psi ω (E.lmul a) * E.listRealization.Kmat ω [a] [a] =
      E.listRealization.readMul ω (E.lmul a) := by
    show ω.map (E.listRealization.lift E.centralLetters (E.lmul a)) *
        (ω.map (E.listRealization.cT E.centralLetters [a] [a]) * ω.J _ _) =
      ω.map (E.listRealization.cT E.centralLetters [a] [a] ≫ E.listRealization.lift E.centralLetters (E.lmul a)) *
        ω.J _ _
    rw [ω.map_comp, Matrix.mul_assoc]
  show E.listRealization.Phi ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) (E.lmul a) = _
  unfold ListRealization.Phi
  rw [E.Wword_two ω hω a a, E.Wword_one ω hω a, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_submatrix, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (E.listRealization.psi ω (E.lmul a)), hk, ListRealization.submatrix_mul_mul_submatrix,
    conjTranspose_kronecker, E.coordMat_mul]

/-- **The coordinate reading of the unit of a code is the constant column.** -/
theorem coordRead_unit (a : σ) :
    E.coordRead ω hω [] [a] (E.unit a) =
      (unitColumn (E.coordSet ω hω a)).submatrix (wordOne (E.coordSet ω hω) a) id := by
  have hs : ∀ k, ∑ j : Fin (ListRealization.nn ω ([] : List σ)), E.listRealization.psi ω (E.lunit a) k j =
      E.listRealization.readUnit ω (E.lunit a) k := fun k => by
    rw [Finset.sum_eq_single (ι := Fin (ListRealization.nn ω ([] : List σ))) ω.unitIdx
      (fun j _ hj => absurd (ω.eq_unitIdx j) hj) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  have hu : E.coordMat ω hω a * (E.listRealization.psi ω (E.lunit a) *
      (E.listRealization.Wword ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) [])ᴴ) =
        (unitColumn (E.coordSet ω hω a)).submatrix id (fun _ => ()) := by
    ext x u
    have h1 := congrFun (congrFun (E.coordMat_unit ω hω a) x) ()
    simp only [Matrix.mul_apply, colOf, Matrix.of_apply] at h1
    simp only [Matrix.mul_apply, ListRealization.Wword, ListRealization.Wnil, conjTranspose_apply, Matrix.of_apply,
      star_one, mul_one, hs]
    exact h1
  show E.listRealization.Phi ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω) (E.lunit a) = _
  unfold ListRealization.Phi
  rw [E.Wword_one ω hω a, Matrix.mul_assoc, ← submatrix_mul_id, hu]
  rfl

/-- **The coordinate reading of the crossing of two codes is the literal exchange.** -/
theorem coordRead_sym (s t : σ) :
    E.coordRead ω hω [s, t] [t, s] (E.sym s t) =
      (coordinateCodeExchange (D := E.coordSet ω hω s) (X := E.coordSet ω hω t)).submatrix
        (wordTwo (E.coordSet ω hω) t s) (wordTwo (E.coordSet ω hω) s t) := by
  have hγ : ∀ b, ω.γ (wordRange E.centralLetters (treeOf [b])) = 1 := fun b =>
    ListRealization.parity_eq_one E.rightUnitor_eqToHom (E.comm_letter_laws b) ω hω
  have h := E.listRealization.Phi_cross ω (wordCoords (E.coordSet ω hω)) (Wa := E.coordMat ω hω) s t
  rw [hγ, hγ, UnitarySuperFibre.superFlipFin_one, E.cons_kron ω hω t s, E.cons_kron ω hω s t,
    conjTranspose_submatrix, ListRealization.submatrix_mul_mul_submatrix, Tensor.Symmetry.kron_comm_ofEquiv,
    Matrix.mul_assoc,
    conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (E.coordMat_unitary ω hω s).2,
    (E.coordMat_unitary ω hω t).2, Matrix.one_kronecker_one, Matrix.mul_one, literal_eq_ofEquiv] at h
  exact (congrArg (E.listRealization.Phi ω (wordCoords (E.coordSet ω hω)) (E.coordMat ω hω))
    (E.cross_letter s t).symm).trans h

end Fibre

/-! ### The coordinate rule -/

/-- **Coordinates of the diagrams with central maps** (Theorem 13.16, the coordinate rule): finite sets for the codes,
of sizes the squared norms of the units, and a faithful linear reading of the diagrams with central maps as matrices
between the words in these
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
  read : ∀ w w' : List σ, ((⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) →ₗ[ℂ] Matrix (wordOf X w') (wordOf X w) ℂ
  read_comp : ∀ {w w' w'' : List σ} (f : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) (g : (⟨w'⟩ : E.Diag) ⟶ ⟨w''⟩),
    read w w'' (f ≫ g) = read w' w'' g * read w w' f
  read_id : ∀ w : List σ, read w w (𝟙 _) = 1
  read_kron : ∀ {v w v' w' : List σ} (f : (⟨v⟩ : E.Diag) ⟶ ⟨w⟩) (g : (⟨v'⟩ : E.Diag) ⟶ ⟨w'⟩),
    read (v ++ v') (w ++ w') (f ⊗ₘ g) = (read v w f ⊗ₖ read v' w' g).submatrix (wordAppend X w w') (wordAppend X v v')
  read_adjoint : ∀ {w w' : List σ} (f : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩),
    read w' w ((Diag.monoidalDagger E).adjoint f) = (read w w' f)ᴴ
  read_injective : ∀ w w' : List σ, Function.Injective (read w w')
  /-- The product of a code is read as COPY. -/
  read_mul : ∀ s, read [s, s] [s] (E.mul s) = (copyProduct (X s)).submatrix (wordOne X s) (wordTwo X s s)
  /-- The unit of a code is read as the constant column. -/
  read_unit : ∀ s, read [] [s] (E.unit s) = (unitColumn (X s)).submatrix (wordOne X s) id
  /-- The crossing of two codes is read as the literal exchange. -/
  read_sym : ∀ s t, read [s, t] [t, s] (E.sym s t) =
    (coordinateCodeExchange (D := X s) (X := X t)).submatrix (wordTwo X t s) (wordTwo X s t)
  /-- A rank of the codes: among the points of the new codes of a family on a sum, those of codes of rank `0` are
  numbered first (`Coords.newEnum`). -/
  rank : σ → ℕ := fun _ => 0

attribute [instance] Coords.fintype Coords.decEq

/-- **The coordinates of the diagrams with central maps** in a fibre whose parity is trivial on the ranges with cups
exchanged by
the symmetry. -/
def coordsOfFibre (ω : UnitarySuperFibre (CentralRanges E.centralLetters)
    (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)))
    (hω : ∀ (X : CentralRanges E.centralLetters)
      (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)) X),
        P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) : E.Coords where
  X := E.coordSet ω hω
  card_eq := E.coordSet_card ω hω
  read := E.coordRead ω hω
  read_comp := E.coordRead_comp ω hω
  read_id := E.coordRead_id ω hω
  read_kron := E.coordRead_kron ω hω
  read_adjoint := E.coordRead_adjoint ω hω
  read_injective := E.coordRead_injective ω hω
  read_mul := E.coordRead_mul ω hω
  read_unit := E.coordRead_unit ω hω
  read_sym := E.coordRead_sym ω hω

/-- **The coordinate rule** (Theorem 15.11): the diagrams with central maps have coordinates. -/
theorem nonempty_coords : Nonempty E.Coords := by
  obtain ⟨ω, hω⟩ := E.exists_parityFibre
  exact ⟨E.coordsOfFibre ω hω⟩


/-! ### Restriction to the code diagrams -/

/-- A code diagram as a diagram with central maps. -/
def incl {w w' : List σ} : ((⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) →ₗ[ℂ] ((⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) where
  toFun f := ⟨f.1, E.isDiag_of_isDiagram f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem incl_val {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) : (E.incl f).1 = f.1 := rfl

/-- **Coordinates of the diagrams with central maps restrict to coordinates of the code diagrams.** -/
def Coords.toCoords (C : E.Coords) : F.Coords where
  X := C.X
  card_eq := C.card_eq
  read w w' := (C.read w w').comp E.incl
  read_comp f g := C.read_comp (E.incl f) (E.incl g)
  read_id w := C.read_id w
  read_kron f g := C.read_kron (E.incl f) (E.incl g)
  read_adjoint f := C.read_adjoint (E.incl f)
  read_injective w w' := fun f g h => by
    have e : E.incl f = E.incl g := C.read_injective w w' h
    exact Subtype.ext (congrArg (fun x : ((⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) => x.1) e)
  read_mul s := C.read_mul s
  read_unit s := C.read_unit s
  read_sym s t := C.read_sym s t
  rank := C.rank

theorem Coords.toCoords_read (C : E.Coords) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) :
    C.toCoords.read w w' f = C.read w w' (E.incl f) := rfl

/-- The reading of a central map. -/
def Coords.readGen (C : E.Coords) (g : E.ι) : Matrix (wordOf C.X (E.tgt g)) (wordOf C.X (E.src g)) ℂ :=
  C.read (E.src g) (E.tgt g) (Diag.ofDiagram (E.mat g) (IsDiag.gen g))

end FrobCodeFamily.CentralMaps

end SymPlGH.Evaluation.Odd.Codes
