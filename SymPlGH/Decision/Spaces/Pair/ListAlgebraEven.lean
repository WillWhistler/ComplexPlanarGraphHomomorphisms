module

public import SymPlGH.Decision.Spaces.Pair.ListAlgebra
public import SymPlGH.Decision.Spaces.Pair.CompressPair

/-!
# A braided commutative special letter algebra is read as an even commutative algebra

Section 13 (in the symmetric calculus each product is commutative since `RΔ = Δ`, and the cup is symmetric;
the coordinate rule on the codes), Theorem 13.32 (signs and the choice of cups: the parity is trivial on an
object whose cups are exchanged by the symmetry; the super fibre reads the symmetry as the super flip) and
Lemma 15.17.

Let `L` be a realization of the lists of letters and `ω` a unitary super fibre of the ranges of central words. A
product `μ : [a] ++ [a] → [a]` and a unit `η : [] → [a]` satisfying associativity, the unit laws, specialness, the
Frobenius law and braided commutativity (`ListRealization.CommLetterLaws`) are read in the fibre of the letter as a
special dagger Frobenius algebra `M = ω(μ) J` with unit `u = ω(η)` (`readMul_laws`). The Frobenius cup `η μ^*` is a
self-conjugate pair of the full range of the letter (`cupPair`, from the snake equation of the cup) exchanged by the
symmetry, the product being braided commutative; so in a fibre whose parity is trivial on such ranges (the fibre of
`PairSetup.exists_unitarySuperFibre_of_units_parity`) the parity of the letter is the identity (`parity_eq_one`). The
symmetry is read as the super flip (`readMul_superFlip`), which is now the exchange of the factors: the reading is
commutative (`readMul_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open SymPlGH.Tensor.Symmetry (ConjugatePair)
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)
open scoped Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

namespace ListRealization

variable (L : ListRealization D) (Z : CentralLetters D d) {a : Λ}

/-- **The laws of a special commutative Frobenius algebra on a letter**: associativity, the unit laws, specialness,
the Frobenius law and braided commutativity. -/
structure CommLetterLaws (mul : L.obj ([a] ++ [a]) ⟶ L.obj [a]) (unit : L.obj [] ⟶ L.obj [a]) : Prop where
  assoc : L.tens mul (𝟙 (L.obj [a])) ≫ mul = L.tens (𝟙 (L.obj [a])) mul ≫ mul
  unitL : L.tens unit (𝟙 (L.obj [a])) ≫ mul = 𝟙 _
  unitR : L.tens (𝟙 (L.obj [a])) unit ≫ mul = 𝟙 _
  special : d.adjoint mul ≫ mul = 𝟙 _
  frob : L.tens (𝟙 (L.obj [a])) (d.adjoint mul) ≫ L.tens (U := [a] ++ [a]) (U' := [a]) mul (𝟙 (L.obj [a])) =
    mul ≫ d.adjoint mul
  comm : L.cross Z [a] [a] ≫ mul = mul

variable {L Z} {mul : L.obj ([a] ++ [a]) ⟶ L.obj [a]} {unit : L.obj [] ⟶ L.obj [a]}
  (hρ : ∀ X : C, ∃ h : X ⊗ 𝟙_ C = X, (ρ_ X).hom = eqToHom h) (H : L.CommLetterLaws Z mul unit)

/-! ### The Frobenius cup on the range of the letter -/

include hρ H in
/-- The Frobenius cup of the range algebra of a letter satisfies the zigzag identity. -/
theorem cup_zag :
    frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit) ▷
        wordRange Z (treeOf [a]) ≫ (α_ _ _ _).hom ≫ wordRange Z (treeOf [a]) ◁
          (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint
            (frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit)) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have h := frobeniusCup_zigzag (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul)
    (L.rangeUnit Z unit) (L.rangeUnit_left Z H.unitL) (L.rangeUnit_right Z hρ H.unitR) (L.rangeMul_frob Z H.frob)
  calc frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit) ▷
        wordRange Z (treeOf [a]) ≫ (α_ _ _ _).hom ≫ wordRange Z (treeOf [a]) ◁
          (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint
            (frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit))
      = (λ_ _).hom ≫ ((λ_ _).inv ≫ frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul)
          (L.rangeUnit Z unit) ▷ wordRange Z (treeOf [a]) ≫ (α_ _ _ _).hom ≫ wordRange Z (treeOf [a]) ◁
            (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint (frobeniusCup
              (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit)) ≫
                (ρ_ _).hom) ≫ (ρ_ _).inv := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (λ_ _).hom ≫ (ρ_ _).inv := by rw [h, Category.id_comp]

include hρ H in
/-- **The Frobenius cup of a letter algebra as a self-conjugate pair** of the full range of the letter. -/
def cupPair : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger Z)) (wordRange Z (treeOf [a])) :=
  ConjugatePair.ofZags
    (frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit))
    (frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger Z)) (L.rangeMul Z mul) (L.rangeUnit Z unit))
    (cup_zag hρ H) (cup_zag hρ H)

/-- **The cups of the pair are exchanged by the symmetry**: the product is braided commutative. -/
theorem cupPair_exchanged : (cupPair hρ H).r ≫ (β_ (cupPair hρ H).dual (wordRange Z (treeOf [a]))).hom =
    (cupPair hρ H).s :=
  frobeniusCup_braiding_of_comm _
    (Fibres.range_braiding_unitary (centralDagger Z) (fun X Y => central_braiding_unitary X Y)) _
    (L.rangeMul_comm Z H.comm)

variable (ω : UnitarySuperFibre (CentralRanges Z) (DaggerKaroubi.monoidalDagger (centralDagger Z)))

include hρ H in
/-- **The parity of the letter is the identity** in a fibre whose parity is trivial on the ranges with cups
exchanged by the symmetry. -/
theorem parity_eq_one (hω : ∀ (X : CentralRanges Z)
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger Z)) X), P.r ≫ (β_ P.dual X).hom = P.s →
      ω.γ X = 1) : ω.γ (wordRange Z (treeOf [a])) = 1 :=
  hω _ (cupPair hρ H) (cupPair_exchanged hρ H)

/-! ### The reading in the fibre -/

variable (L) in
/-- The reading of the product of a letter algebra in the fibre of the letter. -/
abbrev readMul (mul : L.obj ([a] ++ [a]) ⟶ L.obj [a]) : Matrix (Fin (nn ω [a])) (Fin (nn ω [a]) × Fin (nn ω [a])) ℂ :=
  ω.map (L.rangeMul Z mul) * ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf [a]))

variable (L) in
/-- The reading of the unit of a letter algebra in the fibre of the letter. -/
abbrev readUnit (unit : L.obj [] ⟶ L.obj [a]) : Fin (nn ω [a]) → ℂ :=
  ω.unitVec (L.rangeUnit Z unit)

include hρ H in
/-- **The reading of a letter algebra is a special dagger Frobenius algebra.** -/
theorem readMul_laws : SpecialDaggerFrobeniusMatrix (L.readMul ω mul) (colOf (L.readUnit ω unit)) 1 :=
  ω.specialDaggerFrobenius_reading _ _ (L.rangeMul_assoc Z H.assoc) (L.rangeUnit_left Z H.unitL)
    (L.rangeUnit_right Z hρ H.unitR) (L.rangeMul_special Z H.special) (L.rangeMul_frob Z H.frob)

include H in
/-- **The symmetry is read as the super flip**: the reading of a braided commutative product absorbs it. -/
theorem readMul_superFlip :
    L.readMul ω mul * superFlipFin (ω.γ (wordRange Z (treeOf [a]))) (ω.γ (wordRange Z (treeOf [a]))) =
      L.readMul ω mul := by
  have h := congrArg ω.map (L.rangeMul_comm Z H.comm)
  rw [ω.map_comp] at h
  rw [readMul, Matrix.mul_assoc, ← ω.braiding, ← Matrix.mul_assoc, h]

include hρ H in
/-- **The reading of a letter algebra is commutative** in a fibre whose parity is trivial on the ranges with cups
exchanged by the symmetry. -/
theorem readMul_comm (hω : ∀ (X : CentralRanges Z)
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger Z)) X), P.r ≫ (β_ P.dual X).hom = P.s →
      ω.γ X = 1) (x y z : Fin (nn ω [a])) : L.readMul ω mul x (y, z) = L.readMul ω mul x (z, y) := by
  have h := readMul_superFlip H ω
  rw [parity_eq_one hρ H ω hω, UnitarySuperFibre.superFlipFin_one, mul_ofEquiv] at h
  have := congrFun (congrFun h x) (z, y)
  simpa using this

end ListRealization

end SymPlGH.Decision.Spaces.Pair
