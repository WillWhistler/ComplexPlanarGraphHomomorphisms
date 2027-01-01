module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CornerCentreRays
public import SymPlGH.Evaluation.Odd.Detectors.EmbedPair
public import SymPlGH.Evaluation.Odd.Record.Wire.WireWords
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The finite power rays of the diagram `G` at a corner, read on the words of two lift ranges (Lemma 15.17)

Lemma 15.17 (the powers
rule), Lemma 15.16 and Section 44.

The actual maps live on the words over the alphabet, not on their matrix envelope. The diagram `G` of an algebra on the
two lift ranges is therefore read on the word of the two lifts:

* `centreW_conj`: conjugation by a unitary isomorphism carries the diagram of Lemma 15.17;
* `Envelope.ent`, `Envelope.ent_centreW`: the single block of a map of one-summand objects of the matrix envelope; the
  block of the diagram of Lemma 15.17 is the diagram of Lemma 15.17 of the blocks;
* `detector_cornerAlgebra_hG_of_reading`: the finite power rays of the diagram `G` at a simple-unit corner of `Tc`
  from
  an injective multiplicative reading of the ambient carrying the diagram of Lemma 15.17 of the structure maps to a
  nonzero
  multiple of a diagram of Lemma 15.17 of actual maps;
* `liftPairRange_cornerAlgebra_hG`: **for an algebra on two lift ranges with nonzero scales, the diagram `G` of its
  compression to a simple-unit corner of `Tc` has finitely many power rays** in every unitary super fibre of the pair
  setup of the corner: the block on the word of the two lifts reads the diagram of Lemma 15.17 of the structure maps
  as a
  multiple of the diagram of Lemma 15.17 of the unscaled product, the unscaled unit and the cabled passages of the
  lift
  letters, all actual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Symmetric (sepMorW sepMorW_conj)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Conjugation by a unitary isomorphism carries the diagram of Lemma 15.17.** -/
theorem centreW_conj {X X' : C} (w : X ≅ X') (hw : d.adjoint w.hom = w.inv)
    (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    centreW d ((w.inv ⊗ₘ w.inv) ≫ m ≫ w.hom) (η ≫ w.hom) ((w.inv ⊗ₘ w.inv) ≫ c ≫ (w.hom ⊗ₘ w.hom)) =
      w.inv ≫ centreW d m η c ≫ w.hom := by
  have hZ := sepMorW_conj d w hw m η c
  have hinv : d.adjoint w.inv = w.hom := by rw [← hw, d.adjoint_adjoint]
  have hadj : d.adjoint ((w.inv ⊗ₘ w.inv) ≫ m ≫ w.hom) = w.inv ≫ d.adjoint m ≫ (w.hom ⊗ₘ w.hom) := by
    rw [d.adjoint_comp, d.adjoint_comp, hw, DaggerKaroubi.adjoint_tensor d, hinv, Category.assoc]
  unfold centreW
  rw [hZ, hadj]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    Category.comp_id]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- An object embedded in the matrix envelope has a single summand. -/
local instance uniqueEntE (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- The unit of the matrix envelope has a single summand. -/
local instance uniqueEntU : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- A tensor product of one-summand objects of the matrix envelope has a single summand. -/
local instance uniqueEntT (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- The single block of a map of one-summand objects of the matrix envelope. -/
def ent {X Y : Mat_ C} [Unique X.ι] [Unique Y.ι] (g : X ⟶ Y) : X.X default ⟶ Y.X default :=
  (g : Mat_.Hom X Y) default default

/-- The block of a composite is the composite of the blocks. -/
theorem ent_comp {X Y Z : Mat_ C} [Unique X.ι] [Unique Y.ι] [Unique Z.ι] (f : X ⟶ Y) (g : Y ⟶ Z) :
    ent (f ≫ g) = ent f ≫ ent g := by
  unfold ent
  simp only [Mat_.comp_apply, Fintype.sum_unique]

/-- The block of the identity is the identity. -/
theorem ent_id (X : Mat_ C) [Unique X.ι] : ent (𝟙 X) = 𝟙 _ :=
  Mat_.id_apply_self X default

/-- Taking the block is additive. -/
theorem ent_add {X Y : Mat_ C} [Unique X.ι] [Unique Y.ι] (f g : X ⟶ Y) : ent (f + g) = ent f + ent g :=
  Mat_.add_apply f g _ _

/-- Taking the block commutes with scalar multiplication. -/
theorem ent_smul {X Y : Mat_ C} [Unique X.ι] [Unique Y.ι] (k : ℂ) (f : X ⟶ Y) : ent (k • f) = k • ent f :=
  rfl

/-- The block of a tensor product of maps is the tensor product of the blocks. -/
theorem ent_tensorHom {X Y X' Y' : Mat_ C} [Unique X.ι] [Unique Y.ι] [Unique X'.ι] [Unique Y'.ι]
    (f : X ⟶ Y) (g : X' ⟶ Y') : ent (f ⊗ₘ g) = ent f ⊗ₘ ent g :=
  rfl

/-- The block of a left whiskering is the left whiskering of the block. -/
theorem ent_whiskerLeft (X : Mat_ C) {Y Y' : Mat_ C} [Unique X.ι] [Unique Y.ι] [Unique Y'.ι] (g : Y ⟶ Y') :
    ent (X ◁ g) = X.X default ◁ ent g := by
  change ent (𝟙 X) ⊗ₘ ent g = _
  rw [ent_id, id_tensorHom]

/-- The block of a right whiskering is the right whiskering of the block. -/
theorem ent_whiskerRight {X X' : Mat_ C} [Unique X.ι] [Unique X'.ι] (g : X ⟶ X') (Y : Mat_ C) [Unique Y.ι] :
    ent (g ▷ Y) = ent g ▷ Y.X default := by
  change ent g ⊗ₘ ent (𝟙 Y) = _
  rw [ent_id, tensorHom_id]

/-- The block of the adjoint is the adjoint of the block. -/
theorem ent_adjoint {X Y : Mat_ C} [Unique X.ι] [Unique Y.ι] (f : X ⟶ Y) :
    ent ((monoidalDagger d).adjoint f) = d.adjoint (ent f) :=
  rfl

/-- The block of the associator is the associator of the blocks. -/
theorem ent_associator_hom (X Y Z : Mat_ C) [Unique X.ι] [Unique Y.ι] [Unique Z.ι] :
    ent (α_ X Y Z).hom = (α_ (X.X default) (Y.X default) (Z.X default)).hom := by
  have h := route_apply (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.prodAssoc X.ι Y.ι Z.ι)
    (fun i => (α_ (X.X i.1.1) (Y.X i.1.2) (Z.X i.2)).hom) default
  exact h

/-- The block of the inverse associator is the inverse associator of the blocks. -/
theorem ent_associator_inv (X Y Z : Mat_ C) [Unique X.ι] [Unique Y.ι] [Unique Z.ι] :
    ent (α_ X Y Z).inv = (α_ (X.X default) (Y.X default) (Z.X default)).inv :=
  (inv_entry _ default default (ent_associator_hom X Y Z)).trans (IsIso.Iso.inv_hom _)

/-- The block of the left unitor is the left unitor of the block. -/
theorem ent_leftUnitor_hom (X : Mat_ C) [Unique X.ι] : ent (λ_ X).hom = (λ_ (X.X default)).hom := by
  have h := route_apply (X := 𝟙_ (Mat_ C) ⊗ X) (Y := X) (Equiv.uniqueProd X.ι Unit)
    (fun i => (λ_ (X.X i.2)).hom) default
  exact h

/-- The block of the inverse left unitor is the inverse left unitor of the block. -/
theorem ent_leftUnitor_inv (X : Mat_ C) [Unique X.ι] : ent (λ_ X).inv = (λ_ (X.X default)).inv :=
  (inv_entry _ default default (ent_leftUnitor_hom X)).trans (IsIso.Iso.inv_hom _)

/-- **The block of the separability projection is the separability projection of the blocks.** -/
theorem ent_sepMorW {X : Mat_ C} [Unique X.ι] (m : X ⊗ X ⟶ X) (η : 𝟙_ (Mat_ C) ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    ent (sepMorW (monoidalDagger d) m η c) = sepMorW d (ent m) (ent η) (ent c) := by
  unfold sepMorW
  rw [ent_comp, ent_comp, ent_comp, ent_comp, ent_leftUnitor_inv, ent_whiskerRight, ent_comp, ent_adjoint,
    ent_associator_hom, ent_whiskerLeft, ent_comp]
  rfl

/-- **The block of the diagram of Lemma 15.17 is the diagram of Lemma 15.17 of the blocks.** -/
theorem ent_centreW {X : Mat_ C} [Unique X.ι] (m : X ⊗ X ⟶ X) (η : 𝟙_ (Mat_ C) ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    ent (centreW (monoidalDagger d) m η c) = centreW d (ent m) (ent η) (ent c) := by
  unfold centreW
  rw [ent_comp, ent_comp, ent_comp, ent_comp, ent_sepMorW, ent_adjoint, ent_tensorHom, ent_sepMorW]
  rfl

/-- A map of one-summand objects is determined by its block. -/
theorem ent_injective {X Y : Mat_ C} [Unique X.ι] [Unique Y.ι] {f g : X ⟶ Y} (h : ent f = ent g) : f = g := by
  apply Mat_.hom_ext
  intro i j
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : j = default := Subsingleton.elim _ _
  exact h

end SymPlGH.Evaluation.Odd.Detectors.Envelope

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

universe u v u' v'

section Reading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}
variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}

/-- **The diagram `G` of the algebra of a simple-unit corner of `Tc` has finitely many power rays, from a reading of
the ambient** (Lemma 15.17): an injective multiplicative linear reading of the endomorphisms of the ambient carrier
carrying the diagram of Lemma 15.17 of the product, the unit and the cabled self-crossing to a nonzero multiple of a
diagram of
Lemma 15.17 of actual maps, in a category with finitely many actual rays. -/
theorem detector_cornerAlgebra_hG_of_reading (R : DetectorRanges Xs gens)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Q : CentralDuals R.tcRangeCentralLetters)
    {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
    (ho : SimpleUnit (tcDagger Xs gens) o)
    (ω : UnitarySuperFibre (CentralRanges (detectorPairSetup R rows fin Q ho).Z)
      (DaggerKaroubi.monoidalDagger (centralDagger (detectorPairSetup R rows fin Q ho).Z)))
    {W : Word Ξ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) (real R.letter W))
    (he : IsCentral R.tcRangeCentralLetters B.e)
    (hm : IsCentral R.tcRangeCentralLetters (U := .tensor W W) (W := W) B.mul)
    (hu : IsCentral R.tcRangeCentralLetters (U := .empty) (W := W) B.unit)
    (act : ActualClass d') (finite : ActualFiniteRays act) {H : C'}
    (Ψ : (rangeCarrier (real R.letter W) ⟶ rangeCarrier (real R.letter W)) →ₗ[ℂ] (H ⟶ H))
    (hΨ : Function.Injective Ψ) (hΨmul : ∀ f g, Ψ (f ≫ g) = Ψ f ≫ Ψ g)
    {m : H ⊗ H ⟶ H} {η : 𝟙_ C' ⟶ H} {c : H ⊗ H ⟶ H ⊗ H} (hmA : m ∈ act.actual) (hηA : η ∈ act.actual)
    (hcA : c ∈ act.actual) {k : ℂ} (hk : k ≠ 0)
    (hW : Ψ (centreW d (rangeUnd B.mul) (rangeUnd B.unit)
      (rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W)))) = k • centreW d' m η c) :
    FinitePowerRays (ω.map (centreDiagram (B.cornerAlgebra o R.tcRangeCentralLetters he hm hu))) := by
  have hΦ : Function.Injective
      (Ψ.comp (rangeUndL.comp (B.cornerReading o R.tcRangeCentralLetters he hm hu))) := fun f g h =>
    B.cornerReading_injective R.tcRangeCentralLetters he hm hu (DetectorRanges.und_injective (hΨ h))
  have hmul : ∀ f g, (Ψ.comp (rangeUndL.comp (B.cornerReading o R.tcRangeCentralLetters he hm hu))) (f ≫ g) =
      (Ψ.comp (rangeUndL.comp (B.cornerReading o R.tcRangeCentralLetters he hm hu))) f ≫
        (Ψ.comp (rangeUndL.comp (B.cornerReading o R.tcRangeCentralLetters he hm hu))) g := fun f g =>
    (congrArg (fun x => Ψ (rangeUnd x)) (B.cornerReading_comp R.tcRangeCentralLetters he hm hu f g)).trans
      (hΨmul _ _)
  have hPP : rangeUnd (cproj o (real R.letter W)) ≫ rangeUnd (cproj o (real R.letter W)) =
      rangeUnd (cproj o (real R.letter W)) := by
    rw [← DetectorRanges.und_comp, cproj_idem]
  have hPW : centreW d (rangeUnd B.mul) (rangeUnd B.unit)
        (rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W))) ≫ rangeUnd (cproj o (real R.letter W)) =
      rangeUnd (cproj o (real R.letter W)) ≫ centreW d (rangeUnd B.mul) (rangeUnd B.unit)
        (rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W))) := by
    rw [← rangeUnd_centreW, ← DetectorRanges.und_comp, ← DetectorRanges.und_comp, cproj_natural]
  have hPP' : Ψ (rangeUnd (cproj o (real R.letter W))) ≫ Ψ (rangeUnd (cproj o (real R.letter W))) =
      Ψ (rangeUnd (cproj o (real R.letter W))) :=
    (hΨmul _ _).symm.trans (congrArg Ψ hPP)
  have hPW' : centreW d' m η c ≫ Ψ (rangeUnd (cproj o (real R.letter W))) =
      Ψ (rangeUnd (cproj o (real R.letter W))) ≫ centreW d' m η c := by
    have e : k • (centreW d' m η c ≫ Ψ (rangeUnd (cproj o (real R.letter W)))) =
        k • (Ψ (rangeUnd (cproj o (real R.letter W))) ≫ centreW d' m η c) := by
      rw [← Linear.smul_comp, ← Linear.comp_smul, ← hW, ← hΨmul, ← hΨmul, hPW]
    exact smul_right_injective _ hk e
  have hread : (Ψ.comp (rangeUndL.comp (B.cornerReading o R.tcRangeCentralLetters he hm hu)))
      (centreDiagram (B.cornerAlgebra o R.tcRangeCentralLetters he hm hu)) =
      k • (Ψ (rangeUnd (cproj o (real R.letter W))) ≫ centreW d' m η c) := by
    have e := congrArg rangeUnd (B.cornerReading_centreDiagram (o := o) R.tcRangeCentralLetters he hm hu)
    have e2 := rangeUnd_centreW B.mul B.unit (R.tcRangeCentralLetters.crossing W (real R.letter W))
    have e3 : rangeUnd (B.cornerReading o R.tcRangeCentralLetters he hm hu
          (centreDiagram (B.cornerAlgebra o R.tcRangeCentralLetters he hm hu))) =
        rangeUnd (cproj o (real R.letter W)) ≫ centreW d (rangeUnd B.mul) (rangeUnd B.unit)
          (rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W))) :=
      e.trans (congrArg (rangeUnd (cproj o (real R.letter W)) ≫ ·) e2)
    have e4 : Ψ (rangeUnd (B.cornerReading o R.tcRangeCentralLetters he hm hu
          (centreDiagram (B.cornerAlgebra o R.tcRangeCentralLetters he hm hu)))) =
        Ψ (rangeUnd (cproj o (real R.letter W))) ≫ Ψ (centreW d (rangeUnd B.mul) (rangeUnd B.unit)
          (rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W)))) :=
      (congrArg Ψ e3).trans (hΨmul _ _)
    have e5 : Ψ (rangeUnd (cproj o (real R.letter W))) ≫ Ψ (centreW d (rangeUnd B.mul) (rangeUnd B.unit)
          (rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W)))) =
        k • (Ψ (rangeUnd (cproj o (real R.letter W))) ≫ centreW d' m η c) :=
      (congrArg (Ψ (rangeUnd (cproj o (real R.letter W))) ≫ ·) hW).trans (Linear.comp_smul _ _ _ _ _ _)
    exact e4.trans e5
  have a := finitePowerRays_centreDiagram_of_cut_reading act ω (B.cornerAlgebra o R.tcRangeCentralLetters he hm hu)
    (Ψ.comp (rangeUndL.comp (B.cornerReading o R.tcRangeCentralLetters he hm hu))) hΦ hmul finite hmA hηA hcA
    (Ψ (rangeUnd (cproj o (real R.letter W)))) hPP' hPW' k hread
  exact a

end Reading

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric
  Envelope.uniqueEntE Envelope.uniqueEntU Envelope.uniqueEntT

universe u v

section LiftPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

open scoped Notation.E Notation.XsL Record.Notation.GsL Notation.RL

/-- The one-letter object of a lift letter. -/
abbrev liftE (x : Ξ) : AAmbient (lobj X) := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))

/-- The passage of a lift detector through an object of the ambient, on the one-letter object. -/
abbrev liftPassE (y : Ξ) (U : AAmbient (lobj X)) : liftE X y ⊗ U ⟶ U ⊗ liftE X y := (XsL y).pass U

/-- The block of the passage of a lift detector is its cabled passage through the word of the block. -/
theorem ent_liftPassE (y : Ξ) (U : AAmbient (lobj X)) [Unique U.ι] :
    Envelope.ent (liftPassE real ru X hru fix hut law y U) =
      (aWordPassIso ((liftFamily real ru X hru fix hut law).letters y) (U.X default)).hom := by
  have h := route_apply (X := liftE X y ⊗ U) (Y := U ⊗ liftE X y) (Equiv.prodComm Unit U.ι)
    (fun i => (aWordPassIso ((liftFamily real ru X hru fix hut law).letters y) (U.X i.2)).hom) default
  exact h

/-- **The block of the passage of a lift detector is actual.** -/
theorem ent_liftPassE_actual (y : Ξ) (U : AAmbient (lobj X)) [Unique U.ι] :
    Envelope.ent (liftPassE real ru X hru fix hut law y U) ∈ (aWordsAct act (lobj X)).actual := by
  rw [ent_liftPassE]
  exact ALetters.word_actual _ ((liftFamily real ru X hru fix hut law).letters_actual y) _

/-- **The reading on the word of two lifts**: the block of the conjugate by the comparison with the one-word
object. -/
def liftPairRead (x₁ x₂ : Ξ) : (liftE X x₁ ⊗ liftE X x₂ ⟶ liftE X x₁ ⊗ liftE X x₂) →ₗ[ℂ]
    (((E).obj (liftPairWord X x₁ x₂)).X default ⟶ ((E).obj (liftPairWord X x₁ x₂)).X default) where
  toFun g := Envelope.ent ((liftPairCmp X x₁ x₂).inv ≫ g ≫ (liftPairCmp X x₁ x₂).hom)
  map_add' f g := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Envelope.ent_add]
  map_smul' k f := by
    simp only [Linear.smul_comp, Linear.comp_smul, Envelope.ent_smul, RingHom.id_apply]

variable {x₁ x₂ : Ξ}

/-- The reading on the word of two lifts is the block of the map conjugated by the comparison with the one-word
object. -/
theorem liftPairRead_apply (g : liftE X x₁ ⊗ liftE X x₂ ⟶ liftE X x₁ ⊗ liftE X x₂) :
    liftPairRead X x₁ x₂ g = Envelope.ent ((liftPairCmp X x₁ x₂).inv ≫ g ≫ (liftPairCmp X x₁ x₂).hom) :=
  rfl

/-- The reading on the word of two lifts is multiplicative. -/
theorem liftPairRead_mul (f g : liftE X x₁ ⊗ liftE X x₂ ⟶ liftE X x₁ ⊗ liftE X x₂) :
    liftPairRead X x₁ x₂ (f ≫ g) = liftPairRead X x₁ x₂ f ≫ liftPairRead X x₁ x₂ g := by
  rw [liftPairRead_apply, liftPairRead_apply, liftPairRead_apply, ← Envelope.ent_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The reading on the word of two lifts is injective. -/
theorem liftPairRead_injective : Function.Injective (liftPairRead X x₁ x₂) := fun f g h => by
  rw [liftPairRead_apply, liftPairRead_apply] at h
  have h' := congrArg (fun t => (liftPairCmp X x₁ x₂).hom ≫ t ≫ (liftPairCmp X x₁ x₂).inv)
    (Envelope.ent_injective h)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'

/-- The reading of a map of the one-word object conjugated into the word of two lifts is its block. -/
theorem liftPairRead_conj (g : (E).obj (liftPairWord X x₁ x₂) ⟶ (E).obj (liftPairWord X x₁ x₂)) :
    liftPairRead X x₁ x₂ ((liftPairCmp X x₁ x₂).hom ≫ g ≫ (liftPairCmp X x₁ x₂).inv) = Envelope.ent g := by
  rw [liftPairRead_apply]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The block of the comparison with the one-word object is the identity. -/
theorem ent_liftPairCmp_hom : Envelope.ent (liftPairCmp X x₁ x₂).hom = 𝟙 _ :=
  embeddingTensorIso_hom_apply _ _ _ _

/-- The block of the inverse comparison lies in the actual maps of the action. -/
theorem ent_liftPairCmp_inv_actual :
    Envelope.ent (liftPairCmp X x₁ x₂).inv ∈ (aWordsAct act (lobj X)).actual := by
  have e : Envelope.ent (liftPairCmp X x₁ x₂).inv =
      (AWords.dagger d (lobj X)).adjoint (Envelope.ent (liftPairCmp X x₁ x₂).hom) := by
    rw [← liftPairCmp_adjoint (d := d) X (x₁ := x₁) (x₂ := x₂)]
    rfl
  rw [e, ent_liftPairCmp_hom]
  exact (aWordsAct act (lobj X)).adjoint_mem ((aWordsAct act (lobj X)).id_mem _)

/-- The cabled self-crossing of the word of two lift ranges, on the tensor of the two one-letter objects. -/
abbrev liftPairCrossE (x₁ x₂ : Ξ) :
    (liftE X x₁ ⊗ liftE X x₂) ⊗ (liftE X x₁ ⊗ liftE X x₂) ⟶ (liftE X x₁ ⊗ liftE X x₂) ⊗ (liftE X x₁ ⊗ liftE X x₂) :=
  rangeUnd ((RL).tcRangeCentralLetters.crossing (.tensor (.letter x₁) (.letter x₂))
    (SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂))))

/-- **The cabled self-crossing of the word of two lift ranges** is the cable of the passages of the two lift
detectors. -/
theorem liftPairCrossE_eq : liftPairCrossE real ru X hru fix hut law symm x₁ x₂ =
    (α_ (liftE X x₁) (liftE X x₂) (liftE X x₁ ⊗ liftE X x₂)).hom ≫
      (liftE X x₁ ◁ liftPassE real ru X hru fix hut law x₂ (liftE X x₁ ⊗ liftE X x₂)) ≫
      (α_ (liftE X x₁) (liftE X x₁ ⊗ liftE X x₂) (liftE X x₂)).inv ≫
      (liftPassE real ru X hru fix hut law x₁ (liftE X x₁ ⊗ liftE X x₂) ▷ liftE X x₂) ≫
      (α_ (liftE X x₁ ⊗ liftE X x₂) (liftE X x₁) (liftE X x₂)).hom := by
  have h1 := (RL).und_crossing (.tensor (.letter x₁) (.letter x₂))
    (SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)))
  have hp : ((RL).projW (.tensor (.letter x₁) (.letter x₂)) ⊗ₘ
      rangeUnd (𝟙 (SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂))))) = 𝟙 _ := by
    change ((𝟙 (liftE X x₁) ⊗ₘ 𝟙 (liftE X x₂)) ⊗ₘ (𝟙 (liftE X x₁) ⊗ₘ 𝟙 (liftE X x₂))) = 𝟙 _
    simp only [MonoidalCategory.id_tensorHom_id]
  rw [hp, Category.id_comp] at h1
  exact h1

/-- **The block of the conjugated self-crossing of the word of two lift ranges is actual.** -/
theorem ent_liftPairCross_actual :
    Envelope.ent (((liftPairCmp X x₁ x₂).inv ⊗ₘ (liftPairCmp X x₁ x₂).inv) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
      ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom)) ∈ (aWordsAct act (lobj X)).actual := by
  rw [liftPairCrossE_eq]
  simp only [Envelope.ent_comp, Envelope.ent_tensorHom, ent_liftPairCmp_hom,
    Envelope.ent_associator_hom, Envelope.ent_associator_inv, Envelope.ent_whiskerLeft,
    Envelope.ent_whiskerRight]
  have hi := ent_liftPairCmp_inv_actual X (act := act) (x₁ := x₁) (x₂ := x₂)
  have h2 := ent_liftPassE_actual real ru X hru fix hut law (act := act) x₂ (liftE X x₁ ⊗ liftE X x₂)
  have h1 := ent_liftPassE_actual real ru X hru fix hut law (act := act) x₁ (liftE X x₁ ⊗ liftE X x₂)
  exact (aWordsAct act (lobj X)).comp_mem (actual_tensorHom _ hi hi) ((aWordsAct act (lobj X)).comp_mem
    ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).associator_mem _ _ _)
      ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerLeft_mem _ h2)
        ((aWordsAct act (lobj X)).comp_mem (ActualClass.associator_inv_mem (act := aWordsAct act (lobj X)) _ _ _)
          ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerRight_mem _ h1)
            ((aWordsAct act (lobj X)).associator_mem _ _ _)))))
    (actual_tensorHom _ ((aWordsAct act (lobj X)).id_mem _) ((aWordsAct act (lobj X)).id_mem _)))

/-- **The diagram `G` of the compression of an algebra on two lift ranges to a simple-unit corner of `Tc` has finitely
many power rays** (Lemma 15.17): with nonzero scales of the product and the unit, the reading on the word of the two
lifts carries the diagram of Lemma 15.17 of its structure maps to a nonzero multiple of the diagram of Lemma 15.17 of
the unscaled
product, the unscaled unit and the block of the cabled self-crossing, all actual. -/
theorem liftPairRange_cornerAlgebra_hG {B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))}
    (L : LiftPairLaws X B) (ha : L.a ≠ 0) (hb : L.b ≠ 0) (finite : ActualFiniteRays act)
    (rows : ∀ T : AAmbient (lobj X), (aAmbientDagger d (lobj X)).toComplexDagger.RowState T)
    (fin : ∀ T T' : AAmbient (lobj X), FiniteDimensional ℂ (T ⟶ T'))
    (Q : CentralDuals (RL).tcRangeCentralLetters)
    {o : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL))}
    [Fact (UnitProj (tcDagger (XsL) (GsL)) o)] (ho : SimpleUnit (tcDagger (XsL) (GsL)) o)
    (ω : UnitarySuperFibre (CentralRanges (detectorPairSetup (RL) rows fin Q ho).Z)
      (DaggerKaroubi.monoidalDagger (centralDagger (detectorPairSetup (RL) rows fin Q ho).Z)))
    (he : IsCentral (RL).tcRangeCentralLetters (liftPairRange real ru hru fix hut law symm L).e)
    (hm : IsCentral (RL).tcRangeCentralLetters
      (U := .tensor (.tensor (.letter x₁) (.letter x₂)) (.tensor (.letter x₁) (.letter x₂)))
      (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).mul)
    (hu : IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂))
      (liftPairRange real ru hru fix hut law symm L).unit) :
    FinitePowerRays (ω.map (centreDiagram ((liftPairRange real ru hru fix hut law symm L).cornerAlgebra o
      (RL).tcRangeCentralLetters he hm hu))) := by
  have hV := liftPairCmp_adjoint (d := d) X (x₁ := x₁) (x₂ := x₂)
  have hw : (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).symm.hom = (liftPairCmp X x₁ x₂).symm.inv := by
    rw [Iso.symm_hom, Iso.symm_inv, ← hV, (aAmbientDagger d (lobj X)).adjoint_adjoint]
  have e1 : rangeUnd (liftPairRange real ru hru fix hut law symm L).mul =
      ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv) ≫
        (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul ≫
          (liftPairCmp X x₁ x₂).symm.hom := by
    change ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom) ≫
      (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul ≫
        (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom = _
    rw [hV]
    rfl
  have e2 : rangeUnd (liftPairRange real ru hru fix hut law symm L).unit =
      (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).unit ≫
        (liftPairCmp X x₁ x₂).symm.hom := by
    change (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).unit ≫
      (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom = _
    rw [hV]
    rfl
  have e3 : liftPairCrossE real ru X hru fix hut law symm x₁ x₂ =
      ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv) ≫
        (((liftPairCmp X x₁ x₂).symm.hom ⊗ₘ (liftPairCmp X x₁ x₂).symm.hom) ≫
          liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
            ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv)) ≫
        ((liftPairCmp X x₁ x₂).symm.hom ⊗ₘ (liftPairCmp X x₁ x₂).symm.hom) := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  have q := centreW_conj (d := aAmbientDagger d (lobj X)) (liftPairCmp X x₁ x₂).symm hw
    (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul
    (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).unit
    (((liftPairCmp X x₁ x₂).symm.hom ⊗ₘ (liftPairCmp X x₁ x₂).symm.hom) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv))
  rw [← e1, ← e2, ← e3] at q
  have hR := (congrArg (liftPairRead X x₁ x₂) q).trans (liftPairRead_conj X _)
  have hE := Envelope.ent_centreW (d := AWords.dagger d (lobj X))
    (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul
    (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).unit
    (((liftPairCmp X x₁ x₂).symm.hom ⊗ₘ (liftPairCmp X x₁ x₂).symm.hom) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv))
  have hM : Envelope.ent (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul =
      L.a • (InducedCategory.homMk L.m₀ : ((E).obj (liftPairWord X x₁ x₂) ⊗ (E).obj (liftPairWord X x₁ x₂)).X default ⟶
        ((E).obj (liftPairWord X x₁ x₂)).X default) :=
    InducedCategory.hom_ext L.hmul
  have hU : Envelope.ent (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).unit =
      L.b • (InducedCategory.homMk L.u₀ : (𝟙_ (AAmbient (lobj X))).X default ⟶
        ((E).obj (liftPairWord X x₁ x₂)).X default) :=
    InducedCategory.hom_ext L.hunit
  rw [hM, hU] at hE
  have hS := centreW_smul_smul (d := AWords.dagger d (lobj X)) L.a L.b
    (InducedCategory.homMk L.m₀ : ((E).obj (liftPairWord X x₁ x₂) ⊗ (E).obj (liftPairWord X x₁ x₂)).X default ⟶
        ((E).obj (liftPairWord X x₁ x₂)).X default)
    (InducedCategory.homMk L.u₀ : (𝟙_ (AAmbient (lobj X))).X default ⟶
        ((E).obj (liftPairWord X x₁ x₂)).X default)
    (Envelope.ent (((liftPairCmp X x₁ x₂).symm.hom ⊗ₘ (liftPairCmp X x₁ x₂).symm.hom) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv)))
  have hk : (L.b * (starRingEnd ℂ) L.a * L.a * L.a) ^ 4 * (starRingEnd ℂ) L.a * L.a ≠ 0 := by
    have hc : (starRingEnd ℂ) L.a ≠ 0 := (map_ne_zero _).mpr ha
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) ha) ha)) hc) ha
  have hc := ent_liftPairCross_actual real ru X hru fix hut law symm (act := act) (x₁ := x₁) (x₂ := x₂)
  have a := detector_cornerAlgebra_hG_of_reading (RL) rows fin Q ho ω (liftPairRange real ru hru fix hut law symm L)
    he hm hu (aWordsAct act (lobj X)) (aWordsAct_finite (lobj X) finite) (liftPairRead X x₁ x₂)
    (liftPairRead_injective X) (liftPairRead_mul X)
    (m := (InducedCategory.homMk L.m₀ : ((E).obj (liftPairWord X x₁ x₂) ⊗ (E).obj (liftPairWord X x₁ x₂)).X default ⟶
        ((E).obj (liftPairWord X x₁ x₂)).X default))
    (η := (InducedCategory.homMk L.u₀ : (𝟙_ (AAmbient (lobj X))).X default ⟶
        ((E).obj (liftPairWord X x₁ x₂)).X default))
    (c := (Envelope.ent (((liftPairCmp X x₁ x₂).symm.hom ⊗ₘ (liftPairCmp X x₁ x₂).symm.hom) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).symm.inv ⊗ₘ (liftPairCmp X x₁ x₂).symm.inv))))
    L.ma L.ua hc hk (hR.trans (hE.trans hS))
  exact a

end LiftPair

end SymPlGH.Evaluation.Odd.Detectors.Alpha
