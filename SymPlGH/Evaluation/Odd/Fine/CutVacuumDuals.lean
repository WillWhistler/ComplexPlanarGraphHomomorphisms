module

public import SymPlGH.Evaluation.Odd.Fine.CutCrossingRanges
public import SymPlGH.Decision.Spaces.Pair.RangeDuals

/-!
# The vacuum ranges of a cut are self-dual (Lemma 15.16)

Lemma 15.17 (the total-zero words of the two position groups in the symmetric
family, which has a simple unit and positive conjugates), Lemma 43.6
(the pair criterion asks for conjugates of the central letters with central cups and caps), Section 44
(the conjugate passages and their cups and caps are the restricted genuine mates, and each vacuum range is
self-dual by its Frobenius pairing), Lemma 15.16 (the vacuum reader is
symmetric under the cup).

The cup of the Frobenius pairing of a strand, `η m^†` (`CutCrossings.strandCup`), is natural for both
detectors (their naturality for the product and the unit), the vacuum projection is its own mate under it
(`VacuumStrand.cupVacuum`), its snake equations with the adjoint cup as cap are those of the Frobenius
pairing, and it passes every object through the cabled passage of its own strand (the unit flip and the
product law in the passing slot). Cut by the vacuum projections, these cups and caps are central duals of
the vacuum ranges (`CutCrossings.vacuumDuals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.CompactOpening SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K)

/-- The product of a strand, on the object of its detector. -/
abbrev dmul (p : Bool) : (Cr.Xs p).obj ⊗ (Cr.Xs p).obj ⟶ (Cr.Xs p).obj := (K.strand p).A.mul

/-- The unit of a strand, on the object of its detector. -/
abbrev dunit (p : Bool) : 𝟙_ C ⟶ (Cr.Xs p).obj := (K.strand p).A.unit

/-- The cup `η m^†` of the Frobenius pairing of a strand. -/
def strandCup (p : Bool) : 𝟙_ C ⟶ (Cr.Xs p).obj ⊗ (Cr.Xs p).obj := Cr.dunit p ≫ D.adjoint (Cr.dmul p)

/-- The adjoint strand cup is the multiplication followed by the adjoint unit. -/
theorem adjoint_strandCup (p : Bool) : D.adjoint (Cr.strandCup p) = Cr.dmul p ≫ D.adjoint (Cr.dunit p) := by
  rw [strandCup, D.adjoint_comp, D.adjoint_adjoint]

/-- **The snake equation of the strand cup with its adjoint as cap** (the Frobenius pairing). -/
theorem strandCup_zig (p : Bool) :
    (Cr.Xs p).obj ◁ Cr.strandCup p ≫ (α_ _ _ _).inv ≫ D.adjoint (Cr.strandCup p) ▷ (Cr.Xs p).obj =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [Cr.adjoint_strandCup]
  exact (frobeniusPairing (K.strand p).A).coevaluation_evaluation'

/-- **The second snake equation of the strand cup** (the Frobenius pairing). -/
theorem strandCup_zag (p : Bool) :
    Cr.strandCup p ▷ (Cr.Xs p).obj ≫ (α_ _ _ _).hom ≫ (Cr.Xs p).obj ◁ D.adjoint (Cr.strandCup p) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [Cr.adjoint_strandCup]
  exact (frobeniusPairing (K.strand p).A).evaluation_coevaluation'

/-- **The vacuum projection is its own mate under the strand cup** (Lemma 15.16). -/
theorem strandCup_proj (p : Bool) :
    Cr.strandCup p ≫ Cr.detectorRanges.proj p ▷ (Cr.Xs p).obj =
      Cr.strandCup p ≫ (Cr.Xs p).obj ◁ Cr.detectorRanges.proj p :=
  (K.strand p).cupVacuum

/-- **The strand cup is natural for both detectors** (Section 44). -/
theorem strandCup_natural (p p' : Bool) : (Cr.Xs p').Natural (Cr.strandCup p) :=
  DetectorPassage.natural_comp (Cr.natUnit p' p) (DetectorPassage.natural_adjoint (Cr.natMul p' p))

/-- The coproduct of a strand passes `T` as the cable of its two outputs (the adjoint form of the product
law in the passing slot). -/
theorem comul_pass (p : Bool) (T : C) :
    D.adjoint (Cr.dmul p) ▷ T ≫ DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T =
      (Cr.Xs p).pass T ≫ T ◁ D.adjoint (Cr.dmul p) := by
  have h : Cr.dmul p ▷ T ≫ (Cr.Xs p).pass T =
      DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T ≫ T ◁ Cr.dmul p := Cr.flipMul p T
  have ha := congrArg D.adjoint h
  simp only [D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft] at ha
  calc D.adjoint (Cr.dmul p) ▷ T ≫ DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T
      = ((Cr.Xs p).pass T ≫ D.adjoint ((Cr.Xs p).pass T)) ≫ D.adjoint (Cr.dmul p) ▷ T ≫
          DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T := by
        rw [(Cr.Xs p).unitary' T, Category.id_comp]
    _ = (Cr.Xs p).pass T ≫ (D.adjoint ((Cr.Xs p).pass T) ≫ D.adjoint (Cr.dmul p) ▷ T) ≫
          DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T := by
        simp only [Category.assoc]
    _ = (Cr.Xs p).pass T ≫ T ◁ D.adjoint (Cr.dmul p) := by
        rw [ha, Category.assoc, DetectorPassage.cablePass_unitary, Category.comp_id]

/-- The unit of a strand passes every object literally (the unit flip, Lemma 15.16). -/
theorem unit_pass (p : Bool) (T : C) :
    Cr.dunit p ▷ T ≫ (Cr.Xs p).pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ Cr.dunit p := by
  have hu : (λ_ T).inv ≫ Cr.dunit p ▷ T ≫ (Cr.Xs p).pass T = (ρ_ T).inv ≫ T ◁ Cr.dunit p :=
    Cr.flipUnit p T
  rw [← hu, Iso.hom_inv_id_assoc]

/-- **The strand cup passes every object literally** through the cabled passage of its strand (the unit
flip and the product law of the passing slot, Lemma 15.16). -/
theorem strandCup_pass (p : Bool) (T : C) :
    Cr.strandCup p ▷ T ≫ DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ Cr.strandCup p := by
  rw [strandCup, comp_whiskerRight, Category.assoc, Cr.comul_pass, ← Category.assoc, Cr.unit_pass,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- The ambient duality of the strands: the strand cups and their adjoints. -/
def strandDuals : Cr.detectorRanges.AmbientDuals id :=
  DetectorRanges.AmbientDuals.ofDagger Cr.strandCup (fun p p' => Cr.strandCup_natural p p')
    (fun p => Cr.strandCup_proj p) (fun p => Cr.strandCup_zig p) (fun p => Cr.strandCup_zag p)
    (fun p T => Cr.strandCup_pass p T)

/-- **The vacuum ranges of a cut are self-dual central letters** (Lemma 15.17, Lemma 43.6, Section 44): the strand
cups and their adjoints, cut by the vacuum projections, are central duals of the vacuum
ranges, each its own conjugate. -/
def vacuumDuals : CentralDuals Cr.detectorRanges.tcRangeCentralLetters :=
  Cr.strandDuals.centralDuals

end VacuumCrossings

namespace CutCrossings

variable {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossings K)

/-- The cup `η m^†` of the Frobenius pairing of a strand. -/
abbrev strandCup (p : Bool) : 𝟙_ C ⟶ (Cr.Xs p).obj ⊗ (Cr.Xs p).obj := Cr.toVacuum.strandCup p

/-- **The strand cup is natural for both detectors** (Section 44). -/
theorem strandCup_natural (p p' : Bool) : (Cr.Xs p').Natural (Cr.strandCup p) :=
  Cr.toVacuum.strandCup_natural p p'

end CutCrossings

end SymPlGH.Evaluation.Odd.Fine
