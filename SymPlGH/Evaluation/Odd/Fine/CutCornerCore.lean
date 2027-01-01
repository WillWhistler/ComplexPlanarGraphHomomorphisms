module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumRange

/-!
# The crossings of the vacua of a cut up to the closed arrows, and their components (Section 15)

See Section 15.

The crossings of the vacua of a cut (`VacuumCrossings`) ask that the closed arrows natural for both strands be
scalars. Where they are not, the vacuum is read on each component of these closed arrows:

* `VacuumCrossingsCore`: the passages of the two strands through every object with every law of
  `VacuumCrossings` except the scalar closed arrows and the twist laws, the twist being natural for both strands;
  `VacuumCrossings.toCore`;
* `VacuumCrossingsCore.hostCable`, `vacSelf`, `vacZ`, `vacG`, `strandCup`: the host cable, the restricted host
  cable, the centre projection, the diagram `G` and the strand cups, as for `VacuumCrossings`;
* `VacuumCrossingsCore.NaturalUnit`: the closed arrows natural for both strands;
  `VacuumCrossingsCore.Component o`: a self-adjoint idempotent closed arrow natural for both strands and minimal
  among them (`o z o` is a multiple of `o` for every natural closed arrow `z`), on which the vacua of both strands
  are nonzero and on whose corner the passages of the strands through each other are the twist and its adjoint;
* `VacuumCrossingsCore.CutCupClosures o`, `VacuumCrossingsCore.CutPowers o`: the equal closures of the strand cups
  on the arrows natural for both strands, and the finite power rays of the diagram `G`, cut by `o`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The crossings of the vacua of a cut up to the closed arrows** (Lemmas 15.16 and 15.17): the passages of the
two strands through every object with the laws of `VacuumCrossings` except the
scalar closed arrows and the two twist laws, which are asked on the corner of a component
(`VacuumCrossingsCore.Component`); the twist `τ` is natural for both strands. -/
structure VacuumCrossingsCore (K : CutVacua D) extends VacuumDetectors K where
  natTau : ∀ p, (toVacuumDetectors.X p).Natural K.τ
  natMul : ∀ p p', (toVacuumDetectors.X p).Natural (K.strand p').A.mul
  natUnit : ∀ p p', (toVacuumDetectors.X p).Natural (K.strand p').A.unit
  natProj : ∀ p p', (toVacuumDetectors.X p).Natural (K.strand p').P
  braid : ∀ p p' (T : C), (toVacuumDetectors.X p).Natural (pass p' T)
  flipUnit : ∀ p (T : C), (toVacuumDetectors.X p).UnitFlip (K.strand p).A.unit T
  flipMul : ∀ p (T : C), (toVacuumDetectors.X p).MulFlip (K.strand p).A.mul T
  flipVac : ∀ p (T : C), (toVacuumDetectors.X p).EndoFlip (K.strand p).P T
  vacuumLeft : ∀ p, ((K.strand p).P ▷ (K.strand p).A.obj) ≫
      pass p (K.strand p).A.obj ≫ pass p (K.strand p).A.obj = (K.strand p).P ▷ (K.strand p).A.obj
  vacuumRight : ∀ p, ((K.strand p).A.obj ◁ (K.strand p).P) ≫
      pass p (K.strand p).A.obj ≫ pass p (K.strand p).A.obj = (K.strand p).A.obj ◁ (K.strand p).P

variable {K : CutVacua D}

/-- The crossings of the vacua of a cut, up to the closed arrows. -/
def VacuumCrossings.toCore (Cr : VacuumCrossings K) : VacuumCrossingsCore K where
  toVacuumDetectors := Cr.toVacuumDetectors
  natTau p := by rw [← Cr.twist]; exact Cr.braid p false _
  natMul := Cr.natMul
  natUnit := Cr.natUnit
  natProj := Cr.natProj
  braid := Cr.braid
  flipUnit := Cr.flipUnit
  flipMul := Cr.flipMul
  flipVac := Cr.flipVac
  vacuumLeft := Cr.vacuumLeft
  vacuumRight := Cr.vacuumRight

namespace VacuumCrossingsCore

variable (Cr : VacuumCrossingsCore K)

/-- The detectors of the two strands. -/
abbrev Xs : Bool → DetectorPassage D := Cr.toVacuumDetectors.X

/-- **The host cable**: the passage of the host through the host, the cable of the two strands. -/
abbrev hostCable : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  DetectorPassage.cablePass (Cr.Xs true) (Cr.Xs false) K.hostObj

/-- **The self-passage of the vacuum**: the host cable restricted to the vacuum (Lemma 15.17). -/
def vacSelf : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (K.vacE ⊗ₘ K.vacE) ≫ Cr.hostCable ≫ (K.vacE ⊗ₘ K.vacE)

/-- **The centre projection of the vacuum** `Z = sepMorW m η s`. -/
def vacZ : K.hostObj ⟶ K.hostObj := sepMorW D K.vacMul K.vacUnit Cr.vacSelf

/-- **The diagram `G = Z m^* (Z ⊗ Z) m Z`** of the vacuum (Lemma 15.17). -/
def vacG : K.hostObj ⟶ K.hostObj :=
  Cr.vacZ ≫ D.adjoint K.vacMul ≫ (Cr.vacZ ⊗ₘ Cr.vacZ) ≫ K.vacMul ≫ Cr.vacZ

/-- The cup `η m^†` of the Frobenius pairing of a strand. -/
def strandCup (p : Bool) : 𝟙_ C ⟶ (Cr.Xs p).obj ⊗ (Cr.Xs p).obj :=
  (K.strand p).A.unit ≫ D.adjoint (K.strand p).A.mul

/-- **A closed arrow natural for both strands.** -/
def NaturalUnit (z : 𝟙_ C ⟶ 𝟙_ C) : Prop := ∀ p, (Cr.Xs p).Natural z

/-- **A component of the closed arrows natural for both strands** (Lemma 15.17: one common unit
component): a self-adjoint idempotent closed arrow natural for both strands, minimal among them, on which the
vacua of both strands are nonzero, and on whose corner the passage of the second strand through the first is the
twist `τ` and the passage of the first through the second its adjoint (Lemma 15.16: on matching corners the
neutral crossing through a fine probe is the native one). -/
structure Component (o : 𝟙_ C ⟶ 𝟙_ C) : Prop where
  proj : UnitProj D o
  natural : Cr.NaturalUnit o
  minimal : ∀ z, Cr.NaturalUnit z → ∃ c : ℂ, o ≫ z ≫ o = c • o
  vac_ne : ∀ p, lact o (K.strand p).A.obj ≫ (K.strand p).P ≠ 0
  twist : lact o ((K.strand false).A.obj ⊗ (K.strand true).A.obj) ≫ Cr.pass false (K.strand true).A.obj =
    lact o ((K.strand false).A.obj ⊗ (K.strand true).A.obj) ≫ K.τ
  twistBack : lact o ((K.strand true).A.obj ⊗ (K.strand false).A.obj) ≫ Cr.pass true (K.strand false).A.obj =
    lact o ((K.strand true).A.obj ⊗ (K.strand false).A.obj) ≫ D.adjoint K.τ

/-- **The equal closures of the strand cups, cut by `o`** (the proof of Lemma 15.17: the two positive closures
agree): for every arrow of a strand natural for both detectors, the closures on the two legs of the strand cup
have equal cuts by `o`. -/
def CutCupClosures (o : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
  ∀ (p : Bool) (f : (Cr.Xs p).obj ⟶ (Cr.Xs p).obj), (∀ p', (Cr.Xs p').Natural f) →
    o ≫ (Cr.strandCup p ≫ ((Cr.Xs p).obj ◁ f) ≫ D.adjoint (Cr.strandCup p)) =
      o ≫ (Cr.strandCup p ≫ (f ▷ (Cr.Xs p).obj) ≫ D.adjoint (Cr.strandCup p))

/-- **The finite power rays of the diagram `G`, cut by `o`** (Lemma 15.17: its serial powers are actual at one
boundary). -/
def CutPowers (o : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
  (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (lact o K.hostObj ≫ Cr.vacG) ^ (n + 1)).asHom).Finite

end VacuumCrossingsCore

namespace VacuumCrossings

variable (Cr : VacuumCrossings K)

end VacuumCrossings

end SymPlGH.Evaluation.Odd.Fine
