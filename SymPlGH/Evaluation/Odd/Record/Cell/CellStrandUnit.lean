module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandWire
public import SymPlGH.Evaluation.Odd.Fine.HostCableLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit of a vacuum passes the strand of its lift through every word (Section 15)

Section 15 (the realized units pass the letters of the lifts), Lemma 15.16 (the vacua of the lifts with their units).

The unit of the vacuum algebra of a lift passes the strand of the lift literally through every letter
(`LiftVacuum.flipUnit`), hence through every word (`LiftVacuum.flipUnit_word`), and so the strand passes the unit
beside a word as the unitors (`DetectorPassage.UnitFlip.pass_eq`). At the cell this holds for the two vacuum lifts
(`RNatCell.cellStrand_unitFlip`, `RNatCell.cellStrand_unit_pass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : SymPlGH.MonoidalDagger C}

/-- **A point passing `T` literally is passed by the detector as the unitors.** -/
theorem DetectorPassage.UnitFlip.pass_eq {X : DetectorPassage d} {e : 𝟙_ C ⟶ X.obj} {T : C} (h : X.UnitFlip e T) :
    (e ▷ T) ≫ X.pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ e) := by
  have h' := congrArg ((λ_ T).hom ≫ ·) h
  simpa only [Iso.hom_inv_id_assoc] using h'

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The unit of the vacuum algebra passes the strand of its lift through every word** (Section 15). -/
theorem LiftVacuum.flipUnit_word {x : Ξ} (V : LiftVacuum X x) :
    ∀ T : AWords (lobj X), (liftStrand real ru X hru fix hut law x).UnitFlip V.alg.unit T
  | .of l => V.flipUnit real ru hru fix hut law l
  | .unit => DetectorPassage.unitFlip_unit _ _
  | .tensor A B => (LiftVacuum.flipUnit_word V A).tensor (LiftVacuum.flipUnit_word V B)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.StrandY_2 Notation.VacY

/-- **The unit of a vacuum passes the strand of its lift at the cell through every word.** -/
theorem cellStrand_unitFlip (x : Bool) (T : Detectors.Alpha.AWords (LObjY)) :
    (StrandY x).UnitFlip ((VacY) x).alg.unit T :=
  ((VacY) x).flipUnit_word (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract)
    (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw T

/-- **The strand of a vacuum lift of the cell passes the unit of its vacuum beside a word as the unitors.** -/
theorem cellStrand_unit_pass (x : Bool) (T : Detectors.Alpha.AWords (LObjY)) :
    (((VacY) x).alg.unit ▷ T) ≫ (StrandY x).pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ ((VacY) x).alg.unit) :=
  (cellStrand_unitFlip Y x T).pass_eq

end RNatCell

end SymPlGH.Evaluation.Odd.Record
