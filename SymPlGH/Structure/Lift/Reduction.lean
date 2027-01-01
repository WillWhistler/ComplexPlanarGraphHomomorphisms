module

public import SymPlGH.Structure.Fields
public import SymPlGH.Structure.Lift.OrdinaryLift
public import SymPlGH.Structure.Lift.PowerExists

/-!
# The lift reduction from its two remaining directions

See Lemma 20.5. In ordinary mode the lift `OrdinaryLift.Input.lift` is
built and proved lifted, and polynomial time descends from it (by the value formulas of the lift).
`LiftReduction` follows from the reverse payment, the equivalence of the lift with the edge, in
ordinary mode and the sorted lift.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

/-- Lemma 20.5, ordinary mode: hardness of the lift gives hardness of the
edge (summing the copy index once per vertex, with the endpoint corrections
of the normalization by squared norms). -/
def OrdinaryLiftReverse : Prop :=
  ∀ {q : ℕ} (I : OrdinaryLift.Input q), IsTuringHard I.lift → IsTuringHard I.P

/-- Section 20, sorted mode. -/
def SortedLiftReduction : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    (EdgeProblem.sorted F B).Inhabited → (EdgeProblem.sorted F B).ZeroFree →
    (EdgeProblem.sorted F B).Specialized → (EdgeProblem.sorted F B).M1Pass →
    ∃ D : EdgeProblem, D.Lifted ∧ Transfers (.sorted F B) D

/-- Lemma 20.5 in both modes. -/
theorem liftReduction_of (ordinaryReverse : OrdinaryLiftReverse)
    (sorted : SortedLiftReduction) : LiftReduction
  | .ordinary P, ⟨positive, _⟩, zeroFree, specialized, pass =>
      let k := Classical.choose (exists_liftPower (EdgeProblem.ordinary P).entry positive positive
        zeroFree specialized)
      let I : OrdinaryLift.Input _ := ⟨P, positive, zeroFree, specialized, pass.2, k,
        Classical.choose_spec (exists_liftPower (EdgeProblem.ordinary P).entry positive positive
          zeroFree specialized)⟩
      ⟨.ordinary I.lift, I.lifted pass.1, I.fp_of_lift, ordinaryReverse I⟩
  | .sorted F B, inhabited, zeroFree, specialized, pass =>
      sorted F B inhabited zeroFree specialized pass

end SymPlGH.Assembly

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

/-- The hypotheses of the ordinary lift from those of Lemmas 20.4 and 20.5: a zero-free
purified symmetric block on a nonempty set of colours that satisfies the profile law on both
sides, with a power of Section 20 chosen. -/
noncomputable def ofProfileLaws {q : ℕ} (P : Presentation q) (positive : 0 < q)
    (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
    (specialized : (EdgeProblem.ordinary P).Specialized)
    (laws : (EdgeProblem.ordinary P).ProfileLaws) : Input q :=
  ⟨P, positive, zeroFree, specialized, laws,
    Classical.choose (exists_liftPower (EdgeProblem.ordinary P).entry positive positive zeroFree
      specialized),
    Classical.choose_spec (exists_liftPower (EdgeProblem.ordinary P).entry positive positive
      zeroFree specialized)⟩

/-- The block of `ofProfileLaws P …` is `P`. -/
@[simp] theorem ofProfileLaws_P {q : ℕ} (P : Presentation q) (positive : 0 < q)
    (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
    (specialized : (EdgeProblem.ordinary P).Specialized)
    (laws : (EdgeProblem.ordinary P).ProfileLaws) :
    (ofProfileLaws P positive zeroFree specialized laws).P = P := rfl

end SymPlGH.Structure.OrdinaryLift.Input
