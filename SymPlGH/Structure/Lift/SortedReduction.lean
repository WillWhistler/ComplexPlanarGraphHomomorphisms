module

public import SymPlGH.Structure.Lift.SortedReverse
public import SymPlGH.Structure.Lift.OrdinaryReverse

/-!
# The lift reduction in both modes

Lemma 20.5 with the equivalence of the lift with the edge and the value formulas of the lift. In
sorted mode the lift at **every**
power `k` meeting `LiftPower` is lifted with transfers both ways
(`sortedLift_atPower`); with the ordinary half this proves `LiftReduction`.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.SortedLift

/-- Section 20, sorted mode, at every power meeting the test: the lift is
lifted, its entries are those of the edge on copies divided by the two
bases, and the transfers hold both ways. -/
theorem sortedLift_atPower {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k)
    (rankTest : RankTest (EdgeProblem.sorted I.F I.B).entry) :
    (I.lift k).Lifted ∧ Transfers (.sorted I.F I.B) (I.lift k) ∧
      ∀ i j, I.F.complexEmbedding ((I.liftPres k 0).block i j) =
        copyTable I.rows.A (I.rows.E k (I.copiesL k)) (I.cols.E k (I.copiesR k))
          I.rows.w I.cols.w i j :=
  ⟨I.lifted k rankTest, ⟨I.fp_of_lift k (I.powerOK_of_liftPower k hk), I.hard_of_lift k⟩, I.lift_block k⟩

/-- Lemma 20.5 mode. -/
theorem sortedLiftReduction : SortedLiftReduction := by
  intro l r F B inhabited zeroFree specialized pass
  let I : SortedLift.Input l r := ⟨F, B, inhabited.1, inhabited.2, zeroFree, specialized, pass.2⟩
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  exact ⟨I.lift k, I.lifted k pass.1, I.fp_of_lift k hk, I.hard_of_lift k⟩

/-- Lemma 20.5 in both modes. -/
theorem liftReduction : LiftReduction := liftReduction_of_sorted sortedLiftReduction

end SymPlGH.Assembly
