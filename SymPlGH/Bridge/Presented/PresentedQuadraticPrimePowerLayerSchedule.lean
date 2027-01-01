module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerRawSelectedProvenance

/-!
# Fixed-depth mixed-order prime-power layer schedule

One layer runs the source-row guarded pivot clock, then divides the
remaining Gram by the fixed prime. Its next root is the fixed field
element `root^p`; the phase row and ordered block values retain their
physical order. Since the exponent is fixed by the source group,
recursion over it compiles to a finite composition of standard-TM2
programs, with a single carried unary cap.

Exactness of the whole schedule requires the semantic mixed-order
state invariant and an adequate source-derived cap. The physical
composition and its unconditional polynomial-time program are here.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerLayerSchedule := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerLayerSchedule := listBitEncoding N_presentedQuadraticPrimePowerLayerSchedule
abbrev NLL_presentedQuadraticPrimePowerLayerSchedule := listBitEncoding NL_presentedQuadraticPrimePowerLayerSchedule
noncomputable abbrev PresentedQuadraticPrimePowerLayerSchedule.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerLayerSchedule
noncomputable abbrev PresentedQuadraticPrimePowerLayerSchedule.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerLayerSchedule.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerLayerSchedule (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerLayerSchedule.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerLayerSchedule.CappedTrace {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (Trace P)

/-- One paid exponent layer: run up to one unit pivot per initial
row, then physically divide every surviving Gram cell by `p`.
The phase row and block-value list are retained exactly. -/
noncomputable def Presentation.quadraticMixedOrderLayerProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (CappedTrace P) (CappedTrace P) := by
  let input := CappedTrace P
  let folded : Program _ _ input input :=
    P.quadraticGuardedBlockTraceCappedFoldProgram
      p a hp ha root
  let cap : Program _ ℕ input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding (Trace P)).comp
      folded
  let trace : Program _ _ input (Trace P) :=
    (projectSecond unaryNatBitEncoding (Trace P)).comp
      folded
  let state : Program _ _ input (State P) :=
    (projectFirst (State P) (EL P)).comp trace
  let rows : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerLayerSchedule :=
    (projectFirst NLL_presentedQuadraticPrimePowerLayerSchedule (EL P)).comp state
  let phases : Program _ (List P.K) input (EL P) :=
    (projectSecond NLL_presentedQuadraticPrimePowerLayerSchedule (EL P)).comp state
  let values : Program _ (List P.K) input (EL P) :=
    (projectSecond (State P) (EL P)).comp trace
  let lowerRows : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerLayerSchedule :=
    (primePowerGramLevelDropProgram p).comp rows
  exact cap.fanout ((lowerRows.fanout phases).fanout values)

/-- One mixed order layer runs the guarded capped block trace fold and then drops the level of the
    resulting Gram rows. -/
@[simp] theorem Presentation.quadraticMixedOrderLayerProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (input : ℕ ×
      ((List (List ℕ) × List P.K) × List P.K)) :
    (P.quadraticMixedOrderLayerProgram
      p a hp ha root).run input =
      let folded :=
        (P.quadraticGuardedBlockTraceCappedFoldProgram
          p a hp ha root).run input
      (folded.1,
        (((primePowerGramLevelDropProgram p).run
            folded.2.1.1,
          folded.2.1.2),
          folded.2.2)) := by
  rfl

/-- Unroll all exponent layers of a fixed source prime power.
Every recursive call decreases the construction-time exponent;
no instance-varying factorization or runtime recursion is used. -/
noncomputable def Presentation.quadraticMixedOrderAllLayersProgram
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) :
    (a : ℕ) → P.K →
      Program
        (ℕ × ((List (List ℕ) × List P.K) × List P.K))
        (ℕ × ((List (List ℕ) × List P.K) × List P.K))
        (CappedTrace P) (CappedTrace P)
  | 0, _ => Program.identity (CappedTrace P)
  | a + 1, root =>
      (P.quadraticMixedOrderAllLayersProgram
        p hp a (root ^ p)).comp
          (P.quadraticMixedOrderLayerProgram
            p (a + 1) hp (Nat.zero_lt_succ a) root)

/-- With no layers the schedule leaves the input unchanged. -/
@[simp] theorem Presentation.quadraticMixedOrderAllLayersProgram_zero
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) (root : P.K)
    (input : ℕ ×
      ((List (List ℕ) × List P.K) × List P.K)) :
    (P.quadraticMixedOrderAllLayersProgram
      p hp 0 root).run input = input := rfl

/-- One more layer runs the remaining layers after the first. -/
@[simp] theorem Presentation.quadraticMixedOrderAllLayersProgram_succ
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) (a : ℕ)
    (root : P.K)
    (input : ℕ ×
      ((List (List ℕ) × List P.K) × List P.K)) :
    (P.quadraticMixedOrderAllLayersProgram
      p hp (a + 1) root).run input =
      (P.quadraticMixedOrderAllLayersProgram
        p hp a (root ^ p)).run
        ((P.quadraticMixedOrderLayerProgram
          p (a + 1) hp (Nat.zero_lt_succ a)
          root).run input) := rfl

end SymPlGH.Statement
