module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerLayerSchedule
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerMixedOrderTorsionCap
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurSymmetryMatrix
/-!
# Certified physical output of one mixed-order exponent layer

For a canonical symmetric source Gram with torsion generator phases,
the fixed-field catalog supplies an input-independent cap. The paid
one-layer program then executes its complete row clock, stops at a
no-unit or empty state, and prints a canonical symmetric Gram for
the next exponent with exactly the same polarization values.

Semantic generator span and exact quadratic-sum factors at unit
steps are supplied by the separate mixed-order source invariant.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_presentedQuadraticPrimePowerMixedOrderLayerCertificate := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerMixedOrderLayerCertificate := listBitEncoding N_presentedQuadraticPrimePowerMixedOrderLayerCertificate
abbrev NLL_presentedQuadraticPrimePowerMixedOrderLayerCertificate := listBitEncoding NL_presentedQuadraticPrimePowerMixedOrderLayerCertificate
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderLayerCertificate.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerMixedOrderLayerCertificate
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderLayerCertificate.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderLayerCertificate.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerMixedOrderLayerCertificate (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderLayerCertificate.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderLayerCertificate.CappedTrace {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (Trace P)

/-- From physical Gram and phase rows, print the source-width unary
cap, initialize the ordered block list, and run one complete guarded
exponent layer. This is a standard-TM2 program on all inputs. -/
noncomputable def Presentation.quadraticMixedOrderLayerFromStateProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (phaseBound blockBound : ℕ) :
    Program (List (List ℕ) × List P.K)
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (State P) (CappedTrace P) := by
  let input := State P
  let gram : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerMixedOrderLayerCertificate :=
    projectFirst NLL_presentedQuadraticPrimePowerMixedOrderLayerCertificate (EL P)
  let cap : Program _ ℕ input unaryNatBitEncoding :=
    (P.quadraticAutomaticBlockTraceCapProgram
      p a phaseBound blockBound).comp gram
  let values : Program _ (List P.K) input (EL P) :=
    constant input (EL P) []
  let trace : Program _
      ((List (List ℕ) × List P.K) × List P.K)
      input (Trace P) :=
    (Program.identity input).fanout values
  exact (P.quadraticMixedOrderLayerProgram
    p a hp ha root).comp (cap.fanout trace)

/-- The layer program computes the layers from a state. -/
@[simp] theorem Presentation.quadraticMixedOrderLayerFromStateProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (phaseBound blockBound : ℕ)
    (gram : List (List ℕ)) (phases : List P.K) :
    (P.quadraticMixedOrderLayerFromStateProgram
      p a hp ha root phaseBound blockBound).run
        (gram, phases) =
      (P.quadraticMixedOrderLayerProgram
        p a hp ha root).run
          (P.quadraticAutomaticBlockTraceCap
            p a gram.length phaseBound blockBound,
            ((gram, phases), [])) := by
  change
    (P.quadraticMixedOrderLayerProgram
      p a hp ha root).run
        ((P.quadraticAutomaticBlockTraceCapProgram
          p a phaseBound blockBound).run gram,
          ((gram, phases), [])) = _
  rw [P.quadraticAutomaticBlockTraceCapProgram_run]

end SymPlGH.Statement
