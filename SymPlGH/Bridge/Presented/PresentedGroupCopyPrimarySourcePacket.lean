module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithDescendedPrimaryData
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimarySourceStateSeed
public import SymPlGH.Bridge.Presented.PresentedGroupCopyPrimaryNumericPacketProgram

/-!
# Official descended phase to physical primary source state

The source-paid Smith phase table and a descended radical quotient
provide the exact input state for each fixed prime-power block
evaluator. The physical numeric Gram and field phase rows are the
ones printed by the official primary packet program.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]

/-- A descended phase on an arbitrary Smith kernel supplies the
physical prime-power source state without replacing its printed
generator order. -/
theorem Presentation.exists_primary_source_state_of_subgroup_table
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X)
    (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (qbar : L ⧸ hphase.radical → Circle)
    (hbarzero : qbar 0 = 1)
    (hbarleft : ∀ x y z,
      groupPolar qbar (x + y) z =
        groupPolar qbar x z * groupPolar qbar y z)
    (hbarright : ∀ x y z,
      groupPolar qbar x (y + z) =
        groupPolar qbar x y * groupPolar qbar x z)
    (hdesc : ∀ x : L,
      qbar ((QuotientAddGroup.mk' hphase.radical) x) =
        groupCopyCirclePhase hphase.norm_one x)
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (root : P.K) (hroot : IsPrimitiveRoot root e)
    (width : ℕ)
    (word : (Fin width → ZMod e) →+ L)
    (hsurj : Function.Surjective word)
    (p : e.primeFactors)
    (hdetect : ∀ v :
      AddCommGroup.primaryComponent
        (L ⧸ hphase.radical) p.val,
        (∀ w : AddCommGroup.primaryComponent
          (L ⧸ hphase.radical) p.val,
          groupPolar qbar v.val w.val = 1) → v = 0)
    (q : Fin width → P.K)
    (b : Fin width → Fin width → P.K)
    (hq : ∀ i,
      embedding (q i) =
        phase (word (groupCopyCyclicUnit e width i)))
    (hb : ∀ i j,
      embedding (b i j) =
        groupCopyPolarization L phase
          (word (groupCopyCyclicUnit e width i))
          (word (groupCopyCyclicUnit e width j))) :
    let B := AddCommGroup.primaryComponent
      (L ⧸ hphase.radical) p.val
    let phasePrimary : B → ℂ := fun x => (qbar x.val : ℂ)
    let scalar := fixedExponentPrimaryProjectionScalar
      e he p
    let projectedPhases :=
      (P.primaryScalarPhaseFromTableProgram scalar).run
        (List.ofFn q, List.ofFn fun i => List.ofFn (b i))
    ∃ numeric : List (List ℕ),
      ∃ state : PrimePowerSourceState P embedding p.val
          (e.factorization p.val) width phasePrimary,
        (P.primaryScalarNumericTableProgram scalar
          (p.val ^ e.factorization p.val)
          (root ^ (e / (p.val ^ e.factorization p.val)))).run
            (List.ofFn q,
              List.ofFn fun i => List.ofFn (b i)) =
          (projectedPhases, some numeric) ∧
        state.rows = numeric ∧
        state.phases = projectedPhases ∧
        state.root =
          root ^ (e / (p.val ^ e.factorization p.val)) := by
  have hphaseTop :=
    SymPlGH.Bridge.GroupCopyQuadraticPhase.as_top
      hphase
  have hdescTop : ∀ x : L,
      qbar ((QuotientAddGroup.mk' hphase.radical) x) =
        groupCopyCirclePhase hphaseTop.norm_one
          ⟨x, trivial⟩ := by
    intro x
    calc
      qbar ((QuotientAddGroup.mk' hphase.radical) x) =
          groupCopyCirclePhase hphase.norm_one x := hdesc x
      _ = groupCopyCirclePhase hphaseTop.norm_one
          ⟨x, trivial⟩ :=
        (SymPlGH.Bridge.GroupCopyQuadraticPhase.asTop_circle_eq
          hphase x).symm
  have hbTop : ∀ i j,
      embedding (b i j) =
        groupCopyPolarization
          (⊤ : AddSubgroup L)
          (fun x => phase x.val)
          ⟨word (groupCopyCyclicUnit e width i), trivial⟩
          ⟨word (groupCopyCyclicUnit e width j), trivial⟩ := by
    intro i j
    exact hb i j
  exact Presentation.exists_primary_source_state_of_descended_table
    P phase hphaseTop hphase.radical qbar hbarzero
    hbarleft hbarright hdescTop embedding e he
    root hroot width word hsurj p hdetect q b hq hbTop

end SymPlGH.Bridge.FiniteNetworkCyclicSmith

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Statement
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
variable {G : Type*} [AddCommGroup G] [Fintype G]

end SymPlGH.Bridge
