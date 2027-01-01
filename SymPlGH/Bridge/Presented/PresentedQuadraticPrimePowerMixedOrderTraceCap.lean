module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerNoUnitSemanticDescent
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerRawSelectedProvenance
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticBlockTraceCap

/-!
# A checked cap for the mixed-order guarded trace

The guarded trace may stop at a no-unit Gram rather than at an empty
one. Its physical state still has a canonical square and aligned
phase row, its width never increases, and it appends at most one
block value per clock marker. Thus the explicit quadratic
cap applies whenever the source supplies uniform bounds for field
phase entries and constant-size block values.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderTraceCap.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerMixedOrderTraceCap
abbrev N_presentedQuadraticPrimePowerMixedOrderTraceCap := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerMixedOrderTraceCap := listBitEncoding N_presentedQuadraticPrimePowerMixedOrderTraceCap
abbrev NLL_presentedQuadraticPrimePowerMixedOrderTraceCap := listBitEncoding NL_presentedQuadraticPrimePowerMixedOrderTraceCap
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderTraceCap.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderTraceCap.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerMixedOrderTraceCap (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderTraceCap.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)

/-- One guarded tick appends at most one field block value. -/
theorem Presentation.quadraticGuardedBlockTraceTick_values_length_le
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K) (tick : Unit) :
    ((P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run ((state, values), tick)).2.length ≤
      values.length + 1 := by
  rw [P.quadraticGuardedBlockTraceTickProgram_run]
  split_ifs
  · simp
  · exact P.quadraticAutomaticBlockTraceTickProgram_values_length_le
      p a hp ha root state values tick

/-- Canonical shape, input width, and value-count bounds hold for
every prefix of the guarded source-row clock. -/
theorem Presentation.quadraticGuardedBlockTracePrefix_bounds
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid p a state)
    (consumed : List Unit) :
    let current := stateAfter
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
      (state, values) consumed
    P.PrimePowerMixedOrderShapeValid p a current.1 ∧
      current.1.1.length ≤ state.1.length ∧
      current.2.length ≤ values.length + consumed.length := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa [stateAfter] using
        And.intro hvalid
          (And.intro (Nat.le_refl state.1.length)
            (Nat.le_add_right values.length 0))
  | append_singleton prior tick ih =>
      cases tick
      let current := stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        (state, values) prior
      let next := (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run (current, ())
      have hnextValid :
          P.PrimePowerMixedOrderShapeValid p a next.1 :=
        P.quadraticGuardedBlockTraceTick_shape
          p a hp ha root current.1 current.2 ih.1
      have hnextWidth :
          next.1.1.length ≤ current.1.1.length := by
        by_cases hguard :
            (primePowerRawSelectedDivisibleProgram p a).run
              current.1.1 = true
        · have hnoUnit :=
            (primePowerRawSelectedDivisibleProgram_true_iff
              p a hp ha current.1.1).1 hguard
          have hfixed : next = current := by
            simpa only [next, Prod.mk.eta] using
              (P.quadraticGuardedBlockTraceTickProgram_noUnit
                p a hp ha root current.1 current.2 () hnoUnit)
          rw [hfixed]
        · have hfalse :
              (primePowerRawSelectedDivisibleProgram p a).run
                current.1.1 = false := by
            cases h : (primePowerRawSelectedDivisibleProgram
              p a).run current.1.1 with
            | false => rfl
            | true => exact False.elim (hguard h)
          exact Nat.le_of_lt
            (P.quadraticGuardedBlockTraceTick_shrinks
              p a hp ha root current.1 current.2
              ih.1 hfalse)
      have hnextValues :
          next.2.length ≤ current.2.length + 1 :=
        P.quadraticGuardedBlockTraceTick_values_length_le
          p a hp ha root current.1 current.2 ()
      rw [stateAfter_append_singleton]
      refine ⟨hnextValid,
        hnextWidth.trans ih.2.1, ?_⟩
      change next.2.length ≤
        values.length + (prior ++ [()]).length
      simp only [List.length_append,
        List.length_singleton]
      have hprior : current.2.length ≤
          values.length + prior.length := ih.2.2
      omega

/-- Uniform field-entry bounds imply the explicit cap for every
prefix of the guarded trace. The source width pays for both the
numeric square and the block-value list. -/
theorem Presentation.quadraticGuardedBlockTracePrefix_size_le_cap
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid
      p a (gram, phases))
    (phaseBound blockBound : ℕ)
    (hphaseBound : ∀ consumed : List Unit,
      ∀ q ∈ (stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) consumed).1.2,
        (E P).size q ≤ phaseBound)
    (hblockBound : ∀ consumed : List Unit,
      ∀ value ∈ (stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) consumed).2,
        (E P).size value ≤ blockBound)
    (consumed remaining : List Unit)
    (hdecomp : gram.map (fun _ => ()) =
      consumed ++ remaining) :
    (Trace P).size
      (stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) consumed) ≤
      P.quadraticAutomaticBlockTraceCap
        p a gram.length phaseBound blockBound := by
  let current := stateAfter
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run
    ((gram, phases), []) consumed
  have hprefix :=
    P.quadraticGuardedBlockTracePrefix_bounds
      p a hp ha root (gram, phases) [] hvalid consumed
  have hcount : consumed.length ≤ gram.length := by
    have hlength := congrArg List.length hdecomp
    simp only [List.length_map, List.length_append] at hlength
    omega
  have hblocks : current.2.length ≤ gram.length := by
    have hlength :
        current.2.length ≤ consumed.length := by
      simpa using hprefix.2.2
    omega
  exact P.quadraticAutomaticBlockTrace_size_le_cap
    p a gram.length phaseBound blockBound
    current.1.1 current.1.2 current.2
    hprefix.1.1 hprefix.2.1 hprefix.1.2
    (hphaseBound consumed) hblocks
    (hblockBound consumed)

/-- The physical guarded standard-TM2 fold agrees exactly with the
unbounded one-row-per-tick trace under source field-entry bounds. -/
theorem Presentation.quadraticGuardedBlockTraceCappedFoldProgram_exact_of_fieldBounds
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid
      p a (gram, phases))
    (phaseBound blockBound : ℕ)
    (hphaseBound : ∀ consumed : List Unit,
      ∀ q ∈ (stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) consumed).1.2,
        (E P).size q ≤ phaseBound)
    (hblockBound : ∀ consumed : List Unit,
      ∀ value ∈ (stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) consumed).2,
        (E P).size value ≤ blockBound) :
    (P.quadraticGuardedBlockTraceCappedFoldProgram
      p a hp ha root).run
        (P.quadraticAutomaticBlockTraceCap
            p a gram.length phaseBound blockBound,
          ((gram, phases), [])) =
      (P.quadraticAutomaticBlockTraceCap
          p a gram.length phaseBound blockBound,
        foldWords
          (P.quadraticGuardedBlockTraceTickProgram
            p a hp ha root).run
          (((gram, phases), []),
            gram.map fun _ => ())) := by
  rw [P.quadraticGuardedBlockTraceCappedFoldProgram_run]
  exact cappedThreadFold_run_of_prefixBound
    (Trace P) unitBitEncoding
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root)
    (([], []), []) ((gram, phases), [])
    (P.quadraticAutomaticBlockTraceCap
      p a gram.length phaseBound blockBound)
    (gram.map fun _ => ())
    (fun consumed remaining hdecomp =>
      P.quadraticGuardedBlockTracePrefix_size_le_cap
        p a hp ha root gram phases hvalid
        phaseBound blockBound hphaseBound hblockBound
        consumed remaining hdecomp)

end SymPlGH.Statement
