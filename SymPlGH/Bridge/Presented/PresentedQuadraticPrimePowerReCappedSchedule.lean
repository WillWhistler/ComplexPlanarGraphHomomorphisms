module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceCappedTrace
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerMixedOrderLayerCertificate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Fresh paid cap at every fixed prime-power exponent

The source-derived field-entry bounds are fixed separately for each
exponent. This finite TM2 composition recomputes the unary cap from
the current physical Gram at each layer, then appends the ordered
direct block values before descending to the next exponent.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerReCappedSchedule := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerReCappedSchedule := listBitEncoding N_presentedQuadraticPrimePowerReCappedSchedule
abbrev NLL_presentedQuadraticPrimePowerReCappedSchedule := listBitEncoding NL_presentedQuadraticPrimePowerReCappedSchedule
noncomputable abbrev PresentedQuadraticPrimePowerReCappedSchedule.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerReCappedSchedule
noncomputable abbrev PresentedQuadraticPrimePowerReCappedSchedule.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerReCappedSchedule.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerReCappedSchedule (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerReCappedSchedule.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerReCappedSchedule.CappedTrace {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (Trace P)

/-- A fixed list of layer-specific constants selects a complete
standard-TM2 program. The list is compiled once with the fixed source
prime power; its entries are not instance inputs. -/
noncomputable def Presentation.quadraticReCappedAllLayersProgram
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) :
    (a : ℕ) → P.K → List (ℕ × ℕ) →
      Program (List (List ℕ) × List P.K)
        ((List (List ℕ) × List P.K) × List P.K)
        (State P) (Trace P)
  | 0, _, _ =>
      (Program.identity (State P)).fanout
        (constant (State P) (EL P) [])
  | a + 1, root, bounds => by
      let phaseBound := bounds.head?.getD (0, 0) |>.1
      let blockBound := bounds.head?.getD (0, 0) |>.2
      let layer : Program _ _ (State P)
          (CappedTrace P) :=
        P.quadraticMixedOrderLayerFromStateProgram
          p (a + 1) hp (Nat.zero_lt_succ a)
          root phaseBound blockBound
      let layerTrace : Program _ _ (CappedTrace P)
          (Trace P) :=
        projectSecond unaryNatBitEncoding (Trace P)
      let layerState : Program _ _ (CappedTrace P)
          (State P) :=
        (projectFirst (State P) (EL P)).comp
          layerTrace
      let layerBlocks : Program _ (List P.K)
          (CappedTrace P) (EL P) :=
        (projectSecond (State P) (EL P)).comp
          layerTrace
      let later : Program _ _ (CappedTrace P)
          (Trace P) :=
        (P.quadraticReCappedAllLayersProgram
          p hp a (root ^ p) bounds.tail).comp
            layerState
      let finalState : Program _ _ (CappedTrace P)
          (State P) :=
        (projectFirst (State P) (EL P)).comp later
      let laterBlocks : Program _ (List P.K)
          (CappedTrace P) (EL P) :=
        (projectSecond (State P) (EL P)).comp later
      let allBlocks : Program _ (List P.K)
          (CappedTrace P) (EL P) :=
        (appendFramedList (E P)).comp
          (layerBlocks.fanout laterBlocks)
      exact (finalState.fanout allBlocks).comp layer

/-- With no layers the re-capped schedule returns the state and no values. -/
@[simp] theorem Presentation.quadraticReCappedAllLayersProgram_zero
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime)
    (root : P.K) (bounds : List (ℕ × ℕ))
    (state : List (List ℕ) × List P.K) :
    (P.quadraticReCappedAllLayersProgram
      p hp 0 root bounds).run state =
        (state, []) := by
  rfl

/-- One more layer runs the first layer and then the rest. -/
@[simp] theorem Presentation.quadraticReCappedAllLayersProgram_succ
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) (a : ℕ)
    (root : P.K) (phaseBound blockBound : ℕ)
    (bounds : List (ℕ × ℕ))
    (state : List (List ℕ) × List P.K) :
    (P.quadraticReCappedAllLayersProgram
      p hp (a + 1) root
      ((phaseBound, blockBound) :: bounds)).run state =
      let layer :=
        (P.quadraticMixedOrderLayerFromStateProgram
          p (a + 1) hp (Nat.zero_lt_succ a)
          root phaseBound blockBound).run state
      let later :=
        (P.quadraticReCappedAllLayersProgram
          p hp a (root ^ p) bounds).run layer.2.1
      (later.1, layer.2.2 ++ later.2) := by
  rfl

/-- The fixed-field endpoint multiplies the physical ordered block
list printed by the paid layer schedule. -/
noncomputable def Presentation.quadraticReCappedSumProgram
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) (a : ℕ)
    (root : P.K) (bounds : List (ℕ × ℕ)) :
    Program (List (List ℕ) × List P.K) P.K
      (State P) (E P) :=
  P.fieldListProduct.comp
    ((projectSecond (State P) (EL P)).comp
      (P.quadraticReCappedAllLayersProgram
        p hp a root bounds))

/-- The re-capped sum program combines the values of all layers. -/
@[simp] theorem Presentation.quadraticReCappedSumProgram_run
    {d : ℕ} (P : Presentation d)
    (p : ℕ) (hp : p.Prime) (a : ℕ)
    (root : P.K) (bounds : List (ℕ × ℕ))
    (state : List (List ℕ) × List P.K) :
    (P.quadraticReCappedSumProgram
      p hp a root bounds).run state =
        ((P.quadraticReCappedAllLayersProgram
          p hp a root bounds).run state).2.prod := by
  rfl

end SymPlGH.Statement

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical BigOperators

universe u

/-- A fixed prime-power source admits one finite list of layer cap
constants for which the actual standard-TM2 schedule prints an exact
ordered block product. The same constants work for every input state
sharing the fixed root. -/
theorem Presentation.exists_reCappedAllLayers_exact
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (p : ℕ) (hp : p.Prime) :
    ∀ (a : ℕ) (root : P.K),
      root ^ (p ^ a) = 1 →
      ∃ bounds : List (ℕ × ℕ),
        bounds.length = a ∧
        ∀ {A : Type u} [AddCommGroup A] [Fintype A]
          {phase : A → ℂ} {width : ℕ},
        ∀ (state : PrimePowerSourceState P embedding
          p a width phase), state.root = root →
          (∑ x : A, phase x) =
            embedding
              ((P.quadraticReCappedAllLayersProgram
                p hp a root bounds).run
                  (state.rows, state.phases)).2.prod := by
  intro a
  induction a with
  | zero =>
      intro root _
      refine ⟨[], rfl, ?_⟩
      intro A _ _ phase width state _
      rw [P.quadraticReCappedAllLayersProgram_zero]
      simpa using state.sum_eq_one_of_exponent_zero
  | succ a ih =>
      intro root hroot
      have hrootLower :
          (root ^ p) ^ (p ^ a) = 1 := by
        simpa using primePower_rootPower_lower_torsion
          p (a + 1) (Nat.zero_lt_succ a) root hroot
      obtain ⟨tailBounds, htailLength, htailExact⟩ :=
        ih (root ^ p) hrootLower
      obtain ⟨phaseBound, blockBound, hlayerExact⟩ :=
        Presentation.exists_uniform_paid_layer_lower_witness
          P embedding p (a + 1) hp
          (Nat.zero_lt_succ a) root hroot
      refine ⟨(phaseBound, blockBound) :: tailBounds,
        by simp [htailLength], ?_⟩
      intro A _ _ phase width state hstateRoot
      let layer :=
        (P.quadraticMixedOrderLayerFromStateProgram
          p (a + 1) hp (Nat.zero_lt_succ a)
          root phaseBound blockBound).run
            (state.rows, state.phases)
      obtain ⟨lowerWitness, hrootWitness,
          hphysical, -, hfactor⟩ :=
        hlayerExact state hstateRoot
      have hlayerRun : layer =
          (P.quadraticMixedOrderLayerProgram
            p (a + 1) hp (Nat.zero_lt_succ a)
            root).run
              (P.quadraticAutomaticBlockTraceCap
                p (a + 1) state.rows.length
                phaseBound blockBound,
                ((state.rows, state.phases), [])) := by
        exact P.quadraticMixedOrderLayerFromStateProgram_run
          p (a + 1) hp (Nat.zero_lt_succ a)
          root phaseBound blockBound
          state.rows state.phases
      have hinput :
          (lowerWitness.state.rows,
            lowerWitness.state.phases) = layer.2.1 := by
        rw [hlayerRun]
        exact hphysical
      letI : AddCommGroup lowerWitness.Carrier :=
        lowerWitness.group
      letI : Fintype lowerWitness.Carrier :=
        lowerWitness.finite
      have htail := htailExact lowerWitness.state
        (hrootWitness.trans (congrArg (· ^ p) hstateRoot))
      have htailSum : lowerWitness.sum =
          embedding
            ((P.quadraticReCappedAllLayersProgram
              p hp a (root ^ p) tailBounds).run
                layer.2.1).2.prod := by
        rw [← hinput]
        simpa only [PrimePowerSourceWitness.sum] using htail
      have hfactor' : (∑ x : A, phase x) =
          embedding layer.2.2.prod * lowerWitness.sum := by
        rw [hlayerRun]
        exact hfactor
      rw [P.quadraticReCappedAllLayersProgram_succ]
      dsimp only
      calc
        (∑ x : A, phase x) =
            embedding layer.2.2.prod * lowerWitness.sum :=
          hfactor'
        _ = embedding layer.2.2.prod *
            embedding
              ((P.quadraticReCappedAllLayersProgram
                p hp a (root ^ p) tailBounds).run
                  layer.2.1).2.prod := by rw [htailSum]
        _ = embedding
              (layer.2.2 ++
                ((P.quadraticReCappedAllLayersProgram
                  p hp a (root ^ p) tailBounds).run
                    layer.2.1).2).prod := by
          simp only [List.prod_append, map_mul]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Classical BigOperators

/-- There is one fixed standard-TM2 field evaluator for all source
states with the displayed prime-power root. It returns their exact
normalized quadratic sum after the chosen complex embedding. -/
theorem Presentation.exists_reCappedSumProgram_exact
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (p : ℕ) (hp : p.Prime)
    (a : ℕ) (root : P.K)
    (hroot : root ^ (p ^ a) = 1) :
    ∃ bounds : List (ℕ × ℕ),
      bounds.length = a ∧
      ∀ {A : Type*} [AddCommGroup A] [Fintype A]
        {phase : A → ℂ} {width : ℕ},
      ∀ (state : PrimePowerSourceState P embedding
        p a width phase), state.root = root →
        (∑ x : A, phase x) =
          embedding
            ((P.quadraticReCappedSumProgram
              p hp a root bounds).run
                (state.rows, state.phases)) := by
  obtain ⟨bounds, hlength, hexact⟩ :=
    Presentation.exists_reCappedAllLayers_exact
      P embedding p hp a root hroot
  refine ⟨bounds, hlength, ?_⟩
  intro A _ _ phase width state hstateRoot
  rw [P.quadraticReCappedSumProgram_run]
  exact hexact state hstateRoot

end SymPlGH.Statement
