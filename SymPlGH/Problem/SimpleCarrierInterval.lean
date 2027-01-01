module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.PathConnected
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Monoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# Exact parameter interval of a subarc

An injective path contained in a simple carrier has a unique original
parameter at all of its points. Endpoints in increasing carrier order
give a strictly increasing parametrization of the closed subinterval.
-/

@[expose] public section

noncomputable section

namespace Path

open Set unitInterval Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Read the whole subarc in the original increasing carrier parameters. -/
theorem _root_.SymPlGH.Problem.path_exists_strictMono_parameter_of_subarc {carrier : C(I, X)}
    (carrierSimple : Function.Injective carrier) {lo hi : I} (ordered : lo ≤ hi)
    (part : Path (carrier lo) (carrier hi)) (simple : Function.Injective part)
    (included : range part ⊆ range carrier) :
    ∃ time : C(I, I), StrictMono time ∧ time 0 = lo ∧ time 1 = hi ∧
      (∀ t, carrier (time t) = part t) ∧ range time = Icc lo hi := by
  let emb : IsClosedEmbedding carrier :=
    .of_continuous_injective_isClosedMap carrier.continuous carrierSimple
      carrier.continuous.isClosedMap
  let chart := emb.isEmbedding.toHomeomorph
  let inside : C(I, range carrier) :=
    ⟨fun t => ⟨part t, included (mem_range_self t)⟩,
      part.continuous.subtype_mk (fun t => included (mem_range_self t))⟩
  let time : C(I, I) :=
    ⟨fun t => chart.symm (inside t), chart.symm.continuous.comp inside.continuous⟩
  have read (t) : carrier (time t) = part t :=
    congrArg Subtype.val (chart.apply_symm_apply (inside t))
  have initial : time 0 = lo := carrierSimple ((read 0).trans part.source)
  have final : time 1 = hi := carrierSimple ((read 1).trans part.target)
  have injective : Function.Injective time := by
    intro s t same
    exact simple ((read s).symm.trans ((congrArg carrier same).trans (read t)))
  have increasing : StrictMono time :=
    time.continuous.strictMono_of_inj_boundedOrder
      (show time 0 ≤ time 1 from initial.symm ▸ final.symm ▸ ordered) injective
  refine ⟨time, increasing, initial, final, read, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨initial ▸ increasing.monotone bot_le, final ▸ increasing.monotone le_top⟩
  · simpa only [initial, final] using intermediate_value_univ (0 : I) 1 time.continuous

/-- The image of a subarc is the exact parameter interval
of its carrier between the named endpoints. -/
theorem _root_.SymPlGH.Problem.path_range_eq_image_Icc_of_subarc {carrier : C(I, X)}
    (carrierSimple : Function.Injective carrier) {lo hi : I} (ordered : lo ≤ hi)
    (part : Path (carrier lo) (carrier hi)) (simple : Function.Injective part)
    (included : range part ⊆ range carrier) :
    range part = carrier '' Icc lo hi := by
  obtain ⟨time, _, _, _, read, times⟩ :=
    SymPlGH.Problem.path_exists_strictMono_parameter_of_subarc carrierSimple ordered part simple included
  have compose : (⇑carrier ∘ ⇑time) = ⇑part := funext read
  rw [← times, ← range_comp, compose]

end Path
