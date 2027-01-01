module

public import SymPlGH.Problem.Marked.MarkedComponentProbeWord
public import SymPlGH.Problem.ComponentMomentRecovery
public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.FixedVectorMachines

/-!
# Costed extraction of one summand with a paid cross-only bridge

Fixed separating tests come from the actual rooted source language.
A bridge to a single complementary vertex exposes each test on the
required shore. A second bridge joins it to the input. The two bridges
and the complementary fibre size are included in the moment profile.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient SymPlGH.TwoSorted
open SymPlGH.GHStatement (ComponentMomentGrid componentProbeMoment componentMomentRecover
  componentMomentRecover_ofFn fp_componentMomentRecover)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C I K : Type} [Fintype C] [Fintype I] [Field K] {b u : ℕ}
variable {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop} {shore other : Fin 2}
variable (sourceGood : ℕ × MixedCode → Prop) (rooted : ∀ p, sourceGood p → HasMarkedRoot B T shore p)
variable (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin 2 → Set C) (classOf : C → I)

abbrev MarkedComponentFiniteQuery.Distinct :=
  {pair : I × I // ∃ p : {p : ℕ × MixedCode // sourceGood p},
    markedRootValue M (extendedUnaries U D) classOf pair.1 p.val ≠
      markedRootValue M (extendedUnaries U D) classOf pair.2 p.val}
open MarkedComponentFiniteQuery

local instance : Fintype (Distinct sourceGood M U D classOf) := Fintype.ofFinite _

private def test (pair : Distinct sourceGood M U D classOf) : MarkedProbeOn B T shore :=
  let input := Classical.choose pair.property
  let valid := rooted input.val input.property
  ⟨⟨input.val.2, valid.planarValid, ⟨input.val.1, valid.rootLt⟩⟩, valid⟩

private abbrev Grid := ComponentMomentGrid I (Distinct sourceGood M U D classOf)

end SymPlGH.MixedRootedClass
