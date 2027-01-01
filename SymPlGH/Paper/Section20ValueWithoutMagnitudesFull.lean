module

public import SymPlGH.Paper.Section20ValueWithoutMagnitudesEveryPower
public import SymPlGH.Paper.Section20LiftWithBlock
public import SymPlGH.Paper.Classification.ReductionsPrintedLocalFactors

/-!
# Lemma 20.4 in full: one block without magnitudes for the identity and the reduction

`lemma_20_4_full`: **Lemma 20.4**, every clause, with the block without magnitudes of the reduction identified with
the printed `B̂`. The identities for `B^(a)` and `B̂^(a)` at every `a` on every multigraph (`lemma_20_4`); and, for a
nonbipartite block and for the bipartite problem with the printed hypotheses (purified, without zero entry, the
profile law, admissible multiplicities), the presentation of the reduction is `B̂` as printed, for the colours `x_C`
of the classes at the level of a reference row (its colours are the copies of the colours of `B`, one multiplicity
for each magnitude, and its entries are `B(x, y) / (ρ(x) ρ'(y))`, `liftWith_withoutMagnitudes`); the problem of `B`
reduces to that of `B̂` with one question to the oracle, on the same graph (`withoutMagnitudes_reduces`,
`withoutMagnitudes_reduces_bipartite`), with the value identity of the reduction, and the problem of `B` is in FP if
that of `B̂` is.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Paper.WithoutMagnitudesProfileLaw

/-- **Lemma 20.4 (the value of the block without magnitudes), in full.** The identities of `lemma_20_4` for `B^(a)`
and `B̂^(a)` at every `a`, on every bipartite multigraph with named sides and, for a symmetric block, on every
multigraph; and, for a nonbipartite block and for the bipartite problem with the printed hypotheses and admissible
multiplicities, the presentation of the reduction is the printed `B̂` (copies of the colours `x` with one multiplicity
for each magnitude `ρ(x) = |B(x, ·)| / |B(x_C, ·)|`, entries `B(x, y) / (ρ(x) ρ'(y))`), the problem of `B` reduces to
that of `B̂` with one question to the oracle, on the same graph, with the value identity, and it is in FP if that of
`B̂` is. -/
theorem lemma_20_4_full :
    type_of% lemma_20_4_core ∧
    (∀ {q : ℕ} (P : Presentation q) (positive : 0 < q) (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
      (purified : (EdgeProblem.ordinary P).Specialized) (laws : (EdgeProblem.ordinary P).ProfileLaws)
      (ν : Fin (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).n → ℕ)
      (hν : AdmissibleProfileMultiplicity (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).p ν),
      type_of% (OrdinaryLift.Input.liftWith_withoutMagnitudes
        (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws) ν hν) ∧
      type_of% (OrdinaryLift.Input.withoutMagnitudes_reduces
        (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws) ν hν) ∧
      type_of% (lemma20_4_nonbipartite_of_laws P positive zeroFree purified laws ν hν)) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (posL : 0 < l) (posR : 0 < r)
      (zeroFree : (EdgeProblem.sorted F B).ZeroFree) (purified : (EdgeProblem.sorted F B).Specialized)
      (laws : (EdgeProblem.sorted F B).ProfileLaws)
      (νL : Fin (⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r).rows.n → ℕ)
      (νR : Fin (⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r).cols.n → ℕ)
      (admissibleL : AdmissibleProfileMultiplicity
        ((⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r).rows.p
          (⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r).H) νL)
      (admissibleR : AdmissibleProfileMultiplicity
        ((⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r).cols.p
          (⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r).H) νR),
      type_of% (SortedLift.Input.liftWith_withoutMagnitudes
        (⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r) νL νR) ∧
      type_of% (SortedLift.Input.withoutMagnitudes_reduces_bipartite
        (⟨F, B, posL, posR, zeroFree, purified, laws⟩ : SortedLift.Input l r) νL νR admissibleL admissibleR)) :=
  ⟨lemma_20_4_core,
    fun P positive zeroFree purified laws ν hν =>
      ⟨OrdinaryLift.Input.liftWith_withoutMagnitudes _ ν hν,
        OrdinaryLift.Input.withoutMagnitudes_reduces _ ν hν,
        lemma20_4_nonbipartite_of_laws P positive zeroFree purified laws ν hν⟩,
    fun F B posL posR zeroFree purified laws νL νR admissibleL admissibleR =>
      ⟨SortedLift.Input.liftWith_withoutMagnitudes _ νL νR,
        SortedLift.Input.withoutMagnitudes_reduces_bipartite _ νL νR admissibleL admissibleR⟩⟩

end SymPlGH.Paper.Magnitudes
