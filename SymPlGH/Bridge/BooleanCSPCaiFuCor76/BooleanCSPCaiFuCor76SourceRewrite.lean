module

public import SymPlGH.Problem.CSPPortwiseUnaryRewrite
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbeUntwist

/-!
# Cai–Fu Corollary 7.6 at the weighted CSP source

The exceptional ternary is replaced at each selected CSP constraint
by the available ordered table and three unary rows sharing its
three variables. The result has exactly one scalar per replacement.
This is the numerical core of the planar source reduction; no
opposite-shore equality signature is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Core.CaiFu
open scoped BigOperators

variable {K : Type} [Field K]

/-- The explicit three-unary product is the untwist table. -/
theorem caiFuFourProbeUntwist_eq_prod
    (x y z : K) (bits : Fin 3 → Fin 2) :
    caiFuFourProbeUntwist x y z bits =
      ∏ port : Fin 3,
        if bits port = 0 then 1 else ![x, y, z] port := by
  simp [caiFuFourProbeUntwist, Fin.prod_univ_three]

/-- The selected source occurrences carry the exact exceptional
ternary, including its ordered port interpretation. -/
structure CaiFuCor76SelectedSource
    (problem : WeightedInstance K 2) where
  selected : problem.Constraint → Bool
  arityEq : ∀ c : problem.Constraint,
    selected c = true → problem.arity c = 3
  tableEq : ∀ (c : problem.Constraint)
    (hc : selected c = true)
    (states : Fin (problem.arity c) → Fin 2),
      problem.signature c states =
        caiFuFourProbeExceptional
          (fun port => states (Fin.cast (arityEq c hc).symm port))

/-- The old exceptional row becomes the available ternary table;
all other rows retain their exact source signature. -/
def CaiFuCor76SelectedSource.replacement
    {problem : WeightedInstance K 2}
    (source : CaiFuCor76SelectedSource problem)
    (table : (Fin 3 → Fin 2) → K) :
    (c : problem.Constraint) →
      SymPlGH.Signature K 2 (problem.arity c) :=
  fun c =>
    if hc : source.selected c = true then
      fun states =>
        table (fun port => states (Fin.cast (source.arityEq c hc).symm port))
    else problem.signature c

/-- Exactly one chosen normalized unary is placed on each ordered
port of a replaced occurrence. Other ports receive unit weight. -/
def CaiFuCor76SelectedSource.probe
    {problem : WeightedInstance K 2}
    (source : CaiFuCor76SelectedSource problem)
    (x y z : K) :
    (c : problem.Constraint) →
      Fin (problem.arity c) → Fin 2 → K :=
  fun c port state =>
    if hc : source.selected c = true then
      if state = 0 then 1 else
        ![x, y, z] (Fin.cast (source.arityEq c hc) port)
    else 1

/-- Each replaced occurrence pays its one exact nonzero scale. -/
def CaiFuCor76SelectedSource.multiplier
    {problem : WeightedInstance K 2}
    (source : CaiFuCor76SelectedSource problem)
    (scale : K) : problem.Constraint → K :=
  fun c => if source.selected c then scale else 1

/-- Local identity: the rewritten ternary and its three unary rows
are one scaled exceptional row. -/
theorem CaiFuCor76SelectedSource.local_weight
    {problem : WeightedInstance K 2}
    (source : CaiFuCor76SelectedSource problem)
    (table : (Fin 3 → Fin 2) → K)
    (x y z scale : K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits * caiFuFourProbeUntwist x y z bits =
        scale * caiFuFourProbeExceptional bits)
    (c : problem.Constraint)
    (states : Fin (problem.arity c) → Fin 2) :
    source.replacement table c states *
        (∏ port : Fin (problem.arity c),
          source.probe x y z c port (states port)) =
      source.multiplier scale c * problem.signature c states := by
  by_cases hc : source.selected c = true
  · have h3 := source.arityEq c hc
    have hthree :
        (∏ port : Fin (problem.arity c),
          if states port = 0 then (1 : K)
            else ![x, y, z] (Fin.cast h3 port)) =
          caiFuFourProbeUntwist x y z
            (fun port => states (Fin.cast h3.symm port)) := by
      rw [caiFuFourProbeUntwist_eq_prod]
      symm
      refine Fintype.prod_equiv (finCongr h3).symm _ _ ?_
      intro port
      simp
    simp only [CaiFuCor76SelectedSource.replacement,
      CaiFuCor76SelectedSource.probe, dite_eq_left hc]
    rw [hthree, hscale,
      source.tableEq c hc states]
    simp [CaiFuCor76SelectedSource.multiplier, hc]
  · have hfalse : source.selected c = false := by
      cases h : source.selected c <;> simp_all
    simp [CaiFuCor76SelectedSource.replacement,
      CaiFuCor76SelectedSource.probe,
      CaiFuCor76SelectedSource.multiplier, hc]

/-- Exact partition-function reduction for every number of selected
exceptional rows. The product of scales is independent of assignments. -/
theorem CaiFuCor76SelectedSource.partitionFunction
    {problem : WeightedInstance K 2}
    (source : CaiFuCor76SelectedSource problem)
    (table : (Fin 3 → Fin 2) → K)
    (x y z scale : K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits * caiFuFourProbeUntwist x y z bits =
        scale * caiFuFourProbeExceptional bits) :
    (problem.portwiseUnaryRewrite
        (source.replacement table) (source.probe x y z)).partitionFunction =
      (∏ c : problem.Constraint, source.multiplier scale c) *
        problem.partitionFunction :=
  problem.portwiseUnaryRewrite_partitionFunction
    (source.replacement table) (source.probe x y z)
    (source.multiplier scale)
    (source.local_weight table x y z scale hscale)

end SymPlGH.Bridge
