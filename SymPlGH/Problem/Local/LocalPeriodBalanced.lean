module

public import SymPlGH.Problem.Local.LocalPeriodDemandWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicBundle

/-!
# Balanced local residue instances

The balance constraint applies to the signed demand words of a
connected marked graph. A solution of the incidence system supplies
one bounded period-bundle count at every original occurrence. The
replicated graph has the stronger residue certificate and the same
exact value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity.Structured
open scoped Matrix

/-- The degree modulus remaining after full-period bundle increments. -/
def reducedShoreOrder (order period : ℕ) : ℕ := order / order.gcd period

/-- The reduced shore order is positive. -/
theorem reducedShoreOrder_pos (order period : ℕ) (positive : 0 < order) :
    0 < reducedShoreOrder order period := by
  exact Nat.div_pos (Nat.gcd_le_left period positive) (Nat.gcd_pos_of_pos_left period positive)

variable {l r : ℕ} {P : Presentation l r}

/-- The connected branch in which the local degree congruences have a
simultaneous solution on the original graph. -/
structure HasBalancedPeriodDemands (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) : Prop where
  localLaw : (R.phaseLoosened period).Law input
  leftPositive : 0 < input.graph.val.leftVertices
  rightPositive : 0 < input.graph.val.rightVertices
  connected : ∀ v, Relation.EqvGen
    (SymPlGH.Algorithm.Pfaffian.EndpointStep
      (input.graph.val.toGraph (Classical.choose input.graph.property)).src
      (input.graph.val.toGraph (Classical.choose input.graph.property)).dst)
    v (.inl ⟨0, leftPositive⟩)
  compatible : ShoreDemandsCompatible
    (reducedShoreOrder R.leftOrder period) (reducedShoreOrder R.rightOrder period)
    (input.leftPeriodDemand R period) (input.rightPeriodDemand R period)

/-- Fielded inputs with balanced period class. -/
abbrev BalancedPeriodInput (R : ResiduePalette P) (period : ℕ) :=
  {input : FieldedInput P // HasBalancedPeriodDemands R period input}

/-- The bit encoding of `BalancedPeriodInput R period`. -/
def balancedPeriodInputBits (R : ResiduePalette P) (period : ℕ) :
    BitEncoding (BalancedPeriodInput R period) :=
  (fieldedInputBits P).restrict (HasBalancedPeriodDemands R period)

section Counts

variable (R : ResiduePalette P) (period : ℕ)

local notation "LeftOrder" => reducedShoreOrder R.leftOrder period
local notation "RightOrder" => reducedShoreOrder R.rightOrder period
abbrev Word_localPeriodBalanced := listBitEncoding natBitEncoding

/-- Solve exactly on the marked source's computed demand words. -/
def localPeriodBundleCountsProgram :
    Program (BalancedPeriodInput R period) (List ℕ) (balancedPeriodInputBits R period) Word_localPeriodBalanced :=
  (optionGetD Word_localPeriodBalanced []).comp
    ((unequalShoreIncidenceOffsetProgram LeftOrder RightOrder
       (reducedShoreOrder_pos R.leftOrder period R.leftPositive)
       (reducedShoreOrder_pos R.rightOrder period R.rightPositive)).comp
      ((periodBundleDemandsProgram R period).restrictInput))

/-- The local period bundle counts form a word with one entry per edge, each below `lcm LeftOrder
    RightOrder`, whose residue incidence products modulo the left and right orders equal the left
    and right period demands at every vertex. -/
theorem localPeriodBundleCountsProgram_exact (input : BalancedPeriodInput R period) :
    let g := input.val.graph.val
    let word := (localPeriodBundleCountsProgram R period).run input
    word.length = g.edges.length ∧ (∀ n ∈ word, n < Nat.lcm LeftOrder RightOrder) ∧
      (∀ x : Fin g.leftVertices,
        (g.residueIncidenceMatrix LeftOrder *ᵥ residueWordVector LeftOrder g.edges.length word)
          (Fin.castAdd g.rightVertices x) = (input.val.leftPeriodDemand R period x : ZMod LeftOrder)) ∧
      (∀ y : Fin g.rightVertices,
        (g.residueIncidenceMatrix RightOrder *ᵥ residueWordVector RightOrder g.edges.length word)
          (Fin.natAdd g.leftVertices y) = (input.val.rightPeriodDemand R period y : ZMod RightOrder)) := by
  obtain ⟨word, hword, hlen, hbound, hleft, hright⟩ :=
    unequalShoreIncidenceOffsetProgram_some_solution LeftOrder RightOrder
      (reducedShoreOrder_pos R.leftOrder period R.leftPositive)
      (reducedShoreOrder_pos R.rightOrder period R.rightPositive)
      input.val.graph.val (Classical.choose input.val.graph.property)
      input.property.leftPositive input.property.rightPositive input.property.connected
      (input.val.leftPeriodDemand R period) (input.val.rightPeriodDemand R period)
      input.property.compatible
  have computed : (localPeriodBundleCountsProgram R period).run input = word := by
    change ((unequalShoreIncidenceOffsetProgram LeftOrder RightOrder
      (reducedShoreOrder_pos R.leftOrder period R.leftPositive)
      (reducedShoreOrder_pos R.rightOrder period R.rightPositive)).run
      ((periodBundleDemandsProgram R period).run input.val)).getD [] = word
    rw [periodBundleDemandsProgram_run, FieldedInput.periodBundleDemands, hword, Option.getD_some]
  dsimp only
  rw [computed]
  exact ⟨hlen, hbound, hleft, hright⟩

/-- Read the certified edge counts in their original positions. -/
def localPeriodBundleCount (input : BalancedPeriodInput R period)
    (edge : Fin input.val.graph.val.edges.length) : ℕ :=
  ((localPeriodBundleCountsProgram R period).run input)[edge.val]?.getD 0

/-- The left residue incidence after a cast. -/
theorem GraphCode.leftResidueIncidence_cast {M : ℕ} (g : GraphCode)
    (extra : Fin g.edges.length → ℕ) (v : Fin g.leftVertices) :
    (g.residueIncidenceMatrix M *ᵥ (fun e => (extra e : ZMod M))) (Fin.castAdd g.rightVertices v) =
      ((∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => (g.edges.get e).1 = v.val),
        extra e : ℕ) : ZMod M) := by
  simp only [Matrix.mulVec, dotProduct, GraphCode.residueIncidenceMatrix, Fin.addCases_left,
    Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split <;> simp

/-- The right residue incidence after a cast. -/
theorem GraphCode.rightResidueIncidence_cast {M : ℕ} (g : GraphCode)
    (extra : Fin g.edges.length → ℕ) (v : Fin g.rightVertices) :
    (g.residueIncidenceMatrix M *ᵥ (fun e => (extra e : ZMod M))) (Fin.natAdd g.leftVertices v) =
      ((∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => (g.edges.get e).2 = v.val),
        extra e : ℕ) : ZMod M) := by
  simp only [Matrix.mulVec, dotProduct, GraphCode.residueIncidenceMatrix, Fin.addCases_right,
    Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split <;> simp

/-- A solved period demand gives the degree law. -/
theorem degree_law_of_solved_periodDemand (order period : ℕ) (positive : 0 < order)
    (grade degree bundles : ℕ)
    (allowed : (order.gcd period : ℤ) ∣ (grade : ℤ) - (degree : ℤ))
    (solved : (bundles : ZMod (reducedShoreOrder order period)) =
      (periodBundleDemand order period ((grade : ℤ) - (degree : ℤ)) :
        ZMod (reducedShoreOrder order period))) :
    grade % order = (degree + period * bundles) % order := by
  have congruence := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (periodBundleDemand order period ((grade : ℤ) - (degree : ℤ)))
    (bundles : ℤ) (reducedShoreOrder order period)).mp (by
      rw [Int.cast_natCast]
      exact solved.symm)
  have required := (periodBundleDemand_dvd_iff order period positive
    ((grade : ℤ) - (degree : ℤ)) (bundles : ℤ) allowed).mp congruence
  have recovered : (order : ℤ) ∣ (grade : ℤ) - ((degree + period * bundles : ℕ) : ℤ) := by
    convert required using 1
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  have same := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ order).mpr recovered
  rw [Int.cast_natCast, Int.cast_natCast] at same
  exact (ZMod.natCast_eq_natCast_iff grade (degree + period * bundles) order).mp same.symm

/-- The counted full-period bundles give the stronger residue law
without changing the marked sites. -/
theorem localPeriodBundle_law (input : BalancedPeriodInput R period) :
    R.Law (input.val.replicateEdgeOccurrences
      (fun e => 1 + period * localPeriodBundleCount R period input e)) := by
  let extra := localPeriodBundleCount R period input
  obtain ⟨_, _, left, right⟩ := localPeriodBundleCountsProgram_exact R period input
  apply R.periodicReplicate_law period input.val extra
  · intro v
    have hs := R.phaseLoosened_leftDifference_dvd period input.val input.property.localLaw v
    apply degree_law_of_solved_periodDemand R.leftOrder period R.leftPositive _ _ _ hs
    rw [← GraphCode.leftResidueIncidence_cast]
    exact left v
  · intro v
    have hs := R.phaseLoosened_rightDifference_dvd period input.val input.property.localLaw v
    apply degree_law_of_solved_periodDemand R.rightOrder period R.rightPositive _ _ _ hs
    rw [← GraphCode.rightResidueIncidence_cast]
    exact right v

/-- The exact output graph of the balanced local reduction. -/
def localPeriodBundleResult (input : BalancedPeriodInput R period) : ResidueInput R :=
  ⟨input.val.replicateEdgeOccurrences (fun e => 1 + period * localPeriodBundleCount R period input e),
    localPeriodBundle_law R period input⟩

/-- When every block entry has `period`-th power `1`, the residue value of the local period bundle
    result is the fielded value of the input. -/
theorem localPeriodBundleResult_value (periodic : ∀ x y, P.block x y ^ period = 1)
    (input : BalancedPeriodInput R period) :
    residueValue R (localPeriodBundleResult R period input) = fieldedValue P input.val :=
  fieldedValue_periodicReplicateEdgeOccurrences P period periodic input.val
    (localPeriodBundleCount R period input)

end Counts

end SymPlGH.TwoSorted
