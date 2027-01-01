module

public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette

/-!
# Periodic edge bundles of a marked graph

Replacing one edge occurrence by one plus a multiple of the entry
period keeps its weight. The two shore degrees read the sum of the
additional copies at their original endpoints. The original vertex
marks and their positions are preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

private theorem GraphCode.replicated_endpoint_count
    (g : GraphCode) (count : Fin g.edges.length → ℕ)
    (port : ℕ × ℕ → ℕ) (site : ℕ) :
    ((Finset.univ : Finset (Fin (g.replicateEdgeOccurrences count).edges.length)).filter
      (fun e => port ((g.replicateEdgeOccurrences count).edges.get e) = site)).card =
      ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => port (g.edges.get e) = site), count e := by
  rw [Finset.card_filter, Finset.sum_filter]
  calc
    _ = ∑ i : Σ e : Fin g.edges.length, Fin (count e),
          if port (g.edges.get i.1) = site then 1 else 0 := by
      symm
      apply Fintype.sum_equiv (g.replicatedEdgeEquiv count)
      intro i
      rw [g.get_replicatedEdgeEquiv]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp

/-- The left degree of a physical bundle is the sum of its copy
counts over occurrences with that original left endpoint. -/
theorem GraphCode.leftDegree_replicateEdgeOccurrences
    (g : GraphCode) (count : Fin g.edges.length → ℕ) (v : Fin g.leftVertices) :
    (g.replicateEdgeOccurrences count).leftDegree v =
      ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => (g.edges.get e).1 = v.val), count e :=
  g.replicated_endpoint_count count Prod.fst v.val

/-- The analogous right incidence formula uses the numbered right
end of every original occurrence. -/
theorem GraphCode.rightDegree_replicateEdgeOccurrences
    (g : GraphCode) (count : Fin g.edges.length → ℕ) (v : Fin g.rightVertices) :
    (g.replicateEdgeOccurrences count).rightDegree v =
      ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => (g.edges.get e).2 = v.val), count e :=
  g.replicated_endpoint_count count Prod.snd v.val

/-- The replication keeps every marked site and its exact field word. -/
def FieldedInput.replicateEdgeOccurrences {l r : ℕ} {P : Presentation l r}
    (input : FieldedInput P) (count : Fin input.graph.val.edges.length → ℕ) : FieldedInput P where
  graph := input.graph.replicateEdgeOccurrences count
  leftMarks := input.leftMarks
  rightMarks := input.rightMarks

/-- Periodic replication has exactly the same marked value over the
fixed field, including zero field values and isolated vertices. -/
theorem fieldedValue_periodicReplicateEdgeOccurrences {l r : ℕ} (P : Presentation l r)
    (period : ℕ) (periodic : ∀ x y, P.block x y ^ period = 1)
    (input : FieldedInput P) (extra : Fin input.graph.val.edges.length → ℕ) :
    fieldedValue P (input.replicateEdgeOccurrences (fun e => 1 + period * extra e)) =
      fieldedValue P input := by
  rw [fieldedValue_eq_weightedEdgeTableValue, fieldedValue_eq_weightedEdgeTableValue]
  have h := weightedEdgeTableValue_replicateEdgeOccurrences input.graph
    (fun e => 1 + period * extra e) P.block
    (fun v x => ((input.leftMarks v).map (fun mark => P.leftFields.get mark x)).prod)
    (fun v y => ((input.rightMarks v).map (fun mark => P.rightFields.get mark y)).prod)
  simp only [pow_add, pow_mul, periodic, pow_one, one_pow, mul_one] at h
  exact h

/-- The fixed period loosens each shore to the gcd of its original
degree modulus with the entry period. The field tables are unchanged. -/
def ResiduePalette.phaseLoosened {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) : ResiduePalette P where
  leftOrder := R.leftOrder.gcd period
  rightOrder := R.rightOrder.gcd period
  leftPositive := Nat.gcd_pos_of_pos_left _ R.leftPositive
  rightPositive := Nat.gcd_pos_of_pos_left _ R.rightPositive
  left_grade mark := R.left_grade mark % (R.leftOrder.gcd period)
  right_grade mark := R.right_grade mark % (R.rightOrder.gcd period)
  leftGrade_lt _ := Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ R.leftPositive)
  rightGrade_lt _ := Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ R.rightPositive)

private theorem sum_modList_mod (d : ℕ) (marks : List ℕ) :
    (marks.map (· % d)).sum % d = marks.sum % d := by
  induction marks with
  | nil => rfl
  | cons mark tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod _ ((tail.map (· % d)).sum), Nat.mod_mod, ih,
      ← Nat.add_mod]

/-- A grade law modulo `order` gives the grade law modulo every divisor. -/
theorem gradeLaw_of_dvd {A : Type*} (grade : A → ℕ) (marks : List A)
    {order suborder : ℕ} (dvd : suborder ∣ order) (degree : ℕ)
    (law : (marks.map grade).sum % order = degree % order) :
    (marks.map (fun mark => grade mark % suborder)).sum % suborder = degree % suborder := by
  have reduce := sum_modList_mod suborder (marks.map grade)
  rw [List.map_map] at reduce
  refine reduce.trans ?_
  rw [← Nat.mod_mod_of_dvd _ dvd, law, Nat.mod_mod_of_dvd _ dvd]

/-- Dropping the stronger residue requirement preserves every legal
fielded input and its value. -/
theorem ResiduePalette.phaseLoosened_law {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) (input : FieldedInput P) (law : R.Law input) :
    (R.phaseLoosened period).Law input :=
  ⟨fun v => gradeLaw_of_dvd R.left_grade (input.leftMarks v)
      (Nat.gcd_dvd_left _ _) _ (law.1 v),
   fun v => gradeLaw_of_dvd R.right_grade (input.rightMarks v)
      (Nat.gcd_dvd_left _ _) _ (law.2 v)⟩

private theorem gradeDifference_dvd_of_reducedMarks (d : ℕ) (marks : List ℕ) (degree : ℕ)
    (law : (marks.map (· % d)).sum % d = degree % d) :
    (d : ℤ) ∣ (marks.sum : ℤ) - (degree : ℤ) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
  change degree % d = marks.sum % d
  rw [sum_modList_mod] at law
  exact law.symm

/-- The local law supplies divisibility of the original signed left
degree demand by the left core index. -/
theorem ResiduePalette.phaseLoosened_leftDifference_dvd_at {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) (input : FieldedInput P) (v : Fin input.graph.val.leftVertices)
    (law : ((input.leftMarks v).map (R.phaseLoosened period).left_grade).sum %
        (R.phaseLoosened period).leftOrder =
      input.graph.val.leftDegree v % (R.phaseLoosened period).leftOrder) :
    (R.leftOrder.gcd period : ℤ) ∣
      (((input.leftMarks v).map R.left_grade).sum : ℕ) - (input.graph.val.leftDegree v : ℤ) := by
  have hv := law
  have same :
      (input.leftMarks v).map (R.phaseLoosened period).left_grade =
        ((input.leftMarks v).map R.left_grade).map (· % R.leftOrder.gcd period) := by
    rw [List.map_map]
    rfl
  rw [same] at hv
  exact gradeDifference_dvd_of_reducedMarks _ _ _ hv

/-- The right-shore form of the signed local degree divisibility law. -/
theorem ResiduePalette.phaseLoosened_rightDifference_dvd_at {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) (input : FieldedInput P) (v : Fin input.graph.val.rightVertices)
    (law : ((input.rightMarks v).map (R.phaseLoosened period).right_grade).sum %
        (R.phaseLoosened period).rightOrder =
      input.graph.val.rightDegree v % (R.phaseLoosened period).rightOrder) :
    (R.rightOrder.gcd period : ℤ) ∣
      (((input.rightMarks v).map R.right_grade).sum : ℕ) - (input.graph.val.rightDegree v : ℤ) := by
  have hv := law
  have same :
      (input.rightMarks v).map (R.phaseLoosened period).right_grade =
        ((input.rightMarks v).map R.right_grade).map (· % R.rightOrder.gcd period) := by
    rw [List.map_map]
    rfl
  rw [same] at hv
  exact gradeDifference_dvd_of_reducedMarks _ _ _ hv

/-- Under the phase-loosened law, the difference between the left grade sum and the degree of a
    left vertex is divisible by the gcd of the left order and the period. -/
theorem ResiduePalette.phaseLoosened_leftDifference_dvd {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) (input : FieldedInput P)
    (law : (R.phaseLoosened period).Law input) (v : Fin input.graph.val.leftVertices) :
    (R.leftOrder.gcd period : ℤ) ∣
      (((input.leftMarks v).map R.left_grade).sum : ℕ) - (input.graph.val.leftDegree v : ℤ) :=
  R.phaseLoosened_leftDifference_dvd_at period input v (law.1 v)

/-- Under the phase-loosened law, the difference between the right grade sum and the degree of a
    right vertex is divisible by the gcd of the right order and the period. -/
theorem ResiduePalette.phaseLoosened_rightDifference_dvd {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) (input : FieldedInput P)
    (law : (R.phaseLoosened period).Law input) (v : Fin input.graph.val.rightVertices) :
    (R.rightOrder.gcd period : ℤ) ∣
      (((input.rightMarks v).map R.right_grade).sum : ℕ) - (input.graph.val.rightDegree v : ℤ) :=
  R.phaseLoosened_rightDifference_dvd_at period input v (law.2 v)

/-- Every existing occurrence contributes its first copy and the
specified number of additional full-period bundles. -/
theorem GraphCode.leftDegree_periodicReplicate (g : GraphCode)
    (period : ℕ) (extra : Fin g.edges.length → ℕ) (v : Fin g.leftVertices) :
    (g.replicateEdgeOccurrences (fun e => 1 + period * extra e)).leftDegree v =
      g.leftDegree v + period *
        ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => (g.edges.get e).1 = v.val),
          extra e := by
  rw [GraphCode.leftDegree_replicateEdgeOccurrences, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, GraphCode.leftDegree]
  rfl

/-- Replicating each edge `1 + period * extra e` times raises the right degree of `v` by `period`
    times the sum of `extra` over the edges at `v`. -/
theorem GraphCode.rightDegree_periodicReplicate (g : GraphCode)
    (period : ℕ) (extra : Fin g.edges.length → ℕ) (v : Fin g.rightVertices) :
    (g.replicateEdgeOccurrences (fun e => 1 + period * extra e)).rightDegree v =
      g.rightDegree v + period *
        ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => (g.edges.get e).2 = v.val),
          extra e := by
  rw [GraphCode.rightDegree_replicateEdgeOccurrences, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, GraphCode.rightDegree]
  rfl

/-- The solved incidence sums suffice for the stronger residue
certificate of the same marked graph after periodic replication. -/
theorem ResiduePalette.periodicReplicate_law {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (period : ℕ) (input : FieldedInput P)
    (extra : Fin input.graph.val.edges.length → ℕ)
    (left : ∀ v : Fin input.graph.val.leftVertices,
      ((input.leftMarks v).map R.left_grade).sum % R.leftOrder =
        (input.graph.val.leftDegree v + period *
          ∑ e ∈ Finset.univ.filter (fun e : Fin input.graph.val.edges.length =>
            (input.graph.val.edges.get e).1 = v.val), extra e) % R.leftOrder)
    (right : ∀ v : Fin input.graph.val.rightVertices,
      ((input.rightMarks v).map R.right_grade).sum % R.rightOrder =
        (input.graph.val.rightDegree v + period *
          ∑ e ∈ Finset.univ.filter (fun e : Fin input.graph.val.edges.length =>
            (input.graph.val.edges.get e).2 = v.val), extra e) % R.rightOrder) :
    R.Law (input.replicateEdgeOccurrences (fun e => 1 + period * extra e)) := by
  refine ⟨?_, ?_⟩
  · intro v
    exact (left v).trans (congrArg (· % R.leftOrder)
      (input.graph.val.leftDegree_periodicReplicate period extra v)).symm
  · intro v
    exact (right v).trans (congrArg (· % R.rightOrder)
      (input.graph.val.rightDegree_periodicReplicate period extra v)).symm

end SymPlGH.TwoSorted
