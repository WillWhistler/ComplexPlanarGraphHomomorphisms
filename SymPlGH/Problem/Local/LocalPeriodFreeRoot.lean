module

public import SymPlGH.Problem.ShoreBalanceCongruences

/-!
# Period-bundle incidence with a free boundary vertex

A component with a terminal can absorb its unmet incidence demand at
that terminal. At the common lcm of the two shore orders, subtract the
total signed charge from the root and solve the balanced incidence
system. Reduction to the two smaller moduli gives bounded counts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IncidenceCongruence

open SymPlGH.Algorithm.Pfaffian
open scoped Matrix

/-- Charges off the boundary are realized by signed edge weights. -/
theorem exists_signedEdgeWeights_off_boundary {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V]
    (M : ℕ) (source target : E → V) (boundary : Set V)
    (reachesBoundary : ∀ v, ∃ terminal ∈ boundary,
      Relation.EqvGen (EndpointStep source target) v terminal)
    (charge : V → ZMod M) :
    ∃ w : E → ZMod M, ∀ v ∉ boundary, (signedIncidence M source target *ᵥ w) v = charge v := by
  classical
  choose root rootPort rootReach using reachesBoundary
  let D := signedIncidence M source target
  let adjusted := ∑ v : V, charge v • (vertexUnit M v - vertexUnit M (root v))
  have inRange : adjusted ∈ LinearMap.range D.mulVecLin := by
    apply Submodule.sum_mem
    intro v _
    exact (LinearMap.range D.mulVecLin).smul_mem (charge v)
      (endpointDifference_mem_range M source target (rootReach v))
  obtain ⟨w, solved⟩ := inRange
  have rows : D *ᵥ w = adjusted := by simpa only [Matrix.mulVecLin_apply] using solved
  refine ⟨w, fun v away => ?_⟩
  change (D *ᵥ w) v = _
  rw [rows]
  have noRoot (u : V) : root u ≠ v := fun eq => away (eq ▸ rootPort u)
  simp [adjusted, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    vertexUnit, Pi.single_apply, noRoot, Ne.symm]

/-- Charges off the boundary are realized by unsigned edge weights. -/
theorem exists_unsignedEdgeWeights_off_boundary {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V]
    (M : ℕ) (source target : E → V) (side : V → Bool)
    (left : ∀ edge, side (source edge) = false) (right : ∀ edge, side (target edge) = true)
    (boundary : Set V) (reachesBoundary : ∀ v, ∃ terminal ∈ boundary,
      Relation.EqvGen (EndpointStep source target) v terminal)
    (charge : V → ZMod M) :
    ∃ w : E → ZMod M, ∀ v ∉ boundary, (unsignedIncidence M source target *ᵥ w) v = charge v := by
  let signed (v : V) := if side v = true then -charge v else charge v
  obtain ⟨w, solved⟩ := exists_signedEdgeWeights_off_boundary M source target boundary reachesBoundary signed
  refine ⟨w, fun v h => ?_⟩
  have hv := solved v h
  simp only [Matrix.mulVec, dotProduct, signedIncidence_eq_shoreSign_unsigned M source target side left right] at hv
  simp only [Matrix.mulVec, dotProduct]
  cases s : side v with
  | false => simpa only [s, Bool.false_eq_true, ↓reduceIte, signed] using hv
  | true =>
    have negated := congrArg Neg.neg hv
    simpa only [s, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, signed, neg_neg] using negated

end SymPlGH.IncidenceCongruence

namespace SymPlGH.TwoSorted

open SymPlGH.Algorithm.Pfaffian SymPlGH.IncidenceCongruence
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Matrix

/-- Solve the two unequal shore congruences away from the boundary.
Every component has a vertex at which it may absorb its balance. -/
theorem GraphCode.exists_bounded_incidence_off_boundary (g : GraphCode) (valid : g.Valid)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (boundary : Set (Fin g.leftVertices ⊕ Fin g.rightVertices))
    (reachesBoundary : ∀ v, ∃ terminal ∈ boundary,
      Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) v terminal)
    (left : Fin g.leftVertices → ℤ) (right : Fin g.rightVertices → ℤ) :
    ∃ word : List ℕ, word.length = g.edges.length ∧ (∀ k ∈ word, k < m.lcm n) ∧
      (∀ v : Fin g.leftVertices, (Sum.inl v : (Fin g.leftVertices ⊕ Fin g.rightVertices)) ∉ boundary →
        (g.residueIncidenceMatrix m *ᵥ residueWordVector m g.edges.length word)
          (v.castAdd g.rightVertices) = (left v : ZMod m)) ∧
      (∀ v : Fin g.rightVertices, (Sum.inr v : (Fin g.leftVertices ⊕ Fin g.rightVertices)) ∉ boundary →
        (g.residueIncidenceMatrix n *ᵥ residueWordVector n g.edges.length word)
          (v.natAdd g.leftVertices) = (right v : ZMod n)) := by
  let M := m.lcm n
  let : NeZero M := ⟨(Nat.lcm_pos hm hn).ne'⟩
  let side : (Fin g.leftVertices ⊕ Fin g.rightVertices) → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let charge : (Fin g.leftVertices ⊕ Fin g.rightVertices) → ZMod M := Sum.elim (fun v => (left v : ZMod M))
    (fun v => (right v : ZMod M))
  obtain ⟨weight, solved⟩ := exists_unsignedEdgeWeights_off_boundary M
    (g.toGraph valid).src (g.toGraph valid).dst side
    (fun _ => rfl) (fun _ => rfl) boundary reachesBoundary charge
  let word := residueVectorWord weight
  have weightRead : residueWordVector M g.edges.length word = weight := by
    funext e
    simp [word, residueVectorWord, residueWordVector]
  have solvedNumeric (v : (Fin g.leftVertices ⊕ Fin g.rightVertices)) (away : v ∉ boundary) :
      (g.residueIncidenceMatrix M *ᵥ residueWordVector M g.edges.length word)
        (finSumFinEquiv v) = charge v := by
    rw [weightRead, g.residueIncidenceMatrix_mulVec valid]
    exact solved v away
  refine ⟨word, by simp [word, residueVectorWord], ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hk
    exact ZMod.val_lt (weight e)
  · intro v away
    let reduce := ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m)
    have hv := congrArg reduce (solvedNumeric (.inl v) away)
    change reduce ((g.residueIncidenceMatrix M *ᵥ residueWordVector M g.edges.length word)
      (v.castAdd _)) = reduce (left v : ZMod M) at hv
    rw [g.residueIncidenceMatrix_mulVec_reduce (Nat.dvd_lcm_left m n)] at hv
    exact hv.trans (map_intCast reduce _)
  · intro v away
    let reduce := ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n)
    have hv := congrArg reduce (solvedNumeric (.inr v) away)
    change reduce ((g.residueIncidenceMatrix M *ᵥ residueWordVector M g.edges.length word)
      (v.natAdd _)) = reduce (right v : ZMod M) at hv
    rw [g.residueIncidenceMatrix_mulVec_reduce (Nat.dvd_lcm_right m n)] at hv
    exact hv.trans (map_intCast reduce _)

end SymPlGH.TwoSorted
