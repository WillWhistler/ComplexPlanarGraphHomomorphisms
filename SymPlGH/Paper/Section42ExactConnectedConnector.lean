module

public import SymPlGH.Paper.Section14SmallestGadget

/-!
# A connected plane gadget that passes two left terminals (Section 42.2)

The proof that the certificate of Theorem 42.2 is exact makes a gadget with two left terminals connected without
leaving the line of its value. This file gives the gadget that joins: four left terminals `k₀, k₁, s₀, s₁`, in this
order on the boundary, and five right vertices. Each pair `(k₀, s₁)` and `(k₁, s₀)` is joined by two equality paths, an
edge followed by a conjugate edge (`ℓ - 1` parallel edges), in the two directions; a right vertex is joined to `s₀`
and to `s₁` by `ℓ` parallel edges each. Every right vertex has a degree divisible by `ℓ` and no weight; the
terminals `k₀, k₁` have the degree `ℓ` and `s₀, s₁` the degree `2ℓ`. The pair `(k₁, s₀)` is nested in the pair
`(k₀, s₁)`, and the drawing is a one-page drawing with all vertices on the axis.

For a matrix whose entries are `ℓ`th roots of unity and whose rows are orthogonal in the form
`∑_y C(a, y) C(b, y)^{ℓ-1} = n [a = b]` (`n` the number of columns), the value at the colours `x` of the four
terminals is `n⁵ [x k₀ = x s₁] [x k₁ = x s₀]` (`tensor_joinGadget`): each equality path gives `n [·=·]`, and the
right vertex with the two bundles gives `n`.

* `joinGadget`: the gadget, on any residue palette whose two orders divide `ℓ`.
* `joinGadget_leftDegree`, `joinGadget_unmarked`: the degrees and the empty weight lists of its terminals.
* `joinGadget_connected`: its graph is connected.
* `tensor_joinGadget`: its value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section42

open SymPlGH.TwoSorted SymPlGH.Paper.Examples14 SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators

/-! ### The graph and its drawing -/

/-- The graph: left vertices `k₀, k₁, s₀, s₁` (`0, 1, 2, 3`), right vertices `0, 1` on the outer pair, `2, 3` on
the inner pair, and `4` joined to `s₀` and `s₁`. -/
abbrev joinCode : GraphCode where
  leftVertices := 4
  rightVertices := 5
  edges := [(0, 0), (3, 0), (0, 1), (3, 1), (1, 2), (2, 2), (1, 3), (2, 3), (2, 4), (3, 4)]

theorem joinCode_valid : joinCode.Valid := by
  intro e
  fin_cases e <;> decide

/-- The positions on the axis: `k₀, k₁, s₀, s₁` at `0, 3, 5, 7`, the right vertices at `1, 8, 4, 2, 6`. -/
def joinPos : ShoreVertices joinCode → ℕ := Sum.elim (fun i => ![0, 3, 5, 7] i) (fun j => ![1, 8, 4, 2, 6] j)

theorem joinPos_injective : Function.Injective joinPos := by decide

theorem joinPos_ends : ∀ e, arcStart joinCode joinCode_valid joinPos e ≠ arcEnd joinCode joinCode_valid joinPos e := by
  decide

theorem joinPos_laminar : ArcsLaminar joinCode joinCode_valid joinPos := by
  unfold ArcsLaminar
  decide

/-- The plane graph of the joining gadget, before the edges are multiplied. -/
abbrev joinPlane : PlaneInput := arcPlane joinPos_injective joinPos_ends joinPos_laminar

/-- The four terminals, in their order on the axis. -/
def joinPorts : Fin (2 + 2) ↪ ShoreVertices joinPlane.val := ⟨fun i => .inl i, Sum.inl_injective⟩

theorem joinPlane_ordered : joinPlane.HasOrderedBoundary joinPorts :=
  hasOrderedBoundary_of_arcs joinPos_injective joinPos_ends joinPos_laminar joinPorts (by decide)

/-- The multiplicities of the ten edges: the equality paths `1, ℓ - 1`, and `ℓ` on the two bundles. -/
def joinCount (per : ℕ) : Fin 10 → ℕ := ![1, per - 1, per - 1, 1, 1, per - 1, per - 1, 1, per, per]

/-- The left ends of the ten edges. -/
def joinSrc : Fin 10 → Fin 4 := ![0, 3, 0, 3, 1, 2, 1, 2, 2, 3]

/-- The right ends of the ten edges. -/
def joinDst : Fin 10 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4]

theorem joinSrc_spec (e : Fin joinCode.edges.length) (h : (joinCode.edges.get e).1 < 4) :
    (⟨(joinCode.edges.get e).1, h⟩ : Fin 4) = joinSrc e := by
  revert h; revert e; decide

theorem joinDst_spec (e : Fin joinCode.edges.length) (h : (joinCode.edges.get e).2 < 5) :
    (⟨(joinCode.edges.get e).2, h⟩ : Fin 5) = joinDst e := by
  revert h; revert e; decide

/-! ### The gadget -/

variable {l r : ℕ} {P : Presentation l r}

variable (P) in
/-- The fielded input: the plane graph with the multiplied edges and no weights. -/
def joinInput (per : ℕ) : FieldedInput P :=
  FieldedInput.replicateEdgeOccurrences ⟨joinPlane, fun _ => [], fun _ => []⟩ (joinCount per)

theorem joinInput_rightDegree (per : ℕ) (hper : 2 ≤ per) (v : Fin 5) :
    (joinInput P per).graph.val.rightDegree v = if v = 4 then 2 * per else per := by
  have d := GraphCode.rightDegree_replicateEdgeOccurrences joinCode (joinCount per) v
  change (joinCode.replicateEdgeOccurrences (joinCount per)).rightDegree v = _
  rw [d]
  simp only [Finset.sum_filter]
  have hd : ∀ e : Fin joinCode.edges.length, (joinCode.edges.get e).2 = (joinDst e : ℕ) := by decide
  simp only [hd]
  change ∑ e : Fin 10, (if ((joinDst e : Fin 5) : ℕ) = (v : ℕ) then joinCount per e else 0) = _
  fin_cases v <;> simp [Fin.sum_univ_succ, joinDst, joinCount] <;> omega

theorem joinInput_leftDegree (per : ℕ) (hper : 2 ≤ per) (v : Fin 4) :
    (joinInput P per).graph.val.leftDegree v = if v.val < 2 then per else 2 * per := by
  have d := GraphCode.leftDegree_replicateEdgeOccurrences joinCode (joinCount per) v
  change (joinCode.replicateEdgeOccurrences (joinCount per)).leftDegree v = _
  rw [d]
  simp only [Finset.sum_filter]
  have hs : ∀ e : Fin joinCode.edges.length, (joinCode.edges.get e).1 = (joinSrc e : ℕ) := by decide
  simp only [hs]
  change ∑ e : Fin 10, (if ((joinSrc e : Fin 4) : ℕ) = (v : ℕ) then joinCount per e else 0) = _
  fin_cases v <;> simp [Fin.sum_univ_succ, joinSrc, joinCount] <;> omega

/-- **The joining gadget** on a residue palette whose orders divide `ℓ`: four left terminals, the right vertices
without weights and of degrees `ℓ` and `2ℓ`. -/
def joinGadget (R : ResiduePalette P) (per : ℕ) (hper : 2 ≤ per) (hr : R.rightOrder ∣ per) :
    ResidueBoundaryGadget R (fun _ : Fin (2 + 2) => false) where
  input := joinInput P per
  ports := joinPorts
  typed _ := rfl
  ordered := joinPlane_ordered.replicateEdgeOccurrences joinPlane (joinCount per)
  legal := by
    refine ⟨fun v hv => absurd ⟨v, rfl⟩ hv, fun (v : Fin 5) _ => ?_⟩
    change (([] : List (Fin P.rightFields.length)).map R.right_grade).sum % R.rightOrder =
      (joinInput P per).graph.val.rightDegree v % R.rightOrder
    rw [joinInput_rightDegree per hper v]
    simp only [List.map_nil, List.sum_nil, Nat.zero_mod]
    split_ifs
    · exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hr 2)).symm
    · exact (Nat.mod_eq_zero_of_dvd hr).symm

variable (R : ResiduePalette P) (per : ℕ) (hper : 2 ≤ per) (hr : R.rightOrder ∣ per)

@[simp] theorem joinGadget_ports (i : Fin (2 + 2)) : (joinGadget R per hper hr).ports i = .inl i := rfl

/-- The degrees of the terminals: `ℓ` at `k₀, k₁` and `2ℓ` at `s₀, s₁`. -/
theorem joinGadget_leftDegree (i : Fin (2 + 2)) :
    boundaryVertexDegree (joinGadget R per hper hr).input.graph.val ((joinGadget R per hper hr).ports i) =
      if i.val < 2 then per else 2 * per :=
  joinInput_leftDegree per hper i

/-- Every degree of a terminal is a multiple of `ℓ`. -/
theorem joinGadget_dvd_degree (i : Fin (2 + 2)) :
    per ∣ boundaryVertexDegree (joinGadget R per hper hr).input.graph.val ((joinGadget R per hper hr).ports i) := by
  rw [joinGadget_leftDegree]
  split_ifs
  · exact dvd_rfl
  · exact dvd_mul_left _ _

/-- No vertex of the joining gadget carries a weight. -/
theorem joinGadget_unmarked : (joinGadget R per hper hr).UnmarkedTerminals :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem joinGadget_leftMarks (v : Fin (joinGadget R per hper hr).input.graph.val.leftVertices) :
    (joinGadget R per hper hr).input.leftMarks v = [] := rfl

theorem joinGadget_rightMarks (v : Fin (joinGadget R per hper hr).input.graph.val.rightVertices) :
    (joinGadget R per hper hr).input.rightMarks v = [] := rfl

/-! ### Connected -/

/-- The graph of the code, before the edges are multiplied. -/
abbrev joinGraph := joinCode.toGraph joinCode_valid

theorem joinGraph_src : ∀ e : Fin 10, joinGraph.src e = .inl (joinSrc e) := by decide

theorem joinGraph_dst : ∀ e : Fin 10, joinGraph.dst e = .inr (joinDst e) := by decide

/-- Every vertex of the graph of the code is joined to the right vertex `4`. -/
theorem joinGraph_reach (u : ShoreVertices joinCode) :
    Relation.EqvGen (EndpointStep joinGraph.src joinGraph.dst) u (.inr (4 : Fin 5)) := by
  have st : ∀ e : Fin 10, Relation.EqvGen (EndpointStep joinGraph.src joinGraph.dst)
      (.inl (joinSrc e)) (.inr (joinDst e)) :=
    fun e => Relation.EqvGen.rel _ _ ⟨e, joinGraph_src e, joinGraph_dst e⟩
  have l3 := st 9
  have l2 := st 8
  have r0 := (Relation.EqvGen.symm _ _ (st 1)).trans _ _ _ l3
  have r1 := (Relation.EqvGen.symm _ _ (st 3)).trans _ _ _ l3
  have r2 := (Relation.EqvGen.symm _ _ (st 5)).trans _ _ _ l2
  have r3 := (Relation.EqvGen.symm _ _ (st 7)).trans _ _ _ l2
  have l0 := (st 0).trans _ _ _ r0
  have l1 := (st 4).trans _ _ _ r2
  rcases u with u | u
  · fin_cases u
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  · fin_cases u
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact Relation.EqvGen.refl _

/-- **The joining gadget is connected**: every vertex is joined to the right vertex `4`. -/
theorem joinGadget_connected (v w : ShoreVertices (joinGadget R per hper hr).input.graph.val) :
    Relation.EqvGen (EndpointStep
      ((joinGadget R per hper hr).input.graph.val.toGraph (Classical.choose (joinGadget R per hper hr).input.graph.property)).src
      ((joinGadget R per hper hr).input.graph.val.toGraph (Classical.choose (joinGadget R per hper hr).input.graph.property)).dst)
      v w := by
  have pos : ∀ e, 0 < joinCount per e := fun e => by fin_cases e <;> simp [joinCount] <;> omega
  have lift : ∀ u : ShoreVertices joinCode,
      Relation.EqvGen (EndpointStep
        ((joinCode.replicateEdgeOccurrences (joinCount per)).toGraph
          (joinCode.replicateEdgeOccurrences_valid joinCode_valid (joinCount per))).src
        ((joinCode.replicateEdgeOccurrences (joinCount per)).toGraph
          (joinCode.replicateEdgeOccurrences_valid joinCode_valid (joinCount per))).dst) u (.inr (4 : Fin 5)) :=
    fun u => joinCode.eqvGen_replicateEdgeOccurrences joinCode_valid (joinCount per) pos (joinGraph_reach u)
  exact (lift v).trans _ _ _ (Relation.EqvGen.symm _ _ (lift w))

/-! ### The value -/

omit hr in
/-- **The value of the joining gadget**: at the colours `x` of the four terminals, `n⁵ [x 0 = x 3] [x 1 = x 2]`, for
a matrix of `ℓ`th roots of unity with orthogonal rows in the form `∑_y C(a,y) C(b,y)^{ℓ-1} = n [a = b]`. -/
theorem tensor_joinGadget (hr : R.rightOrder ∣ per) (hroot : ∀ a y, P.block a y ^ per = 1)
    (hrow : ∀ a b, ∑ y, P.block a y * P.block b y ^ (per - 1) = if a = b then (r : P.field.K) else 0)
    (x : Fin (2 + 2) → Fin l) :
    (joinGadget R per hper hr).tensor (fun i => .inl (x i)) =
      (r : P.field.K) ^ 5 * ((if x 0 = x 3 then 1 else 0) * (if x 1 = x 2 then 1 else 0)) := by
  rw [ResidueBoundaryGadget.tensor_inl_eq_of_ports (joinGadget R per hper hr) (Equiv.refl _) (fun _ => rfl) x]
  refine (pinnedValue_replicate_leftPinned (P := P) ⟨joinPlane, fun _ => [], fun _ => []⟩ (joinCount per)
    (fun _ => rfl) x).trans ?_
  simp only [List.map_nil, List.prod_nil, Finset.prod_const_one, mul_one]
  have hs : ∀ e : Fin 10, (joinCode.edges.get e).1 = (joinSrc e : ℕ) := by decide
  have hd : ∀ e : Fin 10, (joinCode.edges.get e).2 = (joinDst e : ℕ) := by decide
  let F : Fin 5 → Fin r → P.field.K := ![fun y => P.block (x 0) y * P.block (x 3) y ^ (per - 1),
    fun y => P.block (x 3) y * P.block (x 0) y ^ (per - 1),
    fun y => P.block (x 1) y * P.block (x 2) y ^ (per - 1),
    fun y => P.block (x 2) y * P.block (x 1) y ^ (per - 1),
    fun y => P.block (x 2) y ^ per * P.block (x 3) y ^ per]
  calc _ = ∑ right : Fin 5 → Fin r, ∏ e : Fin 10, P.block (x (joinSrc e)) (right (joinDst e)) ^ joinCount per e := by
        refine Finset.sum_congr rfl fun right _ => Finset.prod_congr rfl fun e _ => ?_
        congr 3
        · exact Fin.ext (hs e)
        · exact Fin.ext (hd e)
    _ = ∑ right : Fin 5 → Fin r, ∏ j : Fin 5, F j (right j) := by
        refine Finset.sum_congr rfl fun right _ => ?_
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, joinSrc, joinDst, joinCount, F]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
          Matrix.cons_val, pow_one, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        have e3 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
        have e4 : ((Fin.succ (2 : Fin 3)).succ : Fin 5) = 4 := rfl
        simp only [e3, e4]
        ring
    _ = ∏ j : Fin 5, ∑ y, F j y := by
        rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    _ = _ := by
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, F]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
          Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one]
        have h4 : ∑ y, P.block (x 2) y ^ per * P.block (x 3) y ^ per = (r : P.field.K) := by
          simp [hroot]
        rw [hrow, hrow, hrow, hrow, h4]
        by_cases h03 : x 0 = x 3 <;> by_cases h12 : x 1 = x 2 <;> simp [h03, h12, eq_comm] <;> ring

end SymPlGH.Paper.Section42
