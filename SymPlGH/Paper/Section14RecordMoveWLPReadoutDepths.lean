module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPReadouts
public import SymPlGH.Paper.Section14RecordMoveWBClearReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveM2ReadoutDepths
public import SymPlGH.Paper.Section14RecordNormRecReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveWLPResidual

/-!
# The unshaded doubled leaf keeps the readout depths below the program (Lemma 14.11, Lemma 14.23)

The move for one term (`wlpStep`, then `wlpDead`) keeps the readout leaves of the trees or adds the readout leaf of
(B2) without absorbed crossings, and appends nodes (`wlpDeadStep_readoutDepths`); the clearing of the hub
(`Record.clearVertex_readoutDepths`), the subdivision (`Record.subdivide_readoutDepths`), the contraction
(`m2Op_readoutDepths`) and the normal form (`normRec_readoutDepths`) keep the readout depths below the program. So the
unshaded doubled leaf on records keeps them, in the residual configuration too (`wlpOp_readoutDepths`,
`wlpOp_moveSpecDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

section Step

variable {K : RecordKit} {letters : List ℕ} {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The move for one term keeps the readout depths below the program.** -/
theorem wlpDeadStep_readoutDepths (h₁ : r.ReadoutDepths) (hstep : wlpStep ops lk r d = some r') :
    (wlpDead r d r').ReadoutDepths := by
  obtain ⟨U, cz, th, hs, -, -, -, ⟨more, hm⟩, -⟩ := wlpStep_parts hstep
  have hprog : (wlpDead r d r').program = r.program ++ more := by rw [wlpDead_fields.2.2.1, hm]
  intro t ht o ho
  rw [hprog, List.length_append]
  rcases wlpDead_trees_sub ht with ht' | ht'
  · rcases wlpStep_trees_cases hstep hs t ht' with rfl | ht'' | rfl
    · rw [hubAfter_readoutLeaves] at ho
      rcases List.mem_append.mp ho with ho | ho
      · cases hro : r.leafReadout lk d with
        | none => rw [hro] at ho; simp [wlpRoLeaves] at ho
        | some v =>
          obtain ⟨key, k, p⟩ := v
          rw [hro] at ho
          simp only [wlpRoLeaves, List.mem_singleton] at ho
          subst ho
          show 0 ≤ _
          omega
      · have := h₁ _ (r.mem_trees_of_vertex (hub_mem_trees hs)) o (hubSplit_readoutLeaves hs o ho)
        omega
    · have := h₁ t ht'' o ho
      omega
    · rcases r.vertexTreeAt_cases d with hl | hl
      · have := h₁ _ (r.mem_trees_of_vertex hl) o ho
        omega
      · rw [hl] at ho
        simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · have := h₁ t ht' o ho
    omega

end Step

/-- **The subdivision keeps the readout depths below the program.** -/
theorem Record.subdivide_readoutDepths {r : Record} (j c : ℕ) (h : r.ReadoutDepths) :
    (r.subdivide j c).ReadoutDepths := by
  intro t ht o ho
  show o.2.2.2 ≤ r.program.length
  rw [Record.trees_eq] at ht
  simp only [Record.subdivide, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.flatMap_map] at ht
  rcases ht with (ht | ht | ht) | ht
  · exact h t (by rw [Record.trees_eq]; exact List.mem_append_left _ ht) o ho
  · subst ht; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · subst ht; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · exact h t (by rw [Record.trees_eq]; exact List.mem_append_right _ ht) o ho

/-! ## The darts at an unshaded doubled leaf -/

/-- **A record where the unshaded doubled leaf applies has at least six darts**, when its rotation is a permutation
of the darts: the two darts of the leaf are not on the cycle of the hub, which has at least four. -/
theorem Record.six_le_count_of_unshadedLeaf {r : Record} {d : ℕ} (hA : Applies r .unshadedLeaf d)
    (hL : ∀ i < r.graph.count, r.graph.L i < r.graph.count)
    (hinj : ∀ i < r.graph.count, ∀ j < r.graph.count, r.graph.L i = r.graph.L j → i = j)
    (hR : r.graph.R d < r.graph.count) : 6 ≤ r.graph.count := by
  obtain ⟨hd, hLL, hLne, -, -, -, h4⟩ := hA
  have hLd : r.graph.L d < r.graph.count := hL d hd
  have hB : ∀ j, (j = d ∨ j = r.graph.L d) → (r.graph.L j = d ∨ r.graph.L j = r.graph.L d) := by
    rintro j (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl hLL
  have hA' : ∀ j < r.graph.count, (r.graph.L j = d ∨ r.graph.L j = r.graph.L d) → (j = d ∨ j = r.graph.L d) := by
    rintro j hj (h | h)
    · exact Or.inr (hinj j hj _ hLd (h.trans hLL.symm))
    · exact Or.inl (hinj j hj d hd h)
  have hit : ∀ m, r.graph.L^[m] (r.graph.R d) < r.graph.count := by
    intro m
    induction m with
    | zero => exact hR
    | succ m ih => rw [Function.iterate_succ_apply']; exact hL _ ih
  have hall : ∀ k, (r.graph.L^[k] (r.graph.R d) = d ∨ r.graph.L^[k] (r.graph.R d) = r.graph.L d) →
      ∀ m, (r.graph.L^[m] (r.graph.R d) = d ∨ r.graph.L^[m] (r.graph.R d) = r.graph.L d) := by
    intro k hk m
    have fwd : ∀ t, (r.graph.L^[k + t] (r.graph.R d) = d ∨ r.graph.L^[k + t] (r.graph.R d) = r.graph.L d) := by
      intro t
      induction t with
      | zero => simpa using hk
      | succ t ih => rw [← Nat.add_assoc, Function.iterate_succ_apply']; exact hB _ ih
    have bwd : ∀ t, t ≤ k →
        (r.graph.L^[k - t] (r.graph.R d) = d ∨ r.graph.L^[k - t] (r.graph.R d) = r.graph.L d) := by
      intro t
      induction t with
      | zero => intro _; simpa using hk
      | succ t ih =>
        intro ht
        have h' := ih (by omega)
        apply hA' _ (hit _)
        rw [← Function.iterate_succ_apply' r.graph.L (k - (t + 1)) (r.graph.R d),
          show (k - (t + 1)).succ = k - t by omega]
        exact h'
    by_cases hm : k ≤ m
    · have := fwd (m - k)
      rwa [show k + (m - k) = m by omega] at this
    · have := bwd (k - m) (by omega)
      rwa [show k - (k - m) = m by omega] at this
  have hmem : ∀ i ∈ (List.range r.graph.count).filter (fun i => decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)),
      ∃ k, r.graph.L^[k] (r.graph.R d) = i := by
    intro i hi
    have := (List.mem_filter.mp hi).2
    simp only [decide_eq_true_eq, DartCode.SameCycle, List.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, -, hk⟩ := this
    exact ⟨k, hk⟩
  have hnodup : ((List.range r.graph.count).filter
      (fun i => decide (r.graph.SameCycle r.graph.L (r.graph.R d) i))).Nodup := List.nodup_range.filter _
  have hnot : ∀ i ∈ (List.range r.graph.count).filter
      (fun i => decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)), ¬ (i = d ∨ i = r.graph.L d) := by
    intro i hi hS
    obtain ⟨k, hk⟩ := hmem i hi
    have hall' := hall k (hk ▸ hS)
    have hsub : (List.range r.graph.count).filter
        (fun i => decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)) ⊆ [d, r.graph.L d] := by
      intro j hj
      obtain ⟨k', hk'⟩ := hmem j hj
      rcases hall' k' with h | h
      · rw [← hk', h]; simp
      · rw [← hk', h]; simp
    have := (hnodup.subperm hsub).length_le
    simp only [List.length_cons, List.length_nil] at this
    omega
  have h1 : ((List.range r.graph.count).filter
      (fun i => decide (r.graph.SameCycle r.graph.L (r.graph.R d) i))).length ≤
      ((List.range r.graph.count).filter fun i => !(decide (i = d ∨ i = r.graph.L d))).length := by
    refine (hnodup.subperm fun i hi => ?_).length_le
    simp only [List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact ⟨List.mem_range.mp (List.mem_filter.mp hi).1, hnot i hi⟩
  have h2 : 2 ≤ ((List.range r.graph.count).filter fun i => decide (i = d ∨ i = r.graph.L d)).length := by
    have hsub : [d, r.graph.L d] ⊆ (List.range r.graph.count).filter fun i => decide (i = d ∨ i = r.graph.L d) := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [hd, hLd]
    have hnd : [d, r.graph.L d].Nodup := by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_true]
      exact fun h => hLne h.symm
    simpa using (hnd.subperm hsub).length_le
  have h3 := List.length_eq_length_filter_add (l := List.range r.graph.count)
    (fun i => decide (i = d ∨ i = r.graph.L d))
  simp only [List.length_range] at h3
  omega

section Op

variable {K : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters' bank Gen) (lk : LeafEmission)

/-- **The unshaded doubled leaf in the residual configuration keeps the readout depths below the program.** -/
theorem wlpResidual_readoutDepths {r : Record} {d : ℕ} (h : r.ReadoutDepths) :
    ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' → r'.ReadoutDepths := by
  have hc : (wlpClear r d).ReadoutDepths := Record.clearVertex_readoutDepths _ h
  intro r' hop
  obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
  refine normRec_readoutDepths ?_
  unfold wlpResidualOp at h₃
  obtain ⟨r₂, h₂, h₂'⟩ := Option.bind_eq_some_iff.mp h₃
  obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h₂
  exact m2Op_readoutDepths ops
    (normRec_readoutDepths (wlpDeadStep_readoutDepths (Record.subdivide_readoutDepths _ _ hc) h₁)) h₂'

/-- **The unshaded doubled leaf on records keeps the readout depths below the program** (Lemma 14.11). -/
theorem wlpOp_readoutDepths {r : Record} {d : ℕ} (h : r.ReadoutDepths) :
    ∀ r', wlpOp ops lk normRec r d = some r' → r'.ReadoutDepths := by
  intro r' hop
  unfold wlpOp at hop
  split at hop
  · exact wlpResidual_readoutDepths ops lk h r' hop
  · have hc : (wlpClear r d).ReadoutDepths := Record.clearVertex_readoutDepths _ h
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h₃
    exact normRec_readoutDepths (wlpDeadStep_readoutDepths hc h₁)

end Op

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf keeps the readout depths below the program** (Lemma 14.11 with Lemma 14.23). -/
theorem wlpOp_moveSpecDepths {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters' bank Gen) (lk : LeafEmission) :
    MoveSpecDepths D K Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) :=
  fun _ _ _ hH _ r' hop => wlpOp_readoutDepths ops lk hH.2.1 r' hop

end Move

end SymPlGH.Paper.Section14Record
