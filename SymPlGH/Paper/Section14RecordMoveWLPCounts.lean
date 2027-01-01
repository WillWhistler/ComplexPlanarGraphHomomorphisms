module

public import SymPlGH.Paper.Section14RecordMoveWLP

/-!
# The counts of the move at an unshaded doubled leaf (Lemma 14.23)

The move at a doubled leaf at `d` (`wlpStep`) keeps the exponent `q`, writes the program nodes and expression nodes of
the emitted vector and four nodes for the content of the face beyond the leg of `P_z`, and removes four darts. On a
dart code read from a map (its rotation and pairing permutations of the darts, the pairing changing the side and the
rotation keeping it), the remaining graph after the move has four darts fewer (`wlpStep_count`), and when the hub has
degree at least four it is not empty (`wlpStep_count_pos`): the move at an unshaded doubled leaf is never the last
move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The move writes what it says**: the remaining graph after the move, the exponent kept, the program and the
expressions written by `wlpContent`. -/
theorem wlpStep_eq {K : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt' letters' bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ} (h : wlpStep ops lk r d = some r') :
    r'.graph = r.graph.leafGraph d ∧ r'.q = r.q ∧
      ∃ U new, r'.program = (wlpContent ops lk r d U new).1.program ∧
        r'.exprs = (wlpContent ops lk r d U new).1.exprs := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · rw [hs] at h
    injection h with h
    subst h
    exact ⟨rfl, rfl, U, (r.leafInterval d).flatMap (fun t => t.2.ritems) ++
      readoutItems ((lk.readout r d).map fun x => (r.freshKey, x.1, x.2)), rfl, rfl⟩

/-! ## The darts -/

/-- **A dart code read from a map**: rotation and pairing map the darts to darts, the rotation is injective and keeps
the side, the pairing is an involution and changes the side. -/
structure DartCode.FromMap (c : DartCode) : Prop where
  L_lt : ∀ i < c.count, c.L i < c.count
  R_lt : ∀ i < c.count, c.R i < c.count
  L_inj : ∀ i < c.count, ∀ j < c.count, c.L i = c.L j → i = j
  RR : ∀ i < c.count, c.R (c.R i) = i
  shore_L : ∀ i < c.count, c.shore.getD (c.L i) false = c.shore.getD i false
  shore_R : ∀ i < c.count, c.shore.getD (c.R i) false = !c.shore.getD i false

theorem DartCode.FromMap.R_inj {c : DartCode} (h : c.FromMap) {i j : ℕ} (hi : i < c.count) (hj : j < c.count)
    (e : c.R i = c.R j) : i = j := by
  rw [← h.RR i hi, ← h.RR j hj, e]

theorem DartCode.FromMap.shore_iterate {c : DartCode} (h : c.FromMap) :
    ∀ (k : ℕ) {i : ℕ}, i < c.count → c.L^[k] i < c.count ∧ c.shore.getD (c.L^[k] i) false = c.shore.getD i false
  | 0, i, hi => ⟨hi, rfl⟩
  | k + 1, i, hi => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h₁, h₂⟩ := h.shore_iterate k (h.L_lt i hi)
    exact ⟨h₁, h₂.trans (h.shore_L i hi)⟩

/-- The four darts of a doubled leaf at `d` are distinct. -/
theorem DartCode.FromMap.leaf_distinct {c : DartCode} (h : c.FromMap) {d : ℕ} (hd : d < c.count)
    (hl : c.L d ≠ d) :
    [d, c.L d, c.R d, c.R (c.L d)].Nodup := by
  have hLd := h.L_lt d hd
  have s₁ := h.shore_R d hd
  have s₂ := h.shore_R (c.L d) hLd
  have s₃ := h.shore_L d hd
  have ne : ∀ {a b : ℕ}, c.shore.getD a false ≠ c.shore.getD b false → a ≠ b := fun hab e => hab (e ▸ rfl)
  have hR : c.R d ≠ c.R (c.L d) := fun e => hl (h.R_inj hd hLd e).symm
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨hl.symm, ne ?_, ne ?_⟩, ⟨ne ?_, ne ?_⟩, hR⟩ <;>
    simp only [s₁, s₂, s₃] <;> cases c.shore.getD d false <;> decide

theorem length_filter_range_not_mem (n : ℕ) (S : List ℕ) (hS : S.Nodup) (hlt : ∀ i ∈ S, i < n) :
    ((List.range n).filter fun i => !decide (i ∈ S)).length + S.length = n := by
  have hp : ((List.range n).filter fun i => decide (i ∈ S)).Perm S := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hS).2 fun a => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt a h, h⟩⟩
  rw [← hp.length_eq]
  have := List.length_eq_length_filter_add (l := List.range n) (fun i => decide (i ∈ S))
  rw [List.length_range] at this
  omega

/-- **The move removes four darts.** -/
theorem DartCode.FromMap.leafGraph_count {c : DartCode} (h : c.FromMap) {d : ℕ} (hd : d < c.count)
    (hl : c.L d ≠ d) : (c.leafGraph d).count + 4 = c.count := by
  have hlt : ∀ i ∈ [d, c.L d, c.R d, c.R (c.L d)], i < c.count := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl)
    · exact hd
    · exact h.L_lt _ hd
    · exact h.R_lt _ hd
    · exact h.R_lt _ (h.L_lt _ hd)
  have := length_filter_range_not_mem c.count _ (h.leaf_distinct hd hl) hlt
  have e : (List.range c.count).filter (c.leafKeep d) =
      (List.range c.count).filter fun i => !decide (i ∈ [d, c.L d, c.R d, c.R (c.L d)]) := by
    refine List.filter_congr fun i _ => ?_
    simp only [DartCode.leafKeep, DartCode.leafGone, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false]
    by_cases h₁ : i = d <;> by_cases h₂ : i = c.L d <;> by_cases h₃ : i = c.R d <;>
      by_cases h₄ : i = c.R (c.L d) <;> simp [h₁, h₂, h₃, h₄]
  show ((List.range c.count).filter (c.leafKeep d)).length + 4 = c.count
  rw [e]
  simpa using this

theorem sameCycle_shore {c : DartCode} (h : c.FromMap) {i j : ℕ} (hi : i < c.count)
    (hs : c.SameCycle c.L i j) : j < c.count ∧ c.shore.getD j false = c.shore.getD i false := by
  unfold DartCode.SameCycle at hs
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hs
  rw [beq_iff_eq] at hk
  subst hk
  exact h.shore_iterate k hi

/-- **The move at an unshaded doubled leaf leaves darts**: the hub has degree at least four and keeps all but two of
its darts. -/
theorem DartCode.FromMap.leafGraph_count_pos {c : DartCode} (h : c.FromMap) {d : ℕ} (hd : d < c.count)
    (hub : 4 ≤ ((List.range c.count).filter fun i => decide (c.SameCycle c.L (c.R d) i)).length) :
    0 < (c.leafGraph d).count := by
  set H := (List.range c.count).filter fun i => decide (c.SameCycle c.L (c.R d) i)
  have hRd := h.R_lt d hd
  have hnd : H.Nodup := List.nodup_range.filter _
  obtain ⟨i, hiH, hi⟩ : ∃ i ∈ H, i ∉ [c.R d, c.R (c.L d)] := by
    by_contra hc
    push_neg at hc
    have := (List.subperm_of_subset hnd hc).length_le
    simp at this
    omega
  have hmem := List.mem_filter.mp hiH
  have ⟨hilt, hish⟩ := sameCycle_shore h hRd (of_decide_eq_true hmem.2)
  have s₁ := h.shore_R d hd
  have s₃ := h.shore_L d hd
  have keep : c.leafKeep d i = true := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hi
    have h₁ : i ≠ d := fun e => by
      subst e; rw [s₁] at hish; cases hc : c.shore.getD i false <;> simp [hc] at hish
    have h₂ : i ≠ c.L d := fun e => by
      subst e; rw [s₁, s₃] at hish; cases hc : c.shore.getD d false <;> simp [hc] at hish
    simp [DartCode.leafKeep, DartCode.leafGone, h₁, h₂, hi.1, hi.2]
  show 0 < ((List.range c.count).filter (c.leafKeep d)).length
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem.1, keep⟩)

/-- **The remaining graph after the move at an unshaded doubled leaf is not empty**, so this move never closes the
record. -/
theorem wlpStep_count_pos {K : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt' letters' bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ} (hc : r.graph.FromMap)
    (hd : d < r.graph.count)
    (hub : 4 ≤ ((List.range r.graph.count).filter fun i =>
      decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)).length)
    (h : wlpStep ops lk r d = some r') : 0 < r'.graph.count := by
  rw [(wlpStep_eq h).1]
  exact hc.leafGraph_count_pos hd hub

/-- **The move at a doubled leaf removes four darts.** -/
theorem wlpStep_count {K : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt' letters' bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ} (hc : r.graph.FromMap) (hd : d < r.graph.count)
    (hl : r.graph.L d ≠ d) (h : wlpStep ops lk r d = some r') : r'.graph.count + 4 = r.graph.count := by
  rw [(wlpStep_eq h).1]
  exact hc.leafGraph_count hd hl

end SymPlGH.Paper.Section14Record
