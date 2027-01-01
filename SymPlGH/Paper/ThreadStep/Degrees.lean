module

public import SymPlGH.Hardness.Sorted.ThreadValue

/-!
# One step of a thread: the degrees

The degrees of the vertices of the graph before and after one step, read on
the column parts of the threaded map (`Thread.Part`, `Thread.Step`). An edge
of the map counts once in the degree, a conjugate edge `h - 1` times, where
`h ≥ 1` is the full period (`edgeDeg`). At a step at the column vertex `c`
with the rows `r` and `r'`:

* the new column vertex `c*` has degree `2h` (`partDeg_cstar`);
* the degree of `c` does not change (`partDeg_trunk_step`,
  `partDeg_resplit`), in particular not modulo `h`;
* the degree of every row grows by `h` for each of `r`, `r'` that it is
  (`rowDeg_step`): the degree of `r` grows by `h` (`rowDeg_step_r`), and a
  new row `r'` has degree `h` (`rowDeg_step_r'`).

`step_degrees` collects the four statements.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadStep

open SymPlGH.Hardness.Sorted.Thread

variable {ι κ : Type}

/-- The degree of an edge of the map in the graph: an edge counts once, a
conjugate edge, which stands for `h - 1` parallel edges, counts `h - 1`
times. -/
def edgeDeg (h : ℕ) (x : Edge) : ℕ := if x.2 then 1 else h - 1

/-- An edge and a conjugate edge together count `h`. -/
theorem edgeDeg_add_not (h : ℕ) (hh : 1 ≤ h) (x : Edge) (r' : ℕ) :
    edgeDeg h x + edgeDeg h (r', !x.2) = h := by
  obtain ⟨r, b⟩ := x
  cases b <;> simp [edgeDeg] <;> omega

/-- The edges of a column part. -/
def edges : Part ι κ → List Edge
  | .trunk _ _ es => es
  | .empty _ _ e₁ e₂ e₃ e₄ => [e₁, e₂, e₃, e₄]

/-- The column of a part. -/
def colOf : Part ι κ → κ
  | .trunk col _ _ => col
  | .empty col _ _ _ _ _ => col

/-- The degree of a column vertex in the graph. -/
def partDeg (h : ℕ) (p : Part ι κ) : ℕ := ((edges p).map (edgeDeg h)).sum

/-- The contribution of one edge to the degree of the row `x`. -/
def rowEdgeDeg (h x : ℕ) (y : Edge) : ℕ := if y.1 = x then edgeDeg h y else 0

/-- The degree of the row `x` in the graph of a network: the edges at `x`
over all column parts. -/
def rowDeg (h : ℕ) (N : List (Part ι κ)) (x : ℕ) : ℕ :=
  (N.map fun p => ((edges p).map (rowEdgeDeg h x)).sum).sum

theorem rowDeg_perm (h : ℕ) {N N' : List (Part ι κ)} (hN : N.Perm N') (x : ℕ) :
    rowDeg h N x = rowDeg h N' x :=
  (hN.map _).sum_eq

theorem rowDeg_cons (h : ℕ) (p : Part ι κ) (N : List (Part ι κ)) (x : ℕ) :
    rowDeg h (p :: N) x = ((edges p).map (rowEdgeDeg h x)).sum + rowDeg h N x := by
  simp [rowDeg]

/-- The edge list of a trunk from which `f` and then `t` are taken. -/
theorem perm_erase_erase {es : List Edge} {f t : Edge} (hf : f ∈ es) (ht : t ∈ es.erase f) :
    es.Perm (f :: t :: (es.erase f).erase t) :=
  (List.perm_cons_erase hf).trans (List.Perm.cons f (List.perm_cons_erase ht))

/-- The four edges of a part carrying the matched pair `(f, t)`, the other
being `(o₁, o₂)`. -/
theorem HasPair.edges_perm {p : Part ι κ} {o₁ o₂ f t : Edge} (hp : HasPair p o₁ o₂ f t) :
    (edges p).Perm [f, t, o₁, o₂] := by
  obtain ⟨col, rfl | rfl | rfl | rfl⟩ := hp
  · exact List.perm_append_comm (l₁ := [o₁, o₂]) (l₂ := [f, t])
  · exact (List.perm_append_comm (l₁ := [o₁, o₂]) (l₂ := [t, f])).trans (List.Perm.swap f t [o₁, o₂])
  · exact List.Perm.refl _
  · exact List.Perm.swap f t [o₁, o₂]

/-- **The new column vertex `c*` has degree `2h`**: its four edges are two
pairs of an edge and a conjugate edge. -/
theorem partDeg_cstar (h : ℕ) (hh : 1 ≤ h) (col : κ) (fz : Bool) (f t : Edge) (r r' : ℕ) :
    partDeg h (Part.empty (ι := ι) col fz t (r, !t.2) (r', !f.2) f) = 2 * h := by
  have h1 := edgeDeg_add_not h hh t r
  have h2 := edgeDeg_add_not h hh f r'
  simp only [partDeg, edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The degree of `c` does not change at a step at a trunk**: it loses
the edges `f`, `t` and receives edges of the same kinds to `r'`, `r`. -/
theorem partDeg_trunk_step (h : ℕ) (col : κ) (fld : ι → ℂ) {es : List Edge} {f t : Edge}
    (hf : f ∈ es) (ht : t ∈ es.erase f) (r r' : ℕ) :
    partDeg h (Part.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) =
      partDeg h (Part.trunk col fld es) := by
  simp only [partDeg, edges]
  rw [((perm_erase_erase hf ht).map (edgeDeg h)).sum_eq]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  simp only [edgeDeg]
  omega

/-- **The degree of `c` does not change at a step at an empty part**. -/
theorem partDeg_resplit (h : ℕ) {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge}
    (hp : HasPair p o₁ o₂ f t) (r r' : ℕ) :
    partDeg h (Part.empty (ι := ι) col false o₁ o₂ (r', f.2) (r, t.2)) = partDeg h p := by
  simp only [partDeg]
  rw [((HasPair.edges_perm hp).map (edgeDeg h)).sum_eq]
  simp only [edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeDeg]
  omega

/-- **The degrees of the rows after a step**: the degree of every row `x`
grows by `h` if `x = r` and by `h` if `x = r'`. -/
theorem rowDeg_step (h : ℕ) (hh : 1 ≤ h) {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}
    (hs : Step N N' f t r r') (x : ℕ) :
    rowDeg h N' x = rowDeg h N x + (if r = x then h else 0) + (if r' = x then h else 0) := by
  have hr : rowEdgeDeg h x (r, t.2) + rowEdgeDeg h x (r, !t.2) = if r = x then h else 0 := by
    unfold rowEdgeDeg
    split_ifs
    · exact edgeDeg_add_not h hh (r, t.2) r
    · rfl
  have hr' : rowEdgeDeg h x (r', f.2) + rowEdgeDeg h x (r', !f.2) = if r' = x then h else 0 := by
    unfold rowEdgeDeg
    split_ifs
    · exact edgeDeg_add_not h hh (r', f.2) r'
    · rfl
  cases hs with
  | trunk hN hf ht =>
    rename_i rest col fld es
    rw [rowDeg_perm h hN, rowDeg_cons, rowDeg_cons, rowDeg_cons]
    simp only [edges]
    rw [((perm_erase_erase hf ht).map (rowEdgeDeg h x)).sum_eq]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    rw [rowDeg_perm h hN, rowDeg_cons, rowDeg_cons, rowDeg_cons]
    rw [((HasPair.edges_perm hp).map (rowEdgeDeg h x)).sum_eq]
    simp only [edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **The degree of `r` grows by `h`**. -/
theorem rowDeg_step_r (h : ℕ) (hh : 1 ≤ h) {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}
    (hs : Step N N' f t r r') (hrr : r ≠ r') : rowDeg h N' r = rowDeg h N r + h := by
  rw [rowDeg_step h hh hs r]
  simp [Ne.symm hrr]

/-- A row at which no edge of the network ends has degree zero. -/
theorem rowDeg_eq_zero (h : ℕ) {N : List (Part ι κ)} {x : ℕ}
    (hx : ∀ p ∈ N, ∀ y ∈ edges p, y.1 ≠ x) : rowDeg h N x = 0 := by
  unfold rowDeg
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  refine List.sum_eq_zero fun m hm => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  simp [rowEdgeDeg, hx p hp y hy]

/-- **A new row `r'` has degree `h`**. -/
theorem rowDeg_step_r' (h : ℕ) (hh : 1 ≤ h) {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}
    (hs : Step N N' f t r r') (hrr : r ≠ r') (hnew : ∀ p ∈ N, ∀ y ∈ edges p, y.1 ≠ r') :
    rowDeg h N' r' = h := by
  rw [rowDeg_step h hh hs r', rowDeg_eq_zero h hnew]
  simp [hrr]

/-- **The degrees at one step** (one step, part (i), the sentence on
degrees). A step replaces one column part `p` of `c` by a part `p'` of `c`
and the new part `c*`, and then: `c*` has degree `2h`, the degree of `c`
does not change, the degree of `r` grows by `h`, and a new row `r'` has
degree `h`. -/
theorem step_degrees (h : ℕ) (hh : 1 ≤ h) {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}
    (hs : Step N N' f t r r') (hrr : r ≠ r') (hnew : ∀ p ∈ N, ∀ y ∈ edges p, y.1 ≠ r') :
    (∃ (p p' : Part ι κ) (rest : List (Part ι κ)) (col : κ) (fz : Bool),
      N.Perm (p :: rest) ∧ N' = p' :: .empty col fz t (r, !t.2) (r', !f.2) f :: rest ∧
      colOf p = col ∧ colOf p' = col ∧
      partDeg h (Part.empty (ι := ι) col fz t (r, !t.2) (r', !f.2) f) = 2 * h ∧
      partDeg h p' = partDeg h p) ∧
    rowDeg h N' r = rowDeg h N r + h ∧ rowDeg h N' r' = h := by
  refine ⟨?_, rowDeg_step_r h hh hs hrr, rowDeg_step_r' h hh hs hrr hnew⟩
  cases hs with
  | trunk hN hf ht =>
    rename_i rest col fld es
    exact ⟨_, _, rest, col, false, hN, rfl, rfl, rfl, partDeg_cstar h hh col false _ _ _ _,
      partDeg_trunk_step h col fld hf ht _ _⟩
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    obtain ⟨fz, e₁, e₂, e₃, e₄, rfl⟩ := hcol
    exact ⟨_, _, rest, col, true, hN, rfl, rfl, rfl, partDeg_cstar h hh col true _ _ _ _,
      partDeg_resplit h hp _ _⟩

end SymPlGH.Paper.ThreadStep
