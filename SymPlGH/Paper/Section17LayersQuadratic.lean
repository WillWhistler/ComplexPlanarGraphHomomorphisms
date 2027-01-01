module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameEvaluation

/-!
# Lemma 17.22: the diagram has a number of layers at most quadratic in `|V| + |E|`

The closed diagram of a nonempty connected input is the compiled expression of its plane tree code: the root
coupon followed by the layers of the compiled groups (`compiledExprOf`, `compiledExpr`, `Group.layers`). Its number
of layers is `diagramLayers`, the number of layers of the groups and the root. For a correct plane tree code of a
graph with `|V|` vertices and `|E|` edges and a collector whose blocks are nonempty words rearranging the lines,
there are at most `|V|` blocks, at most `|V|²` exchanges of neighbouring lines, at most `L (3 L + 5) + 2 L + 3`
groups of the scan of the walk of length `L = 2 |E|` (each step brings a line across at most `L` legs), and `|E|`
caps or fewer; every group has at most five layers. So the number of layers is at most `200 (|V| + |E|)²`
(`diagramLayers_le`).

`diagram_in_layers` is Lemma 17.22 on the physical record tables: the value identity
`ι(Z(G)) = c(G) · val(e(G))` (with `c(G) = 0` when the collection fails, the case certified by Lemma 17.9), the
programs computing the groups of the diagram and the factor, and the quadratic bound.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement

variable {N : ℕ} {W : Type}

/-- **The number of layers of the closed diagram** of a list of groups: the layers of the groups and the root. -/
def diagramLayers (words : W → List (LineLetter N)) (groups : List (Group N W)) : ℕ :=
  (groups.flatMap (Group.layers words)).length + 1

section Groups

variable (words : W → List (LineLetter N))

theorem sortPorts_length_le (w : List (CompiledLetter N)) : (sortPorts w).length ≤ w.length := by
  unfold sortPorts
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem role_io_le (k : CompiledRole N W) (hk : ∀ b, k ≠ .block b) :
    k.input.length ≤ 2 ∧ (k.output words).length ≤ 2 := by
  cases k with
  | block b => exact absurd rfl (hk b)
  | _ => simp [CompiledRole.input, CompiledRole.output]

theorem guarded_layers_le (pos : ℕ) (k : CompiledRole N W) (hk : ∀ b, k ≠ .block b) :
    ((Group.guarded pos k).layers words).length ≤ 5 := by
  have h := role_io_le words k hk
  have h1 := sortPorts_length_le k.input
  have h2 := sortPorts_length_le (k.output words)
  simp only [Group.layers, List.length_append, List.length_map, List.length_singleton]
  omega

theorem plain_layers (pos : ℕ) (k : CompiledRole N W) : ((Group.plain pos k).layers words).length = 1 := rfl

theorem flatMap_length_le {α β : Type} (f : α → List β) (c : ℕ) :
    ∀ gs : List α, (∀ g ∈ gs, (f g).length ≤ c) → (gs.flatMap f).length ≤ c * gs.length
  | [], _ => by simp
  | g :: gs, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := flatMap_length_le f c gs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h g List.mem_cons_self
    rw [Nat.mul_succ]
    omega

end Groups

/-! ## The scan -/

section Scan

variable (words : W → List (LineLetter N))

/-- Every group has at most five layers. -/
def SmallGroups (st : ScanState N W) : Prop := ∀ g ∈ st.groups, (g.layers words).length ≤ 5

/-- An operation of the scan keeps the done legs, adds at most `c` groups, and keeps the groups small. -/
def ScanBound (st st' : ScanState N W) (c : ℕ) : Prop :=
  st'.done = st.done ∧ st'.groups.length ≤ st.groups.length + c ∧ (SmallGroups words st → SmallGroups words st')

theorem scanBound_trans {st st' st'' : ScanState N W} {c c' : ℕ} (h : ScanBound words st st' c)
    (h' : ScanBound words st' st'' c') : ScanBound words st st'' (c + c') :=
  ⟨h'.1.trans h.1, by have := h.2.1; have := h'.2.1; omega, fun hs => h'.2.2 (h.2.2 hs)⟩

theorem scanBound_mono {st st' : ScanState N W} {c c' : ℕ} (h : ScanBound words st st' c) (hc : c ≤ c') :
    ScanBound words st st' c' := ⟨h.1, by have := h.2.1; omega, h.2.2⟩

theorem smallGroups_append {st : ScanState N W} (gs : List (Group N W)) (hs : SmallGroups words st)
    (hg : ∀ g ∈ gs, (g.layers words).length ≤ 5) (st' : ScanState N W) (he : st'.groups = st.groups ++ gs) :
    SmallGroups words st' := by
  intro g hg'
  rw [he, List.mem_append] at hg'
  rcases hg' with h | h
  · exact hs g h
  · exact hg g h

theorem scanBound_emit (st : ScanState N W) (gs : List (Group N W)) (hg : ∀ g ∈ gs, (g.layers words).length ≤ 5) :
    ScanBound words st (st.emit gs) gs.length :=
  ⟨rfl, by simp [ScanState.emit], fun hs => smallGroups_append words gs hs hg _ rfl⟩

theorem scanBound_bringLine (st : ScanState N W) : ScanBound words st st.bringLine st.done.length := by
  unfold ScanState.bringLine
  split
  · exact ⟨rfl, by omega, id⟩
  · rename_i ℓ _
    refine ⟨rfl, by simp, fun hs => smallGroups_append words _ hs ?_ _ rfl⟩
    intro g hg
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    exact guarded_layers_le words _ _ fun b h => by cases h

/-- Appending one guarded group of a role that is not a block. -/
theorem scanBound_one (st st' : ScanState N W) (pos : ℕ) (k : CompiledRole N W) (hk : ∀ b, k ≠ .block b)
    (hd : st'.done = st.done) (hgr : st'.groups = st.groups ++ [Group.guarded pos k]) :
    ScanBound words st st' 1 :=
  ⟨hd, by simp [hgr], fun hs => smallGroups_append words _ hs
    (fun g hg => by rw [List.mem_singleton.mp hg]; exact guarded_layers_le words _ _ hk) _ hgr⟩

variable (hN : 0 < N) (steps : List WalkStep)

theorem scanBound_centreEvent (u i : ℕ) (closing : Bool) (st : ScanState N W) :
    ScanBound words st (centreEvent hN steps u i closing st) (2 * st.done.length + 3) := by
  set st1 : ScanState N W := if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] } else st with hst1
  have h1 : ScanBound words st st1 (st.done.length + 1) := by
    rw [hst1]
    split_ifs
    · exact scanBound_trans words (scanBound_bringLine words st)
        (scanBound_one words _ _ _ (.evenField (residue hN (degreeAt steps u))) (fun b h => by cases h) rfl rfl)
    · exact ⟨rfl, by omega, id⟩
  have hd1 : st1.done = st.done := h1.1
  have e : centreEvent hN steps u i closing st =
      if closing then { st1.emit [Group.guarded st1.focus .counit] with items := st1.items.tail }
      else if 2 ≤ legCount steps u - i then
        { st1.emit [Group.guarded st1.focus .copy,
            Group.guarded st1.focus (.cup (outN steps (legPos steps u i)))] with
          items := Item.leg (outN steps (legPos steps u i)) ::
            Item.leg (!outN steps (legPos steps u i)) :: st1.items }
      else
        { st1.bringLine with
          items := Item.leg (outN steps (legPos steps u i)) :: st1.bringLine.items.tail
          groups := st1.bringLine.groups ++
            [Group.guarded st1.bringLine.focus
              (.oddField (residue hN (degreeAt steps u)) (outN steps (legPos steps u i)))] } := rfl
  rw [e]
  split_ifs
  · refine scanBound_mono words (scanBound_trans words h1 (scanBound_emit words st1 _ ?_)) (by simp; omega)
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact guarded_layers_le words _ _ fun b h => by cases h
  · refine scanBound_mono words (scanBound_trans words h1 (scanBound_emit words st1 _ ?_)) (by simp; omega)
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact guarded_layers_le words _ _ fun b h => by cases h
  · refine scanBound_mono words (scanBound_trans words h1 (scanBound_trans words (scanBound_bringLine words st1)
      (scanBound_one words st1.bringLine _ _
        (.oddField (residue hN (degreeAt steps u)) (outN steps (legPos steps u i))) (fun b h => by cases h)
        rfl rfl))) ?_
    rw [hd1]; omega

theorem scanStep_bound (st : ScanState N W) (k : ℕ) :
    (scanStep hN steps st k).done.length ≤ st.done.length + 1 ∧
      (scanStep hN steps st k).groups.length ≤ st.groups.length + (3 * st.done.length + 5) ∧
      (SmallGroups words st → SmallGroups words (scanStep hN steps st k)) := by
  by_cases ht : tagAt steps k = 1
  · simp only [scanStep, ht, ↓reduceIte]
    split_ifs
    · have := scanBound_centreEvent words hN steps (vertexAt steps k) 0 true st
      exact ⟨by rw [this.1]; omega, by have := this.2.1; omega, this.2.2⟩
    · exact ⟨by omega, by omega, id⟩
  · simp only [scanStep, ht, ↓reduceIte]
    set st1 : ScanState N W := (if st.items.head? = some (Item.centre (vertexAt steps k)) then
      centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) with hst1
    have h1 : ScanBound words st st1 (2 * st.done.length + 3) := by
      rw [hst1]
      split_ifs
      · exact scanBound_centreEvent words hN steps _ _ _ st
      · exact ⟨rfl, by omega, id⟩
    have hd1 : st1.done = st.done := h1.1
    have hg1 := h1.2.1
    have hedge : ∀ o : Bool, ScanBound words st1 (st1.emit [Group.guarded st1.focus (.edge o)]) 1 :=
      fun o => scanBound_one words _ _ _ (.edge o) (fun b h => by cases h) rfl rfl
    split_ifs with h2 ho hc
    · have he := hedge (outN steps k)
      refine ⟨by simp [ScanState.emit, hd1], by have := he.2.1; simp only [ScanState.emit] at this ⊢; omega,
        fun hs => ?_⟩
      exact (he.2.2 (h1.2.2 hs))
    · refine ⟨by simp [hd1], by simp only; omega, fun hs => ?_⟩
      exact h1.2.2 hs
    · have h3 := scanBound_trans words (hedge (outN steps k)) (scanBound_bringLine words _)
      refine ⟨?_, ?_, fun hs => ?_⟩
      · change (st1.emit [Group.guarded st1.focus (.edge (outN steps k))]).bringLine.done.length ≤ _
        rw [h3.1, hd1]; omega
      · simp only [List.length_append, List.length_singleton]
        have := h3.2.1
        have hd3 : (st1.emit [Group.guarded st1.focus (.edge (outN steps k))]).done = st.done := hd1
        rw [hd3] at this
        omega
      · exact smallGroups_append words _ (h3.2.2 (h1.2.2 hs))
          (fun g hg => by rw [List.mem_singleton.mp hg]; exact guarded_layers_le words _ _ fun b h => by cases h) _ rfl
    · have h3 := scanBound_trans words (hedge (outN steps k)) (scanBound_emit words _
        [Group.guarded (st1.emit [Group.guarded st1.focus (.edge (outN steps k))]).focus (.split (outN steps k))]
        (fun g hg => by rw [List.mem_singleton.mp hg]; exact guarded_layers_le words _ _ fun b h => by cases h))
      obtain ⟨hd3, hg3, hs3⟩ := h3
      refine ⟨?_, ?_, fun hs => hs3 (h1.2.2 hs)⟩
      · simp only [ScanState.emit]
        rw [hd1]; omega
      · simp only [ScanState.emit, List.length_append, List.length_singleton] at hg3 ⊢
        omega

theorem scan_fold : ∀ (l : List ℕ) (st : ScanState N W),
    (l.foldl (scanStep hN steps) st).done.length ≤ st.done.length + l.length ∧
      (l.foldl (scanStep hN steps) st).groups.length ≤
        st.groups.length + l.length * (3 * (st.done.length + l.length) + 5) ∧
      (SmallGroups words st → SmallGroups words (l.foldl (scanStep hN steps) st))
  | [], st => by simp
  | a :: l, st => by
    rw [List.foldl_cons]
    obtain ⟨d1, g1, s1⟩ := scanStep_bound words hN steps st a
    obtain ⟨d2, g2, s2⟩ := scan_fold l (scanStep hN steps st a)
    have hm := Nat.mul_le_mul_left l.length
      (show 3 * ((scanStep hN steps st a).done.length + l.length) + 5 ≤
        3 * (st.done.length + 1 + l.length) + 5 by omega)
    refine ⟨by simp only [List.length_cons]; omega, ?_, fun hs => s2 (s1 hs)⟩
    simp only [List.length_cons]
    nlinarith

theorem capGroups_bound : ∀ (caps : List ℕ) (done : List (ℕ × Bool)),
    (capGroups done caps : List (Group N W)).length = caps.length ∧
      ∀ g ∈ (capGroups done caps : List (Group N W)), (g.layers words).length ≤ 5
  | [], _ => by simp [capGroups]
  | e :: rest, done => by
    obtain ⟨h1, h2⟩ := capGroups_bound rest ((done.eraseIdx (done.findIdx fun x => x.1 = e)).eraseIdx
      (done.findIdx fun x => x.1 = e))
    refine ⟨by simp [capGroups, h1], fun g hg => ?_⟩
    simp only [capGroups, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact guarded_layers_le words _ _ fun b h => by cases h
    · exact h2 g hg

end Scan

/-! ## The exchanges of lines -/

section Swaps

theorem swapLines_length {α : Type} (l : List α) (i : ℕ) : (swapLines l i).length = l.length := by
  unfold swapLines
  split
  · rename_i a b rest h
    have hl := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at hl
    simp only [List.length_append, List.length_take, List.length_cons]
    omega
  · rfl

theorem foldl_swapLines_length {α : Type} : ∀ (sw : List ℕ) (l : List α), (sw.foldl swapLines l).length = l.length
  | [], _ => rfl
  | i :: sw, l => by rw [List.foldl_cons, foldl_swapLines_length sw, swapLines_length]

theorem sortSwaps_length {α : Type} [DecidableEq α] : ∀ (ts : List α) (o : ℕ) (cur : List α),
    (sortSwaps o cur ts).length ≤ ts.length * cur.length
  | [], _, _ => by simp [sortSwaps]
  | t :: ts, o, cur => by
    simp only [sortSwaps]
    have ih := sortSwaps_length ts (o + 1) ((bubbleDown o (o + (cur.drop o).idxOf t)).foldl swapLines cur)
    rw [foldl_swapLines_length] at ih
    have hb : (bubbleDown o (o + (cur.drop o).idxOf t)).length ≤ cur.length := by
      simp only [bubbleDown, List.length_map, List.length_range]
      have := List.idxOf_le_length (l := cur.drop o) (a := t)
      simp only [List.length_drop] at this
      omega
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

end Swaps

/-! ## The walk of a correct plane tree code -/

section Walk

variable {steps : List WalkStep}

/-- The number of positions of the walk with a given tag. -/
def tagCount (steps : List WalkStep) (k t : ℕ) : ℕ := ((List.range k).filter fun j => tagAt steps j = t).length

theorem tagCount_succ (k t : ℕ) :
    tagCount steps (k + 1) t = tagCount steps k t + if tagAt steps k = t then 1 else 0 :=
  filter_range_succ_length (fun j => tagAt steps j = t) k

theorem tagCount_sum (hv : ValidWalk steps) : ∀ k ≤ steps.length,
    k = tagCount steps k 0 + tagCount steps k 1 + tagCount steps k 2 := by
  intro k
  induction k with
  | zero => intro _; simp [tagCount]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [tagCount_succ, tagCount_succ, tagCount_succ]
    rcases tag_cases hv (show k < steps.length by omega) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ tagAt steps k = 1),
        ite_eq_right (by omega : ¬ tagAt steps k = 2)]
      omega
    · rw [ite_eq_right (by omega : ¬ tagAt steps k = 0), ite_eq_left h,
        ite_eq_right (by omega : ¬ tagAt steps k = 2)]
      omega
    · rw [ite_eq_right (by omega : ¬ tagAt steps k = 0), ite_eq_right (by omega : ¬ tagAt steps k = 1),
        ite_eq_left h]
      omega

theorem stack_length (hv : ValidWalk steps) : ∀ k ≤ steps.length,
    (stackState steps k).1.length + tagCount steps k 1 = 1 + tagCount steps k 0 := by
  intro k
  induction k with
  | zero => intro _; simp [stackState_zero, tagCount]
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    have ih' := ih (by omega)
    rw [tagCount_succ, tagCount_succ]
    rcases tag_cases hv hk' with h | h | h
    · rw [stackState_succ_down hk' h, ite_eq_right (by omega : ¬ tagAt steps k = 1), ite_eq_left h, List.length_cons]
      omega
    · have h2 := hv.up_ok k hk' h
      rw [stackState_succ_up hk' h, ite_eq_left h, ite_eq_right (by omega : ¬ tagAt steps k = 0), List.length_tail]
      omega
    · rw [stackState_succ_leg hk' h, ite_eq_right (by omega : ¬ tagAt steps k = 1),
        ite_eq_right (by omega : ¬ tagAt steps k = 0)]
      omega

variable {g : GraphCode} {code : PlaneTreeCode}
  (hc : PlaneTreeCorrectOn (farOne g.edges) ((List.range g.vertices).map fun i => (false, i))
    g.edges.length (legsOne g.edges) code)
include hc

/-- The vertices of the walk are the vertices of the graph. -/
theorem vertexCountN_of_correct : vertexCountN code.2.1 = g.vertices := by
  have hv : ValidWalk code.2.1 := validWalk_of_correct hc
  obtain ⟨st, hst, hlen, -, -, -, -⟩ := walk_names (farOne g.edges) code.1 hv hc.replays code.2.1.length le_rfl
  rw [List.take_length] at hst
  have hV : st.entered.length = vertexCountN code.2.1 := by
    rw [hlen, next_eq_childAt hv _ le_rfl, vertexCountN_eq]
  rw [← hV, (hc.entered st hst).length_eq]
  simp

/-- The walk has two steps per edge and at most as many caps as edges. -/
theorem walk_length_of_correct : code.2.1.length = 2 * g.edges.length ∧ code.2.2.length ≤ g.edges.length := by
  have hv : ValidWalk code.2.1 := validWalk_of_correct hc
  obtain ⟨st, hst, -, -, -, hlegs, -⟩ := walk_names (farOne g.edges) code.1 hv hc.replays code.2.1.length le_rfl
  rw [List.take_length] at hst
  have hcaps := capRun_length _ _ (hc.caps st hst)
  have h2 : tagCount code.2.1 code.2.1.length 2 = 2 * code.2.2.length := by
    unfold tagCount
    rw [← hcaps, hlegs, List.length_map]
  have hE := compiledEdgeCount_of_correct hc
  unfold compiledEdgeCount at hE
  have h0 : (code.2.1.filter fun s => s.1 = 0).length = tagCount code.2.1 code.2.1.length 0 := by
    rw [filter_length_range (fun s : WalkStep => s.1 = 0) (0, 0)]
    rfl
  have hsum := tagCount_sum hv _ le_rfl
  have hstk := stack_length hv _ le_rfl
  rw [hv.returns] at hstk
  simp only [List.length_singleton] at hstk
  constructor <;> omega

end Walk

/-! ## The bound -/

section Bound

variable (hN : 0 < N) (words : W → List (LineLetter N))

theorem consumedLines_length (steps : List WalkStep) : (consumedLines hN steps).length = vertexCountN steps := by
  simp [consumedLines, consumptionOrder]

theorem blocks_length_le : ∀ (bs : List W), (∀ b ∈ bs, words b ≠ []) → bs.length ≤ (bs.flatMap words).length
  | [], _ => by simp
  | b :: bs, h => by
    have := blocks_length_le bs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb : 0 < (words b).length := List.length_pos_iff.mpr (h b List.mem_cons_self)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem all_small_layers (gs : List (Group N W)) (h : ∀ g ∈ gs, (g.layers words).length ≤ 5) :
    (gs.flatMap (Group.layers words)).length ≤ 5 * gs.length :=
  flatMap_length_le _ 5 gs h

/-- **The groups of a walk with collected blocks**: their number, and every group has at most five layers. -/
theorem compiledGroups_bound (steps : List WalkStep) (caps : List ℕ) (blocks : List W) :
    (compiledGroups hN steps words caps blocks).length ≤ blocks.length +
        (consumedLines hN steps).length * (blocks.flatMap words).length +
        (steps.length * (3 * steps.length + 5) + (2 * steps.length + 3)) + caps.length ∧
      ∀ g ∈ compiledGroups hN steps words caps blocks, (g.layers words).length ≤ 5 := by
  set st0 : ScanState N W := ScanState.mk (consumedLines hN steps).reverse [] [Item.centre 0] [] with hst0
  set st1 := (List.range steps.length).foldl (scanStep hN steps) st0 with hst1
  obtain ⟨d1, g1, s1⟩ := scan_fold words hN steps (List.range steps.length) st0
  rw [← hst1] at d1 g1 s1
  simp only [List.length_range, hst0, List.length_nil, zero_add] at d1 g1
  have s1' := s1 (fun g hg => by simp [hst0] at hg)
  set st2 := if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1 with hst2
  have h2 : st2.groups.length ≤ steps.length * (3 * steps.length + 5) + (2 * steps.length + 3) ∧
      SmallGroups words st2 := by
    rw [hst2]
    split_ifs
    · have := scanBound_centreEvent words hN steps 0 0 true st1
      exact ⟨by have := this.2.1; nlinarith, this.2.2 s1'⟩
    · exact ⟨by omega, s1'⟩
  obtain ⟨hc1, hc2⟩ := capGroups_bound words caps st2.done
  have hsw := sortSwaps_length (consumedLines hN steps).reverse 0 (blocks.flatMap words)
  rw [List.length_reverse] at hsw
  refine ⟨?_, ?_⟩
  · simp only [compiledGroups, List.length_append, List.length_map, List.length_zipIdx]
    rw [← hst0, ← hst1, ← hst2, hc1]
    omega
  · intro g hg
    simp only [compiledGroups, List.mem_append, List.mem_map] at hg
    rw [← hst0, ← hst1, ← hst2] at hg
    rcases hg with ((⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | hg) | hg
    · simp [plain_layers]
    · simp [plain_layers]
    · exact h2.2 g hg
    · exact hc2 g hg

/-- **Lemma 17.22, the number of layers.** For a correct plane tree code of a graph with `|V|` vertices and `|E|`
edges, and a collector whose blocks are nonempty words that rearrange the lines, the closed diagram has at most
`200 (|V| + |E|)²` layers. -/
theorem diagramLayers_le (collect : List (LineLetter N) → Option (List W))
    (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap words).Perm occ)
    (hne : ∀ occ bs, collect occ = some bs → ∀ b ∈ bs, words b ≠ [])
    {g : GraphCode} {code : PlaneTreeCode}
    (hc : PlaneTreeCorrectOn (farOne g.edges) ((List.range g.vertices).map fun i => (false, i))
      g.edges.length (legsOne g.edges) code) :
    diagramLayers words (compiledGroupsOf hN words collect code) ≤ 200 * (g.vertices + g.edges.length) ^ 2 := by
  have hV := vertexCountN_of_correct hc
  obtain ⟨hL, hC⟩ := walk_length_of_correct hc
  have hV1 : 1 ≤ g.vertices := by rw [← hV]; unfold vertexCountN; omega
  have hsq : 1 ≤ (g.vertices + g.edges.length) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hcounit : diagramLayers words [Group.guarded 0 (CompiledRole.counit : CompiledRole N W)] ≤
      200 * (g.vertices + g.edges.length) ^ 2 := by
    have : diagramLayers words [Group.guarded 0 (CompiledRole.counit : CompiledRole N W)] = 3 := by
      simp [diagramLayers, Group.layers, sortPorts, CompiledRole.input, CompiledRole.output]
    omega
  unfold compiledGroupsOf
  split_ifs
  · exact hcounit
  · split
    · exact hcounit
    · rename_i blocks hcol
      obtain ⟨hn, hs⟩ := compiledGroups_bound hN words code.2.1 code.2.2 blocks
      have hl := all_small_layers words _ hs
      have hperm := (hcollect _ _ hcol).length_eq
      have hb := blocks_length_le words blocks (hne _ _ hcol)
      rw [hperm, consumedLines_length, hV] at hb hn
      rw [hL] at hn
      unfold diagramLayers
      set E := g.edges.length
      set V := g.vertices
      have hm : 2 * E * (3 * (2 * E) + 5) ≤ 20 * (V + E) ^ 2 := by nlinarith
      have hm2 : V * V ≤ (V + E) ^ 2 := by nlinarith
      have hlin : V + E ≤ (V + E) ^ 2 := Nat.le_self_pow (by norm_num) _
      have hl' : (List.flatMap (Group.layers words) (compiledGroups hN code.2.1 words code.2.2 blocks)).length ≤
          5 * (V + V * V + (2 * E * (3 * (2 * E) + 5) + (2 * (2 * E) + 3)) + E) := by
        have : (compiledGroups hN code.2.1 words code.2.2 blocks).length ≤
            V + V * V + (2 * E * (3 * (2 * E) + 5) + (2 * (2 * E) + 3)) + E := by omega
        omega
      have : 5 * (V + V * V + (2 * E * (3 * (2 * E) + 5) + (2 * (2 * E) + 3)) + E) + 1 ≤
          200 * (V + E) ^ 2 := by nlinarith
      omega

end Bound

/-! ## The blocks of the collector are nonempty -/

section Collect

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (charge : LineLetter N → G)

theorem collect_foldl_ne : ∀ (occ : List (LineLetter N)) (st : CollectState N G), (∀ b ∈ st.2.2.2, b ≠ []) →
    ∀ b ∈ (occ.foldl (collectStep charge) st).2.2.2, b ≠ []
  | [], _, h => h
  | x :: occ, st, h => by
    rw [List.foldl_cons]
    refine collect_foldl_ne occ _ ?_
    unfold collectStep
    dsimp only
    split_ifs
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact h b hb
      · rw [List.mem_singleton.mp hb]; simp
    · exact h

/-- **The collected blocks are nonempty words.** -/
theorem collectBlocks_ne (occ : List (LineLetter N)) (bs : List (LineBlock charge))
    (h : collectBlocks charge occ = some bs) : ∀ b ∈ bs, b.val ≠ [] := by
  have e := collectBlocks_map charge occ
  rw [h, Option.map_some] at e
  unfold collectWords at e
  dsimp only at e
  split_ifs at e
  intro b hb
  have hmem : b.val ∈ (occ.foldl (collectStep charge) collectInit).2.2.2 := by
    rw [← Option.some_inj.mp e]
    exact List.mem_map_of_mem hb
  exact collect_foldl_ne charge occ collectInit (by simp [collectInit]) _ hmem

end Collect

/-! ## Lemma 17.22 on the physical record tables -/

namespace Ribbon

open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, SymPlGH.Evaluation.Parity.liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **Lemma 17.22, the diagram.** On the physical record tables, for every nonempty connected input `G` (a plane
graph, drawn by the contour program): the closed diagram `e(G)` is the root followed by the layers of the compiled
groups of the plane tree code; a program computes these groups in polynomial time, and another computes the factor
`c(G)`; the number of layers is at most `200 (|V| + |E|)²`; and `ι(Z(G)) = c(G) · val(e(G))`, with `c(G) = 0` and
`Z(G) = 0` when the lines cannot be collected into blocks of trivial charge (the vanishing of Lemma 17.9). -/
theorem diagram_in_layers :
    (∀ G, compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G) =
      compiledExpr (physRoles T R)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))) ∧
    (∀ G, (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos physRoleCode).run G =
      (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G)).map
        (encodeGroup physRoleCode)) ∧
    (∀ G, (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (1 : R.L.K) (physSingleIn T R) (fun _ => 1)).run G = physScalar T R G) ∧
    (∀ G : NonemptyConnectedPublicGraphInput,
      diagramLayers (physRoles T R).words
          (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G)) ≤
        200 * (G.val.val.val.vertices + G.val.val.val.edges.length) ^ 2) ∧
    (∀ G, R.ι (value P G.val.val) = physScalar T R G *
      (physTables T R).value (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) ∧
    (∀ G, physCollect (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
        (hW₀ := hW₀) (consumedLines Lf.toPeriodicLift.period_pos (physCode G).2.1) = none →
      physScalar T R G = 0 ∧ value P G.val.val = 0) := by
  refine ⟨fun G => rfl, physGroups_run T R, physScalar_run T R, fun G => ?_, phys_value T R, fun G hG => ?_⟩
  · exact diagramLayers_le _ (physRoles T R).words physCollect (fun occ bs h => physCollect_perm T R occ bs h)
      (fun occ bs h b hb => collectBlocks_ne _ occ bs h b hb) (recordTreeCode_correct mapContourProgram G)
  · have h0 : physScalar T R G = 0 := by
      simp only [physScalar, compiledScalar, hG]
    refine ⟨h0, ?_⟩
    have h := phys_value T R G
    rw [h0, zero_mul] at h
    exact (map_eq_zero_iff R.ι R.ι.injective).mp h

end Ribbon

end SymPlGH.Paper.Section17
