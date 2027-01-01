module

public import SymPlGH.Paper.Section14RecordMoveM2AssemblyCounts
public import SymPlGH.Paper.Section14RecordMoveM2RotAgreeStage
public import SymPlGH.Paper.Section14RecordMoveM2DenotesClose

/-!
# The bounds of the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The contraction rotates a content, contracts with its cups and may close the cups (`m2Op`). The rotation writes at
most two nodes of the program for each item read first (`m2RotStage_programNodes_le`), and five expressions
(`m2RotStage_exprNodes_le`); the items read first are items of a face, at most the items of the readings
(`m2RotItems_length_le`). The core writes the string of the pieces of the moved interval and at most three nodes for
the normal form (`m2Core_program_le_of`); the moved interval has at most the nodes of the trees, its two stretches
lying on distinct darts (`m2Interval_nodes_le`), so its pieces and their duals are at most three for each node. The
closing writes one node of the program and two expressions (`m2CloseStage_programNodes_le`). So the contraction
keeps the bounds of a move (`M2Run.m2Op_bounds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The program written by the rotation and the closing -/

theorem pushNodeS_length_le (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    (pushNodeS ws acc p inv).2.length ≤ ws.length + 2 := by
  cases acc <;> cases inv <;> simp [pushNodeS]

theorem pushAll_length_le (ws : WordProgram) : ∀ l : List (ℕ × Bool),
    (pushAll ws l).2.length ≤ ws.length + 2 * l.length
  | [] => by simp [pushAll]
  | x :: xs => by
    have := pushAll_length_le ws xs
    have h := pushNodeS_length_le (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    simp only [pushAll, List.length_cons]
    omega

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_program (s : Record) (fi p k : ℕ) : (s.rotFace ops fi p k).program = s.program := by
  unfold Record.rotFace
  split
  · rfl
  · rename_i fm _
    show (s.pushExprs (rotateNodes ops s fm p k)).program = s.program
    exact (pushExprs_fields_m2r s _).2.2.2.2.1

theorem rotFace_exprs_le (s : Record) (fi p k : ℕ) : (s.rotFace ops fi p k).exprs.length ≤ s.exprs.length + 5 := by
  unfold Record.rotFace
  split
  · omega
  · rename_i fm _
    show (s.pushExprs (rotateNodes ops s fm p k)).exprs.length ≤ _
    rw [Record.pushExprs_length]
    simp [rotateNodes]

/-- **The rotation stage writes at most two nodes of the program for each item read first.** -/
theorem m2RotStage_programNodes_le (r : Record) (d : ℕ) :
    (m2RotStage ops r d).programNodes ≤ r.programNodes + 2 * (r.m2RotItems d).length := by
  unfold m2RotStage Record.programNodes
  split
  · rw [rotFace_program]
    show (pushAll r.program (wlpDualPairs (r.m2RotItems d))).2.length ≤ _
    have := pushAll_length_le r.program (wlpDualPairs (r.m2RotItems d))
    simpa [wlpDualPairs] using this
  · omega

/-- **The rotation stage writes at most five expressions.** -/
theorem m2RotStage_exprNodes_le (r : Record) (d : ℕ) : (m2RotStage ops r d).exprNodes ≤ r.exprNodes + 5 := by
  unfold m2RotStage Record.exprNodes
  split
  · exact rotFace_exprs_le ops _ _ _ _
  · omega

end Ops

theorem m2CloseStage_programNodes_le (dead : Bool) (top pos y : ℕ) (r₂ : Record) :
    (m2CloseStage dead top pos y r₂).programNodes ≤ r₂.programNodes + 1 ∧
      (m2CloseStage dead top pos y r₂).exprNodes ≤ r₂.exprNodes + 2 := by
  unfold m2CloseStage Record.programNodes Record.exprNodes
  split
  · simp
  · omega

/-! ## The items read first -/

theorem length_reverse_flatten_m2b {α : Type} (l : List (List α)) : l.reverse.flatten.length = l.flatten.length := by
  simp [List.length_flatten, List.map_reverse, List.sum_reverse]

theorem length_flatten_drop_m2b {α : Type} (l : List (List α)) (i : ℕ) :
    (l.drop i).flatten.length ≤ l.flatten.length := by
  rw [List.length_flatten, List.length_flatten]
  exact ((List.drop_sublist i l).map List.length).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The items read first are at most the items of the readings.** -/
theorem m2RotItems_length_le (r : Record) (d : ℕ) : (r.m2RotItems d).length ≤ r.items := by
  rw [Record.items_eq_length]
  unfold Record.m2RotItems
  rw [List.length_map, length_reverse_flatten_m2b]
  refine (length_flatten_drop_m2b _ _).trans ?_
  unfold Record.m2White
  cases hf : r.faces[r.m2WhiteIdx d]? with
  | none => simp [List.getD, hf]
  | some f =>
    have hm : f ∈ r.faces := List.mem_of_getElem? hf
    simp only [List.getD, hf, Option.getD_some]
    unfold Record.allItems
    rw [List.flatMap_def]
    exact (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun f => f.2.1.flatten) hm)).length_le

/-! ## The nodes of the moved interval -/

theorem lookup_sum_le_m2b {β : Type} (g : β → ℕ) : ∀ (S : List (ℕ × β)) (a : ℕ),
    ((S.lookup a).map g).getD 0 ≤ (S.map fun s => g s.2).sum
  | [], _ => by simp
  | (k, l) :: S, a => by
    have ih := lookup_sum_le_m2b g S a
    simp only [List.lookup_cons, List.map_cons, List.sum_cons]
    split <;> simp_all <;> omega

theorem two_lookups_le_m2b {β : Type} (g : β → ℕ) : ∀ (S : List (ℕ × β)), (S.map Prod.fst).Nodup →
    ∀ {a b : ℕ}, a ≠ b → ((S.lookup a).map g).getD 0 + ((S.lookup b).map g).getD 0 ≤ (S.map fun s => g s.2).sum
  | [], _, _, _, _ => by simp
  | (k, l) :: S, hnd, a, b, hab => by
    have hnd' : (S.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have ha := lookup_sum_le_m2b g S a
    have hb := lookup_sum_le_m2b g S b
    have ih := two_lookups_le_m2b g S hnd' hab
    simp only [List.lookup_cons, List.map_cons, List.sum_cons]
    by_cases hka : a = k
    · subst hka
      have hkb : (b == a) = false := by simpa using fun e => hab e.symm
      simp only [beq_self_eq_true, hkb, Option.map_some, Option.getD_some]
      omega
    · by_cases hkb : b = k
      · subst hkb
        have hka' : (a == b) = false := by simpa using hka
        simp only [hka', beq_self_eq_true, Option.map_some, Option.getD_some]
        omega
      · have h₁ : (a == k) = false := by simpa using hka
        have h₂ : (b == k) = false := by simpa using hkb
        simp only [h₁, h₂]
        omega

theorem stretchOf_nodes_eq_m2b (r : Record) (i : ℕ) :
    ((r.stretchOf i).map fun f => f.2.nodes).sum =
      ((r.stretches.lookup i).map fun l => (l.map fun t => t.2.nodes).sum).getD 0 := by
  unfold Record.stretchOf
  cases r.stretches.lookup i <;> rfl

/-- **The moved interval has at most the nodes of the trees**: its stretches lie on the two distinct darts `R z` and
`L z`, and the tree of `z` is a vertex tree unless it is a leg that ends nowhere. -/
theorem m2Interval_nodes_le (r : Record) (z : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup)
    (hbc : r.graph.R z ≠ r.graph.L z) : ((r.m2Interval z).map fun f => f.2.nodes).sum ≤ r.treeNodes := by
  have h₂ := two_lookups_le_m2b (fun l : List (Bool × RTree) => (l.map fun t => t.2.nodes).sum) r.stretches hnd hbc
  rw [← stretchOf_nodes_eq_m2b, ← stretchOf_nodes_eq_m2b] at h₂
  have hv : (r.treeAt z).2.isEmptyEquality = false →
      (r.treeAt z).2.nodes ≤ (r.vertexTrees.map fun v => v.2.nodes).sum := by
    intro hne
    unfold Record.treeAt at hne ⊢
    cases hf : r.vertexTrees.find? (fun v => r.atVertex v.1 z) with
    | none => rw [hf] at hne; simp [RTree.isEmptyEquality] at hne
    | some v =>
      simp only [Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ × RTree => v.2.nodes)
        (List.mem_of_find?_eq_some hf))
  unfold Record.treeNodes Record.m2Interval
  split
  · simp only [List.append_nil, List.map_append, List.sum_append]
    omega
  · rename_i hne
    have := hv (by simpa using hne)
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega

/-- **The core of the contraction writes the string of the pieces and at most three nodes more.** -/
theorem m2Core_program_le_of {r r' : Record} {d : ℕ} (h : m2Core r d = some r') (hB : Backward r.program)
    (hn₁ : (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d))).Normal ∨
      r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)) = .equality .nil)
    (hn₂ : (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))).Normal ∨
      r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d))) = .equality .nil)
    (hps : ∀ x ∈ intervalPieces (r.m2Interval (r.m2z d)), x.1 < r.program.length) {N : ℕ}
    (hN : (intervalPieces (r.m2Interval (r.m2z d))).length + dualCount (intervalPieces (r.m2Interval (r.m2z d))) ≤ N) :
    r'.programNodes ≤ r.programNodes + N + 3 := by
  have h₁ := m2Merge_norm_program_le (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
    (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2 hn₁ hn₂
    ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)
  have h₂ : (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1.length ≤ r.program.length + N := by
    unfold m2Write
    split_ifs with hne
    · simp only; omega
    · have := (writePieces_spec hB _ hne hps).2.2.2.2
      omega
  unfold Record.programNodes
  rw [m2Core_program_counts h]
  simp only at h₁
  omega

/-! ## The bounds of the contraction -/

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- **The contraction keeps the counts**: as many corner leaves, readout leaves and leaves, two vertex trees and four
darts fewer, and the same exponent. -/
theorem M2Run.m2Op_counts {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (h : m2Op ops r d = some r') :
    r'.treeCorners = r.treeCorners ∧ r'.treeReadouts = r.treeReadouts ∧ r'.treeLeaves = r.treeLeaves ∧
      r'.vertexTrees.length + 2 = r.vertexTrees.length ∧ r'.graph.count + 4 = r.graph.count ∧ r'.q = r.q := by
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  have hA := m2RotStage_agree ops r d
  have hC := m2CloseStage_agree ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
    ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := R.m2Core_counts hu hI hA h₂
  have hT : ∀ f : RTree → ℕ, ((m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂).trees.map f).sum =
      (r₂.trees.map f).sum := fun f => by rw [hC.trees]
  have hq : r₂.q = r.q := by
    unfold m2Core at h₂
    simp only [Option.some.injEq] at h₂
    rw [← h₂]; exact hA.q
  refine ⟨?_, ?_, ?_, by rw [hC.vertexTrees]; exact e₄, by rw [hC.graph]; exact e₅, by rw [hC.q]; exact hq⟩
  · unfold Record.treeCorners; rw [hT]; exact e₁
  · unfold Record.treeReadouts; rw [hT]; exact e₂
  · rw [Record.treeLeaves_eq, Record.treeLeaves_eq] at *
    unfold Record.treeCorners Record.treeReadouts at *
    rw [hT, hT]; omega

/-- The items read first stand at nodes of the program. -/
theorem m2RotItems_below {K : RecordKit} (hI : RunInv K r) : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
  intro x hx
  unfold Record.m2RotItems at hx
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have hit₁ : it ∈ (r.m2White d).2.1.flatten := by
    have h₁ := (List.reverse_perm _).flatten.subset hit
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
    exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop hl, hil⟩
  have hall : it ∈ r.allItems := by
    unfold Record.m2White at hit₁
    cases hf : r.faces[r.m2WhiteIdx d]? with
    | none => simp [List.getD, hf] at hit₁
    | some f =>
      simp only [List.getD, hf, Option.getD_some] at hit₁
      exact List.mem_flatMap.mpr ⟨f, List.mem_of_getElem? hf, hit₁⟩
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hall)
  exact (RTree.mem_ritems t (hI.treesBelow t ht) it hit').2

/-- **The program after the rotation stage refers backwards.** -/
theorem m2RotStage_backward {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r) :
    Backward (m2RotStage ops r d).program := by
  unfold m2RotStage
  split
  · rw [rotFace_program]
    refine (pushAll_spec hI.backward _ fun x hx => ?_).2.1
    simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact m2RotItems_below hI y hy
  · exact hI.backward

/-- **The bounds of a move for the contraction**: the program grows by at most `44 g + 1` nodes and the expressions
(with their base-vector forms) by at most `144 g`, `g = |V| + |E|`; the readout leaves do not grow; the leaves stay at most `2 g`; the
identity `2 (corners + vertices) = darts` is kept, and so are `darts ≤ 2|E|` and `4 · readouts + darts ≤ 4|V| + 2|E|`. -/
theorem M2Run.m2Op_bounds {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (h : m2Op ops r d = some r') {v e : ℕ} (hl : r.treeLeaves ≤ 2 * (v + e))
    (hcr : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) (hce : r.graph.count ≤ 2 * e)
    (hm : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * e) (hv : 0 < v) :
    r'.programNodes ≤ r.programNodes + 44 * (v + e) + 1 ∧ r'.exprNodes ≤ r.exprNodes + 144 * (v + e) ∧
      r'.treeReadouts ≤ r.treeReadouts + 1 ∧ r'.treeLeaves ≤ 2 * (v + e) ∧
      2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count ∧ r'.graph.count ≤ 2 * e ∧
      4 * r'.treeReadouts + r'.graph.count ≤ 4 * v + 2 * e := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, -⟩ := R.m2Op_counts ops hu hI h
  have hT := Record.treeNodes_lt hI.normal hcr hce hm hv
  have hit := (m2RotItems_length_le r d).trans (Record.items_le_ten hI.normal hI.keyed hl)
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  have hA := m2RotStage_agree ops r d
  have p₁ := m2RotStage_programNodes_le ops r d
  have x₁ := m2RotStage_exprNodes_le ops r d
  set r₁ := m2RotStage ops r d with hr₁
  have hT₁ : r₁.treeNodes = r.treeNodes := by unfold Record.treeNodes; rw [hA.vertexTrees, hA.stretches]
  obtain ⟨p₃, x₃⟩ := m2CloseStage_programNodes_le (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  -- the core
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  have hn₁ := rerootAt_vnormal (B := r.keyBound) (hI.normal.1 _ (SymPlGH.Paper.Section14Record.treeAt_mem hx))
    (R.corner_in_ra hu)
  have hn₂ := rerootAt_vnormal (B := r.keyBound) (hI.normal.1 _ (SymPlGH.Paper.Section14Record.treeAt_mem hx'))
    (R.corner_in_rc hu)
  rw [← hA.rerootAt, ← hA.keyBound, ← hA.m2Ra d] at hn₁
  rw [← hA.rerootAt, ← hA.keyBound, ← hA.m2z d, ← hA.graph] at hn₂
  obtain ⟨more₁, hm₁⟩ := hA.program
  have hps : ∀ x ∈ intervalPieces (r₁.m2Interval (r₁.m2z d)), x.1 < r₁.program.length := by
    intro x hx
    rw [hA.m2Interval, hA.m2z] at hx
    have := m2Pieces_below (d := d) hI.toCore x hx
    rw [hm₁, List.length_append]; omega
  have hbc : r.graph.R (r.m2z d) ≠ r.graph.L (r.m2z d) := by
    have hbl : st.C.faceColour (st.S.left R.x₀) = true := R.black
    obtain ⟨hnd4, -⟩ := m2_darts_distinct st.C R.move hbl
    rw [← R.hx, ← enum_right r.graph R.e R.hR, ← enum_left r.graph R.e R.hL]
    intro e
    have hne : st.S.right R.x₀ ≠ st.S.left R.x₀ := by
      intro e'; rw [e'] at hnd4; simp at hnd4
    exact hne (R.e.injective (Fin.ext e))
  have hN : (intervalPieces (r₁.m2Interval (r₁.m2z d))).length +
      dualCount (intervalPieces (r₁.m2Interval (r₁.m2z d))) ≤ 3 * r.treeNodes := by
    rw [hA.m2Interval, hA.m2z]
    have := intervalPieces_le (r.m2Interval (r.m2z d))
    have := m2Interval_nodes_le r (r.m2z d) hI.stretchesKeyed.1 hbc
    omega
  have p₂ := m2Core_program_le_of h₂ (m2RotStage_backward ops hI) hn₁ hn₂ hps hN
  have x₂ := m2Core_exprs_le h₂
  rw [hT₁] at x₂
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end SymPlGH.Paper.Section14Record
