module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsContent
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsFaces
public import SymPlGH.Paper.Section14RecordMoveWBBare
public import SymPlGH.Paper.Section14RecordMoveM2Bounds

/-!
# The shared leaves after the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merge of the unshaded bigon removes items (the two sides of the crossing of the deleted `P`, the items of the
disk) and the crossing of `P`, and writes nodes of the program and of the expressions for the content of the merged
face. A leaf of the old program lies below a root of the record after the merge (a node of an item, a crossing, a
readout leaf, or a port of the expressions) exactly when it lies below a root before (`roots_mergeOp_iff`):

* the nodes that the content of the merged face writes reach only what the items it is written for reach
  (`pushAll_reach`, `Record.MgPortInv`);
* the items of the merged face are those of `U`, of `V` and the near side of the root crossing, whose crossing stays;
* the removed sides of `P` and its crossing are paid for by a port of the expressions above the node of `P`.

So a leaf of the old program is shared after the merge exactly when it was shared before (`sharedLeaf_mergeOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Nodes written for a string of items -/

theorem getD_snoc_self {ws : WordProgram} {n : WordNode ℕ ℕ} : (ws ++ [n]).getD ws.length .empty = n := by
  simp [List.getD_eq_getElem?_getD]

theorem progReach_of_append {ws more : WordProgram} (hB : Backward ws) {p q : ℕ} (hp : p < ws.length)
    (h : ProgReach (ws ++ more) p q) : ProgReach ws p q := (progReach_append hB more hp).mp h

/-- **A node written for a string of items reaches only what the nodes of the items reach**, among the old nodes. -/
theorem pushAll_reach {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → ∀ P, (pushAll ws l).1 = some P → ∀ q, q < ws.length →
      ProgReach (pushAll ws l).2 P q → ∃ x ∈ l, ProgReach ws x.1 q
  | [], _, P, hP, _, _, _ => by simp [pushAll] at hP
  | x :: xs, hl, P, hP, q, hq, hr => by
    obtain ⟨⟨more, hm⟩, hB', hacc, -, -⟩ := pushAll_spec hB xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < ws.length := hl x List.mem_cons_self
    set ws' := (pushAll ws xs).2 with hws'
    have hxl : x.1 < ws'.length := by rw [hm, List.length_append]; omega
    have hql : q < ws'.length := by rw [hm, List.length_append]; omega
    have back : ∀ {a : ℕ}, a < ws.length → ProgReach ws' a q → ProgReach ws a q := fun ha h => by
      rw [hm] at h; exact progReach_of_append hB ha h
    have ih : ∀ P', (pushAll ws xs).1 = some P' → ProgReach ws' P' q → ∃ y ∈ x :: xs, ProgReach ws y.1 q :=
      fun P' hP' h => by
        obtain ⟨y, hy, h'⟩ := pushAll_reach hB xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)) P' hP' q hq h
        exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩
    simp only [pushAll, Option.some.injEq] at hP hr
    rw [← hws'] at hP hr
    obtain ⟨p, inv⟩ := x
    simp only at hx hxl back hP hr
    cases hacc' : (pushAll ws xs).1 with
    | none =>
      rw [hacc'] at hP hr
      cases inv with
      | false =>
        simp only [pushNodeS] at hP hr
        subst hP
        exact ⟨(p, false), List.mem_cons_self, back hx hr⟩
      | true =>
        simp only [pushNodeS] at hP hr
        subst hP
        rw [progReach_dual_iff getD_snoc_self] at hr
        rcases hr with rfl | hr
        · omega
        · exact ⟨(p, true), List.mem_cons_self, back hx (progReach_of_append hB' hxl hr)⟩
    | some P' =>
      have hP'l : P' < ws'.length := hacc P' hacc'
      rw [hacc'] at hP hr
      cases inv with
      | false =>
        simp only [pushNodeS] at hP hr
        subst hP
        rw [progReach_cat_iff getD_snoc_self] at hr
        rcases hr with rfl | hr | hr
        · omega
        · exact ⟨(p, false), List.mem_cons_self, back hx (progReach_of_append hB' hxl hr)⟩
        · exact ih P' hacc' (progReach_of_append hB' hP'l hr)
      | true =>
        simp only [pushNodeS] at hP hr
        subst hP
        have hg : (ws' ++ [WordNode.dual p, WordNode.cat ws'.length P']).getD (ws'.length + 1) .empty =
            .cat ws'.length P' := by simp [List.getD_eq_getElem?_getD]
        have hg' : (ws' ++ [WordNode.dual p, WordNode.cat ws'.length P']).getD ws'.length .empty = .dual p := by
          simp [List.getD_eq_getElem?_getD]
        rw [progReach_cat_iff hg] at hr
        rcases hr with h | hr | hr
        · omega
        · rw [progReach_dual_iff hg'] at hr
          rcases hr with h | hr
          · omega
          · exact ⟨(p, true), List.mem_cons_self, back hx (progReach_of_append hB' hxl hr)⟩
        · exact ih P' hacc' (progReach_of_append hB' hP'l hr)

/-! ## The ports written for the content of the merged face -/

/-- **The ports of `s` reach, among the nodes of the program of `r`, only what the roots of `r` reach**, `s` having
the drawing, the trees and the readings of `r`, a backward program and its ports on it. -/
structure Record.MgPortInv (r s : Record) : Prop where
  agree : M2RotAgree r s
  backward : Backward s.program
  portsLt : ∀ p ∈ s.exprs.flatMap ENode.portRoots, p < s.program.length
  paid : ∀ p ∈ s.exprs.flatMap ENode.portRoots, ∀ q < r.program.length, ProgReach s.program p q →
    ∃ p' ∈ Record.roots r, ProgReach r.program p' q
  exprs : ∃ es, s.exprs = r.exprs ++ es

namespace Record.MgPortInv

variable {r : Record}

theorem refl (hB : Backward r.program) (hE : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) : Record.MgPortInv r r := by
  refine ⟨M2RotAgree.refl r, hB, fun p hp => ?_, fun p hp q _ hr => ⟨p, ?_, hr⟩, ⟨[], by simp⟩⟩
  · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    exact portRoots_lt (hE e he) p hpe
  · unfold Record.roots; exact List.mem_append_right _ hp

variable {s : Record} (h : Record.MgPortInv r s) (hB : Backward r.program)
include h hB

/-- A node of the program of `r` reaches the same nodes in the program of `s`. -/
theorem reach_old {a q : ℕ} (ha : a < r.program.length) (hr : ProgReach s.program a q) : ProgReach r.program a q := by
  obtain ⟨more, hm⟩ := h.agree.program
  rw [hm] at hr; exact progReach_of_append hB ha hr

omit hB in
theorem len_le : r.program.length ≤ s.program.length := by
  obtain ⟨more, hm⟩ := h.agree.program
  rw [hm, List.length_append]; omega

omit hB in
/-- **A step that appends nodes to the program and the expressions keeps the invariant**, when its new ports reach
only what the roots of `r` reach. -/
theorem step {s' : Record} (hA : M2RotAgree s s') (hB' : Backward s'.program) {es : List ENode}
    (he : s'.exprs = s.exprs ++ es) (hlt : ∀ p ∈ es.flatMap ENode.portRoots, p < s'.program.length)
    (hnew : ∀ p ∈ es.flatMap ENode.portRoots, ∀ q < r.program.length, ProgReach s'.program p q →
      ∃ p' ∈ Record.roots r, ProgReach r.program p' q) : Record.MgPortInv r s' := by
  obtain ⟨more, hm⟩ := hA.program
  obtain ⟨es₀, he₀⟩ := h.exprs
  refine ⟨h.agree.trans hA, hB', fun p hp => ?_, fun p hp q hq hr => ?_, ⟨es₀ ++ es, by rw [he, he₀, List.append_assoc]⟩⟩
  · rw [he, List.flatMap_append, List.mem_append] at hp
    rcases hp with hp | hp
    · have := h.portsLt p hp; rw [hm, List.length_append]; omega
    · exact hlt p hp
  · rw [he, List.flatMap_append, List.mem_append] at hp
    rcases hp with hp | hp
    · rw [hm] at hr
      exact h.paid p hp q hq (progReach_of_append h.backward (h.portsLt p hp) hr)
    · exact hnew p hp q hq hr

end Record.MgPortInv

theorem backward_append_letterNodes {ws : WordProgram} (hB : Backward ws) :
    ∀ more : WordProgram, (∀ n ∈ more, ∃ c o, n = .letter c o) → Backward (ws ++ more)
  | [], _ => by simpa using hB
  | n :: more, h => by
    obtain ⟨c, o, rfl⟩ := h n List.mem_cons_self
    have h1 : Backward (ws ++ [WordNode.letter c o]) :=
      backward_snoc hB (fun _ _ e => by cases e) (fun _ e => by cases e)
    have := backward_append_letterNodes h1 more fun m hm => h m (List.mem_cons_of_mem _ hm)
    simpa using this

theorem portRoots_rotateNodes {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (t : Record) (fm : BVForm)
    (p k : ℕ) : ∀ q ∈ (rotateNodes ops t fm p k).flatMap ENode.portRoots, q = p := by
  intro q hq
  unfold rotateNodes at hq
  cases hR : fm.right <;> cases hL : fm.left <;>
    simp [hR, hL, rotSideNode, ENode.portRoots] at hq <;> omega

theorem item_root {r : Record} {it : RItem} (h : it ∈ r.allItems) : it.node ∈ Record.roots r := by
  unfold Record.roots Record.itemNodes
  simp only [List.mem_append]
  exact .inl (.inl (.inl (List.mem_map.mpr ⟨it, h, rfl⟩)))

theorem rotFace_exprs_cases {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (t : Record)
    (fi p k : ℕ) : (t.rotFace ops fi p k).exprs = t.exprs ∨
      ∃ fm, (t.rotFace ops fi p k).exprs = t.exprs ++ rotateNodes ops t fm p k := by
  unfold Record.rotFace
  split
  · exact .inl rfl
  · rename_i fm _
    exact .inr ⟨fm, by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]⟩

theorem mgJuxt_cases {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fB fD : ℕ) :
    ((s.mgJuxt ops fB fD).program = s.program ∧ (s.mgJuxt ops fB fD).exprs = s.exprs) ∨
      ∃ wl es, (s.mgJuxt ops fB fD).program = s.program ++ mgWireNodes K wl ∧
        (s.mgJuxt ops fB fD).exprs = s.exprs ++ es ∧ es.flatMap ENode.portRoots = [] := by
  unfold Record.mgJuxt
  split
  · refine .inr ⟨_, _, Record.pushExprs_program _ _, Record.pushExprs_exprs _ _, ?_⟩
    simp [juxtNodes, ENode.portRoots]
  · exact .inl ⟨rfl, rfl⟩

theorem mgClose_cases (s : Record) (fi pos p : ℕ) (inv : Bool) :
    ((s.mgClose fi pos p inv).program = (if inv then s.program ++ [.dual p] else s.program) ∧
      (s.mgClose fi pos p inv).exprs = s.exprs) ∨
      ∃ es, (s.mgClose fi pos p inv).program = (if inv then s.program ++ [.dual p] else s.program) ∧
        (s.mgClose fi pos p inv).exprs = s.exprs ++ es ∧
        ∀ q ∈ es.flatMap ENode.portRoots, q = (if inv then s.program.length else p) := by
  unfold Record.mgClose
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact .inr ⟨_, Record.pushExprs_program _ _, Record.pushExprs_exprs _ _, fun q hq => by
        simp [ENode.portRoots] at hq; simp [hq]⟩
    · exact .inl ⟨rfl, rfl⟩
  · simp only [↓reduceIte]
    split
    · exact .inr ⟨_, Record.pushExprs_program _ _, Record.pushExprs_exprs _ _, fun q hq => by
        simp [ENode.portRoots] at hq; simp [hq]⟩
    · exact .inl ⟨rfl, rfl⟩

section Steps

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {r s : Record} (h : Record.MgPortInv r s)
  (hB : Backward r.program)
include h hB

theorem Record.MgPortInv.rotBy (fi : ℕ) {l : List (ℕ × Bool)}
    (hl : ∀ x ∈ l, x.1 < r.program.length ∧ x.1 ∈ Record.roots r) : Record.MgPortInv r (s.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · rename_i P ws heq
    have hl' : ∀ x ∈ Record.dualPairs l, x.1 < s.program.length := by
      intro x hx
      unfold Record.dualPairs at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := (hl y (List.mem_reverse.mp hy)).1
      have := h.len_le; omega
    obtain ⟨⟨more, hm⟩, hBw, hPl, -, -⟩ := pushAll_spec h.backward (Record.dualPairs l) hl'
    rw [heq] at hm hBw hPl
    have hPl' : P < ws.length := hPl P rfl
    have hnew : ∀ q < r.program.length, ProgReach ws P q → ∃ p' ∈ Record.roots r, ProgReach r.program p' q := by
      intro q hq hr
      have hq' : q < s.program.length := by have := h.len_le; omega
      have hr' : ProgReach (pushAll s.program (Record.dualPairs l)).2 P q := by rw [heq]; exact hr
      obtain ⟨x, hx, hrx⟩ := pushAll_reach h.backward (Record.dualPairs l) hl' P (by rw [heq]) q hq' hr'
      unfold Record.dualPairs at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hy1, hy2⟩ := hl y (List.mem_reverse.mp hy)
      exact ⟨y.1, hy2, h.reach_old hB hy1 hrx⟩
    set t : Record := { s with program := ws } with ht
    have hA : M2RotAgree s (t.rotFace ops fi P (itemsString s.program l).length) :=
      (⟨rfl, rfl, rfl, rfl, ⟨more, hm⟩, rfl⟩ : M2RotAgree s t).trans (rotFace_agree ops _ _ _ _)
    have hprog : (t.rotFace ops fi P (itemsString s.program l).length).program = ws := rotFace_program ops _ _ _ _
    rcases rotFace_exprs_cases ops t fi P (itemsString s.program l).length with he | ⟨fm, he⟩
    · exact h.step hA (by rw [hprog]; exact hBw) (es := []) (by rw [he, List.append_nil]) (by simp) (by simp)
    · refine h.step hA (by rw [hprog]; exact hBw) (es := rotateNodes ops t fm P (itemsString s.program l).length)
        he ?_ ?_
      · intro q hq; rw [portRoots_rotateNodes ops _ fm P _ q hq, hprog]; exact hPl'
      · intro q hq q' hq' hr
        rw [portRoots_rotateNodes ops _ fm P _ q hq, hprog] at hr
        exact hnew q' hq' hr
  · exact h.step (M2RotAgree.refl s) h.backward (es := []) (by simp) (by simp) (by simp)

omit hB in
theorem Record.MgPortInv.mgJuxt (fB fD : ℕ) : Record.MgPortInv r (s.mgJuxt ops fB fD) := by
  have hA := mgJuxt_agree ops s fB fD
  rcases mgJuxt_cases ops s fB fD with ⟨hp, he⟩ | ⟨wl, es, hp, he, hes⟩
  · exact h.step hA (by rw [hp]; exact h.backward) (es := []) (by rw [he, List.append_nil]) (by simp) (by simp)
  · refine h.step hA ?_ he (by rw [hes]; simp) (by rw [hes]; simp)
    rw [hp]
    exact backward_append_letterNodes h.backward _ fun n hn => by
      unfold mgWireNodes at hn
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hn
      exact ⟨_, _, rfl⟩

theorem Record.MgPortInv.mgClose (fi pos p : ℕ) (inv : Bool) (hp : p < r.program.length)
    (hpr : p ∈ Record.roots r) : Record.MgPortInv r (s.mgClose fi pos p inv) := by
  have hA := mgClose_agree s fi pos p inv
  have hps : p < s.program.length := by have := h.len_le; omega
  have hB₀ : Backward (if inv then s.program ++ [.dual p] else s.program) := by
    split
    · exact backward_snoc_dual h.backward hps
    · exact h.backward
  rcases mgClose_cases s fi pos p inv with ⟨hpg, he⟩ | ⟨es, hpg, he, hes⟩
  · exact h.step hA (by rw [hpg]; exact hB₀) (es := []) (by rw [he, List.append_nil]) (by simp) (by simp)
  · refine h.step hA (by rw [hpg]; exact hB₀) he ?_ ?_
    · intro q hq
      have hq := hes q hq
      subst hq
      rw [hpg]
      cases inv
      · simpa using hps
      · simp
    · intro q hq q' hq' hr
      have hq := hes q hq
      subst hq
      rw [hpg] at hr
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr
        exact ⟨p, hpr, h.reach_old hB hp hr⟩
      · simp only [↓reduceIte] at hr
        rw [progReach_dual_iff getD_snoc_self] at hr
        rcases hr with h' | hr
        · have := h.len_le; omega
        · exact ⟨p, hpr, h.reach_old hB hp (progReach_of_append h.backward hps hr)⟩

end Steps

/-- **The ports written for the content of the merged face reach only what the roots before the merge reach.** -/
theorem mgPortInv_mgContent {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {letters' : List ℕ}
    {r : Record} (hI : StageInv K letters' r) (i : ℕ) (vis : Bool) : Record.MgPortInv r (r.mgContent i vis ops) := by
  have hB := hI.backward
  have hitem : ∀ (g : ℕ) (it : RItem), it ∈ Record.faceReading (r.faces.getD g ([], [], 0)) →
      it.node < r.program.length ∧ it.node ∈ Record.roots r := fun g it h =>
    ⟨allItems_node_lt_mg hI it (mem_allItems_of_faceReading h), item_root (mem_allItems_of_faceReading h)⟩
  have hB' : ∀ it, it ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis →
      it.node < r.program.length ∧ it.node ∈ Record.roots r := fun it h => by
    rw [← Record.faceReading_mgFB] at h; exact hitem _ it h
  have hD' : ∀ it, it ∈ r.mgDiskPre i vis → it.node < r.program.length ∧ it.node ∈ Record.roots r := by
    intro it h
    have hp : r.mgDiskPre i vis <+: Record.faceReading (r.mgFD i) := by
      unfold Record.mgDiskPre
      split
      · exact List.takeWhile_prefix _
      · exact List.nil_prefix
    have : it ∈ Record.faceReading (r.mgFD i) := hp.subset h
    exact hitem _ it this
  have hmap : ∀ (X : List RItem), (∀ it ∈ X, it.node < r.program.length ∧ it.node ∈ Record.roots r) →
      ∀ x ∈ X.map r.itemPair, x.1 < r.program.length ∧ x.1 ∈ Record.roots r := by
    intro X hX x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hX it hit
  have h0 := Record.MgPortInv.refl hB hI.exprsBelow
  have h1 := Record.MgPortInv.rotBy ops h0 hB (r.faceIdx (r.graph.mgKz i)) (l := (r.mgU i ++ r.mgS i vis).map r.itemPair)
    (hmap _ fun it h => hB' it (by simp only [List.mem_append] at h ⊢; tauto))
  have h2 := Record.MgPortInv.rotBy ops h1 hB (r.faceIdx i) (l := (r.mgDiskPre i vis).map r.itemPair) (hmap _ hD')
  have h3 := Record.MgPortInv.mgJuxt ops h2 (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)
  unfold Record.mgContent
  simp only
  refine Record.MgPortInv.rotBy ops ?_ hB _ (hmap _ fun it h => hB' it (by simp only [List.mem_append] at h ⊢; tauto))
  split
  · rename_i it hS
    have hit := hB' it (by rw [hS]; simp)
    exact Record.MgPortInv.mgClose h3 hB _ _ _ _ hit.1 hit.2
  · exact h3

/-! ## Items and crossings before and after the merge -/

theorem eq_of_mem_of_fst_nodup {α β : Type} {l : List (α × β)} (h : (l.map Prod.fst).Nodup) {a b : α × β}
    (ha : a ∈ l) (hb : b ∈ l) (he : a.1 = b.1) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp ha with ha1 | ha2 <;> rcases List.mem_cons.mp hb with hb1 | hb2
    · rw [ha1, hb1]
    · subst ha1; exact absurd ⟨b, hb2, he.symm⟩ h.1
    · subst hb1; exact absurd ⟨a, ha2, he⟩ h.1
    · exact ih h.2 ha2 hb2

mutual
theorem RTree.far_mem_crossingsKN : ∀ (t : RTree) {κ p : ℕ}, ⟨κ, some true, p⟩ ∈ t.ritems → (κ, p) ∈ t.crossingsKN
  | .equality cs, _, _, h => RForest.far_mem_crossingsKN cs h
  | .crossing κ' p' _ c, κ, p, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · simp at h
    · simp only [RTree.crossingsKN, List.mem_cons]; exact .inr (RTree.far_mem_crossingsKN c h)
    · simp at h; simp [RTree.crossingsKN, h]
  | .readout _ _ _ _, _, _, h => by simp [RTree.ritems] at h
  | .corner _, _, _, h => by simp [RTree.ritems] at h
theorem RForest.far_mem_crossingsKN : ∀ (cs : RForest) {κ p : ℕ}, ⟨κ, some true, p⟩ ∈ cs.ritems →
    (κ, p) ∈ cs.crossingsKN
  | .nil, _, _, h => by simp [RForest.ritems] at h
  | .cons t rest, _, _, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.crossingsKN, List.mem_append]
    rcases h with h | h
    · exact .inl (RTree.far_mem_crossingsKN t h)
    · exact .inr (RForest.far_mem_crossingsKN rest h)
end

theorem crossing_node_unique {r : Record} (hk : (r.trees.flatMap RTree.keys).Nodup) {κ p p' : ℕ}
    (h : (κ, p) ∈ Record.crossingItems r) (h' : (κ, p') ∈ Record.crossingItems r) : p = p' := by
  have hnd : ((Record.crossingItems r).map Prod.fst).Nodup := by
    unfold Record.crossingItems
    rw [List.map_flatMap]
    exact hk.sublist (flatMap_sublist_of_forall fun t _ => RTree.crossingsKN_keys_sub t)
  exact congrArg Prod.snd (eq_of_mem_of_fst_nodup hnd h h' rfl)

theorem mem_allItems_iff {r : Record} {it : RItem} :
    it ∈ r.allItems ↔ ∃ g < r.faces.length, it ∈ Record.faceReading (r.faces.getD g ([], [], 0)) := by
  constructor
  · intro h
    unfold Record.allItems at h
    obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hf
    refine ⟨g, hg, ?_⟩
    rw [List.getD_eq_getElem _ _ hg]
    unfold Record.faceReading
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
    exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mpr hl, hil⟩
  · rintro ⟨g, -, h⟩; exact mem_allItems_of_faceReading h

theorem mgRoot_mem {r : Record} {i : ℕ} {vis : Bool} {ρ : ℕ × ℕ × Bool} (h : r.mgRoot i vis = some ρ) :
    (ρ.1, ρ.2.1) ∈ Record.crossingItems r := by
  unfold Record.mgRoot at h
  split at h
  · unfold Record.mgTreeX at h
    cases hf : r.vertexTrees.find? (fun v => decide (v.1 = i)) with
    | none => rw [hf] at h; simp [RTree.rootCross?] at h
    | some v =>
      rw [hf] at h
      simp only [Option.map_some, Option.getD_some] at h
      have hv := List.mem_of_find?_eq_some hf
      unfold Record.crossingItems Record.trees
      refine List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
      cases hv2 : v.2 with
      | crossing κ p inv c =>
        rw [hv2] at h; simp only [RTree.rootCross?, Option.some.injEq] at h; subst h
        simp [RTree.crossingsKN]
      | equality _ => rw [hv2] at h; simp [RTree.rootCross?] at h
      | readout _ _ _ _ => rw [hv2] at h; simp [RTree.rootCross?] at h
      | corner _ => rw [hv2] at h; simp [RTree.rootCross?] at h
  · cases h

theorem mgTreeX_of_mem {r : Record} {i : ℕ} (hvn : (r.vertexTrees.map Prod.fst).Nodup) {v : ℕ × RTree}
    (hv : v ∈ r.vertexTrees) (hvi : v.1 = i) : r.mgTreeX i = v.2 := by
  unfold Record.mgTreeX
  cases hf : r.vertexTrees.find? (fun w => decide (w.1 = i)) with
  | none =>
    have := List.find?_eq_none.mp hf v hv
    simp [hvi] at this
  | some w =>
    have hw := List.mem_of_find?_eq_some hf
    have hwi : w.1 = i := by simpa using List.find?_some hf
    simp only [Option.map_some, Option.getD_some]
    rw [eq_of_mem_of_fst_nodup hvn hw hv (hwi.trans hvi.symm)]

theorem take_ite_singleton {α : Type} {l : List α} {b : Bool} (h : l.take (if b then 1 else 0) ≠ []) :
    ∃ a, l.take (if b then 1 else 0) = [a] := by
  cases b
  · simp at h
  · cases l with
    | nil => simp at h
    | cons a l => exact ⟨a, by simp⟩

/-! ## The roots and the shared leaves after the merge -/

section Roots

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {Kt : SymPlGH.Decision.Even.Open.OpenKit}
  {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  {letters' : List ℕ} (r : Record) (i : ℕ) (vis : Bool)

/-- **A leaf of the old program lies below a root after the merge exactly when it lies below a root before**: the
stage invariants, the shape of the two faces (`MergeContentShape`), the stretches on the deleted darts empty, the
vertices of the trees distinct, no crossing on the chain of the deleted `Q`, and a port of the expressions after the
merge above the node of the far side of the crossing of `P`. -/
theorem roots_mergeOp_iff (hI : StageInv K letters' r) (hM : MergeContentShape r i vis)
    (hS : ∀ s ∈ r.stretches, ubKeep r.graph i s.1 = false → s.2 = [])
    (hvn : (r.vertexTrees.map Prod.fst).Nodup)
    (hQ : ∀ v ∈ r.vertexTrees, v.1 ≠ i → v.1 = r.graph.F i → v.2.pKey false (r.mgKbN i) = none)
    (hpay : ∀ it ∈ r.mgS i vis, ∃ p₀ ∈ (r.mergeOp i vis ops).exprs.flatMap ENode.portRoots,
      ProgReach (r.mergeOp i vis ops).program p₀ it.node)
    {q : ℕ} (hq : q < r.program.length) :
    (∃ p ∈ Record.roots (r.mergeOp i vis ops), ProgReach (r.mergeOp i vis ops).program p q) ↔
      ∃ p ∈ Record.roots r, ProgReach r.program p q := by
  have hA := mgContent_agree ops r i vis
  have hP := mgPortInv_mgContent ops hI i vis
  have hB := hI.backward
  have hk : (r.trees.flatMap RTree.keys).Nodup := hI.keysNodup
  set r₅ := r.mgContent i vis ops with hr₅
  set r' := r.mergeOp i vis ops with hr'
  have hS₅ : ∀ s ∈ r₅.stretches, ubKeep r₅.graph i s.1 = false → s.2 = [] := by
    rw [hA.stretches, hA.graph]; exact hS
  have hC : Record.crossingItems r₅ = Record.crossingItems r := by unfold Record.crossingItems; rw [hA.trees]
  have hR : Record.readoutItems r₅ = Record.readoutItems r := by unfold Record.readoutItems; rw [hA.trees]
  have hprog : r'.program = r₅.program := rfl
  obtain ⟨more, hmore⟩ := hA.program
  have hne := hM.fB_ne
  have hBlt := hM.fB_lt
  have hj : r.mgJ i < (r.mgFB i).2.1.length := by
    have hmem : r.mgFB i ∈ r.faces := by
      unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hBlt]; exact List.getElem_mem _
    rw [hI.facesNodup.2.2 _ hmem]
    exact List.idxOf_lt_length_of_mem hM.kz_mem
  -- the roots of `r` lie on its program
  have hrootlt : ∀ p ∈ Record.roots r, p < r.program.length := by
    intro p hp
    unfold Record.roots at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases mem_itemNodes.mp hp with hp | ⟨κ, hp⟩ | ⟨κ, d, hp⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp; exact allItems_node_lt_mg hI it hit
      · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hp; exact RTree.crossKN_below t (hI.treesBelow t ht) _ hx
      · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hp; exact RTree.readKND_below t (hI.treesBelow t ht) _ hx
    · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
      exact portRoots_lt (hI.exprsBelow e he) p hpe
  have down : ∀ p ∈ Record.roots r, ProgReach r'.program p q → ∃ p' ∈ Record.roots r, ProgReach r.program p' q :=
    fun p hp hr => ⟨p, hp, hP.reach_old hB (hrootlt p hp) hr⟩
  have lift : ∀ p ∈ Record.roots r, ProgReach r.program p q → ProgReach r'.program p q := fun p hp hr => by
    rw [hprog, hmore]; exact (progReach_append hB more (hrootlt p hp)).mpr hr
  have hcross : ∀ {κ p : ℕ}, (κ, p) ∈ Record.crossingItems r → p ∈ Record.roots r := fun hc => by
    unfold Record.roots; exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨_, hc⟩)))
  have hrootR : ∀ {p : ℕ}, p ∈ Record.itemNodes r' → p ∈ Record.roots r' := fun h => by
    unfold Record.roots; exact List.mem_append_left _ h
  -- the items of the merged face are items after the merge
  have hmerged : ∀ it, it ∈ r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis → it ∈ r'.allItems := by
    intro it hit
    rw [← faceReading_mergeOp_merged ops r i vis hne hBlt hj] at hit
    exact mem_allItems_of_faceReading hit
  have hitemR : ∀ {it : RItem}, it ∈ r'.allItems → it.node ∈ Record.roots r' := fun h =>
    hrootR (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨_, h, rfl⟩)))
  have hpayq : ∀ it ∈ r.mgS i vis, ProgReach r'.program it.node q → ∃ p ∈ Record.roots r', ProgReach r'.program p q := by
    intro it hit hr
    obtain ⟨p₀, hp₀, hr₀⟩ := hpay it hit
    exact ⟨p₀, by unfold Record.roots; exact List.mem_append_right _ hp₀, progReach_trans hr₀ hr⟩
  have hfB : ∀ it, it ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis → it ∈ r.allItems := fun it h => by
    rw [← Record.faceReading_mgFB] at h; exact mem_allItems_of_faceReading h
  constructor
  · rintro ⟨p, hp, hr⟩
    unfold Record.roots at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases mem_itemNodes.mp hp with hp | ⟨κ, hp⟩ | ⟨κ, d, hp⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
        obtain ⟨g, -, hg⟩ := mem_allItems_iff.mp hit
        by_cases hsk : skipIdx (r.faceIdx i) g = r.faceIdx (r.graph.mgKz i)
        · rw [(Record.skipIdx_eq_fB_iff r i hne g).mp hsk, faceReading_mergeOp_merged ops r i vis hne hBlt hj] at hg
          simp only [List.mem_append] at hg
          rcases hg with (hg | hg) | hg
          · exact down _ (item_root (hfB it (by simp [hg]))) hr
          · unfold rootItems at hg
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
            exact down _ (hcross (mgRoot_mem (Option.mem_toList.mp hx))) hr
          · exact down _ (item_root (hfB it (by simp [hg]))) hr
        · rw [faceReading_mergeOp_other ops r i vis g hsk] at hg
          exact down _ (item_root (mem_allItems_of_faceReading hg)) hr
      · have h₅ : (κ, p) ∈ Record.crossingItems r₅ := crossingItems_mgBase_sub r₅ i _ hS₅ hp
        rw [hC] at h₅
        exact down _ (hcross h₅) hr
      · have h₅ : (κ, p, d) ∈ Record.readoutItems r := by
          rw [← hR, ← readoutItems_mgBase r₅ i (r.mgRoot i vis) hS₅]; exact hp
        have hro : p ∈ Record.roots r := by
          unfold Record.roots; exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, h₅⟩)))
        exact down _ hro hr
    · exact hP.paid p hp q hq hr
  · rintro ⟨p, hp, hr⟩
    have hr' := lift p hp hr
    unfold Record.roots at hp
    rcases List.mem_append.mp hp with hp' | hp'
    · rcases mem_itemNodes.mp hp' with hp' | ⟨κ, hp'⟩ | ⟨κ, d, hp'⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp'
        obtain ⟨g, hgl, hg⟩ := mem_allItems_iff.mp hit
        by_cases hgD : g = r.faceIdx i
        · subst hgD
          have hg' : it ∈ Record.faceReading (r.mgFD i) := hg
          by_cases hS0 : r.mgS i vis = []
          · rw [hM.bare hS0] at hg'
            exact ⟨it.node, hitemR (hmerged it (by simp [hg'])), hr'⟩
          · obtain ⟨s, hs⟩ := take_ite_singleton (l := (r.mgEntry i).drop (r.mgN₀ i)) (b := r.mgHasP i vis) hS0
            have hs' : r.mgS i vis = [s] := hs
            obtain ⟨κ, p', -, rfl, post, hrd, hperm⟩ := hM.far s hs'
            rw [hrd] at hg'
            simp only [List.mem_append, List.mem_cons] at hg'
            rcases hg' with hg' | rfl | hg'
            · exact ⟨it.node, hitemR (hmerged it (by
                simp only [List.mem_append]; exact .inl (.inr (hperm.subset (List.mem_append_left _ hg'))))), hr'⟩
            · exact hpayq ⟨κ, some true, p'⟩ (by rw [hs']; exact List.mem_singleton_self _) hr'
            · exact ⟨it.node, hitemR (hmerged it (by
                simp only [List.mem_append]; exact .inl (.inr (hperm.subset (List.mem_append_right _ hg'))))), hr'⟩
        · by_cases hgB : g = r.faceIdx (r.graph.mgKz i)
          · subst hgB
            have hg' : it ∈ Record.faceReading (r.mgFB i) := hg
            rw [Record.faceReading_mgFB r i vis] at hg'
            simp only [List.mem_append] at hg'
            rcases hg' with (hg' | hg') | hg'
            · exact ⟨it.node, hitemR (hmerged it (by simp [hg'])), hr'⟩
            · exact hpayq it hg' hr'
            · exact ⟨it.node, hitemR (hmerged it (by simp [hg'])), hr'⟩
          · set f := if g < r.faceIdx i then g else g - 1 with hf
            have hsk : skipIdx (r.faceIdx i) f = g := by
              rw [hf]; unfold skipIdx; split_ifs <;> omega
            have hit' : it ∈ Record.faceReading (r'.faces.getD f ([], [], 0)) := by
              rw [faceReading_mergeOp_other ops r i vis f (by rw [hsk]; exact hgB), hsk]; exact hg
            exact ⟨it.node, hitemR (mem_allItems_of_faceReading hit'), hr'⟩
      · by_cases hg : r.MgGone i (r.mgRoot i vis) κ
        · obtain ⟨v, hv, ⟨hvi, hpk⟩ | ⟨hvi, hvF, hpk⟩⟩ := hg
          · have hX := mgTreeX_of_mem hvn hv hvi
            have hPK : r.mgPKey i vis = some κ := by unfold Record.mgPKey; rw [hX]; exact hpk
            have hHP : r.mgHasP i vis = true := by unfold Record.mgHasP; rw [hPK]; rfl
            have hS0 : r.mgS i vis ≠ [] := fun h => by
              have := hM.s_iff.mp h; rw [hHP] at this; cases this
            obtain ⟨s, hs⟩ := take_ite_singleton (l := (r.mgEntry i).drop (r.mgN₀ i)) (b := r.mgHasP i vis) hS0
            have hs' : r.mgS i vis = [s] := hs
            obtain ⟨κ', p', hκ', rfl, -⟩ := hM.far s hs'
            rw [hPK] at hκ'; cases hκ'
            have hsI : (⟨κ, some true, p'⟩ : RItem) ∈ r.allItems := hfB _ (by rw [hs']; simp)
            obtain ⟨t, ht, hst⟩ := List.mem_flatMap.mp (hI.itemsOfTrees _ hsI)
            have hc' : (κ, p') ∈ Record.crossingItems r :=
              List.mem_flatMap.mpr ⟨t, ht, RTree.far_mem_crossingsKN t hst⟩
            rw [crossing_node_unique hk hp' hc'] at hr'
            exact hpayq ⟨κ, some true, p'⟩ (by rw [hs']; exact List.mem_singleton_self _) hr'
          · rw [hQ v hv hvi hvF] at hpk; cases hpk
        · have h' := ((sideAgree_mergeOp K ops r i vis hS hk hg).cross _).mpr hp'
          exact ⟨_, hrootR (mem_itemNodes.mpr (.inr (.inl ⟨κ, h'⟩))), hr'⟩
      · have h' : (κ, p, d) ∈ Record.readoutItems r' := by
          show (κ, p, d) ∈ Record.readoutItems (r₅.mgBase i (r.mgRoot i vis))
          rw [readoutItems_mgBase r₅ i _ hS₅, hR]; exact hp'
        exact ⟨_, hrootR (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, h'⟩))), hr'⟩
    · obtain ⟨es, hes⟩ := hP.exprs
      refine ⟨p, ?_, hr'⟩
      unfold Record.roots
      refine List.mem_append_right _ ?_
      show p ∈ r₅.exprs.flatMap ENode.portRoots
      rw [hes, List.flatMap_append]; exact List.mem_append_left _ hp'

/-- **A leaf of the old program is shared after the merge exactly when it was shared before** (hypotheses of
`roots_mergeOp_iff`). -/
theorem sharedLeaf_mergeOp (hI : StageInv K letters' r) (hM : MergeContentShape r i vis)
    (hS : ∀ s ∈ r.stretches, ubKeep r.graph i s.1 = false → s.2 = [])
    (hvn : (r.vertexTrees.map Prod.fst).Nodup)
    (hQ : ∀ v ∈ r.vertexTrees, v.1 ≠ i → v.1 = r.graph.F i → v.2.pKey false (r.mgKbN i) = none)
    (hpay : ∀ it ∈ r.mgS i vis, ∃ p₀ ∈ (r.mergeOp i vis ops).exprs.flatMap ENode.portRoots,
      ProgReach (r.mergeOp i vis ops).program p₀ it.node)
    {q : ℕ} (hq : q < r.program.length) :
    Record.SharedLeaf K (r.mergeOp i vis ops) q ↔ Record.SharedLeaf K r q := by
  obtain ⟨more, hmore⟩ := (mgContent_agree ops r i vis).program
  refine sharedLeaf_congr_roots ?_ fun _ => roots_mergeOp_iff K ops r i vis hI hM hS hvn hQ hpay hq
  show (r.mgContent i vis ops).program.getD q .empty = r.program.getD q .empty
  rw [hmore]; exact List.getD_append _ _ _ _ hq

end Roots

end SymPlGH.Paper.Section14Record
