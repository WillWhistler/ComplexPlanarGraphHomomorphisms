module

public import SymPlGH.Paper.Section14RecordMoveWLPInvBeyondContent

/-!
# The nodes below the new content of the face beyond and below its map (proof of Lemma 14.23, `Boxes`)

The steps that write the content of the face beyond put new nodes on top of the node and the map of the forms they
act on: a rotation the rotated node on the node and the snake with its scalar on the map, a juxtaposition the
juxtaposed node on the two nodes and the gathered map on the two maps, a closing the closed node and the closed map.
So below the new content lie new nodes, the nodes below the emitted vector and the nodes below the old content; and
below the new map new nodes, the nodes below the map of the emitted vector and below the old map
(`below_wlpContent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop}

theorem below_succ_wlp (r : Record) (F i : ℕ) :
    r.below (F + 1) i = i :: ((r.exprs.getD i (.cup 0)).refs.flatMap (r.below F)) := rfl

/-- **Enough fuel reaches all nodes below**: with backward references, the nodes below `u` are the same for all
fuel above `u`. -/
theorem below_fuel_eq_wlp {r : Record} (hB : r.ExprsBackward) : ∀ (u F G : ℕ), u < F → u < G →
    r.below F u = r.below G u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro F G hF hG
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    rw [below_succ_wlp, below_succ_wlp]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    by_cases hu : u < r.exprs.length
    · rw [List.getD_eq_getElem _ _ hu] at hc
      have := hB u hu c hc
      exact ih c this F G (by omega) (by omega)
    · rw [List.getD_eq_default _ _ (by omega)] at hc
      simp [ENode.refs] at hc

/-- **Appended nodes leave the nodes below an old node.** -/
theorem below_append_eq_wlp {r r' : Record} {new : List ENode} (hn : r'.exprs = r.exprs ++ new)
    (hB : r.ExprsBackward) : ∀ (F u : ℕ), u < r.exprs.length → r'.below F u = r.below F u
  | 0, _, _ => rfl
  | F + 1, u, hu => by
    rw [below_succ_wlp, below_succ_wlp]
    have e : r'.exprs.getD u (.cup 0) = r.exprs.getD u (.cup 0) := by
      rw [hn, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hu,
        List.getD_eq_getElem _ _ hu]
    rw [e]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    rw [List.getD_eq_getElem _ _ hu] at hc
    exact below_append_eq_wlp hn hB F c (lt_trans (hB u hu c hc) hu)

/-- The nodes below an old node are old. -/
theorem below_lt_wlp {r : Record} (hB : r.ExprsBackward) : ∀ (F u : ℕ), u < r.exprs.length →
    ∀ x ∈ r.below F u, x < r.exprs.length
  | 0, _, _, x, hx => by simp [Record.below] at hx
  | F + 1, u, hu, x, hx => by
    rw [below_succ_wlp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      rw [List.getD_eq_getElem _ _ hu] at hc
      exact below_lt_wlp hB F c (lt_trans (hB u hu c hc) hu) x hx

/-- The nodes below a node, with enough fuel, on a record whose expressions refer backwards. -/
theorem below_node {R : Record} (hB : R.ExprsBackward) {i : ℕ} (hi : i < R.exprs.length) :
    R.below (R.exprs.length + 1) i = i :: (R.exprs[i]).refs.flatMap (R.below (R.exprs.length + 1)) := by
  rw [below_succ_wlp]
  congr 1
  rw [List.getD_eq_getElem _ _ hi]
  refine List.flatMap_congr fun c hc => ?_
  have := hB i hi c hc
  exact below_fuel_eq_wlp hB c _ _ (by omega) (by omega)

/-- The nodes below an old node do not change when nodes are appended. -/
theorem below_ext {s R : Record} (h : WlpExt s R) (hBs : s.ExprsBackward) {u : ℕ} (hu : u < s.exprs.length) :
    R.below (R.exprs.length + 1) u = s.below (s.exprs.length + 1) u := by
  obtain ⟨-, me, hme⟩ := h
  rw [below_append_eq_wlp hme hBs _ u hu]
  exact below_fuel_eq_wlp hBs u _ _ (by rw [hme, List.length_append]; omega) (by omega)

theorem getElem_of_ext {s x R : Record} {es : List ENode} (he : x.exprs = s.exprs ++ es) (hR : WlpExt x R) (j : ℕ)
    (hj : j < es.length) : ∃ h : s.exprs.length + j < R.exprs.length, R.exprs[s.exprs.length + j] = es[j] := by
  have hlt : s.exprs.length + j < x.exprs.length := by rw [he, List.length_append]; omega
  obtain ⟨h', e⟩ := hR.getElem' _ hlt
  refine ⟨h', e.trans ?_⟩
  simp only [he, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- New nodes below a node: distinct, at or after `lo`, before `hi`. -/
def NewNodes (A : List ℕ) (lo hi : ℕ) : Prop := A.Nodup ∧ ∀ a ∈ A, lo ≤ a ∧ a < hi

theorem NewNodes.append {A A' : List ℕ} {lo mid hi : ℕ} (h : NewNodes A mid hi) (h' : NewNodes A' lo mid)
    (hl : lo ≤ mid) (hh : mid ≤ hi) :
    NewNodes (A ++ A') lo hi := by
  refine ⟨List.nodup_append.mpr ⟨h.1, h'.1, fun a ha b hb e => ?_⟩, fun a ha => ?_⟩
  · have h₁ := (h.2 a ha).1; have h₂ := (h'.2 b hb).2; omega
  · rcases List.mem_append.mp ha with ha | ha
    · have h₁ := h.2 a ha; exact ⟨by omega, by omega⟩
    · have h₁ := h'.2 a ha; exact ⟨by omega, by omega⟩

theorem NewNodes.mono {A : List ℕ} {lo hi lo' hi' : ℕ} (h : NewNodes A lo hi) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    NewNodes A lo' hi' := ⟨h.1, fun a ha => by have := h.2 a ha; exact ⟨by omega, by omega⟩⟩

theorem rotSideNode_refs' (ops : KitFormOps K Kt letters bank Gen) (σ : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops σ Q p o).refs = [] := by
  cases o <;> rfl

section Steps

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **Below a rotation step.** -/
theorem below_rotStep {s R : Record} (fm : BVForm) (l : List (ℕ × Bool)) (hR : WlpExt (wlpRotStep ops s fm l).1 R)
    (hB : R.ExprsBackward) :
    ∃ A M, NewNodes A s.exprs.length (wlpRotStep ops s fm l).1.exprs.length ∧
      NewNodes M s.exprs.length (wlpRotStep ops s fm l).1.exprs.length ∧
      R.below (R.exprs.length + 1) (wlpRotStep ops s fm l).2.node = A ++ R.below (R.exprs.length + 1) fm.node ∧
      R.below (R.exprs.length + 1) (wlpRotStep ops s fm l).2.map = M ++ R.below (R.exprs.length + 1) fm.map := by
  cases l with
  | nil => exact ⟨[], [], ⟨List.nodup_nil, by simp⟩, ⟨List.nodup_nil, by simp⟩, rfl, rfl⟩
  | cons y l =>
    set n := s.exprs.length
    set s₁ : Record := { s with program := (wlpDualNode s.program (y :: l)).2 }
    set es := rotateNodes ops s₁ fm (wlpDualNode s.program (y :: l)).1 (itemsString s.program (y :: l)).length
    have he : (wlpRotStep ops s fm (y :: l)).1.exprs = s.exprs ++ es := Record.pushExprs_exprs _ _
    have hlen : (wlpRotStep ops s fm (y :: l)).1.exprs.length = n + 5 := by rw [he]; simp [es, rotateNodes, n]
    obtain ⟨h0, e0⟩ := getElem_of_ext he hR 0 (by simp [es, rotateNodes])
    simp only [Nat.add_zero] at h0 e0
    obtain ⟨h1, e1⟩ := getElem_of_ext he hR 1 (by simp [es, rotateNodes])
    obtain ⟨h2, e2⟩ := getElem_of_ext he hR 2 (by simp [es, rotateNodes])
    obtain ⟨h3, e3⟩ := getElem_of_ext he hR 3 (by simp [es, rotateNodes])
    obtain ⟨h4, e4⟩ := getElem_of_ext he hR 4 (by simp [es, rotateNodes])
    simp only [es, rotateNodes, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4
    have b0 := below_node hB h0
    have b1 := below_node hB h1
    have b2 := below_node hB h2
    have b3 := below_node hB h3
    have b4 := below_node hB h4
    rw [e0, rotSideNode_refs'] at b0
    rw [e1, rotSideNode_refs'] at b1
    rw [e2] at b2
    rw [e3] at b3
    rw [e4] at b4
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b0 b1 b2 b3 b4
    refine ⟨[n + 4], [n + 3, n + 2, n, n + 1], ⟨List.nodup_singleton _, by simp [hlen]⟩,
      ⟨by simp, by simp [hlen]⟩, ?_, ?_⟩
    · show R.below _ (s.exprs.length + 4) = _
      rw [show s₁.exprs.length = n from rfl, Nat.add_zero] at *
      rw [b4]; rfl
    · show R.below _ (s.exprs.length + 3) = _
      rw [b3, b2, b0, b1]
      simp [n]

/-- **Below a juxtaposition step.** -/
theorem below_juxtStep {s R : Record} (f₁ f₂ : BVForm) (hR : WlpExt (wlpJuxtStep ops s f₁ f₂).1 R)
    (hB : R.ExprsBackward) :
    ∃ A M, NewNodes A s.exprs.length (wlpJuxtStep ops s f₁ f₂).1.exprs.length ∧
      NewNodes M s.exprs.length (wlpJuxtStep ops s f₁ f₂).1.exprs.length ∧
      R.below (R.exprs.length + 1) (wlpJuxtStep ops s f₁ f₂).2.node =
        A ++ (R.below (R.exprs.length + 1) f₁.node ++ R.below (R.exprs.length + 1) f₂.node) ∧
      R.below (R.exprs.length + 1) (wlpJuxtStep ops s f₁ f₂).2.map =
        M ++ (R.below (R.exprs.length + 1) f₁.map ++ R.below (R.exprs.length + 1) f₂.map) := by
  set n := s.exprs.length
  set es : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
        (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))
      ((List.range (wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left).length).map
        (s.program.length + (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·))] ++
    juxtNodes (n + 1) f₁ f₂ n (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)
  have he : (wlpJuxtStep ops s f₁ f₂).1.exprs = s.exprs ++ es := Record.pushExprs_exprs _ _
  have hlen : (wlpJuxtStep ops s f₁ f₂).1.exprs.length = n + 5 := by rw [he]; simp [es, juxtNodes, n]
  obtain ⟨h0, e0⟩ := getElem_of_ext he hR 0 (by simp [es, juxtNodes])
  simp only [Nat.add_zero] at h0 e0
  obtain ⟨h1, e1⟩ := getElem_of_ext he hR 1 (by simp [es, juxtNodes])
  obtain ⟨h2, e2⟩ := getElem_of_ext he hR 2 (by simp [es, juxtNodes])
  obtain ⟨h3, e3⟩ := getElem_of_ext he hR 3 (by simp [es, juxtNodes])
  obtain ⟨h4, e4⟩ := getElem_of_ext he hR 4 (by simp [es, juxtNodes])
  simp only [es, juxtNodes, List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4
  have b0 := below_node hB h0
  have b1 := below_node hB h1
  have b2 := below_node hB h2
  have b3 := below_node hB h3
  have b4 := below_node hB h4
  rw [e0] at b0; rw [e1] at b1; rw [e2] at b2; rw [e3] at b3; rw [e4] at b4
  simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b0 b1 b2 b3 b4
  refine ⟨[n + 4], [n + 3, n + 2, n, n + 1], ⟨List.nodup_singleton _, by simp [hlen]⟩,
    ⟨by simp, by simp [hlen]⟩, ?_, ?_⟩
  · show R.below _ (n + 4) = _
    rw [b4]; rfl
  · show R.below _ (n + 3) = _
    rw [b3, b2, b0, b1]
    simp [n]

/-- **Below a closing step along `U`.** -/
theorem below_closeStep {s R : Record} (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool))
    (hR : WlpExt (wlpCloseStep s fm pos U).1 R) (hB : R.ExprsBackward) :
    ∃ A M, NewNodes A s.exprs.length (wlpCloseStep s fm pos U).1.exprs.length ∧
      NewNodes M s.exprs.length (wlpCloseStep s fm pos U).1.exprs.length ∧
      R.below (R.exprs.length + 1) (wlpCloseStep s fm pos U).2.node = A ++ R.below (R.exprs.length + 1) fm.node ∧
      R.below (R.exprs.length + 1) (wlpCloseStep s fm pos U).2.map = M ++ R.below (R.exprs.length + 1) fm.map := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact ⟨[], [], ⟨List.nodup_nil, by simp⟩, ⟨List.nodup_nil, by simp⟩, rfl, rfl⟩
  · set n := s.exprs.length
    obtain ⟨p₀, he⟩ : ∃ p₀, (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs =
        s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] ∧
        (wlpCloseStep s fm pos (some (k, p, inv))).2 = ⟨n + 1, fm.right, fm.left, n⟩ := by
      cases inv
      · exact ⟨_, Record.pushExprs_exprs _ _, rfl⟩
      · exact ⟨_, Record.pushExprs_exprs _ _, rfl⟩
    obtain ⟨he, hf⟩ := he
    have hlen : (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs.length = n + 2 := by rw [he]; simp [n]
    obtain ⟨h0, e0⟩ := getElem_of_ext he hR 0 (by simp)
    simp only [Nat.add_zero] at h0 e0
    obtain ⟨h1, e1⟩ := getElem_of_ext he hR 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1
    have b0 := below_node hB h0
    have b1 := below_node hB h1
    rw [e0] at b0; rw [e1] at b1
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b0 b1
    rw [hf]
    refine ⟨[n + 1], [n], ⟨List.nodup_singleton _, by simp [hlen]⟩, ⟨List.nodup_singleton _, by simp [hlen]⟩, ?_, ?_⟩
    · show R.below _ (n + 1) = _
      rw [b1]; rfl
    · show R.below _ n = _
      rw [b0]; rfl

end Steps

theorem List.perm_middle_append_left_wlp {X Y Z : List ℕ} : (X ++ (Y ++ Z)).Perm (Y ++ (X ++ Z)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right Z

section Content

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **Below the new content of the face beyond and below its map**: new nodes, the nodes below the emitted vector
(below its map), and the nodes below the old content (below its map). -/
theorem below_wlpContent {R : Record} (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool))
    (new : List RItem) (hR : WlpExt (wlpContent ops lk r d U new).1 R) (hB : R.ExprsBackward) :
    ∃ A M, NewNodes A (r.wlpS₀ lk d).exprs.length R.exprs.length ∧
      NewNodes M (r.wlpS₀ lk d).exprs.length R.exprs.length ∧
      (R.below (R.exprs.length + 1) (wlpContent ops lk r d U new).2.node).Perm
        (A ++ (R.below (R.exprs.length + 1) (r.wlpFE lk d).node ++ R.below (R.exprs.length + 1) (r.wlpFρ d).node)) ∧
      (R.below (R.exprs.length + 1) (wlpContent ops lk r d U new).2.map).Perm
        (M ++ (R.below (R.exprs.length + 1) (r.wlpFE lk d).map ++ R.below (R.exprs.length + 1) (r.wlpFρ d).map)) := by
  set s₀ := r.wlpS₀ lk d
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  set x₄ := wlpRotStep ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have e₁ : WlpExt s₀ x₁.1 := wlpRotStep_ext ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have e₂ : WlpExt x₁.1 x₂.1 := wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2
  have e₃ : WlpExt x₂.1 x₃.1 := wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have e₄ : WlpExt x₃.1 x₄.1 := wlpRotStep_ext ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have h₄R : WlpExt x₄.1 R := hR
  have h₃R : WlpExt x₃.1 R := e₄.trans h₄R
  have h₂R : WlpExt x₂.1 R := e₃.trans h₃R
  have h₁R : WlpExt x₁.1 R := e₂.trans h₂R
  have l₁ := wlpExt_le e₁; have l₂ := wlpExt_le e₂; have l₃ := wlpExt_le e₃; have l₄ := wlpExt_le h₄R
  have l₄' := wlpExt_le e₄
  obtain ⟨A₁, M₁, nA₁, nM₁, b₁, c₁⟩ := below_rotStep ops (r.wlpFρ d) _ h₁R hB
  obtain ⟨A₂, M₂, nA₂, nM₂, b₂, c₂⟩ := below_juxtStep ops (r.wlpFE lk d) x₁.2 h₂R hB
  obtain ⟨A₃, M₃, nA₃, nM₃, b₃, c₃⟩ := below_closeStep x₂.2 (itemsLetters s₀.program new) U h₃R hB
  obtain ⟨A₄, M₄, nA₄, nM₄, b₄, c₄⟩ := below_rotStep ops x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair) h₄R hB
  have nA := ((((nA₄.append nA₃ l₃ l₄').append nA₂ l₂ (le_trans l₃ l₄')).append nA₁ l₁
    (le_trans l₂ (le_trans l₃ l₄')))).mono
    (le_refl _) l₄
  have nM := ((((nM₄.append nM₃ l₃ l₄').append nM₂ l₂ (le_trans l₃ l₄')).append nM₁ l₁
    (le_trans l₂ (le_trans l₃ l₄')))).mono
    (le_refl _) l₄
  refine ⟨A₄ ++ A₃ ++ A₂ ++ A₁, M₄ ++ M₃ ++ M₂ ++ M₁, nA, nM, ?_, ?_⟩
  · show (R.below _ x₄.2.node).Perm _
    rw [b₄, b₃, b₂, b₁]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_))
    exact List.perm_middle_append_left_wlp
  · show (R.below _ x₄.2.map).Perm _
    rw [c₄, c₃, c₂, c₁]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_))
    exact List.perm_middle_append_left_wlp

end Content

end SymPlGH.Paper.Section14Record
