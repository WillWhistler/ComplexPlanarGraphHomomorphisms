module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCapStep
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtend
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# The closing of the cups against the old interval keeps the invariant of the expansion (proof of Lemma 14.8)

After the closing (`m2CloseStage`) the content of the face of `ra` is the closing of the old content: its expansion
is that of the old content followed by the identities around the pairing of the node for `Y^∨`
(`nodeTagged_closeContent`), and the expansions of the old nodes are the old ones with their ports renamed
(`nodeTagged_extendOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The expansion of an old node of an extended record is the old one, renamed**, from the facts of the record that
it uses. -/
theorem plusFrom_extendOf {r r' : Record} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hB : Backward r.program) (hT : r.WellTyped K) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hEB : r.ExprsBackward) (hcov : Record.Covered Cat K r) (h : r.Extends r') {c : ℕ}
    (hc : c < r.exprs.length) :
    (Cat.plusFrom r'.program (Cat.legTag r'.program) K (r'.exprLegs K) 0 [] r'.exprs).getD c none =
      ((Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none).map
        (renameP (extRen Cat r r')) := by
  have hE := progExt_of_extends Cat hCat hB h
  have hon := itemsOn_of_wellTyped hT
  obtain ⟨new, hn⟩ := h.exprs
  rw [hn]
  exact PlusCatalogue.plusFrom_ren hE (PlusCatalogue.legTag_legRen Cat hE.flat) K hK (r.exprLegs K)
    (r'.exprLegs K) r.exprs new
    (fun j hj => exprLegs_extend hK h hB hbelow hon j hj)
    (fun j _ x hx => hon j x hx) (fun i hi => hEB i hi) hbelow (fun e he => hcov e he) c hc

/-- **The expansion with markers of an old node of an extended record is the old one, renamed**, from the facts of
the record that it uses. -/
theorem nodeTagged_extendOf {r r' : Record} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hB : Backward r.program) (hT : r.WellTyped K) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hEB : r.ExprsBackward) (hcov : Record.Covered Cat K r) (h : r.Extends r') {c : ℕ}
    (hc : c < r.exprs.length) :
    Record.nodeTagged Cat K r' c = renameP (extRen Cat r r') (Record.nodeTagged Cat K r c) := by
  have hE := progExt_of_extends Cat hCat hB h
  unfold Record.nodeTagged
  rw [plusFrom_extendOf hCat hK hB hT hbelow hEB hcov h hc]
  cases (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none with
  | none =>
      simp only [Option.map_none, Option.getD_none, renameP, renamePort, extRen]
      rw [PlusCatalogue.plusRen_emptyAddr _ hE.flat]
  | some x => rfl

theorem m2CloseStage_extends (top pos y : ℕ) (r : Record) : r.Extends (m2CloseStage true top pos y r) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **The expansion of the closed content**: the expansion of the old content, renamed, followed by the identities
around the pairing of the node for `Y^∨`, between the items of the first `pos` letters and those after the closed
letters. -/
theorem nodeTagged_closeContent {r : Record} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hB : Backward r.program) (hT : r.WellTyped K) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hEB : r.ExprsBackward) (hcov : Record.Covered Cat K r) {top pos y : ℕ} (htop : top < r.exprs.length)
    {T : List Item} (hT₀ : r.exprLegs K top = some ([], T)) {c e : List Item × List Item}
    (hc : splitItems r.program pos T = some c)
    (he : splitItems r.program (2 * (r.program.word y).length) c.2 = some e)
    (hsome : ∃ x, (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD top none = some x) :
    Record.nodeTagged Cat K (m2CloseStage true top pos y r) (r.exprs.length + 1) =
      .comp (renameP (extRen Cat r (m2CloseStage true top pos y r)) (Record.nodeTagged Cat K r top))
        (Cat.capStepM (m2CloseStage true top pos y r).program
          (Cat.ports (m2CloseStage true top pos y r).program c.1)
          (Cat.flatAddr (m2CloseStage true top pos y r).program r.program.length, true)
          (Cat.ports (m2CloseStage true top pos y r).program e.2)) := by
  set r' := m2CloseStage true top pos y r with hr'
  have hX : r.Extends r' := m2CloseStage_extends top pos y r
  have hon := itemsOn_of_wellTyped hT
  have hlegs : r'.exprLegs K top = some ([], T) := by
    rw [exprLegs_extend hK hX hB hbelow hon top htop, hT₀]
  have hTon : ∀ it ∈ T, it.InProgram r.program := fun it hit => hon top _ hT₀ it (by simpa using hit)
  have hprog : r'.program = r.program ++ [.dual y] := rfl
  have hexprs : r'.exprs = r.exprs ++ [.close ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map
      pos r.program.length, .close top pos r.program.length] := rfl
  have hc' : splitItems r'.program pos T = some c := by rw [hprog, splitItems_append' _ _ _ _ hTon]; exact hc
  obtain ⟨hcT, -⟩ := splitItems_spec' _ _ _ _ hc
  have hc2on : ∀ it ∈ c.2, it.InProgram r.program := fun it hit => hTon it (by rw [hcT]; simp [hit])
  have hwy : (r'.program.word r.program.length).length = (r.program.word y).length := by
    rw [hprog, word_dual_snoc]; simp [WordNode.dualWord]
  have he' : splitItems r'.program (2 * (r'.program.word r.program.length).length) c.2 = some e := by
    rw [hwy, hprog, splitItems_append' _ _ _ _ hc2on]; exact he
  have hi : r.exprs.length + 1 < r'.exprs.length := by rw [hexprs]; simp
  have hget : r'.exprs[r.exprs.length + 1] = .close top pos r.program.length := by
    simp [hexprs]
  have key := PlusCatalogue.plusFrom_close (Cat := Cat) (ws := r'.program) (Cat.legTag r'.program) K
    (r'.exprLegs K) r'.exprs hi hget (by omega)
  unfold Record.nodeTagged
  rw [key]
  obtain ⟨x, hx⟩ := hsome
  have htop_t : (Cat.plusFrom r'.program (Cat.legTag r'.program) K (r'.exprLegs K) 0 [] r'.exprs).getD top none =
      some (renameP (extRen Cat r r') (Record.nodeTagged Cat K r top)) := by
    rw [plusFrom_extendOf hCat hK hB hT hbelow hEB hcov hX htop, hx]
    unfold Record.nodeTagged; rw [hx]; rfl
  rw [htop_t, hlegs]
  simp only [Option.bind_some, hc', he', Option.map_some, Option.getD_some]
  unfold Record.nodeTagged
  rw [hx]

/-! ## The shared leaves -/

theorem m2CloseStage_allItems_true (top pos y : ℕ) (r : Record) :
    (m2CloseStage true top pos y r).allItems = r.allItems := by
  simp only [m2CloseStage, if_true, Record.allItems, List.flatMap_map]
  congr 1; funext f; split <;> rfl

theorem m2CloseStage_itemNodes (top pos y : ℕ) (r : Record) :
    Record.itemNodes (m2CloseStage true top pos y r) = Record.itemNodes r := by
  unfold Record.itemNodes Record.crossingItems Record.readoutItems
  rw [m2CloseStage_allItems_true]; rfl

theorem stubAt_allItems {r₀ r₁ : Record} {K₀ y : ℕ} (h : Record.StubAt r₀ r₁ K₀ y) {it : RItem}
    (hit : it ∈ r₁.allItems) : it ∈ r₀.allItems ∧ stubTest K₀ it = false := by
  unfold Record.allItems at hit ⊢
  obtain ⟨F, hF, hin⟩ := List.mem_flatMap.mp hit
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  have hi₀ : i < r₀.faces.length := by rw [← h.facesLen]; exact hi
  have e := h.items i
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi₀] at e
  rw [e] at hin
  obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hin
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hit₀, ht⟩ := List.mem_filter.mp hitl
  refine ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem hi₀, List.mem_flatten.mpr ⟨l₀, hl₀, hit₀⟩⟩, ?_⟩
  simpa using ht

/-- The nodes of the items without the crossing `K₀` are nodes of the items with it. -/
theorem stubAt_itemNodes {r₀ r₁ : Record} {K₀ y : ℕ} (h : Record.StubAt r₀ r₁ K₀ y) {p : ℕ}
    (hp : p ∈ Record.itemNodes r₁) : p ∈ Record.itemNodes r₀ := by
  rw [mem_itemNodes] at hp ⊢
  rcases hp with hp | ⟨κ, hc⟩ | ⟨κ, d, hc⟩
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
    exact Or.inl (List.mem_map.mpr ⟨it, (stubAt_allItems h hit).1, rfl⟩)
  · rw [h.crossings] at hc
    exact Or.inr (Or.inl ⟨κ, (List.mem_filter.mp hc).1⟩)
  · rw [h.readouts] at hc
    exact Or.inr (Or.inr ⟨κ, d, hc⟩)

/-- The nodes of the items with the crossing `K₀` are those without it, and the node `y`. -/
theorem stubAt_itemNodes_back {r₀ r₁ : Record} {K₀ y : ℕ} (h : Record.StubAt r₀ r₁ K₀ y) {p : ℕ}
    (hp : p ∈ Record.itemNodes r₀) : p ∈ Record.itemNodes r₁ ∨ p = y := by
  rw [mem_itemNodes] at hp
  rcases hp with hp | ⟨κ, hc⟩ | ⟨κ, d, hc⟩
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
    unfold Record.allItems at hit
    obtain ⟨F, hF, hin⟩ := List.mem_flatMap.mp hit
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
    by_cases hs : stubTest K₀ it = true
    · right
      refine h.sideNodes i it ?_ hs
      rw [List.getD_eq_getElem _ _ hi]; exact hin
    · left
      rw [mem_itemNodes]
      left
      refine List.mem_map.mpr ⟨it, ?_, rfl⟩
      have hi₁ : i < r₁.faces.length := by rw [h.facesLen]; exact hi
      have e := h.items i
      rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi] at e
      unfold Record.allItems
      refine List.mem_flatMap.mpr ⟨_, List.getElem_mem hi₁, ?_⟩
      rw [e]
      obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hin
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hl, List.mem_filter.mpr ⟨hitl, by simpa using hs⟩⟩
  · by_cases hk : κ = K₀
    · subst hk; exact Or.inr (h.crossUniq p hc)
    · left; rw [mem_itemNodes]; right; left
      exact ⟨κ, by rw [h.crossings]; exact List.mem_filter.mpr ⟨hc, by simpa using hk⟩⟩
  · left; rw [mem_itemNodes]; right; right
    exact ⟨κ, d, by rw [h.readouts]; exact hc⟩

theorem progReach_dual_snoc {ws : WordProgram} (hB : Backward ws) {y q : ℕ} (hy : y < ws.length) :
    ProgReach (ws ++ [.dual y]) ws.length q ↔ q = ws.length ∨ ProgReach ws y q := by
  have hget : (ws ++ [WordNode.dual y]).getD ws.length .empty = .dual y := by simp
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | catL h' _ => rw [hget] at h'; cases h'
    | catR h' _ => rw [hget] at h'; cases h'
    | dual h' hr =>
        rw [hget] at h'; cases h'
        exact Or.inr ((progReach_append hB _ hy).mp hr)
  · rintro (rfl | hr)
    · exact .refl _
    · exact .dual hget ((progReach_append hB _ hy).mpr hr)

/-- **The closing against the crossing `K₀` keeps the shared leaves**: the leaves below `y` lose the item node `y`
and gain the port of the closings, the dual of `y`. -/
theorem sharedLeaf_closeStub {r₀ r₁ : Record} {K₀ y : ℕ} (h : Record.StubAt r₀ r₁ K₀ y) (top pos : ℕ)
    (hB : Backward r₀.program) (hy : y < r₀.program.length)
    (hitems : ∀ p ∈ Record.itemNodes r₀, p < r₀.program.length)
    (hports : ∀ p ∈ r₀.exprs.flatMap ENode.portRoots, p < r₀.program.length) (q : ℕ) :
    Record.SharedLeaf K (m2CloseStage true top pos y r₁) q ↔ Record.SharedLeaf K r₀ q := by
  set r' := m2CloseStage true top pos y r₁ with hr'
  have hprog : r'.program = r₀.program ++ [.dual y] := by
    show r₁.program ++ [WordNode.dual y] = _; rw [h.program]
  have hP : r₁.program.length = r₀.program.length := by rw [h.program]
  have hports' : ∀ p, p ∈ r'.exprs.flatMap ENode.portRoots ↔
      p ∈ r₀.exprs.flatMap ENode.portRoots ∨ p = r₀.program.length := by
    intro p
    show p ∈ (r₁.exprs ++ _).flatMap ENode.portRoots ↔ _
    rw [h.exprs]
    simp only [List.flatMap_append, List.mem_append, ENode.portRoots, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false, hP]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hreach : ∀ p, p < r₀.program.length → (ProgReach r'.program p q ↔ ProgReach r₀.program p q) := by
    intro p hp; rw [hprog]; exact progReach_append hB _ hp
  have hletter : ∀ c o, r'.program.getD q .empty = .letter c o ↔ q < r₀.program.length ∧
      r₀.program.getD q .empty = .letter c o := by
    intro c o
    rw [hprog]
    by_cases hq : q < r₀.program.length
    · rw [List.getD_append _ _ _ _ hq]; simp [hq]
    · simp only [hq, false_and, iff_false]
      by_cases hq' : q = r₀.program.length
      · subst hq'; simp
      · rw [List.getD_eq_default _ _ (by simp; omega)]; simp
  have hnodes : Record.itemNodes r' = Record.itemNodes r₁ := m2CloseStage_itemNodes top pos y r₁
  unfold Record.SharedLeaf Record.PortFree
  constructor
  · rintro ⟨⟨c, o, hl, hb, hpf⟩, hit⟩
    obtain ⟨hq, hl₀⟩ := (hletter c o).mp hl
    refine ⟨⟨c, o, hl₀, hb, fun p hp hr => hpf p ((hports' p).mpr (Or.inl hp)) ((hreach p (hports p hp)).mpr hr)⟩,
      fun p hp hr => ?_⟩
    rcases stubAt_itemNodes_back h hp with hp₁ | rfl
    · exact hit p (by rw [hnodes]; exact hp₁) ((hreach p (hitems p hp)).mpr hr)
    · refine hpf r₀.program.length ((hports' _).mpr (Or.inr rfl)) ?_
      rw [hprog]; exact (progReach_dual_snoc hB hy).mpr (Or.inr hr)
  · rintro ⟨⟨c, o, hl, hb, hpf⟩, hit⟩
    have hq : q < r₀.program.length := by
      by_contra hq; rw [List.getD_eq_default _ _ (by omega)] at hl; cases hl
    refine ⟨⟨c, o, (hletter c o).mpr ⟨hq, hl⟩, hb, fun p hp hr => ?_⟩, fun p hp hr => ?_⟩
    · rcases (hports' p).mp hp with hp₀ | rfl
      · exact hpf p hp₀ ((hreach p (hports p hp₀)).mp hr)
      · rw [hprog] at hr
        rcases (progReach_dual_snoc hB hy).mp hr with e | hr'
        · omega
        · have hyn : y ∈ Record.itemNodes r₀ := by
            rw [mem_itemNodes]; exact Or.inr (Or.inl ⟨K₀, h.cross⟩)
          exact hit y hyn hr'
    · rw [hnodes] at hp
      have hp₀ := stubAt_itemNodes h hp
      exact hit p hp₀ ((hreach p (hitems p hp₀)).mp hr)

end SymPlGH.Paper.Section14Record
