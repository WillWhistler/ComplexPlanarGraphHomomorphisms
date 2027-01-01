module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotTyped

/-!
# The unshaded bigon on records: the items of appended nodes (Theorem 14.10, `The content`)

A node has its items when its items exist, their words are the source and the target of its value, and they lie on
the program (`VTyped`, the clause of `Record.WellTyped`). The identities, fixed tensors and maps, cups, placed cups,
tensor products, compositions, applications, scalars and juxtapositions have their items when their operands do and
the words of the composed items agree (`vtyped_ident`, ...); and then the compositions and applications typecheck.
The items and the value of an appended node are computed from those of the earlier nodes (`vac_legs_at`,
`vac_value_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A node with its items**: they exist, their words are the source and the target of its value, and they lie on
the program. -/
def VTyped (ws : WordProgram) (l : Option (List Item × List Item)) (v : NVal) : Prop :=
  ∃ src tgt, l = some (src, tgt) ∧ itemsWord ws src = v.src ∧ itemsWord ws tgt = v.tgt ∧
    ∀ it ∈ src ++ tgt, it.InProgram ws

theorem wellTyped_iff_vtyped (K : RecordKit) (r : Record) :
    r.WellTyped K ↔ ∀ i < r.exprs.length, VTyped r.program (r.exprLegs K i) (nodeValue K r i) := Iff.rfl

theorem itemsWord_app_vi (ws : WordProgram) (a b : List Item) : itemsWord ws (a ++ b) = itemsWord ws a ++ itemsWord ws b :=
  List.flatMap_append

theorem itemsWord_nodes_vi (ws : WordProgram) (s : List ℕ) :
    itemsWord ws (s.map (Item.node · false)) = legWord ws s := by
  simp [itemsWord, legWord, List.flatMap_map, Item.word]

section Rules

variable (K : RecordKit) (ws : WordProgram) (envL : ℕ → Option (List Item × List Item)) (envV : ℕ → NVal)

theorem vtyped_ident (p : ℕ) (hp : p < ws.length) :
    VTyped ws ((ENode.ident p).legs K ws envL) ((ENode.ident p).value K ws envV) :=
  ⟨[Item.node p false], [Item.node p false], rfl, by simp [itemsWord, Item.word, ENode.value],
    by simp [itemsWord, Item.word, ENode.value], fun it hit => by
      simp only [List.mem_append, List.mem_singleton, or_self] at hit; subst hit; exact hp⟩

theorem vtyped_fixed (t : ℕ) (s g : List ℕ) (hs : ∀ p ∈ s, p < ws.length) (hg : ∀ p ∈ g, p < ws.length) :
    VTyped ws ((ENode.fixed t s g).legs K ws envL) ((ENode.fixed t s g).value K ws envV) :=
  ⟨s.map (Item.node · false), g.map (Item.node · false), rfl, itemsWord_nodes_vi _ _, itemsWord_nodes_vi _ _,
    fun it hit => by
      rcases List.mem_append.mp hit with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact hs p hp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact hg p hp⟩

theorem vtyped_fixedMap (t : ℕ) (s g : List ℕ) (hs : ∀ p ∈ s, p < ws.length) (hg : ∀ p ∈ g, p < ws.length) :
    VTyped ws ((ENode.fixedMap t s g).legs K ws envL) ((ENode.fixedMap t s g).value K ws envV) :=
  ⟨s.map (Item.node · false), g.map (Item.node · false), rfl, itemsWord_nodes_vi _ _, itemsWord_nodes_vi _ _,
    fun it hit => by
      rcases List.mem_append.mp hit with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact hs p hp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact hg p hp⟩

theorem vtyped_cup (p : ℕ) (hp : p < ws.length) :
    VTyped ws ((ENode.cup p).legs K ws envL) ((ENode.cup p).value K ws envV) :=
  ⟨[], [Item.node p false, Item.node p true], rfl, by simp [itemsWord, ENode.value, NVal.cupOf],
    by simp [itemsWord, Item.word, ENode.value, NVal.cupOf], fun it hit => by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> exact hp⟩

theorem vtyped_mtensor (a b : ℕ) {xa xb : List Item × List Item} (ea : envL a = some xa) (eb : envL b = some xb)
    (ha : VTyped ws (envL a) (envV a)) (hb : VTyped ws (envL b) (envV b)) :
    VTyped ws ((ENode.mtensor a b).legs K ws envL) ((ENode.mtensor a b).value K ws envV) ∧
      (ENode.mtensor a b).legs K ws envL = some (xa.1 ++ xb.1, xa.2 ++ xb.2) := by
  obtain ⟨sa, ta, ea', wa, va, pa⟩ := ha
  obtain ⟨sb, tb, eb', wb, vb, pb⟩ := hb
  rw [ea] at ea'; rw [eb] at eb'; cases ea'; cases eb'
  have hl : (ENode.mtensor a b).legs K ws envL = some (sa ++ sb, ta ++ tb) := by simp [ENode.legs, ea, eb]
  refine ⟨⟨sa ++ sb, ta ++ tb, hl, ?_, ?_, fun it hit => ?_⟩, hl⟩
  · simp only [ENode.value, NVal.tensor]; rw [itemsWord_app_vi, wa, wb]
  · simp only [ENode.value, NVal.tensor]; rw [itemsWord_app_vi, va, vb]
  · simp only [List.mem_append] at hit
    rcases hit with (h | h) | (h | h)
    · exact pa it (List.mem_append_left _ h)
    · exact pb it (List.mem_append_left _ h)
    · exact pa it (List.mem_append_right _ h)
    · exact pb it (List.mem_append_right _ h)

theorem vtyped_juxt (a b : ℕ) {xa xb : List Item × List Item} (ea : envL a = some xa) (eb : envL b = some xb)
    (ha : VTyped ws (envL a) (envV a)) (hb : VTyped ws (envL b) (envV b)) :
    VTyped ws ((ENode.juxt a b).legs K ws envL) ((ENode.juxt a b).value K ws envV) ∧
      (ENode.juxt a b).legs K ws envL = some (xa.1 ++ xb.1, xa.2 ++ xb.2) := by
  obtain ⟨⟨s, t, h, w₁, w₂, p⟩, h'⟩ := vtyped_mtensor K ws envL envV a b ea eb ha hb
  exact ⟨⟨s, t, by simpa [ENode.legs] using h, by simpa [ENode.value] using w₁, by simpa [ENode.value] using w₂, p⟩,
    by simpa [ENode.legs] using h'⟩

theorem vtyped_mcomp (a b : ℕ) {xa xb : List Item × List Item} (ea : envL a = some xa) (eb : envL b = some xb)
    (ha : VTyped ws (envL a) (envV a)) (hb : VTyped ws (envL b) (envV b))
    (hw : (envV a).tgt = (envV b).src) :
    VTyped ws ((ENode.mcomp a b).legs K ws envL) ((ENode.mcomp a b).value K ws envV) ∧
      (ENode.mcomp a b).legs K ws envL = some (xa.1, xb.2) := by
  obtain ⟨sa, ta, ea', wa, va, pa⟩ := ha
  obtain ⟨sb, tb, eb', wb, vb, pb⟩ := hb
  rw [ea] at ea'; rw [eb] at eb'; cases ea'; cases eb'
  have hl : (ENode.mcomp a b).legs K ws envL = some (sa, tb) := by
    simp only [ENode.legs, ea, eb, Option.bind_some]; rw [if_pos (by rw [va, wb, hw])]
  refine ⟨⟨sa, tb, hl, ?_, ?_, fun it hit => ?_⟩, hl⟩
  · simp only [ENode.value, NVal.comp]; exact wa
  · simp only [ENode.value, NVal.comp]; exact vb
  · rcases List.mem_append.mp hit with h | h
    · exact pa it (List.mem_append_left _ h)
    · exact pb it (List.mem_append_right _ h)

theorem vtyped_apply (m a : ℕ) {xm xa : List Item × List Item} (em : envL m = some xm) (ea : envL a = some xa)
    (hm : VTyped ws (envL m) (envV m)) (ha : VTyped ws (envL a) (envV a))
    (hw : (envV a).tgt = (envV m).src) :
    VTyped ws ((ENode.apply m a).legs K ws envL) ((ENode.apply m a).value K ws envV) ∧
      (ENode.apply m a).legs K ws envL = some (xa.1, xm.2) := by
  obtain ⟨sm, tm, em', wm, vm, pm⟩ := hm
  obtain ⟨sa, ta, ea', wa, va, pa⟩ := ha
  rw [em] at em'; rw [ea] at ea'; cases em'; cases ea'
  have hl : (ENode.apply m a).legs K ws envL = some (sa, tm) := by
    simp only [ENode.legs, ea, em, Option.bind_some]; rw [if_pos (by rw [va, wm, hw])]
  refine ⟨⟨sa, tm, hl, ?_, ?_, fun it hit => ?_⟩, hl⟩
  · simp only [ENode.value, NVal.comp]; exact wa
  · simp only [ENode.value, NVal.comp]; exact vm
  · rcases List.mem_append.mp hit with h | h
    · exact pa it (List.mem_append_left _ h)
    · exact pm it (List.mem_append_right _ h)

theorem vtyped_scalar (c a : ℕ) {xa : List Item × List Item} (ea : envL a = some xa)
    (ha : VTyped ws (envL a) (envV a)) :
    VTyped ws ((ENode.scalar c a).legs K ws envL) ((ENode.scalar c a).value K ws envV) ∧
      (ENode.scalar c a).legs K ws envL = some xa := by
  obtain ⟨sa, ta, ea', wa, va, pa⟩ := ha
  exact ⟨⟨sa, ta, ea', wa, va, pa⟩, ea⟩

/-- A placed cup at an item boundary. -/
theorem vtyped_placeCup (p a i : ℕ) (hp : p < ws.length) {xa : List Item × List Item} (ea : envL a = some xa)
    (ha : VTyped ws (envL a) (envV a)) {c : List Item × List Item} (hc : splitItems ws i xa.2 = some c) :
    VTyped ws ((ENode.placeCup p a i).legs K ws envL) ((ENode.placeCup p a i).value K ws envV) ∧
      (ENode.placeCup p a i).legs K ws envL = some (xa.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2) := by
  obtain ⟨sa, ta, ea', wa, va, pa⟩ := ha
  rw [ea] at ea'; cases ea'
  obtain ⟨c1, c2⟩ := splitItems_spec' ws i ta c hc
  replace c1 := c1.symm
  have hl : (ENode.placeCup p a i).legs K ws envL = some (sa, c.1 ++ [Item.node p false, Item.node p true] ++ c.2) := by
    simp [ENode.legs, ea, hc]
  refine ⟨⟨_, _, hl, ?_, ?_, fun it hit => ?_⟩, hl⟩
  · simp only [ENode.value, NVal.insertOut]; exact wa
  · simp only [ENode.value, NVal.insertOut, NVal.cupOf]
    rw [← va, ← c1, itemsWord_app_vi, itemsWord_app_vi, itemsWord_app_vi, List.take_left' c2, List.drop_left' c2]
    simp [itemsWord, Item.word]
  · rcases List.mem_append.mp hit with h | h
    · exact pa it (List.mem_append_left _ h)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h | rfl | rfl) | h
      · exact pa it (List.mem_append_right _ (c1 ▸ List.mem_append_left _ h))
      · exact hp
      · exact hp
      · exact pa it (List.mem_append_right _ (c1 ▸ List.mem_append_right _ h))

end Rules

/-! ## Appended nodes -/

theorem vac_legs_at (K : RecordKit) {R s : Record} {D : List ENode} (hR : R.exprs = s.exprs ++ D) (k : ℕ)
    (hk : k < D.length) :
    R.exprLegs K (s.exprs.length + k) =
      D[k].legs K R.program (fun j => if j < s.exprs.length + k then R.exprLegs K j else none) := by
  have hl : s.exprs.length + k < R.exprs.length := by rw [hR, List.length_append]; omega
  rw [exprLegs_eq K _ _ hl]
  congr 1
  simp only [hR]
  rw [List.getElem_append_right (by omega)]
  simp

theorem vac_value_at (K : RecordKit) {R s : Record} {D : List ENode} (hR : R.exprs = s.exprs ++ D) (k : ℕ)
    (hk : k < D.length) :
    nodeValue K R (s.exprs.length + k) =
      D[k].value K R.program (fun j => if j < s.exprs.length + k then nodeValue K R j else NVal.unit) := by
  have hl : s.exprs.length + k < R.exprs.length := by rw [hR, List.length_append]; omega
  rw [nodeValue_eq K _ _ hl]
  congr 1
  simp only [hR]
  rw [List.getElem_append_right (by omega)]
  simp

end SymPlGH.Paper.Section14Record
