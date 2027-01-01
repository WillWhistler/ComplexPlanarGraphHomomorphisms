module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxItemSim
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxBridge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxLetters

/-!
# The ports of the target of a box alike to the items of a tree (Lemma 14.40, (R3); Lemma 14.22)

When the target items of a box are alike below the cutoff, item by item, to the items of the target of the map of a
tree, the passages of the crossings of the tree being those of the record, the box reads its target port by port as
the tree reads its items (`boxPorts_of_sim`): the ports of its target, backwards, have the letters and the occurrences
of the ports of the items of the tree, each the dual of its item.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The ports of the target -/

theorem forall₂_and_map_bx {α β γ δ : Type} {R₁ : α → β → Prop} {R₂ : γ → δ → Prop} {f : α → γ} {g : β → δ} :
    ∀ {l : List α} {S : List β}, List.Forall₂ R₁ l S → List.Forall₂ R₂ (l.map f) (S.map g) →
      List.Forall₂ (fun a b => R₁ a b ∧ R₂ (f a) (g b)) l S
  | _, _, .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ hs, h₂ => by
    cases h₂ with
    | cons h hr => exact .cons ⟨h₁, h⟩ (forall₂_and_map_bx hs hr)

theorem range_reverse_map_getD {α : Type} (d : α) (L : List α) :
    (List.range L.length).reverse.map (fun i => L.reverse.getD i d) = L := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
  congr 1; omega

theorem forall₂_getD_bx {α β : Type} {Rel : α → β → Prop} (da : α) (db : β) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rel l l' → ∀ i, i < l.length → Rel (l.getD i da) (l'.getD i db)
  | _, _, .nil, _, h => by simp at h
  | _ :: _, _ :: _, .cons h hs, 0, _ => by simpa using h
  | _ :: _, _ :: _, .cons _ hs, i + 1, hi => by
    simp only [List.getD_cons_succ]
    exact forall₂_getD_bx da db hs i (by simpa using hi)

/-- **The box reads its target port by port as the tree reads its items** (see the head of the file), when its
target items are alike to the items of the map of the tree, the passages of the crossings of the tree are those of
the record, and the nodes of its contour lie on the program. -/
theorem boxPorts_of_sim {R : Record} {t₀ : RTree} {ta : List Item} {n₀ : ℕ}
    (hS : List.Forall₂ (ItemSim Cat R.program n₀) ta (contourItems t₀))
    (hlook : ∀ x ∈ t₀.crossingsKI, (Record.crossingInvs R).lookup x.1 = some x.2)
    (hlt : ∀ x ∈ t₀.contour, x.1 < R.program.length) :
    Record.BoxPorts Cat R t₀ (fun i => (Cat.ports R.program ta).reverse.getD i (0, false)) n₀ ∧
      boxPortList t₀ (fun i => (Cat.ports R.program ta).reverse.getD i (0, false)) = Cat.ports R.program ta := by
  set g : RItem → ℕ × Bool := fun it =>
    (Cat.flatAddr R.program it.node, !Record.sideDual R it.key it.sideCode) with hg
  set PSim : ℕ × Bool → ℕ × Bool → Prop := fun v w => Cat.plen R.program v = Cat.plen R.program w ∧
    ∀ q, q < n₀ → portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) v =
      portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w with hPSim
  -- the ports of the two lists of items
  have hports : ∀ {A B : List Item}, List.Forall₂ (ItemSim Cat R.program n₀) A B →
      List.Forall₂ PSim (Cat.ports R.program A) (Cat.ports R.program B) := by
    intro A B h
    induction h with
    | nil => exact .nil
    | @cons a b A B hab _ ih =>
      obtain ⟨-, i, bi, j, bj, rfl, rfl, hpl, hocc⟩ := hab
      simp only [PlusCatalogue.ports, List.flatMap_cons, PlusCatalogue.itemPorts, List.singleton_append] at ih ⊢
      exact .cons ⟨hpl, hocc⟩ ih
  have hcont := RTree.contour_eq_sideDual R t₀ hlook
  have hJ : Cat.ports R.program (contourItems t₀) = (t₀.ritems.map g).reverse := by
    unfold contourItems
    rw [hcont]
    simp only [PlusCatalogue.ports, List.map_reverse, List.map_map, List.flatMap_reverse, hg]
    rw [List.flatMap_map]
    congr 1
    generalize t₀.ritems = L
    induction L <;> simp_all [PlusCatalogue.itemPorts]
  have hP := hports hS
  rw [hJ] at hP
  have hP' : List.Forall₂ PSim (Cat.ports R.program ta).reverse (t₀.ritems.map g) := by
    have := List.forall₂_reverse_iff.mpr hP
    simpa using this
  have hlen : (Cat.ports R.program ta).length = t₀.ritems.length := by
    have := hP'.length_eq; simpa using this
  have hat : ∀ i, i < t₀.ritems.length →
      PSim ((Cat.ports R.program ta).reverse.getD i (0, false)) (g (tItem t₀ i)) := by
    intro i hi
    have := forall₂_getD_bx (0, false) (g ⟨0, none, 0⟩) hP' i (by simpa [hlen] using hi)
    rw [List.getD_eq_getElem?_getD (l := t₀.ritems.map g), List.getElem?_map,
      List.getElem?_eq_getElem hi] at this
    have e : tItem t₀ i = t₀.ritems[i] := by unfold tItem; rw [List.getD_eq_getElem _ _ hi]
    rw [e]; simpa using this
  have hnode : ∀ i, i < t₀.ritems.length → (tItem t₀ i).node < R.program.length := by
    intro i hi
    have hm := List.mem_map_of_mem (f := fun it : RItem => (it.node, Record.sideDual R it.key it.sideCode))
      (tItem_mem hi)
    rw [← hcont] at hm
    exact hlt _ hm
  refine ⟨⟨fun i hi => ?_, fun q hq i hi => (hat i hi).2 q hq⟩, ?_⟩
  · rw [(hat i hi).1, hg, plen_flat_bLam]
    unfold PlusCatalogue.bLam Record.itemLen PlusCatalogue.flatW
    simp [portWordAt, Cat.word_flatAddr _ _ (hnode i hi)]
  · unfold boxPortList
    rw [← hlen]
    exact range_reverse_map_getD _ _


/-- **The passages of the crossings of a tree of a record are those listed for their keys**, when the keys over the
trees are distinct. -/
theorem tree_lookup_of_mem {S : Record} {t : RTree} (ht : t ∈ S.trees) (hkeys : (S.trees.flatMap RTree.keys).Nodup) :
    ∀ x ∈ t.crossingsKI, (Record.crossingInvs S).lookup x.1 = some x.2 := by
  intro x hx
  refine lookup_some_rn ?_ (List.mem_flatMap.mpr ⟨_, ht, hx⟩)
  have hp := (flatMap_perm_of RTree.keys_perm_cross_read S.trees).trans (flatMap_append_perm_of _ _ _)
  have hnd := (List.nodup_append.mp (hp.nodup_iff.mp hkeys)).1
  unfold Record.crossingInvs
  rw [List.map_flatMap]
  have e : ∀ t : RTree, t.crossingsKI.map Prod.fst = t.crossingKeys := fun t => by
    rw [← RTree.keys_crossings, RTree.crossingKeys_map]
  simp only [e]
  exact hnd

end SymPlGH.Paper.Section14Record
