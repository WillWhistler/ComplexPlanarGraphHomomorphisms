module

public import SymPlGH.Paper.Section14RecordMoveM2FacesItems
public import SymPlGH.Paper.Section14RecordMoveM2FacesY

/-!
# The items of the moved interval in the face of `z` (Lemma 14.8)

In the face of `z`, the items of the entry of `z`, then those of the stretch of `c = L z` at the start of the entry of
`R (L z)`, are the items of the moved interval (`M2Run.W_moved_items`): both read the old legs of the interval, and
lists of items of the trees are determined by their legs, the legs of the trees being distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- In a list whose images concatenate without repetition, two members whose images share a point are equal. -/
theorem eq_of_flatMap_nodup_pool {α β : Type} (g : α → List β) :
    ∀ {l : List α}, (l.flatMap g).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → ∀ {a : β}, a ∈ g x → a ∈ g y → x = y
  | [], _, _, _, hx, _, _, _, _ => by simp at hx
  | z :: l, hnd, x, y, hx, hy, a, hax, hay => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (hnd.2.2 a hax a (List.mem_flatMap.mpr ⟨y, hy', hay⟩))
    · exact absurd rfl (hnd.2.2 a hay a (List.mem_flatMap.mpr ⟨x, hx', hax⟩))
    · exact eq_of_flatMap_nodup_pool g hnd.2.1 hx' hy' hax hay

/-- **Lists of items of a pool with distinct nonempty legs are determined by their legs.** -/
theorem items_eq_of_readingLegs_pool (ws : WordProgram) (nm : Naming) {U : List RItem}
    (hnd : (readingLegs ws nm U).Nodup) (hne : ∀ it ∈ U, it.legs ws nm ≠ []) :
    ∀ l₁ l₂ : List RItem, (∀ x ∈ l₁, x ∈ U) → (∀ x ∈ l₂, x ∈ U) →
      readingLegs ws nm l₁ = readingLegs ws nm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: l₂, _, h₂, h => by
    have := hne b (h₂ b List.mem_cons_self)
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 this
  | a :: l₁, [], h₁, _, h => by
    have := hne a (h₁ a List.mem_cons_self)
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 this
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    have ha := h₁ a List.mem_cons_self
    have hb := h₂ b List.mem_cons_self
    simp only [readingLegs, List.flatMap_cons] at h
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (hne a ha)
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (hne b hb)
    have hxy : x = y := by
      rw [hx, hy] at h
      exact (List.cons.inj h).1
    have hab : a = b := eq_of_flatMap_nodup_pool (RItem.legs ws nm) hnd ha hb (a := x) (by rw [hx]; simp) (by rw [hy, hxy]; simp)
    subst hab
    have ih := items_eq_of_readingLegs_pool ws nm hnd hne l₁ l₂ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) (List.append_cancel_left h)
    rw [ih]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The items of the moved interval in the face of `z`**: the items of the entry of `z`, then the first items of
the entry of `R (L z)`, as many as the stretch of `L z` has, are the items of the moved interval. -/
theorem M2Run.W_moved_items (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces)
    (hzW : r.m2z d ∈ W.1) :
    faceItems W (r.m2z d) ++ (faceItems W (r.graph.R (r.graph.L (r.m2z d)))).take
      (r.stretchItems (r.graph.L (r.m2z d))).length = intervalItems (r.m2Fz d) := by
  obtain ⟨-, hTL, hTw⟩ := treeItems_facts hu hI hD
  have hne : ∀ it ∈ r.treeItems, it.legs r.program nm ≠ [] := fun it hit => by
    simp [RItem.legs, names, (hTw it hit).2]
  obtain ⟨W', hW', hzW', hrcW', -, -⟩ := R.zFace hu hI
  have e := face_of_dart hI hW' hW hzW' hzW
  subst e
  have hnd : W'.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 W' hW'
  have hlen := hI.facesNodup.2.2 W' hW'
  have hall : ∀ it, it ∈ r.allItems → it ∈ r.treeItems := fun it h => hI.itemsOfTrees it h
  refine items_eq_of_readingLegs_pool r.program nm hTL hne _ _ (fun x hx => hall x ?_) (fun x hx => ?_) ?_
  · rcases List.mem_append.mp hx with h | h
    · exact mem_allItems hW' hzW' hnd hlen h
    · exact mem_allItems hW' hrcW' hnd hlen (List.mem_of_mem_take h)
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨g.2, m2Fz_mem_rtrees hg, hxg⟩
  · rw [R.zrc_legs hu hI hW' hzW']
    rfl

end SymPlGH.Paper.Section14Record
