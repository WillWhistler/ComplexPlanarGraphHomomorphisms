module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReadoutBack

/-!
# Every old item of the re-rooted tree is spelled once (Theorem 14.10, Lemma 14.23, Lemma 14.39)

Every item of the re-rooted tree of the vertex is an atom of exactly one token of the contour of the cleared tree,
at one place (`hubTok_old_exists`, `hubTok_old_unique`): the old items of the atoms the tokens spell are the items of
the re-rooted tree, without repetition (`hubTok_olds`, `hubTok_olds_nodup`). The letter at the place of an atom of a
token is a letter of that atom (`backL_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The old item of an atom with a stack. -/
def PAtom.oldItem : PAtom → Option RItem
  | .old it _ => some it
  | _ => none

theorem PAtom.oldItem_erase (a : PAtom) : a.oldItem = Section14Record.oldItem a.erase := by
  cases a <;> rfl

theorem filterMap_oldItem_cleanA (A : List CAtom) :
    (cleanA A).filterMap Section14Record.oldItem = A.filterMap Section14Record.oldItem := by
  unfold cleanA
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases a <;> simp [CAtom.kept, Section14Record.oldItem, List.filter_cons, List.filterMap_cons, ih]

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram)

/-- **The letter at the place of an atom**: the letter `k` of the atom `a` after the atoms `A₁`. -/
theorem backL_at (A₁ A₂ : List PAtom) (a : PAtom) {k : ℕ} (hk : k < a.flen Cat W) :
    backL Cat W (A₁ ++ a :: A₂) (patomsFlen Cat W A₁ + k) = a.back Cat W k := by
  rw [backL_append]
  simp only [show ¬ patomsFlen Cat W A₁ + k < patomsFlen Cat W A₁ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  simp [backL, hk]

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **The old items the tokens spell are the items of the re-rooted tree.** -/
theorem hubTok_olds : (r.hubTok x).flatMap (fun tk => tk.2.filterMap PAtom.oldItem) = (r.cvTree x).ritems := by
  have h₁ : (r.hubTok x).flatMap (fun tk => tk.2.filterMap PAtom.oldItem) =
      ((r.hubTok x).flatMap Prod.snd).filterMap PAtom.oldItem := by
    rw [List.filterMap_flatMap]
  rw [h₁, hubTok_atoms hs hS hd, RTree.ritems_oatoms, ← RTree.clean_midA none (r.cvTree x) r.cvState,
    filterMap_oldItem_cleanA, ← RTree.midP_erase [] none (r.cvTree x) r.cvState, List.filterMap_map]
  congr 1
  funext a
  exact PAtom.oldItem_erase a

theorem hubTok_olds_nodup : ((r.hubTok x).flatMap (fun tk => tk.2.filterMap PAtom.oldItem)).Nodup := by
  rw [hubTok_olds hs hS hd]
  obtain ⟨-, -, -, hnd, -⟩ := cvTree_facts hs hS
  exact (RTree.cvRitems_ks_nodup _ hnd).of_map _

end Hub

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem flatMap_nodup_mem_eq {α β : Type} {g : α → List β} : ∀ {l : List α}, (l.flatMap g).Nodup →
    ∀ {x y : α} {a : β}, x ∈ l → y ∈ l → a ∈ g x → a ∈ g y → x = y
  | [], _, _, _, _, hx, _, _, _ => absurd hx (by simp)
  | z :: l, hnd, x, y, a, hx, hy, hax, hay => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdis⟩ := hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (hdis a hax a (List.mem_flatMap.mpr ⟨y, hy', hay⟩))
    · exact absurd rfl (hdis a hay a (List.mem_flatMap.mpr ⟨x, hx', hax⟩))
    · exact flatMap_nodup_mem_eq hnd' hx' hy' hax hay

theorem split_unique_filterMap {α β : Type} (f : α → Option β) {v : β} :
    ∀ (A₁ A₂ A₁' A₂' : List α) (a a' : α), ((A₁ ++ a :: A₂).filterMap f).Nodup →
      A₁ ++ a :: A₂ = A₁' ++ a' :: A₂' → f a = some v → f a' = some v → A₁ = A₁' ∧ a = a' ∧ A₂ = A₂'
  | [], A₂, [], A₂', a, a', _, h, _, _ => by simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h⟩
  | [], A₂, b :: A₁', A₂', a, a', hnd, h, ha, ha' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exfalso
    rw [List.nil_append, List.filterMap_cons, ha] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_filterMap.mpr ⟨a', by simp, ha'⟩)
  | b :: A₁, A₂, [], A₂', a, a', hnd, h, ha, ha' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exfalso
    rw [List.cons_append, List.filterMap_cons, ha'] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_filterMap.mpr ⟨a, by simp, ha⟩)
  | b :: A₁, A₂, b' :: A₁', A₂', a, a', hnd, h, ha, ha' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hnd' : ((A₁ ++ a :: A₂).filterMap f).Nodup := by
      rw [List.cons_append, List.filterMap_cons] at hnd
      split at hnd
      · exact hnd
      · exact (List.nodup_cons.mp hnd).2
    obtain ⟨h₁, h₂, h₃⟩ := split_unique_filterMap f A₁ A₂ A₁' A₂' a a' hnd' h ha ha'
    exact ⟨by rw [h₁], h₂, h₃⟩

end SymPlGH.Paper.Section14Record
