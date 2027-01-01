module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesLoc
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesInsert

/-!
# The unshaded bigon on records: the sides of the crossing above the leaf of the deleted `Q` (Theorem 14.10)

Two items of the trees that share a leg are one item (`eq_of_mem_flatMap_disjoint`), when the legs of the items of
the trees are distinct. So when an entry of the record reads, at its end, the legs of the near side of the crossing,
its last item is that near side (`entry_last_eq`); when it reads the legs of the far side right after the legs of the
items of the stretch, the item after them is that far side (`entry_after_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- In a list whose images under `g` concatenate without repetition, two members whose images share a point are
equal. -/
theorem eq_of_mem_flatMap_disjoint {α β : Type} (g : α → List β) :
    ∀ {l : List α}, (l.flatMap g).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → ∀ {a : β}, a ∈ g x → a ∈ g y → x = y
  | [], _, _, _, hx, _, _, _, _ => by simp at hx
  | z :: l, hnd, x, y, hx, hy, a, hax, hay => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (hnd.2.2 a hax a (List.mem_flatMap.mpr ⟨y, hy', hay⟩))
    · exact absurd rfl (hnd.2.2 a hay a (List.mem_flatMap.mpr ⟨x, hx', hax⟩))
    · exact eq_of_mem_flatMap_disjoint g hnd.2.1 hx' hy' hax hay

section Items

variable {ws : WordProgram} {nm : Naming} {T : List RItem}

/-- **The last item of an entry reading the legs of a side at its end is that side**, for items of the trees with
distinct legs and nonempty strings. -/
theorem entry_last_eq (hnd : (readingLegs ws nm T).Nodup) {E : List RItem} (hE : ∀ it ∈ E, it ∈ T)
    (hw : ∀ it ∈ E, ws.word it.node ≠ []) {x : RItem} (hx : x ∈ T) (hxw : ws.word x.node ≠ [])
    {X : List ℕ} (h : readingLegs ws nm E = X ++ x.legs ws nm) :
    ∃ E₀, E = E₀ ++ [x] := by
  have hxl : x.legs ws nm ≠ [] := by simp [RItem.legs, names, hxw]
  rcases List.eq_nil_or_concat E with hE0 | ⟨E₀, y, rfl⟩
  · subst hE0
    simp [readingLegs] at h
    exact absurd h.2 hxl
  · refine ⟨E₀, ?_⟩
    have hyl : y.legs ws nm ≠ [] := by
      simp [RItem.legs, names, hw y (by simp)]
    have h' : readingLegs ws nm E₀ ++ y.legs ws nm = X ++ x.legs ws nm := by
      rw [← h]; simp [readingLegs]
    have hlast : (y.legs ws nm).getLast hyl = (x.legs ws nm).getLast hxl := by
      have e₁ := congrArg (fun l => l.getLast?) h'
      simp only [List.getLast?_append, List.getLast?_eq_getLast hyl, List.getLast?_eq_getLast hxl] at e₁
      simpa using e₁
    have hy := eq_of_mem_flatMap_disjoint (RItem.legs ws nm) hnd (hE y (by simp)) hx
      (List.getLast_mem hyl) (by rw [hlast]; exact List.getLast_mem hxl)
    rw [List.concat_eq_append, hy]

/-- **The item after the items of a stretch is the side whose legs follow theirs.** -/
theorem entry_after_eq (hnd : (readingLegs ws nm T).Nodup) {S E : List RItem} (hE : ∀ it ∈ E, it ∈ T)
    (hw : ∀ it ∈ E, ws.word it.node ≠ []) {x : RItem} (hx : x ∈ T) (hxw : ws.word x.node ≠ [])
    {Z : List ℕ} (h : readingLegs ws nm (S ++ E) = readingLegs ws nm S ++ x.legs ws nm ++ Z) :
    ∃ B, E = x :: B := by
  have hxl : x.legs ws nm ≠ [] := by simp [RItem.legs, names, hxw]
  have h' : readingLegs ws nm E = x.legs ws nm ++ Z := by
    have := h
    simp only [readingLegs, List.flatMap_append, List.append_assoc] at this
    exact List.append_cancel_left this
  rcases E with _ | ⟨y, B⟩
  · simp [readingLegs] at h'
    exact absurd h'.1 hxl
  · refine ⟨B, ?_⟩
    have hyl : y.legs ws nm ≠ [] := by simp [RItem.legs, names, hw y (by simp)]
    have h'' : y.legs ws nm ++ readingLegs ws nm B = x.legs ws nm ++ Z := by rw [← h']; simp [readingLegs]
    have hhead : (y.legs ws nm).head hyl = (x.legs ws nm).head hxl := by
      have e₁ := congrArg (fun l => l.head?) h''
      simp only [List.head?_append, List.head?_eq_head hyl, List.head?_eq_head hxl] at e₁
      simpa using e₁
    have hy := eq_of_mem_flatMap_disjoint (RItem.legs ws nm) hnd (hE y (by simp)) hx
      (List.head_mem hyl) (by rw [hhead]; exact List.head_mem hxl)
    rw [hy]

end Items

/-! ## The entry of a dart -/

/-- **The entry of the dart `j`** in the face of the record holding it. -/
def Record.vacEntryOf (r : Record) (j : ℕ) : List RItem :=
  ((r.faces.find? fun f => decide (j ∈ f.1)).map fun f => f.2.1.getD (f.1.idxOf j) []).getD []

theorem vacEntryOf_eq {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1) : r.vacEntryOf j = f.2.1.getD (f.1.idxOf j) [] := by
  unfold Record.vacEntryOf
  cases hfind : r.faces.find? (fun f => decide (j ∈ f.1)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (by simpa using hj) (hfind f hf)
  | some g =>
    have hg := List.mem_of_find?_eq_some hfind
    have hjg : j ∈ g.1 := by simpa using List.find?_some hfind
    have e := eq_of_mem_flatMap_disjoint Prod.fst hnd hg hf hjg hj
    simp [e]

theorem mem_allItems_of_entry {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {j : ℕ}
    {x : RItem} (hx : x ∈ f.2.1.getD j []) : x ∈ r.allItems := by
  unfold Record.allItems
  refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
  by_cases hj : j < f.2.1.length
  · rw [List.getD_eq_getElem _ _ hj] at hx
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx

theorem entry_ks_nodup {r : Record} (hk : (r.allItems.map fun i => (i.key, i.side)).Nodup)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (j : ℕ) :
    ((f.2.1.getD j []).map fun i => (i.key, i.side)).Nodup := by
  by_cases hj : j < f.2.1.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hsub : (f.2.1[j]).Sublist r.allItems := by
      unfold Record.allItems
      rw [List.flatMap_def]
      exact ((List.sublist_flatten_of_mem (List.getElem_mem hj))).trans
        (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ =>
          f.2.1.flatten) hf))
    exact hk.sublist (hsub.map _)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

/-- **An item stands in the entry of one dart only.** -/
theorem vacEntryOf_unique {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    (hl : ∀ f ∈ r.faces, f.2.1.length = f.1.length) (hk : (r.allItems.map fun i => (i.key, i.side)).Nodup)
    {j₁ j₂ : ℕ} (h₁ : ∃ f ∈ r.faces, j₁ ∈ f.1) (h₂ : ∃ f ∈ r.faces, j₂ ∈ f.1) {x : RItem}
    (hx₁ : x ∈ r.vacEntryOf j₁) (hx₂ : x ∈ r.vacEntryOf j₂) : j₁ = j₂ := by
  obtain ⟨f₁, hf₁, hj₁⟩ := h₁
  obtain ⟨f₂, hf₂, hj₂⟩ := h₂
  rw [vacEntryOf_eq hnd hf₁ hj₁] at hx₁
  rw [vacEntryOf_eq hnd hf₂ hj₂] at hx₂
  exact entry_unique r.faces hnd hl hk f₁ hf₁ f₂ hf₂ j₁ hj₁ j₂ hj₂ hx₁ hx₂

theorem not_mem_of_nodup_map {α β : Type} (g : α → β) {A B : List α} {x : α} (h : ((A ++ x :: B).map g).Nodup) :
    x ∉ A ∧ x ∉ B := by
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
  refine ⟨fun hx => h.2.2 (g x) (List.mem_map_of_mem hx) (g x) List.mem_cons_self rfl,
    fun hx => h.2.1.1 (List.mem_map_of_mem hx)⟩

/-- **The locations of the sides of the crossing above the leaf** (`VacLocC`) at every dart of a face: the near side
ends the entry of `W₁` (whose legs end with its legs), the far side follows the stretch in the entry of `kb` (whose
legs follow those of the stretch with its legs), and no other entry holds an item of the crossing. -/
theorem vacLocC_of {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m} {κ p : ℕ} {W₁ kb : Dt}
    {fr : List ℕ} (hnd : (r.faces.flatMap Prod.fst).Nodup) (hl : ∀ f ∈ r.faces, f.2.1.length = f.1.length)
    (hk : (r.allItems.map fun i => (i.key, i.side)).Nodup) {T : List RItem} (hT : ∀ it ∈ r.allItems, it ∈ T)
    (hTnd : (readingLegs r.program nm T).Nodup) (hTw : ∀ it ∈ T, r.program.word it.node ≠ [])
    (hnear : (⟨κ, some false, p⟩ : RItem) ∈ T) (hfar : (⟨κ, some true, p⟩ : RItem) ∈ T)
    (hκ : ∀ it ∈ T, it.key = κ → it = ⟨κ, some false, p⟩ ∨ it = ⟨κ, some true, p⟩)
    (hold : ∀ it ∈ r.allItems, VacOld r it)
    (hW : ∃ f ∈ r.faces, (e W₁).val ∈ f.1) (hK : ∃ f ∈ r.faces, (e kb).val ∈ f.1) (hWk : W₁ ≠ kb)
    {X Z : List ℕ} (hEW : readingLegs r.program nm (r.vacEntryOf (e W₁).val) =
      X ++ (⟨κ, some false, p⟩ : RItem).legs r.program nm)
    {S : List RItem} (hS : S <+: r.vacEntryOf (e kb).val) (hSfr : readingLegs r.program nm S = fr)
    (hEk : readingLegs r.program nm (r.vacEntryOf (e kb).val) =
      fr ++ (⟨κ, some true, p⟩ : RItem).legs r.program nm ++ Z) :
    ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) → VacLocC r nm κ p W₁ kb fr w (r.vacEntryOf (e w).val) := by
  have memA : ∀ j, (∃ f ∈ r.faces, j ∈ f.1) → ∀ x ∈ r.vacEntryOf j, x ∈ r.allItems := by
    rintro j ⟨f, hf, hj⟩ x hx
    rw [vacEntryOf_eq hnd hf hj] at hx
    exact mem_allItems_of_entry hf hx
  have ksE : ∀ j, (∃ f ∈ r.faces, j ∈ f.1) → ((r.vacEntryOf j).map fun i => (i.key, i.side)).Nodup := by
    rintro j ⟨f, hf, hj⟩
    rw [vacEntryOf_eq hnd hf hj]; exact entry_ks_nodup hk hf _
  have inT : ∀ j, (∃ f ∈ r.faces, j ∈ f.1) → ∀ x ∈ r.vacEntryOf j, x ∈ T := fun j hj x hx => hT x (memA j hj x hx)
  have wT : ∀ j, (∃ f ∈ r.faces, j ∈ f.1) → ∀ x ∈ r.vacEntryOf j, r.program.word x.node ≠ [] :=
    fun j hj x hx => hTw x (inT j hj x hx)
  obtain ⟨E₀, hE₀⟩ := entry_last_eq hTnd (inT _ hW) (wT _ hW) hnear (hTw _ hnear) hEW
  obtain ⟨E', hE'⟩ := hS
  have hEk' : readingLegs r.program nm (S ++ E') =
      readingLegs r.program nm S ++ (⟨κ, some true, p⟩ : RItem).legs r.program nm ++ Z := by
    rw [hE', hEk, hSfr]
  obtain ⟨B, hB⟩ := entry_after_eq hTnd (S := S) (E := E')
    (fun x hx => inT _ hK x (by rw [← hE']; exact List.mem_append_right _ hx))
    (fun x hx => wT _ hK x (by rw [← hE']; exact List.mem_append_right _ hx)) hfar (hTw _ hfar) hEk'
  subst hB
  have nearOnly : ∀ w, (∃ f ∈ r.faces, (e w).val ∈ f.1) → (⟨κ, some false, p⟩ : RItem) ∈ r.vacEntryOf (e w).val →
      w = W₁ := fun w hw hx => e.injective (Fin.ext (vacEntryOf_unique hnd hl hk hw hW hx (by rw [hE₀]; simp)))
  have farOnly : ∀ w, (∃ f ∈ r.faces, (e w).val ∈ f.1) → (⟨κ, some true, p⟩ : RItem) ∈ r.vacEntryOf (e w).val →
      w = kb := fun w hw hx => e.injective (Fin.ext (vacEntryOf_unique hnd hl hk hw hK hx (by rw [← hE']; simp)))
  intro w hw
  refine ⟨fun it hit => hold it (memA _ hw it hit), fun h₁ => ?_, fun h₂ => ?_, fun h₁ h₂ it hit hkey => ?_⟩
  · subst h₁
    refine ⟨E₀, hE₀, fun it hit hkey => ?_⟩
    have hnd' := ksE _ hW
    rw [hE₀] at hnd'
    rcases hκ it (inT _ hW it (by rw [hE₀]; exact List.mem_append_left _ hit)) hkey with rfl | rfl
    · exact (not_mem_of_nodup_map _ (B := []) hnd').1 hit
    · exact hWk (farOnly _ hW (by rw [hE₀]; exact List.mem_append_left _ hit))
  · subst h₂
    refine ⟨S, B, hE'.symm, fun it hit hkey => ?_, hSfr⟩
    have hnd' := ksE _ hK
    rw [← hE'] at hnd'
    have hin : it ∈ r.vacEntryOf (e w).val := by
      rw [← hE']
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rcases hκ it (inT _ hK it hin) hkey with rfl | rfl
    · exact hWk (nearOnly _ hK hin).symm
    · rcases List.mem_append.mp hit with h | h
      · exact (not_mem_of_nodup_map _ hnd').1 h
      · exact (not_mem_of_nodup_map _ hnd').2 h
  · rcases hκ it (inT _ hw it hit) hkey with rfl | rfl
    · exact h₁ (nearOnly _ hw hit)
    · exact h₂ (farOnly _ hw hit)

/-- **The entries of a face, with a property of the entry of each dart**: along the darts of a face of the record,
the entry at each place is the entry of its dart (`Record.vacEntryOf`), so a property of the entries of the darts
holds along the face. -/
theorem forall₂_entries_with {r : Record} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hlt : ∀ j ∈ f.1, j < m) {P : Dt × Dt → List RItem → Prop} {Q : Dt → List RItem → Prop}
    (h : List.Forall₂ P ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hQ : ∀ w ∈ dartsOf e f.1, Q w (r.vacEntryOf (e w).val)) :
    List.Forall₂ (fun ww E => P ww E ∧ Q ww.1 E)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1 := by
  have hf1 : f.1.Nodup := (List.nodup_flatMap.mp hnd).1 f hf
  rw [List.forall₂_iff_get] at h ⊢
  obtain ⟨hlen, hk⟩ := h
  refine ⟨hlen, fun k h₁ h₂ => ⟨hk k h₁ h₂, ?_⟩⟩
  have hL := vac_dartsOf_length e f.1 hlt
  have hk₁ : k < (dartsOf e f.1).length := by simp at h₁; omega
  have hkf : k < f.1.length := by omega
  simp only [List.get_eq_getElem, List.getElem_zip]
  have hq := hQ _ (List.getElem_mem hk₁)
  rw [vac_dartsOf_getElem e f.1 hlt k hk₁, vacEntryOf_eq hnd hf (List.getElem_mem hkf), hf1.idxOf_getElem k hkf,
    List.getD_eq_getElem _ _ h₂] at hq
  exact hq

end SymPlGH.Paper.Section14Record
