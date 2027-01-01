module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvFits

/-!
# Leg lists standing at items, for any relation (proof of Theorem 14.10, `Clearing`, on records)

The transfer and the insertion of `Section14RecordMoveWBClearPassInvFits` for leg lists related to the items of a
reading by any relation `Rel` (`GFaceFit`), given how `Rel` behaves at the new items: the item `n'` of a transfer is
related to the legs of the items it replaces and of the moved items (`gfaceFit_transfer`), the moved items of an
insertion to the strings of the nodes of the pieces and `far'` to their duals in reverse order with the legs of the
items it replaces (`gfaceFit_insert`). Used with the letters of the strings of the items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

section Generic

variable (Rel : RItem → List Item → Prop)

/-- **Leg lists standing dart by dart**, for the relation `Rel`. -/
def GFaceFit (ds : List ℕ) (e : ℕ → List RItem) (legs : List Item) : Prop :=
  ∃ P : ℕ → List (List Item), (∀ i ∈ ds, List.Forall₂ Rel (e i) (P i)) ∧
    legs = (ds.reverse.map fun i => (P i).flatten).flatten

variable {Rel}

theorem forall₂_append_left' {R₂ : List RItem} : ∀ {R₁ : List RItem} {its : List (List Item)},
    List.Forall₂ Rel (R₁ ++ R₂) its → ∃ i₁ i₂, its = i₁ ++ i₂ ∧ List.Forall₂ Rel R₁ i₁ ∧ List.Forall₂ Rel R₂ i₂
  | [], its, h => ⟨[], its, rfl, List.Forall₂.nil, h⟩
  | x :: R₁, its, h => by
    cases h with
    | cons hx hrest =>
      obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ := forall₂_append_left' hrest
      exact ⟨_ :: i₁, i₂, rfl, List.Forall₂.cons hx h₁, h₂⟩

theorem forall₂_flatten' {L : List (List RItem)} {parts : List (List (List Item))}
    (h : List.Forall₂ (List.Forall₂ Rel) L parts) : List.Forall₂ Rel L.flatten parts.flatten := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.rel_append h ih

theorem forall₂_flatten_split' : ∀ {L : List (List RItem)} {its : List (List Item)},
    List.Forall₂ Rel L.flatten its → ∃ parts, its = parts.flatten ∧ List.Forall₂ (List.Forall₂ Rel) L parts
  | [], its, h => by
    cases h
    exact ⟨[], rfl, List.Forall₂.nil⟩
  | R :: L, its, h => by
    obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ := forall₂_append_left' h
    obtain ⟨parts, rfl, hp⟩ := forall₂_flatten_split' h₂
    exact ⟨i₁ :: parts, rfl, List.Forall₂.cons h₁ hp⟩

theorem GFaceFit.congr {ds : List ℕ} {e e' : ℕ → List RItem} {legs : List Item} (h : GFaceFit Rel ds e legs)
    (he : ∀ i ∈ ds, e' i = e i) : GFaceFit Rel ds e' legs := by
  obtain ⟨P, hP, hl⟩ := h
  exact ⟨P, fun i hi => by rw [he i hi]; exact hP i hi, hl⟩

theorem gfaceFit_of_fits {ds : List ℕ} (hnd : ds.Nodup) {e : ℕ → List RItem} {its : List (List Item)}
    (h : List.Forall₂ Rel (ds.map e).reverse.flatten its) : GFaceFit Rel ds e its.flatten := by
  rw [← List.map_reverse] at h
  obtain ⟨parts, rfl, hp⟩ := forall₂_flatten_split' h
  have hlen : parts.length = ds.reverse.length := by
    rw [← List.length_map (f := e)]; exact hp.length_eq.symm
  set P : ℕ → List (List Item) := fun i => parts.getD (ds.reverse.idxOf i) []
  have hnd' : ds.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hparts : ds.reverse.map P = parts := by
    apply List.ext_getElem (by simp [hlen])
    intro j h₁ h₂
    simp only [List.getElem_map, P]
    rw [hnd'.idxOf_getElem j (by simpa using h₁), List.getD_eq_getElem _ _ h₂]
  refine ⟨P, fun i hi => ?_, ?_⟩
  · rw [← hparts, forall₂_map_left_iff, forall₂_map_right_iff] at hp
    exact List.forall₂_same.mp hp i (List.mem_reverse.mpr hi)
  · rw [← hparts, List.flatten_flatten, List.map_map]
    rfl

theorem fits_of_gfaceFit {ds : List ℕ} {e : ℕ → List RItem} {legs : List Item} (h : GFaceFit Rel ds e legs) :
    ∃ its, legs = its.flatten ∧ List.Forall₂ Rel (ds.map e).reverse.flatten its := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨(ds.reverse.map P).flatten, by rw [List.flatten_flatten, List.map_map]; rfl, ?_⟩
  rw [← List.map_reverse]
  refine forall₂_flatten' ?_
  rw [forall₂_map_left_iff, forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun i hi => hP i (List.mem_reverse.mp hi)

/-- **A transfer of legs**, for a relation that relates the new item to the legs it takes. -/
theorem gfaceFit_transfer {ds : List ℕ} {e : ℕ → List RItem} {legs : List Item} (h : GFaceFit Rel ds e legs)
    {pre post : List ℕ} {a b : ℕ} (hds : ds = pre ++ a :: b :: post) (hnd : ds.Nodup)
    {M A' B N : List RItem} (hea : e a = M ++ A') (heb : e b = B ++ N) {n' : RItem}
    (hn' : ∀ PN Pm, List.Forall₂ Rel N PN → List.Forall₂ Rel M Pm → Rel n' (PN.flatten ++ Pm.flatten)) :
    GFaceFit Rel ds (fun i => if i = a then A' else if i = b then B ++ [n'] else e i) legs := by
  obtain ⟨P, hP, rfl⟩ := h
  have hab : a ≠ b := by
    rw [hds] at hnd
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact fun e => this.1 (by rw [e]; exact List.mem_cons_self)
  have haM := hP a (by rw [hds]; simp)
  rw [hea] at haM
  obtain ⟨Pm, PA, hPa, hm, hA⟩ := forall₂_append_left' haM
  have hbM := hP b (by rw [hds]; simp)
  rw [heb] at hbM
  obtain ⟨PB, PN, hPb, hB, hN⟩ := forall₂_append_left' hbM
  refine ⟨fun i => if i = a then PA else if i = b then PB ++ [PN.flatten ++ Pm.flatten] else P i, fun i hi => ?_, ?_⟩
  · by_cases hia : i = a
    · simp only [hia, ite_true]; exact hA
    · by_cases hib : i = b
      · simp only [hib, hab.symm, ite_true, ite_false]
        exact List.rel_append hB (List.Forall₂.cons (hn' PN Pm hN hm) List.Forall₂.nil)
      · simp only [hia, hib, ite_false]; exact hP i hi
  · have hpre : a ∉ pre ∧ b ∉ pre := by
      rw [hds] at hnd
      have hd := (List.nodup_append.mp hnd).2.2
      exact ⟨fun h => hd a h a (by simp) rfl, fun h => hd b h b (by simp) rfl⟩
    have hpost : a ∉ post ∧ b ∉ post := by
      rw [hds] at hnd
      have h1 := (List.nodup_append.mp hnd).2.1
      rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at h1
      exact ⟨fun h => h1.1 (Or.inr h), h1.2.1⟩
    have eq_out : ∀ l : List ℕ, a ∉ l → b ∉ l →
        (l.map fun i => (if i = a then PA else if i = b then PB ++ [PN.flatten ++ Pm.flatten] else P i).flatten) =
          l.map fun i => (P i).flatten := by
      intro l ha hb
      refine List.map_congr_left fun i hi => ?_
      have h1 : i ≠ a := fun e => ha (e ▸ hi)
      have h2 : i ≠ b := fun e => hb (e ▸ hi)
      simp [h1, h2]
    rw [hds]
    simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil]
    rw [eq_out _ (by simpa using hpost.1) (by simpa using hpost.2), eq_out _ (by simpa using hpre.1)
      (by simpa using hpre.2)]
    simp only [ite_true, hab.symm, ite_false, hPa, hPb, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]

/-- **An insertion of cups**, for a relation that relates the moved items to the strings of the nodes and the new
far side to their duals in reverse order with the legs it takes. -/
theorem gfaceFit_insert {ds : List ℕ} {e : ℕ → List RItem} {legs : List Item} (h : GFaceFit Rel ds e legs)
    {preK postK : List ℕ} {k : ℕ} (hds : ds = preK ++ k :: postK) (hnd : ds.Nodup)
    {T F W : List RItem} (hek : e k = T ++ F ++ W) {moved : List RItem} {ps : List ℕ}
    (hmv : List.Forall₂ (fun (it : RItem) (p : ℕ) => Rel it [Item.node p false]) moved ps)
    {far' : RItem} (hfar : ∀ PF, List.Forall₂ Rel F PF → Rel far' (dualRevItems ps ++ PF.flatten)) :
    ∃ s : List Item × List Item, ∃ parts : List (List Item), legs = s.1 ++ s.2 ∧ s.1 = parts.flatten ∧
      List.Forall₂ Rel ((postK.reverse.map e).flatten ++ T) parts ∧
      GFaceFit Rel ds (fun i => if i = k then T ++ moved ++ [far'] ++ W else e i)
        (s.1 ++ fwdItems ps ++ dualRevItems ps ++ s.2) := by
  obtain ⟨P, hP, rfl⟩ := h
  have hkM := hP k (by rw [hds]; simp)
  rw [hek] at hkM
  obtain ⟨PTF, PW, hPk, hTF, hW⟩ := forall₂_append_left' hkM
  obtain ⟨PT, PF, hPTF, hT, hF⟩ := forall₂_append_left' hTF
  have hpre : k ∉ preK := by
    rw [hds] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 k h k (by simp) rfl
  have hpost : k ∉ postK := by
    rw [hds] at hnd
    have h1 := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at h1
    exact h1.1
  have eq_out : ∀ l : List ℕ, k ∉ l → ∀ Q : List (List Item),
      (l.map fun i => (if i = k then Q else P i).flatten) = l.map fun i => (P i).flatten := by
    intro l hk Q
    refine List.map_congr_left fun i hi => ?_
    have h1 : i ≠ k := fun e => hk (e ▸ hi)
    simp [h1]
  have hsing : List.Forall₂ Rel moved (ps.map fun p => [Item.node p false]) := by
    rw [forall₂_map_right_iff]; exact hmv
  have hpk : List.Forall₂ (List.Forall₂ Rel) (postK.reverse.map e) (postK.reverse.map P) := by
    rw [forall₂_map_left_iff, forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun i hi => hP i (by rw [hds]; simp [List.mem_reverse.mp hi])
  refine ⟨((postK.reverse.map fun i => (P i).flatten).flatten ++ PT.flatten,
    PF.flatten ++ PW.flatten ++ (preK.reverse.map fun i => (P i).flatten).flatten),
    (postK.reverse.map P).flatten ++ PT, ?_, ?_, List.rel_append (forall₂_flatten' hpk) hT, ?_⟩
  · rw [hds]
    simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, hPk, hPTF, List.append_assoc, List.nil_append]
  · simp only [List.flatten_append, List.flatten_flatten, List.map_map]; rfl
  · refine ⟨fun i => if i = k then PT ++ ps.map (fun p => [Item.node p false]) ++
      [dualRevItems ps ++ PF.flatten] ++ PW else P i, fun i hi => ?_, ?_⟩
    · by_cases hik : i = k
      · simp only [hik, ite_true]
        exact List.rel_append (List.rel_append (List.rel_append hT hsing)
          (List.Forall₂.cons (hfar PF hF) List.Forall₂.nil)) hW
      · simp only [hik, ite_false]; exact hP i hi
    · rw [hds]
      simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil]
      rw [eq_out _ (by simpa using hpost), eq_out _ (by simpa using hpre)]
      simp only [ite_true, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc, flatten_singletons, List.nil_append]

end Generic

end SymPlGH.Paper.Section14Record
