module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvExprs

/-!
# Legs standing at the items of a reading, dart by dart (proof of Theorem 14.10, `Clearing`, on records)

The legs of the content of a face stand at the items of its reading, item by item (`Record.ContentItems`): a list of
leg items for each item of the reading, of the length of its string (`LegsFit`). Read dart by dart
(`FaceFit`: a list of leg lists for each dart, the reading running against the walk), two changes of the entries keep
the legs standing:

* **a transfer** (`faceFit_transfer`): when `b` follows `a` in the face, the items `M` at the start of the entry of
  `a` give their legs to an item `n'` ending the entry of `b`, in place of the items `N` there, when `n'` reads as
  many letters as `N` and `M`;
* **an insertion** (`faceFit_insert`): after the items `T` of the entry of `k`, the items `moved` take the legs of
  the strings of the nodes `ps`, one each, and an item `far'` in place of the items `F` takes the legs of their duals
  in reverse order and those of `F`; the legs are those before with the strings of `ps` and their duals in reverse
  order inserted after the legs of the items before `T`'s end.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Leg lists fitting a list of items**: one for each item, of the length of its string. -/
def LegsFit (ws : WordProgram) (R : List RItem) (its : List (List Item)) : Prop :=
  List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) R its

theorem fits_append {ws : WordProgram} {R₁ R₂ : List RItem} {i₁ i₂ : List (List Item)} (h₁ : LegsFit ws R₁ i₁)
    (h₂ : LegsFit ws R₂ i₂) : LegsFit ws (R₁ ++ R₂) (i₁ ++ i₂) :=
  List.rel_append h₁ h₂

theorem fits_append_left {ws : WordProgram} : ∀ {R₁ R₂ : List RItem} {its : List (List Item)},
    LegsFit ws (R₁ ++ R₂) its → ∃ i₁ i₂, its = i₁ ++ i₂ ∧ LegsFit ws R₁ i₁ ∧ LegsFit ws R₂ i₂
  | [], _, its, h => ⟨[], its, rfl, List.Forall₂.nil, h⟩
  | x :: R₁, R₂, its, h => by
    cases h with
    | cons hx hrest =>
      obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ := fits_append_left hrest
      exact ⟨_ :: i₁, i₂, rfl, List.Forall₂.cons hx h₁, h₂⟩

theorem itemsWord_flatten_length (ws : WordProgram) : ∀ its : List (List Item),
    (itemsWord ws its.flatten).length = (its.map fun l => (itemsWord ws l).length).sum
  | [] => rfl
  | l :: its => by
    have ih := itemsWord_flatten_length ws its
    simp only [itemsWord] at ih ⊢
    simp only [List.flatten_cons, List.flatMap_append, List.length_append, List.map_cons, List.sum_cons, ih]

theorem fits_letters {ws : WordProgram} {R : List RItem} {its : List (List Item)} (h : LegsFit ws R its) :
    (itemsWord ws its.flatten).length = itemLetters ws R := by
  induction h with
  | nil => rfl
  | @cons x l R its hx _ ih =>
    rw [itemsWord_flatten_length] at ih ⊢
    simp only [List.map_cons, List.sum_cons, itemLetters] at ih ⊢
    rw [hx, ih]

theorem fits_flatten {ws : WordProgram} {L : List (List RItem)} {parts : List (List (List Item))}
    (h : List.Forall₂ (LegsFit ws) L parts) : LegsFit ws L.flatten parts.flatten := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact fits_append h ih

theorem fits_flatten_split {ws : WordProgram} : ∀ {L : List (List RItem)} {its : List (List Item)},
    LegsFit ws L.flatten its → ∃ parts, its = parts.flatten ∧ List.Forall₂ (LegsFit ws) L parts
  | [], its, h => by
    cases h
    exact ⟨[], rfl, List.Forall₂.nil⟩
  | R :: L, its, h => by
    obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ := fits_append_left h
    obtain ⟨parts, rfl, hp⟩ := fits_flatten_split h₂
    exact ⟨i₁ :: parts, rfl, List.Forall₂.cons h₁ hp⟩

theorem fits_single {ws : WordProgram} {it : RItem} {l : List Item}
    (h : (itemsWord ws l).length = (ws.word it.node).length) : LegsFit ws [it] [l] :=
  List.Forall₂.cons h List.Forall₂.nil

/-! ## Dart by dart -/

/-- **Legs standing at the entries of the darts `ds`**: a leg list for every item of every entry, the legs running
against the walk. -/
def FaceFit (ws : WordProgram) (ds : List ℕ) (e : ℕ → List RItem) (legs : List Item) : Prop :=
  ∃ P : ℕ → List (List Item), (∀ i ∈ ds, LegsFit ws (e i) (P i)) ∧
    legs = (ds.reverse.map fun i => (P i).flatten).flatten

theorem FaceFit.congr {ws : WordProgram} {ds : List ℕ} {e e' : ℕ → List RItem} {legs : List Item}
    (h : FaceFit ws ds e legs) (he : ∀ i ∈ ds, e' i = e i) : FaceFit ws ds e' legs := by
  obtain ⟨P, hP, hl⟩ := h
  exact ⟨P, fun i hi => by rw [he i hi]; exact hP i hi, hl⟩

theorem forall₂_map_left_iff {α β γ : Type} {R : γ → β → Prop} {f : α → γ} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R (l.map f) m ↔ List.Forall₂ (fun a b => R (f a) b) l m
  | [], m => by simp
  | a :: l, m => by
    cases m with
    | nil => simp
    | cons b m => simp [forall₂_map_left_iff]

theorem forall₂_map_right_iff {α β γ : Type} {R : α → γ → Prop} {f : β → γ} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l (m.map f) ↔ List.Forall₂ (fun a b => R a (f b)) l m
  | [], m => by cases m <;> simp
  | a :: l, m => by
    cases m with
    | nil => simp
    | cons b m => simp [forall₂_map_right_iff]

/-- **A content fitting a reading fits it dart by dart.** -/
theorem faceFit_of_fits {ws : WordProgram} {ds : List ℕ} (hnd : ds.Nodup) {e : ℕ → List RItem}
    {its : List (List Item)} (h : LegsFit ws (ds.map e).reverse.flatten its) : FaceFit ws ds e its.flatten := by
  rw [← List.map_reverse] at h
  obtain ⟨parts, rfl, hp⟩ := fits_flatten_split h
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
    have := List.forall₂_same.mp hp i (List.mem_reverse.mpr hi)
    exact this
  · rw [← hparts, List.flatten_flatten, List.map_map]
    rfl

/-- **Legs fitting dart by dart fit the reading.** -/
theorem fits_of_faceFit {ws : WordProgram} {ds : List ℕ} {e : ℕ → List RItem} {legs : List Item}
    (h : FaceFit ws ds e legs) : ∃ its, legs = its.flatten ∧ LegsFit ws (ds.map e).reverse.flatten its := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨(ds.reverse.map P).flatten, by rw [List.flatten_flatten, List.map_map]; rfl, ?_⟩
  rw [← List.map_reverse]
  refine fits_flatten ?_
  rw [forall₂_map_left_iff, forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun i hi => hP i (List.mem_reverse.mp hi)

/-! ## The transfer of legs -/

/-- **A transfer of legs from the start of the entry of `a` to the end of the entry of `b`**, the dart after `a`. -/
theorem faceFit_transfer {ws : WordProgram} {ds : List ℕ} {e : ℕ → List RItem} {legs : List Item}
    (h : FaceFit ws ds e legs) {pre post : List ℕ} {a b : ℕ} (hds : ds = pre ++ a :: b :: post) (hnd : ds.Nodup)
    {M A' B N : List RItem} (hea : e a = M ++ A') (heb : e b = B ++ N) {n' : RItem}
    (hn' : (ws.word n'.node).length = itemLetters ws N + itemLetters ws M) :
    FaceFit ws ds (fun i => if i = a then A' else if i = b then B ++ [n'] else e i) legs := by
  obtain ⟨P, hP, rfl⟩ := h
  have hab : a ≠ b := by
    rw [hds] at hnd
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact fun e => this.1 (by rw [e]; exact List.mem_cons_self)
  have haM := hP a (by rw [hds]; simp)
  rw [hea] at haM
  obtain ⟨Pm, PA, hPa, hm, hA⟩ := fits_append_left haM
  have hbM := hP b (by rw [hds]; simp)
  rw [heb] at hbM
  obtain ⟨PB, PN, hPb, hB, hN⟩ := fits_append_left hbM
  refine ⟨fun i => if i = a then PA else if i = b then PB ++ [PN.flatten ++ Pm.flatten] else P i, fun i hi => ?_, ?_⟩
  · by_cases hia : i = a
    · simp only [hia, ite_true]; exact hA
    · by_cases hib : i = b
      · simp only [hib, hab.symm, ite_true, ite_false]
        refine fits_append hB (fits_single ?_)
        rw [hn', ← fits_letters hN, ← fits_letters hm]
        simp [itemsWord, List.flatMap_append]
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
      List.append_nil, List.reverse_nil, List.nil_append, List.append_assoc]

/-! ## The insertion of cups -/

theorem itemsWord_dualRevItems_length (ws : WordProgram) : ∀ ps : List ℕ,
    (itemsWord ws (dualRevItems ps)).length = nodesLetters ws ps
  | [] => rfl
  | p :: ps => by
    have ih := itemsWord_dualRevItems_length ws ps
    simp only [dualRevItems, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, itemsWord,
      List.flatMap_append, List.length_append, nodesLetters, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [Item.word, WordNode.dualWord, Nat.add_comm]

theorem flatten_singletons : ∀ ps : List ℕ, (ps.map fun p => [Item.node p false]).flatten = fwdItems ps
  | [] => rfl
  | p :: ps => by simp [fwdItems, flatten_singletons ps]

/-- **An insertion after the items `T` of the entry of `k`**: the items `moved` take the legs of the strings of the
nodes `ps`, one each, and `far'` in place of `F` the legs of their duals in reverse order and those of `F`. -/
theorem faceFit_insert {ws : WordProgram} {ds : List ℕ} {e : ℕ → List RItem} {legs : List Item}
    (h : FaceFit ws ds e legs) {preK postK : List ℕ} {k : ℕ} (hds : ds = preK ++ k :: postK) (hnd : ds.Nodup)
    {T F W : List RItem} (hek : e k = T ++ F ++ W) {moved : List RItem} {ps : List ℕ}
    (hmv : List.Forall₂ (fun (it : RItem) (p : ℕ) => (ws.word p).length = (ws.word it.node).length) moved ps)
    {far' : RItem} (hfar : (ws.word far'.node).length = nodesLetters ws ps + itemLetters ws F) :
    ∃ s : List Item × List Item, legs = s.1 ++ s.2 ∧
      (itemsWord ws s.1).length = itemLetters ws ((postK.reverse.map e).flatten ++ T) ∧
      FaceFit ws ds (fun i => if i = k then T ++ moved ++ [far'] ++ W else e i)
        (s.1 ++ fwdItems ps ++ dualRevItems ps ++ s.2) := by
  obtain ⟨P, hP, rfl⟩ := h
  have hkM := hP k (by rw [hds]; simp)
  rw [hek] at hkM
  obtain ⟨PTF, PW, hPk, hTF, hW⟩ := fits_append_left hkM
  obtain ⟨PT, PF, hPTF, hT, hF⟩ := fits_append_left hTF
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
  set S₁ := (postK.reverse.map fun i => (P i).flatten).flatten ++ PT.flatten
  set S₂ := PF.flatten ++ PW.flatten ++ (preK.reverse.map fun i => (P i).flatten).flatten
  have hsing : LegsFit ws moved (ps.map fun p => [Item.node p false]) := by
    rw [LegsFit, forall₂_map_right_iff]
    refine hmv.imp fun it p hp => ?_
    simpa [itemsWord, Item.word] using hp
  refine ⟨(S₁, S₂), ?_, ?_, ?_⟩
  · rw [hds]
    simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, hPk, hPTF, S₁, S₂, List.append_assoc,
      List.nil_append]
  · have hpk : List.Forall₂ (LegsFit ws) (postK.reverse.map e) (postK.reverse.map P) := by
      rw [forall₂_map_left_iff, forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun i hi => hP i (by rw [hds]; simp [List.mem_reverse.mp hi])
    have := fits_letters (fits_append (fits_flatten hpk) hT)
    rw [← this]
    simp only [S₁, List.flatten_append, List.flatten_flatten, List.map_map]
    rfl
  · refine ⟨fun i => if i = k then PT ++ ps.map (fun p => [Item.node p false]) ++
      [dualRevItems ps ++ PF.flatten] ++ PW else P i, fun i hi => ?_, ?_⟩
    · by_cases hik : i = k
      · simp only [hik, ite_true]
        refine fits_append (fits_append (fits_append hT hsing) (fits_single ?_)) hW
        rw [hfar, ← fits_letters hF]
        rw [show itemsWord ws (dualRevItems ps ++ PF.flatten) = itemsWord ws (dualRevItems ps) ++
          itemsWord ws PF.flatten by simp [itemsWord], List.length_append, itemsWord_dualRevItems_length]
      · simp only [hik, ite_false]; exact hP i hi
    · rw [hds]
      simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil]
      rw [eq_out _ (by simpa using hpost), eq_out _ (by simpa using hpre)]
      simp only [ite_true, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, S₁, S₂,
        List.append_assoc, flatten_singletons, List.nil_append]

end SymPlGH.Paper.Section14Record
