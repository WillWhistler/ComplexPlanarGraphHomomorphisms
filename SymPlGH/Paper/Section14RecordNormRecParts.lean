module

public import SymPlGH.Paper.Section14RecordNormRecFaces

/-!
# Parts of the normal form of a record (proof of Lemma 14.23, `Trees`)

* A face of the state matched by a face of the record is matched by the face after the normal form, its entries
  keeping their legs and its content its values (`faceMatch_norm`).
* The stretches after the normal form, looked up at a dart (`lookup_rel`), carry the items the steps make
  (`stretchItems_normRec`).
* Distinct legs give distinct keys and sides (`keySide_nodup_of_legs`, `legs_nodup_of_keySide`).
* The lists of items of a content are regrouped along the coarsened entries of a reading (`regroup_flatten`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Faces -/

theorem forall₂_imp_right {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, b ∈ l' → R a b → S a b) → List.Forall₂ S l l'
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hab h, f =>
    .cons (f _ _ List.mem_cons_self hab) (forall₂_imp_right h fun a b hb => f a b (List.mem_cons_of_mem _ hb))

theorem faceReading_legs {ws ws' : WordProgram} {nm nm' : Naming} (A : List RItem → List RItem)
    (f : List ℕ × List (List RItem) × ℕ)
    (h : ∀ its ∈ f.2.1, readingLegs ws' nm' (A its) = readingLegs ws nm its) :
    readingLegs ws' nm' (Record.faceReading (f.1, f.2.1.map A, f.2.2)) = readingLegs ws nm (Record.faceReading f) := by
  unfold Record.faceReading
  simp only [readingLegs_flatten, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun its hits => h its hits

/-- **A face matched before the normal form is matched after it.** -/
theorem faceMatch_norm {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List (ℕ ⊕ ℕ)} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R : List ℕ → ℂ} {reading : List (ℕ ⊕ ℕ)} (A : List RItem → List RItem)
    (hm : FaceMatch K r nm e entry ltr f ds R reading)
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' (A its) = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2) :
    FaceMatch K r' nm' e entry ltr (f.1, f.2.1.map A, f.2.2) ds R reading := by
  obtain ⟨hF, j, t, hds, hrd, hmap⟩ := hm
  have hfr := faceReading_legs A f hlegs
  refine ⟨?_, j, t, hds, by rw [hrd, hfr], fun l hl => ?_⟩
  · simp only
    rw [List.forall₂_map_right_iff]
    refine forall₂_imp_right hF fun ww its hits h => ?_
    rw [hlegs its hits]
    exact h
  · simp only at hl ⊢
    rw [hfr] at hl
    rw [hcont]
    exact hmap l hl

/-! ## Stretches -/

/-- **Looking up related stretches** gives related lists. -/
theorem lookup_rel {β γ : Type} {Q : List β → List γ → Prop} (h0 : Q [] []) :
    ∀ {ss : List (ℕ × List β)} {ss' : List (ℕ × List γ)},
      List.Forall₂ (fun s s' => s.1 = s'.1 ∧ Q s.2 s'.2) ss ss' →
      ∀ k : ℕ, Q ((ss.lookup k).getD []) ((ss'.lookup k).getD [])
  | [], [], .nil, _ => h0
  | (a₁, a₂) :: _, (b₁, b₂) :: _, .cons hab h, k => by
    obtain ⟨h₁, hq⟩ := hab
    simp only at h₁ hq
    subst h₁
    by_cases hk : k = a₁
    · subst hk; simpa [List.lookup] using hq
    · have : (k == a₁) = false := by simpa using hk
      simp only [List.lookup, this]
      exact lookup_rel h0 h k

/-! ## Keys and legs -/

theorem RItem.legs_head {ws : WordProgram} {nm : Naming} {it : RItem} (h : it.legs ws nm ≠ []) :
    nm it.key it.sideCode 0 ∈ it.legs ws nm := by
  unfold RItem.legs names at *
  obtain ⟨n, hn⟩ : ∃ n, (ws.word it.node).length = n + 1 := by
    cases hl : (ws.word it.node).length with
    | zero => simp [hl] at h
    | succ n => exact ⟨n, rfl⟩
  rw [hn]
  exact List.mem_map.mpr ⟨0, by simp, rfl⟩

/-- **Distinct nonempty legs give distinct keys and sides.** -/
theorem keySide_nodup_of_legs {ws : WordProgram} {nm : Naming} {l : List RItem}
    (hnd : (l.flatMap (RItem.legs ws nm)).Nodup) (hne : ∀ it ∈ l, it.legs ws nm ≠ []) :
    (l.map RItem.keySide).Nodup := by
  have hp := (List.nodup_flatMap.mp hnd).2
  unfold List.Nodup
  rw [List.pairwise_map]
  refine hp.imp_of_mem fun {a b} ha hb hd he => ?_
  have hk : a.key = b.key := congrArg Prod.fst he
  have hs : a.side = b.side := congrArg Prod.snd he
  have h₁ := RItem.legs_head (hne a ha)
  have h₂ := RItem.legs_head (hne b hb)
  have hsc : a.sideCode = b.sideCode := by simp [RItem.sideCode, hs]
  rw [hk, hsc] at h₁
  exact hd h₁ h₂

/-- **Distinct keys and sides of items of the trees give distinct legs.** -/
theorem legs_nodup_of_keySide {ws : WordProgram} {nm : Naming} {U l : List RItem}
    (hU : (U.flatMap (RItem.legs ws nm)).Nodup) (hl : ∀ x ∈ l, x ∈ U) (hk : (l.map RItem.keySide).Nodup) :
    (l.flatMap (RItem.legs ws nm)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x hx => (List.nodup_flatMap.mp hU).1 x (hl x hx), ?_⟩
  have hp : List.Pairwise (fun a b => RItem.keySide a ≠ RItem.keySide b) l := by
    have := hk; unfold List.Nodup at this; rwa [List.pairwise_map] at this
  refine hp.imp_of_mem fun {a b} ha hb hne n hn hn' => hne ?_
  rw [legs_disjoint_norm hU (hl a ha) (hl b hb) hn hn']

/-! ## Regrouping along a reading -/

/-- **The lists of items of a content regrouped along coarsened entries.** -/
theorem regroup_flatten {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {β : Type}
    (len : List β → ℕ) (hadd : ∀ a b, len (a ++ b) = len a + len b) (hnil : len [] = 0)
    (A : List RItem → List RItem) :
    ∀ (E : List (List RItem)), (∀ G ∈ E, ICoarse steps ws nm ws' nm' G (A G)) →
      ∀ ls : List (List β), List.Forall₂ (fun (it : RItem) l => len l = (ws.word it.node).length) E.flatten ls →
      ∃ ls' : List (List β), ls'.flatten = ls.flatten ∧
        List.Forall₂ (fun (it : RItem) l => len l = (ws'.word it.node).length) (E.map A).flatten ls'
  | [], _, ls, h => by
    obtain rfl := List.forall₂_nil_left_iff.mp h
    exact ⟨[], rfl, .nil⟩
  | G :: E, hE, ls, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨ls₁, ls₂, rfl, h₁, h₂⟩ := forall₂_split _ _ h
    obtain ⟨bs, e₁, e₂, hb⟩ := hE G List.mem_cons_self
    obtain ⟨l₁, f₁, k₁⟩ := ICoarse.regroup len hadd hnil bs G (A G) e₁ e₂ hb ls₁ h₁
    obtain ⟨l₂, f₂, k₂⟩ := regroup_flatten len hadd hnil A E (fun G' h' => hE G' (List.mem_cons_of_mem _ h')) ls₂ h₂
    refine ⟨l₁ ++ l₂, by simp [f₁, f₂], ?_⟩
    simp only [List.map_cons, List.flatten_cons]
    exact List.rel_append k₁ k₂

/-! ## Readout leaves and kinds of items -/

mutual
theorem RTree.letters_readouts {ltr : ℕ → Letter} {ws : WordProgram} {nm : Naming} : ∀ t : RTree,
    t.Letters ltr ws nm → ∀ o ∈ t.readoutLeaves,
      (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1
  | .equality cs, h => RForest.letters_readouts cs h
  | .crossing _ _ _ c, h => RTree.letters_readouts c h.2.2
  | .readout key k p d, h => by
    intro o ho
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact h
  | .corner _, _ => by intro o ho; simp [RTree.readoutLeaves] at ho

theorem RForest.letters_readouts {ltr : ℕ → Letter} {ws : WordProgram} {nm : Naming} : ∀ cs : RForest,
    cs.Letters ltr ws nm → ∀ o ∈ cs.readoutLeaves,
      (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1
  | .nil, _ => by intro o ho; simp [RForest.readoutLeaves] at ho
  | .cons t rest, h => by
    intro o ho
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.letters_readouts t h.1 o ho
    · exact RForest.letters_readouts rest h.2 o ho
end

mutual
/-- **The items of a tree name its crossings by their sides and its readout leaves.** -/
theorem RTree.ritems_kinds : ∀ (t : RTree), ∀ it ∈ t.ritems,
    (it.side.isSome → it.key ∈ t.crossingKeys) ∧ (it.side = none → it.key ∈ t.readoutKeys)
  | .equality cs, it, h => RForest.ritems_kinds cs it h
  | .crossing key p _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.crossingKeys]
    · obtain ⟨h₁, h₂⟩ := RTree.ritems_kinds c it h
      exact ⟨fun hs => by simp [RTree.crossingKeys, h₁ hs], fun hs => by simpa [RTree.readoutKeys] using h₂ hs⟩
    · simp [RTree.crossingKeys]
  | .readout key _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.readoutKeys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.ritems_kinds : ∀ (cs : RForest), ∀ it ∈ cs.ritems,
    (it.side.isSome → it.key ∈ cs.crossingKeys) ∧ (it.side = none → it.key ∈ cs.readoutKeys)
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := RTree.ritems_kinds t it h
      exact ⟨fun hs => by simp [RForest.crossingKeys, h₁ hs], fun hs => by simp [RForest.readoutKeys, h₂ hs]⟩
    · obtain ⟨h₁, h₂⟩ := RForest.ritems_kinds rest it h
      exact ⟨fun hs => by simp [RForest.crossingKeys, h₁ hs], fun hs => by simp [RForest.readoutKeys, h₂ hs]⟩
end

/-! ## Lists of related trees -/

theorem forall₂_flatMap_eq_mem {α β γ : Type} {R : α → β → Prop} (f : α → List γ) (g : β → List γ) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, a ∈ l → R a b → g b = f a) →
      l'.flatMap g = l.flatMap f
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons hab h, hfg => by
    simp only [List.flatMap_cons, hfg _ _ List.mem_cons_self hab,
      forall₂_flatMap_eq_mem f g h fun a b ha => hfg a b (List.mem_cons_of_mem _ ha)]

theorem forall₂_sum_eq_mem {α β : Type} {R : α → β → Prop} (f : α → ℕ) (g : β → ℕ) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, a ∈ l → R a b → g b = f a) →
      (l'.map g).sum = (l.map f).sum
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons hab h, hfg => by
    simp only [List.map_cons, List.sum_cons, hfg _ _ List.mem_cons_self hab,
      forall₂_sum_eq_mem f g h fun a b ha => hfg a b (List.mem_cons_of_mem _ ha)]

end SymPlGH.Paper.Section14Record
