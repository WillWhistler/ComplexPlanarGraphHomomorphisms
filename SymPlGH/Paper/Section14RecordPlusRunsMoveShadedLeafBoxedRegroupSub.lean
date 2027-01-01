module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupComp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxed

/-!
# A content composed with identities, as a subdivision (Lemma 14.39(d))

The record `r` with the content of the face `fa` replaced by a node `c'` whose expansion is that of the old content
composed with identities (`Record.regroupRec`) is a subdivision of `r` by no cup and no crossing
(`Record.cupSub_regroup`): the letters of the identities go back to the letters of the old target at their places
(`regroupTr`). So it keeps the runs of the diagram, given its chains and the old occurrences of the leaves
(`Record.regroup_runLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The content of the face `fa` replaced by `c'`.** -/
def Record.regroupRec (r : Record) (fa c' : ℕ) : Record :=
  { r with faces := r.faces.set fa ((r.faces.getD fa ([], [], 0)).1, (r.faces.getD fa ([], [], 0)).2.1, c') }

namespace Record

variable {r : Record} {fa c' : ℕ}

theorem regroupRec_getD_ne {f : ℕ} (hf : f ≠ fa) :
    (r.regroupRec fa c').faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
  show (r.faces.set fa _).getD f ([], [], 0) = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]

theorem regroupRec_getD_self (hfa : fa < r.faces.length) :
    (r.regroupRec fa c').faces.getD fa ([], [], 0) =
      ((r.faces.getD fa ([], [], 0)).1, (r.faces.getD fa ([], [], 0)).2.1, c') := by
  show (r.faces.set fa _).getD fa ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa]; rfl

theorem regroupRec_slots (hfa : fa < r.faces.length) (f : ℕ) :
    Record.readingSlots Cat (r.regroupRec fa c') f = Record.readingSlots Cat r f := by
  unfold Record.readingSlots
  by_cases hf : f = fa
  · subst hf; rw [regroupRec_getD_self hfa]; rfl
  · rw [regroupRec_getD_ne hf]; rfl

theorem regroupRec_content_ne {f : ℕ} (hf : f ≠ fa) :
    Record.faceContent (r.regroupRec fa c') f = Record.faceContent r f := by
  unfold Record.faceContent; rw [regroupRec_getD_ne hf]

theorem regroupRec_content_self (hfa : fa < r.faces.length) : Record.faceContent (r.regroupRec fa c') fa = c' := by
  unfold Record.faceContent; rw [regroupRec_getD_self hfa]

theorem regroupRec_readoutPairs (p d o : ℕ) :
    Record.readoutPairs Cat (r.regroupRec fa c') p d o = Record.readoutPairs Cat r p d o := by
  induction d generalizing p o with
  | zero => rfl
  | succ d ih => simp only [Record.readoutPairs, ih]; rfl

theorem regroupRec_allItems (hfa : fa < r.faces.length) : (r.regroupRec fa c').allItems = r.allItems := by
  have hget : r.faces[fa]? = some (r.faces.getD fa ([], [], 0)) := by
    rw [List.getD_eq_getElem _ _ hfa, List.getElem?_eq_getElem hfa]
  unfold Record.allItems
  show (r.faces.set fa _).flatMap _ = _
  generalize r.faces.getD fa ([], [], 0) = F at hget ⊢
  obtain ⟨A, B, hl, hA⟩ := list_split_at hget
  rw [hl, List.set_append_right _ _ (by omega), hA]
  simp

theorem regroupRec_shared (hfa : fa < r.faces.length) (q : ℕ) :
    Record.SharedLeaf K (r.regroupRec fa c') q ↔ Record.SharedLeaf K r q := by
  have hn : Record.itemNodes (r.regroupRec fa c') = Record.itemNodes r := by
    unfold Record.itemNodes; rw [regroupRec_allItems hfa]; rfl
  unfold Record.SharedLeaf
  rw [hn]; rfl

variable {Q : CExpr P.R.signature}

/-- **A content composed with identities is a subdivision by no cup** (see the head of the file). -/
theorem cupSub_regroup {K₀ : ℕ} (hfa : fa < r.faces.length)
    (htag : Record.nodeTagged Cat K r c' = .comp (Record.tagF Cat K r fa) Q)
    (hQs : runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)) =
      runTgt (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)))
    (hQj : ∀ x y φ, ¬ RunJoins (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)) x y φ)
    (hQl : ∀ e ∈ leavesFrom Q (leafCount (Record.tagF Cat K r fa)), ∀ x,
      (x ∈ (runSrc (Cat.plusProgram r.program) e.2 e.1).map Prod.fst ∨
        x ∈ (runTgt (Cat.plusProgram r.program) e.2 e.1).map Prod.fst) →
      x ∈ (runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).map Prod.fst)
    (hQn : ((runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).map Prod.fst).Nodup)
    (hlen : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      (runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).length)
    (hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t)
    (tgtLen : ∀ f < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems r) (hK₀r : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r)
    (hK₀s : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀) :
    Record.CupSub Cat K r (r.regroupRec fa c') fa fa 0 0 K₀ 0 0
      (regroupTr (Cat.plusProgram r.program) (Record.tagF Cat K r fa) Q) [] := by
  have hT : Record.tagF Cat K (r.regroupRec fa c') fa = .comp (Record.tagF Cat K r fa) Q := by
    show Record.nodeTagged Cat K (r.regroupRec fa c') (Record.faceContent (r.regroupRec fa c') fa) = _
    rw [regroupRec_content_self hfa]; exact htag
  have hO : ∀ f, f ≠ fa → Record.tagF Cat K (r.regroupRec fa c') f = Record.tagF Cat K r f := fun f hf => by
    show Record.nodeTagged Cat K (r.regroupRec fa c') (Record.faceContent (r.regroupRec fa c') f) = _
    rw [regroupRec_content_ne hf]; rfl
  have hcr : Record.crossingItems (r.regroupRec fa c') = Record.crossingItems r := rfl
  have hrd : Record.readoutItems (r.regroupRec fa c') = Record.readoutItems r := rfl
  refine
    { len := by simp [Record.regroupRec]
      hfa := hfa
      hfW := hfa
      letterO := fun f _ hf y => by rw [hO f hf]; rfl
      joinsO := fun f _ hf a b φ => by rw [hO f hf]; rfl
      tgtO := fun f _ hf => by rw [hO f hf]; rfl
      letterA := fun y hy => by
        rw [hT] at hy
        obtain ⟨z, hz, hz'⟩ := regroup_letter hQl hQn hlen hy
        exact .inl ⟨z, hz, hz'⟩
      joinsA := fun a b φ h => by
        rw [hT] at h
        exact regroup_joins hQj hQn hlen h
      linkA := fun y => by rw [hT]; exact regroup_link hQn hlen y
      oldJoinA := fun a b φ h => by rw [hT]; exact .inl h
      tgtA := by
        rw [hT]
        show _ = (List.take 0 _ ++ _ ++ List.drop 0 _)
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.map_nil, List.reverse_nil,
          List.append_nil]
        exact regroup_tgt hQs hQn hlen
      cfLen := rfl
      cfNodup := List.nodup_nil
      slotsO := fun f _ _ _ => regroupRec_slots hfa f
      slotsW := fun h => absurd rfl h
      slotsA := by
        rw [regroupRec_slots hfa, if_pos rfl]
        simp [insL, replL, farSlots, nearSlots]
      uL := by simp
      tgtLen := tgtLen
      hA := Nat.zero_le _
      apart := fun _ => .inl le_rfl
      cross := fun κ p => by
        rw [hcr]
        constructor
        · exact .inl
        · rintro (h | ⟨rfl, rfl, h⟩)
          · exact h
          · exact h
      memY := fun h => absurd h (Nat.lt_irrefl 0)
      freshC := hK₀c
      reads := fun κ p d => by rw [hrd]
      freshR := hK₀r
      lenY := fun h => absurd h (hK₀c _)
      itemLenC := fun _ _ _ => rfl
      itemLenR := fun _ _ _ _ => ⟨rfl, fun _ _ => regroupRec_readoutPairs _ _ _⟩
      freshS := hK₀s
      markersEq := ⟨id, fun _ => ⟨rfl, rfl⟩, fun f _ => by
        by_cases hf : f = fa
        · subst hf; rw [hT, markers_comp0 _ _ hQt, List.map_id]
        · rw [hO f hf, List.map_id]⟩
      markerTr := fun e he => regroup_old (by simpa using markers_lt he)
      legsEq := fun _ _ _ _ => ⟨rfl, rfl⟩
      wordR := fun _ _ _ _ => rfl }

/-- **A content composed with identities keeps the runs of the diagram**, given the chains of the new record and the
old occurrences of the leaves (see the head of the file). -/
theorem regroup_runLink {K₀ : ℕ} (hfa : fa < r.faces.length)
    (htag : Record.nodeTagged Cat K r c' = .comp (Record.tagF Cat K r fa) Q)
    (hQs : runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)) =
      runTgt (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)))
    (hQj : ∀ x y φ, ¬ RunJoins (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)) x y φ)
    (hQl : ∀ e ∈ leavesFrom Q (leafCount (Record.tagF Cat K r fa)), ∀ x,
      (x ∈ (runSrc (Cat.plusProgram r.program) e.2 e.1).map Prod.fst ∨
        x ∈ (runTgt (Cat.plusProgram r.program) e.2 e.1).map Prod.fst) →
      x ∈ (runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).map Prod.fst)
    (hQn : ((runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).map Prod.fst).Nodup)
    (hlen : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      (runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).length)
    (hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t)
    (tgtLen : ∀ f < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems r) (hK₀r : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r)
    (hK₀s : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀)
    (chains : PlusRunInvW Cat K r → Record.WRibbonsChain Cat K (r.regroupRec fa c'))
    (leafOcc : PlusRunInvW Cat K r → ∀ q p x, Record.WOcc Cat K (r.regroupRec fa c') q p x →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y
        (cupBack fa fa 0 0 K₀ (regroupTr (Cat.plusProgram r.program) (Record.tagF Cat K r fa) Q) []
          (Record.tgtF Cat K r fa) x)) :
    Record.RunLink Cat K r (r.regroupRec fa c') := by
  have H := cupSub_regroup (K := K) hfa htag hQs hQj hQl hQn hlen hQt tgtLen hK₀c hK₀r hK₀s
  exact Record.RunLink.transfer fun hr => ⟨_, _, _, _, H.runTransfer hr (Old := fun _ => True) (chains hr)
    (fun _ _ => trivial) (fun _ _ hq => hq) (fun _ _ => rfl) (fun q _ => regroupRec_shared hfa q) (fun q _ => leafOcc hr q)⟩

end Record

end SymPlGH.Paper.Section14Record
