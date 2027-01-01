module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddBeyond
public import SymPlGH.Paper.Section14RecordPlusRunsExprsAt

/-!
# The strings of the faces after the addition (Theorem 14.10, Lemma 14.40)

The items of an old key read the same strings after the addition, and the two sides of `kM` read the letter `M`:
its dual on the near side, itself on the far side (`Record.vacAdd_itemWord`, `Record.vacAdd_itemWordNM`,
`Record.vacAdd_itemWordMM`). So every face after the addition has its target items item by item of its reading
(`Record.vacAdd_words₃`): the disk the target items of the old content and the identity on `M^∨`, the face beyond
those of the content after the first rotation and the base vector of `N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Words

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

theorem Record.vacAdd_exprLegs₃ :
    (r.vacTrack₃ ops i N fm fm₂).exprLegs K = (r.vacTrackY₁ ops i N fm fm₂).exprLegs K := by
  funext j; unfold Record.exprLegs
  rw [Record.vacTrack₃_program, Record.vacTrack₃_exprs, Record.vacTrackY₁_program, Record.vacTrackY₁_exprs]

/-- **An item of an old key reads the same string after the addition.** -/
theorem Record.vacAdd_itemWord {it : RItem} (hk : it.key ≠ r.vacKM i) :
    (r.vacTrack₃ ops i N fm fm₂).itemWord it = (r.vacTrackY₁ ops i N fm fm₂).itemWord it := by
  rw [Record.itemWord_by, Record.itemWord_by]
  unfold itemWordBy
  rw [Record.passOf_eq_lookup, Record.passOf_eq_lookup, Record.vacTrack₃_invs, Record.vacTrackY₁_invs,
    vacAdd_lookup_ne r i hk, Record.vacTrack₃_program, Record.vacTrackY₁_program]

theorem vacLookup_append_fresh (l : List (ℕ × ℕ × Bool)) (k : ℕ) (h : ∀ c ∈ l, c.1 ≠ k) :
    ((l.map fun c => (c.1, c.2.2)) ++ [(k, false)]).lookup k = some false := by
  induction l with
  | nil => simp [List.lookup]
  | cons a l ih =>
    have ha : (k == a.1) = false := by simpa using fun e => h a List.mem_cons_self e.symm
    simp only [List.map_cons, List.cons_append, List.lookup, ha]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem Record.vacAdd_lookupKM :
    (Record.crossingInvs (r.vacTrack₃ ops i N fm fm₂)).lookup (r.vacKM i) = some false := by
  have e : Record.crossingInvs r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    unfold Record.crossingInvs
    simp [List.map_flatMap, RTree.crossT_ki]
  rw [Record.vacTrack₃_invs, e]
  have hge := r.vacKM_ge i
  have hfresh : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 ≠ r.vacKM i := fun c hc => by
    have := (vacAdd_keys_lt r).1 c hc; omega
  exact vacLookup_append_fresh _ _ hfresh

/-- The near side of `kM` reads the dual of `M`. -/
theorem Record.vacAdd_itemWordNM :
    (r.vacTrack₃ ops i N fm fm₂).itemWord (r.vacNM i) =
      WordNode.dualWord ((r.vacTrack₃ ops i N fm fm₂).program.word r.program.length) := by
  rw [Record.itemWord_by]
  unfold itemWordBy
  simp only [Record.vacNM]
  rw [Record.passOf_eq_lookup, Record.vacAdd_lookupKM]
  rfl

/-- The far side of `kM` reads `M`. -/
theorem Record.vacAdd_itemWordMM :
    (r.vacTrack₃ ops i N fm fm₂).itemWord (r.vacMM i) =
      (r.vacTrack₃ ops i N fm fm₂).program.word r.program.length := by
  rw [Record.itemWord_by]
  unfold itemWordBy
  simp only [Record.vacMM]
  rw [Record.passOf_eq_lookup, Record.vacAdd_lookupKM]
  rfl

include C in
/-- **The faces after the addition have their target items item by item of their readings.** -/
theorem Record.vacAdd_words₃ (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    ∀ f < (r.vacTrack₃ ops i N fm fm₂).faces.length, ∃ t,
      (r.vacTrack₃ ops i N fm fm₂).exprLegs K (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) f) = some ([], t) ∧
      itemsWord (r.vacTrack₃ ops i N fm fm₂).program t =
        (Record.faceReading ((r.vacTrack₃ ops i N fm fm₂).faces.getD f ([], [], 0))).flatMap
          (r.vacTrack₃ ops i N fm fm₂).itemWord := by
  have hS := C.stage
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  have hp : s₃.program = s₂.program := by rw [hs₃, hs₂, Record.vacTrack₃_program, Record.vacTrackY₁_program]
  have hL₃ : s₃.exprLegs K = s₂.exprLegs K := Record.vacAdd_exprLegs₃ ops
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  have hge := r.vacKM_ge i
  -- the items read after the first rotation keep their strings
  have hold : ∀ f < r.faces.length, ∀ it ∈ Record.faceReading (s₂.faces.getD f ([], [], 0)),
      s₃.itemWord it = s₂.itemWord it := by
    intro f hf it hit
    have hlt := Record.vacAdd_keyLt₂ ops C hmem₂ hnode₂ it
      ((mem_allItems_iff_getD _ _).mpr ⟨f, by rw [Record.vacTrackY₁_length]; exact hf, hit⟩)
    exact Record.vacAdd_itemWord ops (by omega)
  have fm_old : ∀ f < r.faces.length, (Record.faceReading (s₂.faces.getD f ([], [], 0))).flatMap s₃.itemWord =
      (Record.faceReading (s₂.faces.getD f ([], [], 0))).flatMap s₂.itemWord :=
    fun f hf => List.flatMap_congr (hold f hf)
  intro f hf
  rw [hs₃, Record.vacTrack₃_length] at hf
  have hf₂ : f < s₂.faces.length := by rw [hs₂, Record.vacTrackY₁_length]; exact hf
  obtain ⟨t₂, ht₂, hw₂⟩ := F₂.words f hf₂
  by_cases hD : f = r.vacFaceIdx i
  · subst hD
    -- the disk
    obtain ⟨hA, O₂, -, -, -, -, -, -, -, ext₂, -, -, its, hits, -, hdV, -⟩ :=
      vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, extR, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
    have ext₂' := vacFull_ext_disk ops hfm hL
    have hdF : (r.vacFull ops i).exprLegs K (vacDiskNode r.exprs.length fm.right) =
        some ([], its.flatten ++ [Item.node (r.vacTrees i (K.wire N)).program.length false]) := by
      rw [exprLegs_extend hK ext₂' O₂.backward O₂.below (itemsOn_of_wellTyped O₂.typed) _ hA.node_new.2]
      exact hdV
    have hcF : (r.vacFull ops i).exprLegs K fm.node = some ([], its.flatten) := by
      rw [exprLegs_extend hK extR hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ (hF.1 fm hmem).1]
      exact hits
    have hc₂ : Record.faceContent s₂ (r.vacFaceIdx i) = fm.node := by
      unfold Record.faceContent; rw [hs₂, Record.vacAdd_faceD ops C]; exact hnode.symm
    have hLF : ∀ j, s₂.exprLegs K j = (r.vacFull ops i).exprLegs K j := by
      intro j; unfold Record.exprLegs; rw [hs₂, Record.vacTrackY₁_program, Record.vacTrackY₁_exprs]
    rw [hc₂, hLF, hcF] at ht₂
    obtain rfl : t₂ = its.flatten := by
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at ht₂; exact ht₂.symm
    refine ⟨its.flatten ++ [Item.node (r.vacTrees i (K.wire N)).program.length false], ?_, ?_⟩
    · rw [hL₃, Record.vacAdd_contentD ops C hfm, hLF]; exact hdF
    · obtain ⟨-, hwA, -, hwD, -⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
      rw [Record.vacAdd_readD ops C, List.flatMap_append, List.flatMap_singleton, Record.vacAdd_itemWordNM ops,
        hwA, itemsWord_app_vi, hp, hw₂, ← Record.vacAdd_faceD ops C (N := N) (fm := fm) (fm₂ := fm₂),
        ← fm_old _ hfi, Record.vacAdd_faceD ops C]
      congr 1
      simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
      rw [← hp, hwD]
  · by_cases hB : f = r.vacFaceIdx (r.graph.vacKb i)
    · subst hB
      -- the face beyond
      obtain ⟨hE₂, hE₃⟩ := Record.vacAdd_expOK ops hWL hOW F₂
      obtain ⟨m, k', hcB, j6, j0, hc₁, -, -⟩ := Record.vacAdd_beyondNodes ops C hF hfm hL hfm₂ hE₃
      have hc₂B : Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)) = r.vacC₁ ops i N fm fm₂ := by
        unfold Record.faceContent; rw [hs₂, Record.vacTrackY₁_face ops hfj hnode₂, if_pos rfl]
      rw [hc₂B] at ht₂
      have hm6 : m + 6 < s₃.exprs.length := (List.getElem?_eq_some_iff.mp j6).1
      have hm0 : m < s₃.exprs.length := by omega
      have e6 : s₃.exprs[m + 6] = .juxt (r.vacC₁ ops i N fm fm₂) m := (List.getElem?_eq_some_iff.mp j6).2
      have e0 : s₃.exprs[m] = .fixed (ops.baseTag N) [] [r.program.length] := (List.getElem?_eq_some_iff.mp j0).2
      have hLm : s₃.exprLegs K m = some ([], [Item.node r.program.length false]) := by
        rw [exprLegs_at K s₃ hm0, e0]; rfl
      have hLc : s₃.exprLegs K (r.vacC₁ ops i N fm fm₂) = some ([], t₂) := by rw [hL₃]; exact ht₂
      refine ⟨t₂ ++ [Item.node r.program.length false], ?_, ?_⟩
      · rw [hcB, exprLegs_at K s₃ hm6, e6]
        simp only [ENode.legs, if_pos (show r.vacC₁ ops i N fm fm₂ < m + 6 by omega),
          if_pos (show m < m + 6 by omega), hLc, hLm, Option.bind_some, Option.map_some, List.append_nil]
      · obtain ⟨-, hwA, -⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
        have hR : Record.faceReading (s₃.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
            Record.faceReading (s₂.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) ++ [r.vacMM i] :=
          (Record.vacAdd_readB ops C hmem₂ hnode₂).1
        have hMM : s₃.itemWord (r.vacMM i) = s₃.program.word r.program.length := Record.vacAdd_itemWordMM ops
        have hI : itemsWord s₃.program [Item.node r.program.length false] = s₃.program.word r.program.length := by
          simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        have h1 := fm_old _ hfj
        rw [hR, List.flatMap_append, List.flatMap_singleton, hMM, h1, itemsWord_app_vi, hI, hp, hw₂]
    · -- the other faces
      obtain ⟨h3, h2⟩ := Record.vacAdd_faceOther ops C hf hD hB hnode₂
      have hc : Record.faceContent s₃ f = Record.faceContent s₂ f := by
        unfold Record.faceContent; rw [hs₃, hs₂, h3, h2]
      refine ⟨t₂, by rw [hc, hL₃]; exact ht₂, ?_⟩
      rw [hp, hw₂, hs₃, h3, ← h2, fm_old f hf]

end Words

end SymPlGH.Paper.Section14Record
