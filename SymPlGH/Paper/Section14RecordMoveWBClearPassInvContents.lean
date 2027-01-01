module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvEntries

/-!
# The contents after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The legs of the content of every face stand at the items of its reading, dart by dart (`FaceFit`), in the program
after the pass (`pass_old_faceFit`). The first step of the entries (`Record.passE₁`) is a transfer of legs: the legs
of the moved items at the start of the entry of `a` go to the near side of the crossing of the pass, ending the
entry of `b` (`pass_faceFit₁`). The second step (`Record.passE₂`) is an insertion in the face of `k`: the content
there gets the cups of the pieces at the letter of the cut (`Record.passPos`, an item boundary), the moved items stand
at the strings of the pieces and the far side at their duals (`pass_faceFit₂`).

So the contents after the pass stand at the items of the readings (`passRec_contentItems`), the two chains of cups
are typed (`pass_chains_typed`), the record after the pass is well typed (`passRec_wellTyped`), and the nodes and
maps of its forms have the same target items (`passRec_formItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

theorem forall₂_imp_mem' {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → S a b) → List.Forall₂ S l m
  | [], [], _, _ => List.Forall₂.nil
  | a :: _, b :: _, List.Forall₂.cons h hrest, hS =>
    List.Forall₂.cons (hS a List.mem_cons_self b List.mem_cons_self h)
      (forall₂_imp_mem' hrest fun x hx y hy => hS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

theorem itemLetters_append (ws : WordProgram) (l₁ l₂ : List RItem) :
    itemLetters ws (l₁ ++ l₂) = itemLetters ws l₁ + itemLetters ws l₂ := by
  simp [itemLetters]

theorem item_word_ne_nil {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {it : Item}
    (h : it.InProgram ws) : it.word ws ≠ [] := by
  cases it with
  | node j b =>
    have := hne j h
    cases b <;> simp [Item.word, WordNode.dualWord, this]
  | wire x => simp [Item.word]

/-! ## The old contents -/

/-- **The legs of a content stand at the items of its reading, dart by dart**, in an extended program. -/
theorem pass_old_faceFit (hS : StageInv K letters r) {ws : WordProgram} (hws : ∃ more, ws = r.program ++ more)
    {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) :
    ∃ tgt, r.exprLegs K f.2.2 = some ([], tgt) ∧ (∀ it ∈ tgt, it.InProgram r.program) ∧
      FaceFit ws f.1 (faceItems f) tgt := by
  obtain ⟨more, rfl⟩ := hws
  obtain ⟨its, hl, hF⟩ := hS.contentItems f hff
  have hc : f.2.2 < r.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨src, tgt, he, -, -, hon⟩ := hS.typed _ hc
  rw [hl] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨its.flatten, hl, fun it hit => hon it (List.mem_append_right _ hit), ?_⟩
  have hread : Record.faceReading f = (f.1.map (faceItems f)).reverse.flatten := by
    rw [Record.faceReading, map_faceItems (hS.facesNodup.2.2 f hff) (face_nodup hS hff)]
  have hall : ∀ it ∈ Record.faceReading f, it.node < r.program.length := by
    intro it hit
    refine node_lt_of_allItems hS (List.mem_flatMap.mpr ⟨f, hff, ?_⟩)
    rw [Record.faceReading] at hit
    obtain ⟨l₀, hl₀, hit₀⟩ := List.mem_flatten.mp hit
    exact List.mem_flatten.mpr ⟨l₀, List.mem_reverse.mp hl₀, hit₀⟩
  rw [hread] at hF hall
  refine faceFit_of_fits (face_nodup hS hff) (forall₂_imp_mem' hF fun it hit l hl' h => ?_)
  rw [WordProgram.word_append _ _ (hall it hit), itemsWord_append_prog _ _ _ fun x hx =>
    hon x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))]
  exact h

/-! ## The two steps -/

section Steps

variable (hS : StageInv K letters r) (hs : PassSpot r k)

include hS hs in
/-- The near side of the crossing of the pass reads the old near side and the moved items. -/
theorem passNear_letters :
    ((r.passWs k).word (r.passNear k).node).length = foundLetters r.program (r.passFound k) +
      itemLetters (r.passWs k) (r.passMoved k) := by
  obtain ⟨hws, -, -, -, -, hw, -⟩ := passWs_facts hS hs
  rw [passMoved_letters hS hws]
  exact hw

include hS hs in
/-- **The first step keeps the legs standing.** -/
theorem pass_faceFit₁ {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {tgt : List Item}
    (hF : FaceFit (r.passWs k) f.1 (faceItems f) tgt) : FaceFit (r.passWs k) f.1 (r.passE₁ k f) tgt := by
  obtain ⟨fA, hfA, pre, post, hea⟩ := hs.face_a
  have haA : r.passA k ∈ fA.1 := by rw [hea]; simp
  have hbA : r.passB k ∈ fA.1 := by rw [hea]; simp
  obtain ⟨⟨more, hm⟩, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
  by_cases ha : r.passA k ∈ f.1
  · have hfe : f = fA := face_unique hS hff hfA ha haA
    subst hfe
    have hpa : faceItems f (r.passA k) =
        r.passMoved k ++ (faceItems f (r.passA k)).drop (r.passMoved k).length := by
      obtain ⟨t, ht⟩ := stretch_prefix hS hff ha
      rw [passR_a hs, stretchItems_lk] at ht
      rw [← ht]; simp
    cases hf : r.passFresh k
    · rw [hfr] at hf
      obtain ⟨κ, p, inv, hfd⟩ : ∃ κ p inv, r.passFound k = some (κ, p, inv) := by
        rcases h : r.passFound k with _ | ⟨κ, p, inv⟩
        · rw [h] at hf; simp at hf
        · exact ⟨κ, p, inv, rfl⟩
      obtain ⟨l, hl, -⟩ := passO_b hS hs hfd hff hbA
      obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hfd
      have hT := faceFit_transfer hF hea (face_nodup hS hff) hpa hl (n' := r.passNear k) (by
        rw [passNear_letters hS hs, hfd]
        simp only [foundLetters, itemLetters, oldNear, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero]
        rw [show r.passWs k = r.program ++ more from hm, WordProgram.word_append _ _ hp])
      refine hT.congr fun i hi => ?_
      unfold Record.passE₁
      have hf' : r.passFresh k = false := by rw [hfr, hfd]; rfl
      by_cases hia : i = r.passA k
      · simp [hia]
      · by_cases hib : i = r.passB k
        · subst hib; simp [hia, hf', hl]
        · simp [hia, hib]
    · have hnone : r.passFound k = none := by
        rw [hfr] at hf; exact Option.isNone_iff_eq_none.mp hf
      have hT := faceFit_transfer hF hea (face_nodup hS hff) hpa (List.append_nil _).symm (n' := r.passNear k) (by
        rw [passNear_letters hS hs, hnone]
        simp [foundLetters, itemLetters])
      refine hT.congr fun i hi => ?_
      unfold Record.passE₁
      by_cases hia : i = r.passA k
      · simp [hia]
      · by_cases hib : i = r.passB k
        · subst hib; simp [hia, hf]
        · simp [hia, hib]
  · refine hF.congr fun i hi => ?_
    have hia : i ≠ r.passA k := fun e => ha (e ▸ hi)
    have hib : i ≠ r.passB k := by
      intro e
      exact ha (face_unique hS hff hfA (e ▸ hi) hbA ▸ haA)
    unfold Record.passE₁
    simp [hia, hib]

/-- The old far side as items (none for a new crossing). -/
def passFarItems : Option (ℕ × ℕ × Bool) → List RItem
  | none => []
  | some (κ, p, _) => [oldFar κ p]

include hS hs in
/-- **The entry of `k` after the first step**: the items of its stretch, the old far side (none for a new crossing),
the rest; after the second step the moved items and the far side follow the items of the stretch. -/
theorem passE₁_k {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hk : k ∈ f.1) :
    ∃ T F W : List RItem, r.passE₁ k f k = T ++ F ++ W ∧ T = (faceItems f k).take (r.passNR k) ∧
      itemLetters (r.passWs k) F = foundLetters r.program (r.passFound k) ∧
      r.passE₂ k f k = T ++ r.passMoved k ++ [r.passFar k] ++ W ∧ F = passFarItems (r.passFound k) := by
  have hak := hs.a_ne
  obtain ⟨⟨more, hm⟩, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
  have hle := passNR_le hS hff hk
  have hlen : ((faceItems f k).take (r.passNR k)).length = r.passNR k := by
    rw [List.length_take]; exact Nat.min_eq_left hle
  have hE₂ : r.passE₂ k f k = (r.passE₁ k f k).take (r.passNR k) ++ r.passMoved k ++ [r.passFar k] ++
      (if r.passFresh k then (r.passE₁ k f k).drop (r.passNR k) else ((r.passE₁ k f k).drop (r.passNR k)).tail) := by
    unfold Record.passE₂; simp
  cases hf : r.passFresh k
  · rw [hfr] at hf
    obtain ⟨κ, p, inv, hfd⟩ : ∃ κ p inv, r.passFound k = some (κ, p, inv) := by
      rcases h : r.passFound k with _ | ⟨κ, p, inv⟩
      · rw [h] at hf; simp at hf
      · exact ⟨κ, p, inv, rfl⟩
    have hf' : r.passFresh k = false := by rw [hfr, hfd]; rfl
    obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hfd
    have hFl : itemLetters (r.passWs k) [oldFar κ p] = foundLetters r.program (r.passFound k) := by
      rw [hfd]
      simp only [itemLetters, oldFar, foundLetters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      rw [hm, WordProgram.word_append _ _ hp]
    by_cases hbk : r.passB k = k
    · obtain ⟨l, he, -, -⟩ := passO_bk hS hs hfd hbk hff hk
      have hE₁ : r.passE₁ k f k =
          (faceItems f k).take (r.passNR k) ++ [oldFar κ p] ++ (l ++ [r.passNear k]) := by
        unfold Record.passE₁
        simp only [if_neg (Ne.symm hak), if_pos hbk.symm, hf', Bool.false_eq_true, ite_false]
        generalize (faceItems f k).take (r.passNR k) = T at he hlen ⊢
        rw [he, dropLast_mid]; simp
      refine ⟨_, _, _, hE₁, rfl, hFl, ?_, by rw [hfd]; rfl⟩
      rw [hE₂, hf', hE₁]
      generalize (faceItems f k).take (r.passNR k) = T at hlen ⊢
      simp [List.take_left' hlen, List.drop_left' hlen]
    · obtain ⟨l, he, -, -⟩ := passO_k hS hs hfd hff hk
      have hE₁ : r.passE₁ k f k = (faceItems f k).take (r.passNR k) ++ [oldFar κ p] ++ l := by
        unfold Record.passE₁
        simp only [if_neg (Ne.symm hak), if_neg (Ne.symm hbk), ite_false]
        conv_lhs => rw [he]
        simp
      refine ⟨_, _, _, hE₁, rfl, hFl, ?_, by rw [hfd]; rfl⟩
      rw [hE₂, hf', hE₁]
      generalize (faceItems f k).take (r.passNR k) = T at hlen ⊢
      simp [List.take_left' hlen, List.drop_left' hlen]
  · have hnone : r.passFound k = none := by
      rw [hfr] at hf; exact Option.isNone_iff_eq_none.mp hf
    refine ⟨(r.passE₁ k f k).take (r.passNR k), [], (r.passE₁ k f k).drop (r.passNR k), by simp, ?_,
      by rw [hnone]; rfl, by rw [hE₂, hf]; simp, by rw [hnone]; rfl⟩
    unfold Record.passE₁
    simp only [if_neg (Ne.symm hak)]
    split
    · simp [hf, List.take_append_of_le_length hle]
    · rfl

include hS hs in
/-- The face of `k` is the face holding `k`. -/
theorem passCupFace_eq {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hk : k ∈ f.1) :
    r.passCupFace k = f := by
  obtain ⟨h1, h2⟩ := passCupFace_mem hs.face_k
  exact face_unique hS h1 hff h2 hk

include hS hs in
/-- **The second step places the cups at the letter of the cut**: the target items of the content are cut there at
an item boundary, and the legs with the cups inserted stand at the entries after the second step. -/
theorem pass_faceFit₂ {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hk : k ∈ f.1) {tgt : List Item}
    (hon : ∀ it ∈ tgt, it.InProgram r.program) (hF : FaceFit (r.passWs k) f.1 (r.passE₁ k f) tgt) :
    ∃ s : List Item × List Item, splitItems (r.passWs k) (r.passPos k) tgt = some s ∧
      FaceFit (r.passWs k) f.1 (r.passE₂ k f)
        (s.1 ++ fwdItems (r.passPn k) ++ dualRevItems (r.passPn k) ++ s.2) := by
  obtain ⟨⟨more, hm⟩, -, -, hne, -, hw, -⟩ := passWs_facts hS hs
  obtain ⟨preK, postK, hds⟩ := List.append_of_mem hk
  have hnd := face_nodup hS hff
  obtain ⟨T, F, W, hE₁, hT, hFl, hE₂, -⟩ := passE₁_k hS hs hff hk
  have hfar : ((r.passWs k).word (r.passFar k).node).length = nodesLetters (r.passWs k) (r.passPn k) +
      itemLetters (r.passWs k) F := by
    rw [hFl, nodesLetters_passPn hS hs]
    show ((r.passWs k).word (r.passNode k)).length = _
    rw [hw]; omega
  obtain ⟨s, hs₁, hs₂, hfit⟩ := faceFit_insert hF hds hnd hE₁ (passMoved_pn hS hs) hfar
  have hkpost : k ∉ postK := by
    rw [hds] at hnd
    have h1 := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at h1
    exact h1.1
  refine ⟨s, ?_, hfit.congr fun i hi => ?_⟩
  · have hpos : r.passPos k = (itemsWord (r.passWs k) s.1).length := by
      rw [hs₂, itemLetters_append]
      unfold Record.passPos
      rw [passCupFace_eq hS hs hff hk]
      have hk' : k ∉ preK := by
        rw [hds] at hnd
        exact fun h => (List.nodup_append.mp hnd).2.2 k h k (by simp) rfl
      have hdrop : f.1.drop (f.1.idxOf k + 1) = postK := by
        rw [hds, List.idxOf_append_of_notMem hk', List.idxOf_cons_self, Nat.add_zero,
          show preK ++ k :: postK = (preK ++ [k]) ++ postK by simp,
          show preK.length + 1 = (preK ++ [k]).length by simp, List.drop_left]
      rw [hdrop, ← hT]
      congr 2
      rw [List.flatMap_def]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hik : i ≠ k := fun e => hkpost (e ▸ List.mem_reverse.mp hi)
      rw [passE_eq_passE₂ hS hs hff (by rw [hds]; simp [List.mem_reverse.mp hi])]
      unfold Record.passE₂
      simp [hik]
    rw [hpos, hs₁]
    refine splitItems_of_append _ _ _ fun it hit => ?_
    have hit' : it.InProgram r.program := hon it (by rw [hs₁]; exact List.mem_append_left _ hit)
    refine item_word_ne_nil hne ?_
    rw [hm]; exact hit'.append more
  · by_cases hik : i = k
    · subst i; simp only [ite_true]; exact hE₂
    · unfold Record.passE₂; simp [hik]

end Steps

/-! ## The contents after the pass -/

section Contents

variable (hS : StageInv K letters r) (hs : PassSpot r k)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)

include hS hs hform in
/-- **The two chains of cups are typed**: the content of the face of `k` and the map of its form have the same
target items, cut at the letter of the cut; the `j`-th cup on the content has no input and the target items with the
first `j + 1` pieces inserted, the `j`-th cup on the map has the input of the map and the same target items; and the
legs of the last cup on the content stand at the entries of the face of `k` after the pass. -/
theorem pass_chains_typed (hK : K.DetachedLocal) :
    ∃ srcm tgt s, r.exprLegs K (r.passCupFace k).2.2 = some ([], tgt) ∧
      r.exprLegs K (r.passForm k).map = some (srcm, tgt) ∧
      splitItems (r.passWs k) (r.passPos k) tgt = some s ∧
      FaceFit (r.passWs k) (r.passCupFace k).1 (r.passE k (r.passCupFace k))
        (s.1 ++ fwdItems (r.passPn k) ++ dualRevItems (r.passPn k) ++ s.2) ∧
      ∀ j (hj : j < (r.passPn k).length),
      ((r.passRec k).exprLegs K (r.exprs.length + j) = some ([], m2ChainTgt s (r.passPn k) j) ∧
        itemsWord (r.passRec k).program [] = (nodeValue K (r.passRec k) (r.exprs.length + j)).src ∧
        itemsWord (r.passRec k).program (m2ChainTgt s (r.passPn k) j) =
          (nodeValue K (r.passRec k) (r.exprs.length + j)).tgt ∧
        ∀ it ∈ [] ++ m2ChainTgt s (r.passPn k) j, it.InProgram (r.passRec k).program) ∧
      ((r.passRec k).exprLegs K (r.exprs.length + (r.passPn k).length + j) =
          some (srcm, m2ChainTgt s (r.passPn k) j) ∧
        itemsWord (r.passRec k).program srcm =
          (nodeValue K (r.passRec k) (r.exprs.length + (r.passPn k).length + j)).src ∧
        itemsWord (r.passRec k).program (m2ChainTgt s (r.passPn k) j) =
          (nodeValue K (r.passRec k) (r.exprs.length + (r.passPn k).length + j)).tgt ∧
        ∀ it ∈ srcm ++ m2ChainTgt s (r.passPn k) j, it.InProgram (r.passRec k).program) := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hE := passRec_extends hS hs
  obtain ⟨hws, -, -, hne, -⟩ := passWs_facts hS hs
  obtain ⟨hc0, hk0⟩ := passCupFace_mem hs.face_k
  obtain ⟨hfm, hfn⟩ := passForm_mem hform
  obtain ⟨hc, -⟩ := pass_content_facts hS hs
  obtain ⟨hmap, -, -⟩ := pass_map_facts hS hform
  obtain ⟨tgt, hlc, hon, hF⟩ := pass_old_faceFit hS hws hc0
  obtain ⟨srcm, tgt', hlc', hlm⟩ := hS.formItems _ hfm
  rw [hfn, hlc] at hlc'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hlc'
  subst hlc'
  obtain ⟨s, hsplit, hF₂⟩ := pass_faceFit₂ hS hs hc0 hk0 hon (pass_faceFit₁ hS hs hc0 hF)
  have hs' : splitItems (r.passRec k).program (r.passPos k) tgt = some s := by
    rw [passRec_program hs.fz_ne]; exact hsplit
  obtain ⟨c₁, c₂, c₃, c₄⟩ := old_typed hO hE hc hlc
  obtain ⟨m₁, m₂, m₃, m₄⟩ := old_typed hO hE hmap hlm
  have hps : ∀ p ∈ r.passPn k, p < (r.passRec k).program.length := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [passRec_program hs.fz_ne]
    exact ((passPn_facts hS hs).2 j hj).1
  have hne' : ∀ p < (r.passRec k).program.length, (r.passRec k).program.word p ≠ [] := by
    rw [passRec_program hs.fz_ne]; exact hne
  refine ⟨srcm, tgt, s, hlc, hlm, hsplit, hF₂.congr fun i hi => passE_eq_passE₂ hS hs hc0 hi,
    fun j hj => ⟨?_, ?_⟩⟩
  · exact cupChain_typed (r.passRec k) (r.passPn k) (r.passCupFace k).2.2 (r.passPos k) r.exprs.length
      (fun j hj => passRec_getElem_first hs j hj) hc hps hne' c₁ c₂ c₃ c₄ hs' j hj
  · exact cupChain_typed (r.passRec k) (r.passPn k) (r.passForm k).map (r.passPos k)
      (r.exprs.length + (r.passPn k).length) (fun j hj => passRec_getElem_second hs j hj) (by omega) hps hne'
      m₁ m₂ m₃ m₄ hs' j hj

include hS hs hform in
/-- **The record after the pass is well typed.** -/
theorem passRec_wellTyped (hK : K.DetachedLocal) : (r.passRec k).WellTyped K := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  obtain ⟨srcm, tgt, s, -, -, -, -, hch⟩ := pass_chains_typed hS hs hform hK
  refine wellTyped_extend hO (passRec_extends hS hs) fun i hold hi => ?_
  rcases passRec_new_cases hs i hi hold with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨_, _, (hch j hj).1⟩
  · exact ⟨_, _, (hch j hj).2⟩

theorem m2ChainTgt_last (s : List Item × List Item) {ps : List ℕ} (h : ps ≠ []) :
    m2ChainTgt s ps (ps.length - 1) = s.1 ++ fwdItems ps ++ dualRevItems ps ++ s.2 := by
  have : ps.length - 1 + 1 = ps.length := by have := List.length_pos_iff.mpr h; omega
  simp [m2ChainTgt, this]

include hS hs hform in
/-- **The contents after the pass stand at the items of the readings.** -/
theorem passRec_contentItems (hK : K.DetachedLocal) : (r.passRec k).ContentItems K := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hE := passRec_extends hS hs
  obtain ⟨hws, -⟩ := passWs_facts hS hs
  have hpn := passPn_ne hs
  intro f' hf'
  rw [passRec_faces hs.fz_ne] at hf'
  obtain ⟨f, hff, rfl⟩ := List.mem_map.mp hf'
  have hread : ∀ legs : List Item, FaceFit (r.passWs k) f.1 (r.passE k f) legs →
      ∃ its : List (List Item), legs = its.flatten ∧ List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord (r.passRec k).program l).length = ((r.passRec k).program.word it.node).length)
        (Record.faceReading (f.1, f.1.map (r.passE k f), if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2
          r.exprs.length else f.2.2)) its := by
    intro legs hfit
    obtain ⟨its, hl, hF⟩ := fits_of_faceFit hfit
    refine ⟨its, hl, ?_⟩
    rw [passRec_program hs.fz_ne]
    exact hF
  by_cases hk : k ∈ f.1
  · have hfc : r.passCupFace k = f := passCupFace_eq hS hs hff hk
    obtain ⟨srcm, tgt, s, -, -, -, hfit, hch⟩ := pass_chains_typed hS hs hform hK
    rw [hfc] at hfit
    obtain ⟨its, hl, hF⟩ := hread _ hfit
    refine ⟨its, ?_, hF⟩
    simp only [hk, ite_true]
    have hL : (r.passPn k).length - 1 < (r.passPn k).length := by
      have := List.length_pos_iff.mpr hpn; omega
    rw [cupChainTop_of_ne hpn, ← hl, (hch _ hL).1.1, m2ChainTgt_last s hpn]
  · obtain ⟨tgt, hlc, hon, hF⟩ := pass_old_faceFit hS hws hff
    have hF₁ := pass_faceFit₁ hS hs hff hF
    have hfit : FaceFit (r.passWs k) f.1 (r.passE k f) tgt := hF₁.congr fun i hi => by
      rw [passE_eq_passE₂ hS hs hff hi]
      have hik : i ≠ k := fun e => hk (e ▸ hi)
      unfold Record.passE₂; simp [hik]
    obtain ⟨its, hl, hF'⟩ := hread _ hfit
    refine ⟨its, ?_, hF'⟩
    simp only [hk, ite_false]
    have hc : f.2.2 < r.exprs.length := lt_of_exprLegs_some hlc
    rw [exprLegs_extend hO.detached hE hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ hc, hlc, hl]

include hS hs hform in
/-- **The node of each form and its map have the same target items after the pass.** -/
theorem passRec_formItems (hK : K.DetachedLocal) :
    ∀ fm ∈ (r.passRec k).forms, ∃ src tgt, (r.passRec k).exprLegs K fm.node = some ([], tgt) ∧
      (r.passRec k).exprLegs K fm.map = some (src, tgt) := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hE := passRec_extends hS hs
  have hpn := passPn_ne hs
  intro fm hfm
  rcases passRec_mem_forms hs fm hfm with ⟨h1, -⟩ | rfl
  · obtain ⟨src, tgt, e1, e2⟩ := hS.formItems fm h1
    obtain ⟨l1, l2⟩ := form_lt' hS h1
    refine ⟨src, tgt, ?_, ?_⟩
    · rw [exprLegs_extend hO.detached hE hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ l1, e1]
    · rw [exprLegs_extend hO.detached hE hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ l2, e2]
  · obtain ⟨srcm, tgt, s, -, -, -, -, hch⟩ := pass_chains_typed hS hs hform hK
    have hL : (r.passPn k).length - 1 < (r.passPn k).length := by
      have := List.length_pos_iff.mpr hpn; omega
    exact ⟨srcm, _, (hch _ hL).1.1, (hch _ hL).2.1⟩

end Contents

end SymPlGH.Paper.Section14Record
