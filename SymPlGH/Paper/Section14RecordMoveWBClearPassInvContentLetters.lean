module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvLetters

/-!
# The letters of the contents after the pass, face by face (proof of Theorem 14.10, `Clearing`, on records)

Item by item the legs of a content read the letters of the string of the item (`wbPassLetterRel`): for the old record from
the letters of the whole content and the lengths item by item (`forall₂_letters_of_lengths`); the transfer and the
insertion of the pass keep this (`passLetters_transfer`, `passLetters_insert`), so the contents after the pass read
the letters of their readings (`passRec_contentMap`, for any map of the letters): their letters' dimensions
(`passRec_contentLetters`) and their strings (`passRec_contentWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Legs reading the letters of the string of an item.** -/
def wbPassLetterRel {α : Type} (D : Letter → α) (r' : Record) (it : RItem) (l : List Item) : Prop :=
  (itemsWord r'.program l).map D = (r'.itemWord it).map D

theorem pass_itemsWord_append' (ws : WordProgram) (l₁ l₂ : List Item) :
    itemsWord ws (l₁ ++ l₂) = itemsWord ws l₁ ++ itemsWord ws l₂ := by simp [itemsWord]

theorem itemsWord_flatten' (ws : WordProgram) : ∀ its : List (List Item),
    itemsWord ws its.flatten = (its.map (itemsWord ws)).flatten
  | [] => rfl
  | l :: its => by simp [pass_itemsWord_append', itemsWord_flatten' ws its]

theorem letterRel_flatten {α : Type} {D : Letter → α} {r' : Record} {R : List RItem} {its : List (List Item)}
    (h : List.Forall₂ (wbPassLetterRel D r') R its) :
    (itemsWord r'.program its.flatten).map D =
      ((R.map r'.itemWord).flatten).map D := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.flatten_cons, pass_itemsWord_append', List.map_append, List.map_cons]
    unfold wbPassLetterRel at hx
    rw [hx, ih]

theorem pass_itemWord_length (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  rw [itemWord_eq]
  unfold itemWordWith crossWord
  rcases it with ⟨key, _ | _ | _, node⟩ <;> simp [WordNode.dualWord] <;> split <;> simp [WordNode.dualWord]

/-- **Lengths item by item and letters of the whole give letters item by item.** -/
theorem forall₂_letters_of_lengths {β : Type} (A : List Item → List β) (B : RItem → List β) :
    ∀ {R : List RItem} {its : List (List Item)}, List.Forall₂ (fun it l => (A l).length = (B it).length) R its →
      (its.map A).flatten = (R.map B).flatten → List.Forall₂ (fun it l => A l = B it) R its
  | [], [], _, _ => List.Forall₂.nil
  | x :: R, l :: its, List.Forall₂.cons hx hrest, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h hx
    exact List.Forall₂.cons h1 (forall₂_letters_of_lengths A B hrest h2)

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Faces

variable {α : Type} (D : Letter → α) (hS : StageInv K letters r) (hs : PassSpot r k)
  (hD : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map D = (Record.faceReading f).flatMap fun it => (r.itemWord it).map D)

include hS hs hD in
/-- **The old legs read the letters of the old items**, after the pass. -/
theorem passLetters_old {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) :
    ∃ tgt, r.exprLegs K f.2.2 = some ([], tgt) ∧ GFaceFit (wbPassLetterRel D (r.passRec k)) f.1 (faceItems f) tgt := by
  obtain ⟨⟨more, hm⟩, -⟩ := passWs_facts hS hs
  obtain ⟨its, hl, hF⟩ := hS.contentItems f hff
  have hc : f.2.2 < r.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨src, tgt, he, -, ht, hon⟩ := hS.typed _ hc
  rw [hl] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hletters := hD f hff
  rw [← ht, itemsWord_flatten', List.map_flatten, List.map_map] at hletters
  have hlen : List.Forall₂ (fun it l => ((itemsWord r.program l).map D).length =
      ((r.itemWord it).map D).length) (Record.faceReading f) its :=
    forall₂_imp_mem' hF fun it _ l _ h => by simp [h, pass_itemWord_length]
  have hper := forall₂_letters_of_lengths (fun l => (itemsWord r.program l).map D)
    (fun it => (r.itemWord it).map D) hlen (by
      simpa [Function.comp_def, List.flatMap_def] using hletters)
  have hread : Record.faceReading f = (f.1.map (faceItems f)).reverse.flatten := by
    rw [Record.faceReading, map_faceItems (hS.facesNodup.2.2 f hff) (face_nodup hS hff)]
  have hmem : ∀ it ∈ Record.faceReading f, it ∈ r.allItems := by
    intro it hit
    refine List.mem_flatMap.mpr ⟨f, hff, ?_⟩
    rw [Record.faceReading] at hit
    obtain ⟨l₀, hl₀, hit₀⟩ := List.mem_flatten.mp hit
    exact List.mem_flatten.mpr ⟨l₀, List.mem_reverse.mp hl₀, hit₀⟩
  refine ⟨its.flatten, hl, ?_⟩
  have hfit : List.Forall₂ (wbPassLetterRel D (r.passRec k)) (Record.faceReading f) its :=
    forall₂_imp_mem' hper fun it hit l hl' h => by
      unfold wbPassLetterRel
      rw [passRec_program hs.fz_ne, hm, itemsWord_append_prog _ _ _ fun x hx =>
        hon x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩)), passRec_itemWord_old hS hs (hmem it hit)]
      exact h
  rw [hread] at hfit
  exact gfaceFit_of_fits (face_nodup hS hff) hfit

include hS hs in
theorem passPieces_words : (r.passMoved k).map (r.passRec k).itemWord =
    (intervalPieces (r.passFz k)).map (pieceWord r.program) := by
  rw [passRec_itemWord_moved hS hs]
  obtain ⟨⟨more, hm⟩, -⟩ := passWs_facts hS hs
  refine List.map_congr_left fun x hx => ?_
  have := passPieces_below (k := k) hS x hx
  rw [hm]
  simp only [pieceWord, crossWord, WordProgram.word_append _ _ this]

theorem flatten_map_pieceWord (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (ps.map (pieceWord ws)).flatten = piecesWord ws ps := by
  simp [piecesWord, List.flatMap_def]

include hS hs in
/-- The nodes of the pieces read the strings of the pieces. -/
theorem passPn_words :
    (r.passPn k).map (r.passWs k).word = (intervalPieces (r.passFz k)).map (pieceWord r.program) := by
  have hz := pieceNodes_word hS.backward _ (passPieces_below (k := k) hS)
  have hlen := length_pieceNodes r.program (intervalPieces (r.passFz k))
  obtain ⟨⟨m₁, hm₁⟩, -⟩ := passWy_facts hS hs
  obtain ⟨⟨m₂, hm₂, -, -⟩, -⟩ := passCrossing_facts (K' := r.keyBound) (found := r.passFound k)
    (passWy_facts hS hs).2.1 (passWy_facts hS hs).2.2.1 (fun κ p inv h => by
      obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS h
      rw [hm₁, List.length_append]; omega)
  have hws : r.passWs k = (r.passWy k).1 ++ m₂ := by
    show (r.passPc k).1 = _
    rw [Record.passPc, hm₂]
  apply List.ext_getElem (by simp [Record.passPn, hlen])
  intro j h₁ h₂
  simp only [List.getElem_map]
  have hj : j < (intervalPieces (r.passFz k)).length := by simpa using h₂
  have hmem : ((r.passPn k)[j]'(by simpa using h₁), (intervalPieces (r.passFz k))[j]) ∈
      (pieceNodes r.program (intervalPieces (r.passFz k))).zip (intervalPieces (r.passFz k)) := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hlen]; exact hj, by simp [Record.passPn]⟩
  obtain ⟨g1, g2⟩ := hz _ hmem
  have g1' : (r.passPn k)[j]'(by simpa using h₁) < (r.passWy k).1.length := g1
  have g2' : (r.passWy k).1.word ((r.passPn k)[j]'(by simpa using h₁)) =
      pieceWord r.program (intervalPieces (r.passFz k))[j] := g2
  generalize (r.passPn k)[j]'(by simpa using h₁) = x at g1' g2' ⊢
  rw [hws, WordProgram.word_append _ _ g1', g2']

theorem itemsWord_fwdItems' (ws : WordProgram) (ps : List ℕ) :
    itemsWord ws (fwdItems ps) = (ps.map ws.word).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [fwdItems, itemsWord, Item.word] at ih ⊢; rw [ih]

theorem itemsWord_dualRevItems' (ws : WordProgram) (ps : List ℕ) :
    itemsWord ws (dualRevItems ps) = WordNode.dualWord (itemsWord ws (fwdItems ps)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [dualRevItems, fwdItems, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [pass_itemsWord_append', ih]
    simp [itemsWord, Item.word]

theorem pass_forall₂_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {m : List β}, l.map f = m.map g → List.Forall₂ (fun a b => g b = f a) l m
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact List.Forall₂.cons h.1.symm (pass_forall₂_of_map_eq h.2)

include hS hs in
/-- **The letters along the transfer and the insertion of the pass.** -/
theorem passLetters_face {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {tgt : List Item}
    (hF : GFaceFit (wbPassLetterRel D (r.passRec k)) f.1 (faceItems f) tgt) :
    GFaceFit (wbPassLetterRel D (r.passRec k)) f.1 (r.passE₁ k f) tgt ∧
      (k ∈ f.1 → ∃ s : List Item × List Item, ∃ parts : List (List Item), tgt = s.1 ++ s.2 ∧ s.1 = parts.flatten ∧
        List.Forall₂ (wbPassLetterRel D (r.passRec k))
          ((((f.1.drop (f.1.idxOf k + 1)).reverse.map (r.passE₁ k f)).flatten) ++
            (faceItems f k).take (r.passNR k)) parts ∧
        GFaceFit (wbPassLetterRel D (r.passRec k)) f.1 (r.passE₂ k f)
          (s.1 ++ fwdItems (r.passPn k) ++ dualRevItems (r.passPn k) ++ s.2)) := by
  obtain ⟨⟨more, hm⟩, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
  have hY : ((r.passMoved k).map (r.passRec k).itemWord).flatten = piecesWord r.program (intervalPieces (r.passFz k)) :=
    by rw [passPieces_words hS hs, flatten_map_pieceWord]
  -- the first step
  have h₁ : GFaceFit (wbPassLetterRel D (r.passRec k)) f.1 (r.passE₁ k f) tgt := by
    obtain ⟨fA, hfA, pre, post, hea⟩ := hs.face_a
    have haA : r.passA k ∈ fA.1 := by rw [hea]; simp
    have hbA : r.passB k ∈ fA.1 := by rw [hea]; simp
    by_cases ha : r.passA k ∈ f.1
    · have hfe : f = fA := face_unique hS hff hfA ha haA
      subst hfe
      have hpa : faceItems f (r.passA k) =
          r.passMoved k ++ (faceItems f (r.passA k)).drop (r.passMoved k).length := by
        obtain ⟨t, ht⟩ := stretch_prefix hS hff ha
        rw [passR_a hs, stretchItems_lk] at ht
        rw [← ht]; simp
      have hclose : ∀ (N : List RItem), ((N.map (r.passRec k).itemWord).flatten = passNearOld (r.passWs k)
          (r.passFound k)) → ∀ PN Pm, List.Forall₂ (wbPassLetterRel D (r.passRec k)) N PN →
          List.Forall₂ (wbPassLetterRel D (r.passRec k)) (r.passMoved k) Pm →
          wbPassLetterRel D (r.passRec k) (r.passNear k) (PN.flatten ++ Pm.flatten) := by
        intro N hN PN Pm h1 h2
        unfold wbPassLetterRel
        rw [pass_itemsWord_append', List.map_append, letterRel_flatten h1, letterRel_flatten h2, hN, hY,
          passRec_itemWord_near hS hs, List.map_append]
      cases hf : r.passFresh k
      · rw [hfr] at hf
        obtain ⟨κ, p, inv, hfd⟩ : ∃ κ p inv, r.passFound k = some (κ, p, inv) := by
          rcases h : r.passFound k with _ | ⟨κ, p, inv⟩
          · rw [h] at hf; simp at hf
          · exact ⟨κ, p, inv, rfl⟩
        obtain ⟨l, hl, -⟩ := passO_b hS hs hfd hff hbA
        have hT := gfaceFit_transfer hF hea (face_nodup hS hff) hpa hl (n' := r.passNear k)
          (hclose [oldNear κ p] (by simp [(passRec_itemWord_oldSides hS hs hfd).1]))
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
        have hT := gfaceFit_transfer hF hea (face_nodup hS hff) hpa (List.append_nil _).symm
          (n' := r.passNear k) (hclose [] (by rw [hnone]; rfl))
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
  refine ⟨h₁, fun hk => ?_⟩
  -- the second step
  obtain ⟨preK, postK, hds⟩ := List.append_of_mem hk
  have hnd := face_nodup hS hff
  obtain ⟨T, F, W, hE₁, hT, -, hE₂, hFe⟩ := passE₁_k hS hs hff hk
  have hmv : List.Forall₂ (fun (it : RItem) (p : ℕ) => wbPassLetterRel D (r.passRec k) it [Item.node p false])
      (r.passMoved k) (r.passPn k) := by
    have heq : (r.passMoved k).map (r.passRec k).itemWord = (r.passPn k).map (r.passWs k).word := by
      rw [passPieces_words hS hs, passPn_words hS hs]
    refine (pass_forall₂_of_map_eq heq).imp fun it p h => ?_
    unfold wbPassLetterRel
    rw [passRec_program hs.fz_ne]
    simp [itemsWord, Item.word, h]
  have hfar : ∀ PF, List.Forall₂ (wbPassLetterRel D (r.passRec k)) F PF →
      wbPassLetterRel D (r.passRec k) (r.passFar k) (dualRevItems (r.passPn k) ++ PF.flatten) := by
    intro PF hPF
    have hFw : (F.map (r.passRec k).itemWord).flatten = passFarOld (r.passWs k) (r.passFound k) := by
      rw [hFe]
      cases hfd : r.passFound k with
      | none => rfl
      | some x =>
        obtain ⟨κ, p, inv⟩ := x
        simp [passFarItems, (passRec_itemWord_oldSides hS hs hfd).2, hfd]
    unfold wbPassLetterRel
    rw [pass_itemsWord_append', List.map_append]
    have := letterRel_flatten hPF
    unfold wbPassLetterRel at this
    rw [this, hFw, passRec_itemWord_far hS hs, List.map_append, passRec_program hs.fz_ne,
      itemsWord_dualRevItems', itemsWord_fwdItems', passPn_words hS hs, flatten_map_pieceWord]
  obtain ⟨s, parts, hs₁, hs₂, hpar, hfit⟩ := gfaceFit_insert h₁ hds hnd hE₁ hmv hfar
  have hk' : k ∉ preK := by
    rw [hds] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 k h k (by simp) rfl
  have hdrop : f.1.drop (f.1.idxOf k + 1) = postK := by
    rw [hds, List.idxOf_append_of_notMem hk', List.idxOf_cons_self, Nat.add_zero,
      show preK ++ k :: postK = (preK ++ [k]) ++ postK by simp,
      show preK.length + 1 = (preK ++ [k]).length by simp, List.drop_left]
  refine ⟨s, parts, hs₁, hs₂, by rw [hdrop, ← hT]; exact hpar, hfit.congr fun i hi => ?_⟩
  by_cases hik : i = k
  · subst i; simp only [ite_true]; exact hE₂
  · unfold Record.passE₂; simp [hik]

end Faces

section Contents

variable {α : Type} (D : Letter → α) (hS : StageInv K letters r) (hs : PassSpot r k)
  (hD : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map D = (Record.faceReading f).flatMap fun it => (r.itemWord it).map D)

include hS hs hD in
/-- **The letters of the contents after the pass are those of the strings of the items of their readings.** -/
theorem passRec_contentMap_of_form (hK : K.DetachedLocal)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) :
    ∀ f ∈ (r.passRec k).faces, (nodeValue K (r.passRec k) f.2.2).tgt.map D =
      (Record.faceReading f).flatMap fun it => ((r.passRec k).itemWord it).map D := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hE := passRec_extends hS hs
  have hpn := passPn_ne hs
  obtain ⟨⟨more, hm⟩, -, -, hne, -⟩ := passWs_facts hS hs
  have hflat : ∀ (l : List RItem), (l.flatMap fun it => ((r.passRec k).itemWord it).map D) =
      ((l.map (r.passRec k).itemWord).flatten).map D := by
    intro l; simp [List.flatMap_def, List.map_flatten, Function.comp_def]
  intro f' hf'
  rw [passRec_faces hs.fz_ne] at hf'
  obtain ⟨f, hff, rfl⟩ := List.mem_map.mp hf'
  obtain ⟨tgt, hl, hG⟩ := passLetters_old D hS hs hD hff
  obtain ⟨h₁, h₂⟩ := passLetters_face D hS hs hff hG
  have hread : ∀ legs : List Item, GFaceFit (wbPassLetterRel D (r.passRec k)) f.1 (r.passE k f) legs →
      (itemsWord (r.passRec k).program legs).map D =
        (Record.faceReading (f.1, f.1.map (r.passE k f), if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2
          r.exprs.length else f.2.2)).flatMap fun it => ((r.passRec k).itemWord it).map D := by
    intro legs hfit
    obtain ⟨its, rfl, hF'⟩ := fits_of_gfaceFit hfit
    rw [letterRel_flatten hF', hflat]
    rfl
  by_cases hk : k ∈ f.1
  · obtain ⟨s', parts, ht', hs1, hpar, hfit⟩ := h₂ hk
    obtain ⟨srcm, tgt₀, s, hlc, -, hsplit, -, hch⟩ := pass_chains_typed hS hs hform hK
    have hfc := passCupFace_eq hS hs hff hk
    rw [hfc, hl] at hlc
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hlc
    subst hlc
    -- the cut of the legs is the cut at the letter of the cups
    have hlen : List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.passWs k) l).length =
        ((r.passWs k).word it.node).length) ((((f.1.drop (f.1.idxOf k + 1)).reverse.map (r.passE₁ k f)).flatten) ++
          (faceItems f k).take (r.passNR k)) parts := by
      refine hpar.imp fun it l h => ?_
      have h' := congrArg List.length h
      simp only [List.length_map] at h'
      rw [pass_itemWord_length, passRec_program hs.fz_ne] at h'
      exact h'
    have hpos : r.passPos k = (itemsWord (r.passWs k) s'.1).length := by
      rw [hs1, fits_letters hlen, itemLetters_append]
      unfold Record.passPos
      rw [hfc]
      congr 1
      rw [List.flatMap_def]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_reverse.mp hi
      have hif : i ∈ f.1 := List.mem_of_mem_drop hi'
      have hik : i ≠ k := by
        intro e; subst e
        have hnd := face_nodup hS hff
        obtain ⟨preK, postK, hds⟩ := List.append_of_mem hk
        have hk' : i ∉ preK := by
          rw [hds] at hnd
          exact fun h => (List.nodup_append.mp hnd).2.2 i h i (by simp) rfl
        have hdrop : f.1.drop (f.1.idxOf i + 1) = postK := by
          rw [hds, List.idxOf_append_of_notMem hk', List.idxOf_cons_self, Nat.add_zero,
            show preK ++ i :: postK = (preK ++ [i]) ++ postK by simp,
            show preK.length + 1 = (preK ++ [i]).length by simp, List.drop_left]
        rw [hdrop] at hi'
        rw [hds] at hnd
        have h1 := (List.nodup_append.mp hnd).2.1
        rw [List.nodup_cons] at h1
        exact h1.1 hi'
      rw [passE_eq_passE₂ hS hs hff hif]
      unfold Record.passE₂; simp [hik]
    have hcut : splitItems (r.passWs k) (r.passPos k) tgt = some s' := by
      rw [hpos, ht']
      refine splitItems_of_append _ _ _ fun it hit => item_word_ne_nil hne ?_
      obtain ⟨-, -, -, -, -, hon⟩ := hS.typed _ (lt_of_exprLegs_some hl)
      have : it.InProgram r.program := by
        obtain ⟨src', tgt', he, -, -, hon'⟩ := hS.typed _ (lt_of_exprLegs_some hl)
        rw [hl] at he; cases he
        exact hon' it (List.mem_append_right _ (by rw [ht']; exact List.mem_append_left _ hit))
      rw [hm]; exact this.append more
    rw [hcut] at hsplit
    cases hsplit
    simp only [hk, ite_true]
    have hL : (r.passPn k).length - 1 < (r.passPn k).length := by
      have := List.length_pos_iff.mpr hpn; omega
    rw [cupChainTop_of_ne hpn, ← (hch _ hL).1.2.2.1, m2ChainTgt_last _ hpn]
    exact hread _ (hfit.congr fun i hi => passE_eq_passE₂ hS hs hff hi)
  · simp only [hk, ite_false]
    have hc : f.2.2 < r.exprs.length := lt_of_exprLegs_some hl
    obtain ⟨-, -, ht, -⟩ := old_typed hO hE hc hl
    rw [← ht]
    refine hread _ (h₁.congr fun i hi => ?_)
    rw [passE_eq_passE₂ hS hs hff hi]
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    unfold Record.passE₂; simp [hik]

include hS hs hD in
/-- **The letters of the contents after the pass are those of the strings of the items of their readings**, the
content of the face of `k` having a form. -/
theorem passRec_contentMap {Kt : OpenKit} (hK : K.DetachedLocal) (hF : r.FormsSound K Kt) :
    ∀ f ∈ (r.passRec k).faces, (nodeValue K (r.passRec k) f.2.2).tgt.map D =
      (Record.faceReading f).flatMap fun it => ((r.passRec k).itemWord it).map D :=
  passRec_contentMap_of_form D hS hs hD hK (hF.2 _ (passCupFace_mem hs.face_k).1)

omit hD in
include hS hs in
/-- The letters of the contents after the pass, from the form of the content of the face of `k`. -/
theorem passRec_contentLetters_of_form (hK : K.DetachedLocal)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)
    (hL : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => (r.itemWord it).map fun a => K.A.dim a.1) :
    ∀ f ∈ (r.passRec k).faces, (nodeValue K (r.passRec k) f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => ((r.passRec k).itemWord it).map fun a => K.A.dim a.1 :=
  passRec_contentMap_of_form (fun a => K.A.dim a.1) hS hs hL hK hform

omit hD in
include hS hs in
/-- The strings of the contents after the pass, from the form of the content of the face of `k`. -/
theorem passRec_contentWord_of_form (hK : K.DetachedLocal)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)
    (hW : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) :
    ∀ f ∈ (r.passRec k).faces, (nodeValue K (r.passRec k) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.passRec k).itemWord := by
  have h := passRec_contentMap_of_form (fun a : Letter => a) hS hs (fun f hf => by simpa using hW f hf) hK hform
  intro f hf
  simpa using h f hf

include hS hs in
/-- **The letters of the contents after the pass are those of the strings of the items of their readings.** -/
theorem passRec_contentLetters {Kt : OpenKit} (hK : K.DetachedLocal) (hF : r.FormsSound K Kt)
    (hL : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => (r.itemWord it).map fun a => K.A.dim a.1) :
    ∀ f ∈ (r.passRec k).faces, (nodeValue K (r.passRec k) f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => ((r.passRec k).itemWord it).map fun a => K.A.dim a.1 :=
  passRec_contentMap (fun a => K.A.dim a.1) hS hs hL hK hF

include hS hs in
/-- **The contents after the pass read the strings of the items of their readings.** -/
theorem passRec_contentWord {Kt : OpenKit} (hK : K.DetachedLocal) (hF : r.FormsSound K Kt)
    (hW : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) :
    ∀ f ∈ (r.passRec k).faces, (nodeValue K (r.passRec k) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.passRec k).itemWord := by
  have h := passRec_contentMap (fun a : Letter => a) hS hs (fun f hf => by simpa using hW f hf) hK hF
  intro f hf
  simpa using h f hf

end Contents

end SymPlGH.Paper.Section14Record
