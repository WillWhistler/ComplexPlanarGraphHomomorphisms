module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBelowFull

/-!
# The unshaded bigon on records: the vacuum step keeps the invariants between the stages (Theorem 14.10)

The record after the vacuum step keeps the invariants between the stages (`vacFull_stageInv`): its trees, items and
entries as `Record.vacTrees` leaves them, its program of nonempty words of listed letters, its expressions well
typed, typechecked, backward and linear, its contents and maps free and visited once each, its forms of distinct
nodes with distinct maps, with bank wires, generated maps and the target items of their nodes, and its contents on
the strings of their readings, item by item.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem entriesStart_of_same {s s' : Record} (hs : VacSame s s') (h : s.EntriesStart) : s'.EntriesStart := by
  intro f hf a ha
  have : (f.1, f.2.1) ∈ s.faces.map (fun f => (f.1, f.2.1)) := by
    rw [← hs.faces]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨g, hg, e⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at e
  have hst : ∀ d, s'.stretchItems d = s.stretchItems d := fun d => by
    unfold Record.stretchItems; rw [hs.stretches]
  rw [hst, hs.graph]
  exact h g hg a (by rw [e.1, e.2]; exact ha)

/-- **The forms after the vacuum step have bank wires and generated maps.** -/
theorem vacFull_formsBanksGen (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    (∀ fm ∈ (r.vacFull ops i).forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
      ∀ N, fm.left = some N → K.bank false (K.wire N)) ∧
    ∀ fm ∈ (r.vacFull ops i).forms, K.gen (nodeValue K (r.vacFull ops i) fm.map).src
      (nodeValue K (r.vacFull ops i) fm.map).tgt (nodeValue K (r.vacFull ops i) fm.map).f := by
  have hS := C.stage
  obtain ⟨hP, hcr, ⟨fm, hfm, -, -⟩, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact ⟨hS.formsInBanks, hS.formsGen⟩
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨hA, O₂, -, -, -, -, -, -, -, ext₂, keep₂, -, -⟩ := vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
  obtain ⟨⟨new, hFS⟩, hpR, heR, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  set r₁ := r.vacTrees i (K.wire N) with hr₁
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ with hr₂
  have ext₀ : r.Extends r₁ := vacTrees_extends r i (K.wire N)
  have hP₁ : VacProg r₁ := vacTrees_vacProg hP (K.wire N) hcr
  have hpA₁ : r.program.length < r₁.program.length := by
    rw [hr₁, vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have keep₁ : ∀ j < r.exprs.length, nodeValue K r₁ j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK ext₀ hS.backward hS.exprsBelow j hj
  have hf₁ : r₁.FormSoundAt K Kt fm := formSoundAt_keep keep₁ ext₀ hf
  obtain ⟨-, -, -, -, d₅, -, -, -, -, -, -⟩ := vacDiskStep_facts hK hdim PL ops M hbl hvac (vac := vac) hP₁ hf₁ hR hL
    hN hpA₁ (vacTrees_word_pA r i (K.wire N)) (by rw [keep₁ _ hf.2.1]; exact hg) (r.vacFaceIdx i)
  -- the face beyond
  have hpA : r.program.length < r₂.program.length := lt_of_lt_of_le hpA₁ hA.applyExtends.programLength_le
  have hpw : r₂.program.word r.program.length = [K.wire N] := by
    rw [hA.applyExtends.word _ hpA₁, vacTrees_word_pA]
  have hYn₂ : ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2,
      it.node < r₂.program.length ∧ r₂.program.word it.node = r.program.word it.node := fun it hit =>
    ⟨lt_of_lt_of_le (hYn it hit) ext₂.programLength_le, ext₂.word _ (hYn it hit)⟩
  obtain ⟨-, -, c₃, c₄, -, -, c₇, -, -, -, -⟩ := vacBeyond_sound hK hdim PL ops M hbl r (r.vacSplit i (K.wire N)).1
    (r.vacSplit i (K.wire N)).2 (N := N) (pA := r.program.length) (r := r₂) (fm := fm₂)
    ⟨O₂.backward, O₂.below⟩ (formSoundAt_keep keep₂ ext₂ hf₂) hR₂ hL₂ hN hpA hpw hYn₂ hon₁ hon₂
    (by rw [keep₂ _ hf₂.1]; exact hv₂) (by rw [keep₂ _ hf₂.2.1]; exact hJ₂) (by rw [keep₂ _ hf₂.2.1]; exact hg₂)
  have ext₂' : r₂.Extends (r.vacFull ops i) := hFS.extends_
  have extR : r.Extends (r.vacFull ops i) := ext₂.vacTrans ext₂'
  have keepR : ∀ j < r.exprs.length, nodeValue K (r.vacFull ops i) j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK extR hS.backward hS.exprsBelow j hj
  refine ⟨fun g hg' => ?_, fun g hg' => ?_⟩
  · rw [hFS.forms] at hg'
    rcases mem_forms_replace hg' with rfl | ⟨hg', -⟩
    · exact ⟨fun N' h => c₃ N' h, fun N' h => c₄ N' h⟩
    · rw [hA.forms] at hg'
      rcases mem_forms_replace hg' with rfl | ⟨hg', -⟩
      · exact ⟨fun N' h => hR N' h, fun N' h => by cases h⟩
      · exact hS.formsInBanks g hg'
  · rw [hFS.forms] at hg'
    rcases mem_forms_replace hg' with rfl | ⟨hg', -⟩
    · rw [nodeValue_congr_pe K hpR heR]; exact c₇
    · rw [hA.forms] at hg'
      rcases mem_forms_replace hg' with rfl | ⟨hg', -⟩
      · rw [nodeValue_extend hK ext₂' O₂.backward O₂.below _ hA.map_new.2]; exact d₅
      · rw [keepR _ (hF.1 g hg').2.1]; exact hS.formsGen g hg'

/-- **The vacuum step keeps the invariants between the stages** (proof of Theorem 14.10, `The content`). -/
theorem vacFull_stageInv (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    StageInv K letters (r.vacFull ops i) := by
  have hS := C.stage
  obtain ⟨-, -, ⟨fm, hfm, -, -⟩, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact hS
  have hs := vacSame_full ops hfm hL
  have hext := vacFull_ext_trees ops hfm hL
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇⟩ := vacInv_treeFields C (K.wire N) hs hext
  obtain ⟨k₁, k₂⟩ := vacInv_keyed C (K.wire N) hs
  obtain ⟨-, -, -, O', T', B', L', CF', MF', ND', -, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  obtain ⟨CI, FI⟩ := vacFull_contentItems C hF hK hdim PL ops hrot M hbl hvac
  obtain ⟨PO, AO⟩ := vacFull_progArity C hF hK hdim PL ops M hbl hvac
  obtain ⟨FB, FG⟩ := vacFull_formsBanksGen C hF hK hdim PL ops hrot M hbl hvac
  have CW := vacFull_contentWord C hF hK hdim PL ops M hbl hvac
  exact {
    backward := O'.backward
    treesBelow := t₁
    fit := t₂
    keyed := k₁
    typed := O'.typed
    exprsBelow := O'.below
    exprLinear := L'
    exprBackward := B'
    contentsFree := CF'
    contentItems := CI
    stretchesKeyed := t₅
    facesNodup := t₇
    keysNodup := t₃
    wordsNonempty := fun p hp => (PO p hp).1
    formItems := FI
    mapsFree := MF'
    formsNodup := ND'
    formsInBanks := FB
    formsGen := FG
    exprTyped := T'
    entriesStart := entriesStart_of_same hs (vacTrees_entriesStart C (K.wire N))
    fixedArity := AO
    programOn := fun p hp => (PO p hp).2
    itemsOfTrees := k₂
    vertexLeaves := t₄
    stretchesShaded := t₆
    contentLetters := fun f hf => by rw [CW f hf, List.map_flatMap]
    belowSep := vacFull_belowSep C hF hK hdim PL ops hrot M hbl hvac
    contentWord := CW }

end SymPlGH.Paper.Section14Record
