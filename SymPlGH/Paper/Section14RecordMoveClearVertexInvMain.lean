module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvContent

/-!
# The contents after the clearing of a vertex (proof of Theorem 14.10, `Clearing`; Lemma 14.23, `Boxes`)

The cups of every face fit its content one after the other (`clear_chainFits`), so the cups placed face after face
keep the invariants of the expressions and the forms; the content of every face, with its cups placed, has the letters
of its new reading (`clearVertex_contentWord`) and target items standing at its items (`clearVertex_contentItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped List

theorem cvForall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (h : ∀ a b c, R a b → S b c → T a c) : ∀ {A : List α} {B : List β} {C : List γ}, List.Forall₂ R A B →
      List.Forall₂ S B C → List.Forall₂ T A C
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h _ _ _ h₁ h₂) (cvForall₂_comp h t₁ t₂)

theorem cvFlatMap_eq_of_forall₂ {ws : WordProgram} {w : RItem → Word} :
    ∀ {A : List CAtom} {L : List RItem}, List.Forall₂ (fun (a : CAtom) (it : RItem) => CAtom.word ws a = w it) A L →
      atomsWord ws A = L.flatMap w
  | _, _, .nil => rfl
  | _, _, .cons h t => by
    have ih := cvFlatMap_eq_of_forall₂ t
    simp only [atomsWord, List.flatMap_cons] at ih ⊢
    rw [h, ih]

section Main

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree}
  {gp : List (Option ℕ)} {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r)
  (hd : r.clearData x = some (ρ, ch, gp, ws))

include hs hS hd in
/-- **The program of the clearing writes strings of the listed letters, none empty.** -/
theorem clear_progOK : CvProgOK letters ws := by
  obtain ⟨-, rfl, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact RTree.bare_progOK _ none r.cvState (fun p hp => ⟨hS.programOn p hp, hS.wordsNonempty p hp⟩) hS.backward hn
    (fun _ h => by cases h)

include hs hS hd in
/-- The gaps of the clearing are nodes of its program. -/
theorem clear_gaps_lt {P : ℕ} (hP : some P ∈ gp) : P < ws.length := by
  obtain ⟨-, rfl, rfl, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact (RTree.bareGaps_words _ none r.cvState hS.backward hn (fun _ h => by cases h) (fun _ _ _ => 0)).2 _ hP P rfl

include hs hS hd in
/-- **The cups of the atoms of a face are strings of the program of the listed letters, none empty.** -/
theorem face_cups_ok {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hc : Cupped (r.faceAtoms x (splitCorners (chainToks ch gp))
      (splitAC ((r.cvTree x).midA none r.cvState)) f)) :
    ∀ P, CAtom.cupA P ∈ r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f →
      P < ws.length ∧ MagicBlocks.OnWord letters (ws.word P) ∧ ws.word P ≠ [] := by
  intro P hP
  have hg := hc.gap_of_cupA hP
  unfold Record.faceAtoms at hg
  obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hg
  unfold Record.slotAtoms at hq
  have hA : CAtom.gapM (some P) ∈ (r.cvTree x).midA none r.cvState := by
    split at hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨it, -, he⟩ := List.mem_map.mp hq; cases he
      · next j _ _ =>
        rw [List.getD_eq_getElem?_getD] at hq
        cases h : (splitAC ((r.cvTree x).midA none r.cvState))[j]? with
        | none => rw [h] at hq; simp at hq
        | some sj =>
          rw [h] at hq
          exact splitAC_sub _ sj (List.mem_of_getElem? h) _ hq
    · obtain ⟨it, -, he⟩ := List.mem_map.mp hq; cases he
  have hlt := clear_gaps_lt hs hS hd (chainToks_gaps ch gp ((hub_TA hs hS hd).gap_of_gapM hA))
  obtain ⟨h₁, h₂⟩ := clear_progOK hs hS hd P hlt
  exact ⟨hlt, h₁, h₂⟩

end Main

/-! ## The cups of every face fit its content -/

theorem cvForall₂_imp_right_mem {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {m : List β}, List.Forall₂ R l m →
    (∀ a b, b ∈ m → R a b → S a b) → List.Forall₂ S l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H _ _ List.mem_cons_self h)
      (cvForall₂_imp_right_mem t fun a b hb => H a b (List.mem_cons_of_mem _ hb))

section Fits

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree}
  {gp : List (Option ℕ)} {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r)
  (hd : r.clearData x = some (ρ, ch, gp, ws)) {m : ℕ} (hm : m < (r.hubSecs x).length)
  (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))

include hS in
theorem content_items_nonempty {f : List ℕ × List (List RItem) × ℕ} {its : List (List Item)}
    (hl : r.exprLegs K f.2.2 = some ([], its.flatten)) (hc : f.2.2 < r.exprs.length) :
    ∀ l ∈ its, NonemptyItems r.program l ∧ ∀ it ∈ l, it.InProgram r.program := by
  obtain ⟨src, tgt, he, -, -, hon⟩ := hS.typed _ hc
  rw [hl] at he; cases he
  intro l hl' 
  have hin : ∀ it ∈ l, it.InProgram r.program := fun it hit =>
    hon it (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hit⟩))
  refine ⟨fun it hit => ?_, hin⟩
  have := hin it hit
  cases it with
  | node i b =>
    have hne := hS.wordsNonempty i this
    cases b <;> simpa [Item.word, WordNode.dualWord] using hne
  | wire a => simp [Item.word]

include hs hS hd hm hx in
/-- **The cups of a face fit its content one after the other**, and give the items of its atoms. -/
theorem clear_chainFits (hF : r.FormsSound K Kt) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {its : List (List Item)} (hl : r.exprLegs K f.2.2 = some ([], its.flatten))
    (hfit : List.Forall₂ (fun (it : RItem) (l : List Item) =>
      (itemsWord r.program l).length = (r.program.word it.node).length) (Record.faceReading f) its) :
    ItsFit ws (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f) its ∧
      ChainFits ws letters its.flatten (clearFaceCups r ws x (splitCorners (chainToks ch gp)) f) ∧
      chainItems ws its.flatten (clearFaceCups r ws x (splitCorners (chainToks ch gp)) f) =
        (expandIts (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f)
          its).flatten := by
  obtain ⟨-, a₂, a₃, a₄, a₅⟩ := face_atoms hs hS hd (r'' := r.clearBase x ch gp ws) rfl rfl hm hx hf 0
  obtain ⟨hB, hW, -⟩ := chains_ext hs hS hd
  have hcl : f.2.2 < r.exprs.length := by
    obtain ⟨fm, hfm, hn⟩ := hF.2 f hf; exact hn ▸ (hF.1 fm hfm).1
  have hne := content_items_nonempty hS hl hcl
  obtain ⟨more, hWm⟩ := hW
  have hfit' : List.Forall₂ (fun (it : RItem) (l : List Item) =>
      (itemsWord ws l).length = (r.program.word it.node).length) (Record.faceReading f) its :=
    cvForall₂_imp_right_mem hfit fun it l hl' h => by rw [hWm, itemsWord_append_prog _ _ _ (hne l hl').2]; exact h
  have hits : ItsFit ws (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f)
      its := cvForall₂_comp (fun a it l h₁ h₂ => by rw [h₂, h₁, length_itemWord_S]) a₄ hfit'
  have hne' : ∀ l ∈ its, NonemptyItems ws l := fun l hl' it hit => by
    rw [hWm, Item.word_append _ _ _ ((hne l hl').2 it hit)]; exact (hne l hl').1 it hit
  have := a₂.chainFits_atoms ws letters a₃ (face_cups_ok hs hS hd hm hx hf a₂) [] its [] hits (by simp [NonemptyItems])
    hne'
  simp only [itemsWord, List.flatMap_nil, List.length_nil, List.nil_append, List.append_nil, a₅] at this
  exact ⟨hits, this.1, this.2⟩

end Fits

end SymPlGH.Paper.Section14Record
