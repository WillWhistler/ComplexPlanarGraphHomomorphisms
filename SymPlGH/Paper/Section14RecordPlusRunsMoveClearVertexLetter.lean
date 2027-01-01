module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexJoinFwd
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp

/-!
# The letters of the cleared diagram go back to letters (Theorem 14.10, Lemma 14.23)

A letter of the cleared diagram goes back (`Record.cvBack`) to a letter of the diagram with the program of the clearing
written first (`cvLetter`): a letter of a content traces to a letter of the old content, or to a letter of a cup, read
at a place of the reading; a side of an item of the chains goes to the old letter of its atom, of an old crossing or
readout leaf of the tree of the vertex; a side of an item of the other trees stays.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **A letter that traces to a letter of the original expression traces to a letter of it.** -/
theorem traceR_runLetter (ws W : WordProgram) (x : CExpr Pd.R.signature) :
    ∀ (ss : List PlusCatalogue.CupData) (u v : ℕ × ℕ), RunLetter W (Cat.cupChainR ws x ss) u →
      Cat.traceR ws W x ss u = .inl v → RunLetter W x v
  | [], u, v, h, e => by
    simp only [PlusCatalogue.traceR, Sum.inl.injEq] at e
    subst e
    simpa [PlusCatalogue.cupChainR] using h
  | s :: ss, u, v, h, e => by
    simp only [PlusCatalogue.traceR] at e
    split_ifs at e with h1 h2
    · rw [PlusCatalogue.cupChainR, runLetter_comp0] at h
      rcases h with ⟨-, h⟩ | ⟨hl, -⟩
      · exact traceR_runLetter ws W x ss u v h e
      · omega
    · split at e
      next vb hvb =>
        exact traceR_runLetter ws W x ss vb.1 v (runTgt_letter (ws := W) _ 0 vb (List.mem_of_getElem? hvb)) e
      all_goals cases e
    all_goals cases e

/-- The old letter of a letter of a list of atoms with stacks: of an old atom, or of the stack of a cup. -/
theorem backL_cases (W : WordProgram) : ∀ (A : List PAtom) {k : ℕ} {a : RItem × Bool × ℕ},
    backL Cat W A k = some a → ∃ c ∈ A, (c = .old a.1 a.2.1 ∧ a.2.2 < c.flen Cat W) ∨
      ∃ P S, c.cupOf = some (P, S) ∧ ∃ m, locateA Cat W S m = some a
  | [], _, _, h => by simp [backL] at h
  | c :: A, k, a, h => by
    unfold backL at h
    split_ifs at h with hk
    · refine ⟨c, List.mem_cons_self, ?_⟩
      cases c with
      | old it inv =>
        simp only [PAtom.back, Option.some.injEq] at h
        subst h
        exact .inl ⟨rfl, hk⟩
      | cupA P S => simp only [PAtom.back] at h; exact .inr ⟨P, S, rfl, _, h⟩
      | cupB P S => simp only [PAtom.back] at h; exact .inr ⟨P, S, rfl, _, h⟩
      | gapM g => simp [PAtom.back] at h
      | corner c => simp [PAtom.back] at h
    · obtain ⟨c', hc', h'⟩ := backL_cases W A h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

theorem RItem.unren_node (b : ℕ) (it : RItem) : (it.unren b).node = it.node := by
  unfold RItem.unren; split <;> rfl

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

theorem hub_old_mem {tk : CTok × List PAtom} (htk : tk ∈ r.hubTok x) {it : RItem} {inv : Bool}
    (h : PAtom.old it inv ∈ tk.2) : CAtom.old it inv ∈ (r.cvTree x).oatoms := by
  have hm : PAtom.old it inv ∈ (r.cvTree x).midP [] none r.cvState := by
    rw [← hubTok_atoms hs hS hd]
    exact List.mem_flatMap.mpr ⟨tk, htk, h⟩
  have hA : CAtom.old it inv ∈ (r.cvTree x).midA none r.cvState := by
    rw [← RTree.midP_erase [] none]
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [← RTree.clean_midA none (r.cvTree x) r.cvState]
  exact List.mem_filter.mpr ⟨hA, rfl⟩

/-- **The old letter of a letter of a token is a letter of an old atom of the re-rooted tree.** -/
theorem backL_hub {tk : CTok × List PAtom} (htk : tk ∈ r.hubTok x) {k : ℕ} {a : RItem × Bool × ℕ}
    (h : backL Cat ws tk.2 k = some a) :
    CAtom.old a.1 a.2.1 ∈ (r.cvTree x).oatoms ∧ a.2.2 < (CAtom.old a.1 a.2.1).flen Cat ws := by
  obtain ⟨c, hc, ⟨e, hk⟩ | ⟨P, S, hcS, m, hm⟩⟩ := backL_cases Cat ws tk.2 h
  · subst e
    exact ⟨hub_old_mem K hs hS hd htk hc, hk⟩
  · obtain ⟨it, inv, o⟩ := a
    obtain ⟨hmS, hlt⟩ := locateA_mem Cat ws S hm
    exact ⟨(hubTok_cup_stack hs hS hd htk hc hcS _ hmS).1, hlt⟩

/-- **An old letter of the re-rooted tree is a letter of the diagram before the clearing.** -/
theorem oldPos_letter {it : RItem} {inv : Bool} {o : ℕ}
    (ha : CAtom.old it inv ∈ (r.cvTree x).oatoms) (hk : o < (CAtom.old it inv).flen Cat ws) :
    Record.WLetter Cat K (r.clearGrown x) (oldPos r.freshKey (it, inv, o)) := by
  have hws := Record.clearGrown_program_eq hd
  have hu := cvTree_unren_mem hs hS ha rfl (fun c h => by cases h)
  have e : ∃ inv', CAtom.unren r.freshKey (.old it inv) = .old (it.unren r.freshKey) inv' := by
    by_cases hb : r.freshKey ≤ it.key
    · exact ⟨!inv, by simp [CAtom.unren, hb]⟩
    · exact ⟨inv, by simp [CAtom.unren, RItem.unren, hb]⟩
  obtain ⟨inv', e⟩ := e
  rw [e] at hu
  have hnode := RItem.unren_node r.freshKey it
  have hlen : (CAtom.old it inv).flen Cat ws = (Cat.flatW (ws.word it.node)).length := by
    obtain ⟨κ₀, s₀, p₀⟩ := it
    rcases s₀ with _ | _ | _
    · simp [CAtom.flen, CAtom.word, itemWordS]
    · exact flen_old_side Cat ws κ₀ p₀ false inv
    · exact flen_old_side Cat ws κ₀ p₀ true inv
  rw [hlen] at hk
  unfold oldPos
  simp only
  generalize hg : it.unren r.freshKey = it' at hu hnode
  obtain ⟨κ, s, p⟩ := it'
  simp only at hnode
  have hk' : o < Record.itemLen Cat (r.clearGrown x) p := by
    rw [Record.itemLen, hws, hnode]; exact hk
  rcases s with _ | s'
  · have hr := (RTree.readout_mem_ritems _ κ p).mp (mem_oatoms_ritems hu)
    obtain ⟨d, hdm⟩ := hr
    exact .inr ⟨p, d, (hub_readout_grown hs hS hd hdm).1, rfl, hk'⟩
  · refine .inl ⟨p, hub_crossing_grown hs hS hd hu, ?_, hk'⟩
    cases s' <;> simp [RItem.sideCode, nearSide, farSide]

/-- **A side that takes part in the cleared diagram goes back to a letter.** -/
theorem cvLetter_side (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k)) :
    Record.WLetter Cat K (r.clearGrown x) (r.cvBack Cat K x ws (.side κ c k)) := by
  rw [cvBack_side' Cat K hd hreg]
  rcases cvRegSide Cat K hs hS hd hS' hreg with ⟨it, Ch, a, hCh, rfl, rfl, hcc, ha⟩ | ⟨hcc, hat, it, hit, rfl, rfl, hlt⟩
  · simp only [Record.cvBackSide', hcc, ha]
    obtain ⟨hm, hk⟩ := backL_hub Cat K hs hS hd hCh ha
    exact oldPos_letter Cat K hs hS hd hm hk
  · simp only [Record.cvBackSide', hcc, if_neg hat]
    obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
    have hT₀ := otherTrees_sub K hs hS hd hT
    have hl : Record.itemLen Cat (r.clearVertex x) it.node = Record.itemLen Cat (r.clearGrown x) it.node := by
      simp [Record.itemLen, Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
    rw [hl] at hlt
    obtain ⟨κ, s, p⟩ := it
    rcases s with _ | _ | _
    · obtain ⟨d, hdm⟩ := (RTree.readout_mem_ritems T κ p).mp hiT
      exact .inr ⟨p, d, List.mem_flatMap.mpr ⟨T, hT₀, hdm⟩, rfl, hlt⟩
    · exact .inl ⟨p, List.mem_flatMap.mpr ⟨T, hT₀, (RTree.near_mem_ritems_iff T κ p).mp hiT⟩, by simp [RItem.sideCode, nearSide, farSide], hlt⟩
    · exact .inl ⟨p, List.mem_flatMap.mpr ⟨T, hT₀, (RTree.far_mem_ritems_iff T κ p).mp hiT⟩, by simp [RItem.sideCode, nearSide, farSide], hlt⟩

/-- **A letter of a content of the cleared diagram goes back to a letter.** -/
theorem cvLetter_content (hS' : StageInv K letters (r.clearVertex x))
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ} {y : ℕ × ℕ}
    (h : Record.WLetter Cat K (r.clearVertex x) (.content f y)) :
    Record.WLetter Cat K (r.clearGrown x) (r.cvBack Cat K x ws (.content f y)) := by
  rw [cvBack_content Cat K hd (.inl h)]
  obtain ⟨hf', hrl⟩ := h
  have hf : f < r.faces.length := by rwa [clearVertex_faces_length] at hf'
  obtain ⟨θ, hE, -, -, hnew, hcov⟩ := cvAlign Cat K hd hAlign hf
  rw [Record.clearVertex_program hd, hE] at hrl
  unfold Record.cvBackContent
  cases ht : Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse y with
  | inl y₀ =>
    refine ⟨by rw [clearGrown_faces]; exact hf, ?_⟩
    rw [Record.clearGrown_program_eq hd]
    rw [PlusCatalogue.chainE_eq_cupChainR] at hrl
    exact traceR_runLetter Cat ws _ _ _ y y₀ hrl ht
  | inr u =>
    obtain ⟨j, vb, hj, hu, hθ⟩ := hcov y u hrl ht
    have hjl : j < (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    obtain ⟨vb', u', hvb', hu', jA, jB, vbA, vbB, tA, tB, -, -, -, hsA, -, hvA, -, hrA, -⟩ := hnew j hjl hθ
    rw [hj] at hvb'
    cases hvb'
    rw [hu] at hu'
    cases hu'
    have hex : ∃ t, r.CupRead Cat K x ws f u t := ⟨tA, jA, vbA, hsA, by rw [hE]; exact hvA, hrA⟩
    simp only
    rw [dif_pos hex]
    obtain ⟨j', vb'', hs', hv', -⟩ := hex.choose_spec
    have hjn : Record.WJoin Cat K (r.clearVertex x) (.content f vb''.1)
        (.side hex.choose.1 hex.choose.2.1 hex.choose.2.2) :=
      ⟨hf', j', vb''.2, by rw [Record.clearVertex_program hd]; simpa using hv', by simpa using hs'⟩
    have hreg : Record.WRegular Cat K (r.clearVertex x) (.side hex.choose.1 hex.choose.2.1 hex.choose.2.2) :=
      .inr (.inr (.inr ⟨_, hjn⟩))
    have := cvLetter_side Cat K hs hS hd hS' hreg
    rwa [cvBack_side' Cat K hd hreg] at this

/-- **The letters of the cleared diagram go back to letters.** -/
theorem cvLetter (hS' : StageInv K letters (r.clearVertex x))
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (w : WPos)
    (h : Record.WLetter Cat K (r.clearVertex x) w) :
    Record.WLetter Cat K (r.clearGrown x) (r.cvBack Cat K x ws w) := by
  cases w with
  | content f y => exact cvLetter_content Cat K hs hS hd hS' hAlign h
  | side κ c k => exact cvLetter_side Cat K hs hS hd hS' (.inl h)

end Hub

end SymPlGH.Paper.Section14Record
