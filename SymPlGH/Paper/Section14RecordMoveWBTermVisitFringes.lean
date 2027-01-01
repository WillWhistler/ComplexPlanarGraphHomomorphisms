module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitVerts

/-!
# The unshaded bigon on records: the hanging trees after the visit (Theorem 14.10, `The diagram`)

On an edge of `F₁` every hanging tree of the record gets a crossing by `PQ` at its root
(`WBVisitKeys.stretchAfter`), and every fringe tree of the state the strip of its visit (`replayFringes`): they match
when the old ones match and the new crossings name the sides of the visits (`fringes_after`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A crossing at the root of a matching hanging tree matches the strip of its visit.** -/
theorem merged_crossing_root {ws : WordProgram} {nm : Naming} {g : RTree} {T : CTree} {κ P : ℕ} {x y : List ℕ}
    (hold : CTree.Merged (g.toCTree ws nm) T.clean) (hW : ws.word P ≠ [])
    (hx : names nm κ nearSide 0 (ws.word P).length = x) (hy : names nm κ farSide 0 (ws.word P).length = y) :
    CTree.Merged ((RTree.crossing κ P false g).toCTree ws nm) (CTree.strip (ws.word P) x y T).clean := by
  show CTree.Merged (CTree.strip (crossWord ws P false) _ _ _) _
  rw [CTree.clean_strip _ (fun h => hW h.1)]
  have := CTree.Merged.strip [(ws.word P, x, y)] _ _ (List.cons_ne_nil _ _)
    (fun z hz => by
      rw [List.mem_singleton] at hz; subst hz
      exact ⟨by rw [← hx, length_names], by rw [← hy, length_names]⟩) hold
  simpa [stackWord, stackA, stackB, stackOn, crossWord, hx, hy] using this

/-- **The hanging trees of an edge of `F₁` after the visit match the replayed fringes**: the `j`-th tree gets the
crossing with the key `κ j`, whose sides are the sides of the visit of the `j`-th fringe. -/
theorem fringes_after {Kt : OpenKit} {ws : WordProgram} {nm nm' : Naming} {P : ℕ} (hW : ws.word P ≠ [])
    (κ : ℕ → ℕ) : ∀ (fs : List (Bool × CTree)) (gs : List (Bool × RTree)) (xys : List (List ℕ × List ℕ)),
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) fs gs →
    xys.length = fs.length →
    (∀ g ∈ gs, ∀ k ∈ g.2.keys, nm' k = nm k) →
    (∀ j (h : j < xys.length), names nm' (κ j) nearSide 0 (ws.word P).length = xys[j].1 ∧
      names nm' (κ j) farSide 0 (ws.word P).length = xys[j].2) →
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm')) (replayFringes (ws.word P) fs xys)
      (gs.mapIdx fun j g => (g.1, RTree.crossing (κ j) P false g.2))
  | [], [], [], _, _, _, _ => by simp [replayFringes]
  | f :: fs, g :: gs, xy :: xys, .cons hfg hr, hl, hk, hn => by
    simp only [replayFringes, List.mapIdx_cons]
    refine .cons ⟨hfg.1, CTree.matches_of_merged Kt f.1 ?_⟩ ?_
    · have hold := hfg.2.2
      rw [← RTree.toCTree_congr ws nm nm' g.2 (hk g List.mem_cons_self)] at hold
      obtain ⟨h₁, h₂⟩ := hn 0 (by simp)
      exact merged_crossing_root hold hW h₁ h₂
    · exact fringes_after hW (fun j => κ (j + 1)) fs gs xys hr (by simpa using hl)
        (fun g' hg' => hk g' (List.mem_cons_of_mem _ hg'))
        (fun j h => hn (j + 1) (by simp; omega))
  | [], _ :: _, _, h, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _ => by cases h
  | [], [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hl, _, _ => by simp at hl

end SymPlGH.Paper.Section14Record
