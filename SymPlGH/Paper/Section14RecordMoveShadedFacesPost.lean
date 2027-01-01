module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesPreValue
public import SymPlGH.Paper.Section14RecordMoveShadedFacesSides

/-!
# The merged content after the closings against the cleaned state (proof of Lemma 14.23)

The strip pairs of a well-formed tree have sides of equal lengths (`CTree.stripPairs_lengths`). The closings of the
removed crossings and the sums of the cleaning over strip pairs with the same sides and atoms agree, when the contents
they close agree at every labelling visiting the closed legs (`close_transfer`). So the merged face after the cleaning
reads the merged content after the closings (`sb_post_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem CTree.stripPairs_lengths {K : StrandKit} {letters : List ℕ} {q : List ℕ × List ℕ} :
    ∀ {T : CTree}, T.WF K letters → q ∈ T.stripPairs → q.1.length = q.2.length
  | .copy cs, h, hq => CForest.stripPairs_lengths (cs := cs) h hq
  | .strip W a b c, h, hq => by
    simp only [CTree.stripPairs, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1.trans h.2.1.symm
    · exact CTree.stripPairs_lengths h.2.2.2 hq
  | .decoder _ _, _, hq => by simp [CTree.stripPairs] at hq
  | .leaf _, _, hq => by simp [CTree.stripPairs] at hq

theorem CForest.stripPairs_lengths {K : StrandKit} {letters : List ℕ} {q : List ℕ × List ℕ} :
    ∀ {cs : CForest}, cs.WF K letters → q ∈ cs.stripPairs → q.1.length = q.2.length
  | .nil, _, hq => by simp [CForest.stripPairs] at hq
  | .cons t rest, h, hq => by
    simp only [CForest.stripPairs, List.mem_append] at hq
    rcases hq with hq | hq
    · exact CTree.stripPairs_lengths h.1 hq
    · exact CForest.stripPairs_lengths h.2 hq
end

/-- **The strip pairs of an unmarked state have sides of equal lengths.** -/
theorem hasStrip_lengths {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ}
    {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D}
    (hu : UInv Kt letters decs PM st) {p : List ℕ × List ℕ} (h : st.HasStrip p) : p.1.length = p.2.length := by
  rcases h with ⟨v, hv, hp⟩ | ⟨e, -, f, hf, hp⟩
  · exact CTree.stripPairs_lengths (hu.tree_ok v hv).1 hp
  · exact CTree.stripPairs_lengths (hu.fringe_ok e f hf).2.1 hp

theorem closePairs_lengths (ws : WordProgram) (nm : Naming) (l : List (ℕ × ℕ × Bool)) :
    ∀ q ∈ closePairs ws nm l, q.1.length = q.2.length := by
  intro q hq
  rw [closePairs_eq_reverse, List.mem_reverse] at hq
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
  simp [crossPair, length_names]

/-- **The closings against the sums of the cleaning**: the closings of the removed crossings of one content and the
sum over strip pairs with the same sides and atoms of another agree, when the two contents agree at every labelling
visiting the closed legs. -/
theorem close_transfer (rg : ℕ → ℕ) (ws : WordProgram) (nm : Naming) (l : List (ℕ × ℕ × Bool))
    {ps : List (List ℕ × List ℕ)} (hsides : (closeNames ws nm l).Perm (pairSides ps))
    (hnd : (closeNames ws nm l).Nodup) (hatoms : (atomsOf (closePairs ws nm l)).Perm (atomsOf ps))
    (hp : ∀ p ∈ ps, p.1.length = p.2.length) (F G : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hFG : ∀ ℓ', Visits rg (pairSides ps) ℓ ℓ' → F ℓ' = G ℓ') :
    sumVars rg (closeNames ws nm l) (fun ℓ' => closeCups ws nm l ℓ' * F ℓ') ℓ =
      sumVars rg (pairSides ps) (fun ℓ' => pairCups ps ℓ' * G ℓ') ℓ := by
  rw [sumVars_close_atoms rg ws nm l hsides hnd hatoms (closePairs_lengths ws nm l) hp F ℓ]
  exact sumVars_congr_on rg _ _ _ ℓ fun ℓ' hv => by rw [hFG ℓ' hv]

end SymPlGH.Paper.Section14Record
