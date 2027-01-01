module

public import SymPlGH.Paper.Section44QueryTrimTransfer
public import SymPlGH.Decision.Compile.Bal.Graded.OddSound
public import SymPlGH.Decision.Bounded.QueryCover

/-!
# Theorem 44.4: validity of a shape with the queries that it reads

Section 41.4, (VB1): validity reads the queries of a shape only through the universal diagram lists of the completion
and through the presence of the queries of the tested spaces of its layout and of its decoding entries (`qHas`). So
the shape with the queries kept at keys containing those of the tested spaces is valid exactly when the shape is
(`gValid_trimQ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

set_option smartUnfolding false

namespace Shape

variable (s : Shape)

/-- **A query of a completed shape with normalized keys is present** exactly when its normalized key is listed. -/
theorem qHas_fill {Q : List (List ℕ × List ℕ)} (hn : ∀ k ∈ Q, Prog.nrm s k.1 = k.1 ∧ Prog.nrm s k.2 = k.2)
    (u v : List ℕ) :
    qHas (s.withQueries (Q.map fun k => (k.1, k.2, s.univQ k.1 k.2))) u v = decide ((Prog.nrm s u, v) ∈ Q) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  change (Q.map fun k => (k.1, k.2, s.univQ k.1 k.2)).any (fun e => decide (Prog.nrm s e.1 = Prog.nrm s u) &&
    decide (Prog.nrm s e.2.1 = v)) = true ↔ _
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    have e : k = (Prog.nrm s u, v) := Prod.ext ((hn k hk).1.symm.trans h1) ((hn k hk).2.symm.trans h2)
    exact e ▸ hk
  · intro h
    exact ⟨_, h, s.nrm_nrm u, (hn _ h).2⟩

/-- The tested spaces read at two query lists agree when the queries of their keys are present at both or at
neither. -/
theorem queriesPresent_withQueries {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (w : Space)
    (h : ∀ k ∈ s.spaceKeys w, qHas (s.withQueries q₁) k.1 k.2 = qHas (s.withQueries q₂) k.1 k.2) :
    queriesPresent (s.withQueries q₁) w = queriesPresent (s.withQueries q₂) w := by
  rw [Bool.eq_iff_iff, ← spaceKeys_iff, ← spaceKeys_iff]
  exact forall₂_congr fun k hk => by rw [h k hk]

set_option maxHeartbeats 4000000 in
/-- **The block checks at two query lists** agree when both lists carry their universal diagram lists and the
queries of the tested spaces agree. -/
theorem blkOK_withQueries {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (lay : RowsLayout)
    (hu₁ : (s.withQueries q₁).univB = true) (hu₂ : (s.withQueries q₂).univB = true)
    (h : ∀ t ∈ testsAtFn s lay [], queriesPresent (s.withQueries q₁) t.1 = queriesPresent (s.withQueries q₂) t.1) :
    blkOK (s.withQueries q₁) lay = blkOK (s.withQueries q₂) lay := by
  unfold blkOK
  rw [hu₁, hu₂]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun t ht => by rw [h t ht]

set_option maxHeartbeats 4000000 in
/-- **The checks of the decoding at two query lists** agree when the queries of the tested spaces of the decoding
entries agree. -/
theorem decOK_withQueries {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (g : GPart) (lay : Cols.ColsLayout)
    (h : ∀ e ∈ decEntsLay s g lay, queriesPresent (s.withQueries q₁) e.1 = queriesPresent (s.withQueries q₂) e.1) :
    decOK (s.withQueries q₁) g lay = decOK (s.withQueries q₂) g lay := by
  unfold decOK
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun e he => ?_
  rw [show queriesPresent (s.withQueries q₁) e.1 = queriesPresent (s.withQueries q₂) e.1 from h e he]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The checks of the odd branch at two query lists** agree when both lists carry their universal diagram lists
and the queries of the tested spaces of the layout (no bridges) or of the decoding entries (bridges) agree. -/
theorem oddRV_withQueries {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (c : SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (g : GPart)
    (hu₁ : (s.withQueries q₁).univB = true) (hu₂ : (s.withQueries q₂).univB = true)
    (h : ∀ lay, s.layout Cols.ColsLayout = some lay →
      (∀ t ∈ testsAtFn s lay.toRows [], queriesPresent (s.withQueries q₁) t.1 = queriesPresent (s.withQueries q₂) t.1) ∧
      ∀ e ∈ decEntsLay s g lay, queriesPresent (s.withQueries q₁) e.1 = queriesPresent (s.withQueries q₂) e.1) :
    oddRV oddMoreW c w (s.withQueries q₁) g = oddRV oddMoreW c w (s.withQueries q₂) g := by
  unfold oddRV
  change (s.layout Cols.ColsLayout).elim false _ = (s.layout Cols.ColsLayout).elim false _
  cases hl : s.layout Cols.ColsLayout with
  | none => rfl
  | some lay =>
    obtain ⟨h1, h2⟩ := h lay hl
    simp only [Option.elim]
    split_ifs
    · unfold oddRVplain
      rw [s.blkOK_withQueries lay.toRows hu₁ hu₂ h1]
      unfold OddPal.oddCheckW
      rfl
    · unfold oddRVbrg
      rw [s.decOK_withQueries g lay h2]
      unfold blkShapeOK OddPal.oddCheckW
      rw [hu₁, hu₂]
      rfl

end Shape

/-! ### The queries of the library's skeleton have normalized keys -/

set_option smartUnfolding true

/-- The letters of a word in letter numbers are below `N`. -/
def wLt (N : ℕ) : Word ℕ → Prop
  | .empty => True
  | .letter c => c < N
  | .tensor U V => wLt N U ∧ wLt N V

/-- The words of the enumeration `wordsD N D` have letters below `N`. -/
theorem wLt_of_mem_wordsD {N : ℕ} : ∀ (D : ℕ) (W : Word ℕ), W ∈ SymPlGH.Decision.Bounded.wordsD N D → wLt N W
  | 0, W, h => by
    simp only [SymPlGH.Decision.Bounded.wordsD, List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with rfl | ⟨c, hc, rfl⟩
    · trivial
    · exact hc
  | D + 1, W, h => by
    simp only [SymPlGH.Decision.Bounded.wordsD, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.mem_flatMap] at h
    rcases h with (rfl | ⟨c, hc, rfl⟩) | ⟨U, hU, V, hV, rfl⟩
    · trivial
    · exact hc
    · exact ⟨wLt_of_mem_wordsD D U hU, wLt_of_mem_wordsD D V hV⟩

/-- **The tokens of a word with letters below the number of symmetric letters are normalized.** -/
theorem nrm_encW_of_wLt (s : Shape) : ∀ (W : Word ℕ), wLt s.nsym W → Prog.nrm s (encW W) = encW W := by
  intro W hW
  unfold Prog.nrm
  rw [decW_encW]
  induction W with
  | empty => rfl
  | letter c =>
    have hc : c < s.nsym := hW
    simp [Prog.wcata, encW, hc]
  | tensor U V hU hV =>
    simp only [Prog.wcata, encW]
    rw [hU hW.1, hV hW.2]

/-- **The queries of all pairs of words of bounded depth have normalized keys.** -/
theorem nrm_allQ (s : Shape) (D : ℕ) :
    ∀ e ∈ SymPlGH.Decision.Bounded.allQ s.nsym D, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1 := by
  intro e he
  simp only [SymPlGH.Decision.Bounded.allQ, List.mem_flatMap, List.mem_map] at he
  obtain ⟨U, hU, V, hV, rfl⟩ := he
  exact ⟨nrm_encW_of_wLt s U (wLt_of_mem_wordsD D U hU), nrm_encW_of_wLt s V (wLt_of_mem_wordsD D V hV)⟩

end SymPlGH.Decision.Compile.Bal
