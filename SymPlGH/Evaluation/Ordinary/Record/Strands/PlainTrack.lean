module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainPrograms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFrames

/-!
# The strands of the plain roles read at their tags

See Lemma 17.27. A reader letter at a transition keeps its strand at
that transition and needs it there (`TrLetter g g`). So a program preceded by reader letters on all its input strands
(`readerTMoves`) has, at every nonzero kernel entry, every input strand at the transition of its reader letter
(`diag_track`). For a line swap read at its tags the crossings and the transition-keeping letter then carry these
transitions to the output strands, where the marks of the lines, letters at the transitions of the lines, keep them
(`swapProgram_track`); for a collected block read at its tag the strands of `A` keep the transition of its reader
(`blockProgram_track`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

section Track

variable {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- **The tracked reader letters of a letter on its strands** from a position, at one transition. -/
def readerTMoves (pos : ℕ) (A : ℕ → Matrix (Fin sd) (Fin sd) K) (g : G) (m : ℕ) : List (TMove K sd G) :=
  (List.range m).map fun j => .mat (pos + j) (A j) g g

/-- The reader moves preserve the transport letters. -/
theorem readerTMoves_good (pos : ℕ) (A : ℕ → Matrix (Fin sd) (Fin sd) K) (g : G) (m : ℕ)
    (hA : ∀ j, TrLetter crd (A j) g g) : ∀ μ ∈ readerTMoves pos A g m, μ.Good crd := by
  intro μ hμ
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hμ
  exact hA j

/-- The reader moves are diagonal moves. -/
theorem readerTMoves_diag (pos : ℕ) (A : ℕ → Matrix (Fin sd) (Fin sd) K) (g : G) (m : ℕ) :
    ∀ μ ∈ readerTMoves pos A g m, ∃ i B h, μ = TMove.mat i B h h := by
  intro μ hμ
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hμ
  exact ⟨_, _, _, rfl⟩

/-- **Letters keeping their strand at one transition**: they need their strands at that transition and leave the
transitions unchanged. -/
theorem diag_track : ∀ (μs : List (TMove K sd G)), (∀ μ ∈ μs, ∃ i B h, μ = TMove.mat i B h h) →
    ∀ L : List (Option G), needsAll μs L → afterAll μs L = L ∧ ∀ μ ∈ μs, μ.needs L
  | [], _, _, _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | μ :: μs, hd, L, ⟨hμ, hrest⟩ => by
    obtain ⟨i, B, h, rfl⟩ := hd μ List.mem_cons_self
    have hL : (TMove.mat i B h h).after L = L := by
      simp only [TMove.needs] at hμ
      obtain ⟨hi, hg⟩ := List.getElem?_eq_some_iff.1 hμ
      simp only [TMove.after]
      rw [← hg]
      exact List.set_getElem_self hi
    rw [hL] at hrest
    obtain ⟨ih1, ih2⟩ := diag_track μs (fun μ' h' => hd μ' (List.mem_cons_of_mem _ h')) L hrest
    refine ⟨by simp only [afterAll]; rw [hL]; exact ih1, fun μ' hμ' => ?_⟩
    rcases List.mem_cons.1 hμ' with rfl | h'
    · exact hμ
    · exact ih2 μ' h'

/-- The reader moves need only the stated transitions. -/
theorem readerTMoves_needs (pos : ℕ) (A : ℕ → Matrix (Fin sd) (Fin sd) K) (g : G) (m : ℕ) (L : List (Option G))
    (h : ∀ μ ∈ readerTMoves pos A g m, μ.needs L) : ∀ j < m, L[pos + j]? = some (some g) := by
  intro j hj
  exact h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-- **A line swap read at its tags**: at a nonzero kernel entry the strands of each line are at its transition on the
input, and the strands of the second line come first on the output, where the marks of the lines keep them. -/
theorem swapProgram_track (A₁ A₂ M₁ M₂ : ℕ → Matrix (Fin sd) (Fin sd) K) (t₁ t₂ : G) (h₁ : ∀ j, TrLetter crd (A₁ j) t₁ t₁)
    (h₂ : ∀ j, TrLetter crd (A₂ j) t₂ t₂) (hM₁ : ∀ j, TrLetter crd (M₁ j) t₁ t₁) (hM₂ : ∀ j, TrLetter crd (M₂ j) t₂ t₂)
    (S : Matrix (Fin sd) (Fin sd) K) (hS : KeepLetter crd S) (xs ys : List (Fin sd)) (hx : xs.length = 4)
    (hk : kern par ((readerTMoves 0 A₁ t₁ 2 ++ readerTMoves 2 A₂ t₂ 2).map TMove.toMove ++ swapMoves (G := G) S ++
      (readerTMoves 0 M₂ t₂ 2 ++ readerTMoves 2 M₁ t₁ 2).map TMove.toMove) ys xs ≠ 0) :
    trList crd xs = [some t₁, some t₁, some t₂, some t₂] ∧ trList crd ys = [some t₂, some t₂, some t₁, some t₁] := by
  have h0 : SuppIn (delta (K := K) xs) fun w => True ∧ trList crd w = trList crd xs :=
    suppIn_mono (suppIn_delta xs) fun w hw => ⟨trivial, by rw [hw]⟩
  have hgood : ∀ μ ∈ readerTMoves 0 A₁ t₁ 2 ++ readerTMoves 2 A₂ t₂ 2, μ.Good crd := by
    intro μ hμ
    rcases List.mem_append.1 hμ with h | h
    · exact readerTMoves_good crd 0 A₁ t₁ 2 h₁ μ h
    · exact readerTMoves_good crd 2 A₂ t₂ 2 h₂ μ h
  have hdiag : ∀ μ ∈ readerTMoves 0 A₁ t₁ 2 ++ readerTMoves 2 A₂ t₂ 2, ∃ i B h, μ = TMove.mat i B h h := by
    intro μ hμ
    rcases List.mem_append.1 hμ with h | h
    · exact readerTMoves_diag 0 A₁ t₁ 2 μ h
    · exact readerTMoves_diag 2 A₂ t₂ 2 μ h
  have hgoodM : ∀ μ ∈ readerTMoves 0 M₂ t₂ 2 ++ readerTMoves 2 M₁ t₁ 2, μ.Good crd := by
    intro μ hμ
    rcases List.mem_append.1 hμ with h | h
    · exact readerTMoves_good crd 0 M₂ t₂ 2 hM₂ μ h
    · exact readerTMoves_good crd 2 M₁ t₁ 2 hM₁ μ h
  have hdiagM : ∀ μ ∈ readerTMoves 0 M₂ t₂ 2 ++ readerTMoves 2 M₁ t₁ 2, ∃ i B h, μ = TMove.mat i B h h := by
    intro μ hμ
    rcases List.mem_append.1 hμ with h | h
    · exact readerTMoves_diag 0 M₂ t₂ 2 μ h
    · exact readerTMoves_diag 2 M₁ t₁ 2 μ h
  have h1 := track_run crd par _ hgood h0
  have h2 := track_run crd par (swapCrosses (G := G) (K := K) (sd := sd)) (by simp [swapCrosses, TMove.Good]) h1
  have h3 := trackRun_keep crd par [(0, S)] (by simpa using hS) h2
  have h4 := track_run crd par _ hgoodM h3
  rw [swapMoves, kern, run_append, run_append, run_append] at hk
  obtain ⟨⟨⟨⟨-, hneeds⟩, -⟩, hneedsM⟩, hy⟩ := h4 ys (by simpa using hk)
  obtain ⟨hafter, hμs⟩ := diag_track _ hdiag _ hneeds
  have n1 := readerTMoves_needs 0 A₁ t₁ 2 (trList crd xs) fun μ h => hμs μ (List.mem_append_left _ h)
  have n2 := readerTMoves_needs 2 A₂ t₂ 2 (trList crd xs) fun μ h => hμs μ (List.mem_append_right _ h)
  have hxs : trList crd xs = [some t₁, some t₁, some t₂, some t₂] := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 4
    · interval_cases i
      · simpa using n1 0 (by norm_num)
      · simpa using n1 1 (by norm_num)
      · simpa using n2 0 (by norm_num)
      · simpa using n2 1 (by norm_num)
    · rw [List.getElem?_eq_none (by simp [trList, hx]; omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨hxs, ?_⟩
  rw [hafter, afterAll_swapCrosses _ (by rw [hxs]; rfl), hxs] at hneedsM hy
  rw [hy, (diag_track _ hdiagM _ hneedsM).1]
  rfl

end Track

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
