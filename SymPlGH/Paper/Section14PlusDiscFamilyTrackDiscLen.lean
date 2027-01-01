module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrackLen
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

/-! The length of the symbolic insertion trace as a function of its input disc. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

mutual

/-- Each visited token gives at most four steps. The action is one of the
five terminal actions. -/
theorem sInsTrace_length : ∀ (d : SDisc P) (n : ℕ),
    (sInsTrace Cat ws d n).1.length ≤ 4 * (Disc.stoks Cat ws d).length ∧ (sInsTrace Cat ws d n).2 ≤ 4
  | .local p lam b, n => by
      have ih := sBodyInsTrace_length b n
      cases lam <;> rw [sInsTrace, Disc.stoks] <;> split_ifs <;>
        simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  | .wrap p Y chi d, n => by
      have ih := sInsTrace_length d (n - sWLen Cat ws Y)
      rw [sInsTrace, Disc.stoks]
      split_ifs <;> simp only [List.length_append, wrapStepsT, List.length_cons, List.length_nil] <;> omega
  | .bend Y, n => by
      rw [sInsTrace, Disc.stoks]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  | .pairing d L Y R pp, n => by
      have ih := sInsTrace_length d n
      have ih' := sInsTrace_length d (n + 2 * sWLen Cat ws Y)
      rw [sInsTrace, Disc.stoks]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  | .bendFront p d Y, n => by
      have ih := sInsTrace_length d n
      rw [sInsTrace, Disc.stoks]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem sBodyInsTrace_length : ∀ (b : SBody P) (n : ℕ),
    (sBodyInsTrace Cat ws b n).1.length ≤ 4 * (Body.stoks Cat ws b).length ∧
      (sBodyInsTrace Cat ws b n).2 ≤ 4
  | .nil, _ => by rw [sBodyInsTrace, Body.stoks]; simp only [List.length_cons, List.length_nil]; omega
  | .disc d r, n => by
      have ih := sInsTrace_length d n
      have ih' := sBodyInsTrace_length r (n - sFrontLen Cat ws d)
      rw [sBodyInsTrace, Body.stoks]
      split_ifs <;> simp only [List.length_append, List.length_cons] <;> omega
  | .leg w r, n => by
      have ih := sBodyInsTrace_length r (n - sWLen Cat ws w)
      rw [sBodyInsTrace, Body.stoks]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

end

private theorem cup_steps_size (l : List Step) : stepsBits.size l ≤ 6 * l.length + 2 := by
  induction l with
  | nil => decide
  | cons s l ih =>
    have hs : stepBits.size s ≤ 2 := by cases s <;> decide
    simp only [stepsBits, listBitEncoding_size_cons', List.length_cons] at ih ⊢
    omega

theorem sInsTrace_size (d : SDisc P) (n : ℕ) :
    cupTraceB.size (sInsTrace Cat ws d n) ≤ 1024 * ((Disc.stoks Cat ws d).length + 1) := by
  obtain ⟨hl, hn⟩ := sInsTrace_length Cat ws d n
  have hs := cup_steps_size (sInsTrace Cat ws d n).1
  have hb : NB.size (sInsTrace Cat ws d n).2 ≤ 3 :=
    (natBitEncoding_size_mono hn).trans (by decide)
  rw [cupTraceB, prodBitEncoding_size]
  omega


end SymPlGH.Paper.Section14Record
