module

public import SymPlGH.Even.Direct.Elim.ElimEntrySorts

/-!
# Carried entries read at runs

See Lemmas 13.25, 14.23, 14.34 and 14.37, on the nodes of the elimination.

A carried entry of a state read at a right lift `ρ` is read at a run (`EntryAtRun`) when its member has the value of the
member of a run of a port, its letter is the segment of that run, and its variable reads, at its lift, a typed letter of
the sort of the letter of the segment at its running lift. An entry read at a run whose port is typed is at the sort of
its variable (`entSortAt_of_atRun`): the member of the run carries the start sort of its letter to the sort of the
letter at its running lift. So a state whose runs are typed at the lifts of its row and whose entries are read at runs
has its entries at their sorts (`entSortsL_of_atRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (addr : ℕ → ℕ)

/-- **A carried entry of a state read at the right lift `ρ` is read at a run** Lemmas 14.34 and 14.37: at a
run `i` of a port `k`, its member having the value of the member of the run at the leaves of the occurrences at `ρ`
and the frames at `ν`, its letter the segment of the run, and its variable, when the word of the segment is one letter,
reading at its lift a typed letter of the sort of that letter at the running lift of the run. -/
def EntryAtRun (ν : ℕ → H) (ρ : H) (z : List (ℕ × Bool) × NodeW R₀) (e : AccTerm × (ℕ × ℕ × Bool) × ℕ) : Prop :=
  ∃ k i, RunIdx z.1 z.2 k i ∧
    e.1.eval (leafTwAt T X ws z.2.1 ρ) ν = ((z.2.2.1.getD k []).getD i .one).eval (leafTwAt T X ws z.2.1 ρ) ν ∧
    (e.2.1.1, e.2.1.2.2) = (portSegsW segs (z.1.getD k (0, false))).getD i (0, false) ∧
    ∀ t' : DecoLetter, decoWordAt P e.2.1.1 e.2.1.2.2 = [t'] → ∀ (a : Fin R₀.letters) (l : H),
      (varLifts T X ws z.2.1 ρ)[e.2.2]? = some (some a, l) →
        RT.letterSort (T.lo l a) = RT.letterSort (T.lo (wordPerm T.σ (segsLetters X.letterOf P
          ((portSegsW segs (z.1.getD k (0, false))).take i)) * rowPortLift T X ws addr z.1 ρ k) (X.letterOf t'.1))

variable {T X ws st tw P segs addr}

variable (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st tw P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

include hsortR hone in
/-- **An entry read at a typed run is at the sort of its variable** (Lemmas 13.27 and 14.37). -/
theorem entSortAt_of_atRun {ν : ℕ → H} {ρ : H} {z : List (ℕ × Bool) × NodeW R₀}
    (hT : PortsTypedL T X ws st tw P segs addr ν ρ z) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (he : EntryAtRun T X ws P segs addr ν ρ z e) : EntSortAt T X ws st P ν z.2.1 ρ e := by
  obtain ⟨k, i, hidx, hm, hs, hl⟩ := he
  intro a l hlk t' hw
  have hrun := hT k i hidx
  unfold StRun SegTyped at hrun
  rw [← hs, ← hm] at hrun
  have h := sort_of_typesPort_one hsortR hone hw _ _ hrun
  rw [h]
  exact (hl t' hw a l hlk).symm

end Runs

end SymPlGH.Record.Direct
