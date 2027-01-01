module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrack

/-! Tracing the displacement of positions during cup insertion (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


/-- Appending trace steps along the descent. Neither the emitted prefix
of the disc nor the tokens after the current tree affect the trace. -/
def TracesTo (n : ℕ) (src : List (DTok P)) (z : CupTrace) : Prop :=
  ∀ (a b : List (DTok P)) (u : List Step) (j k : ℕ), src.length ≤ k →
    ((trackedTick Cat ws)^[k] ((a, src ++ b, n), u, j)).2 = (u ++ z.1, z.2)

private theorem traced_halt (a : List (DTok P)) (n k : ℕ) (z : CupTrace) :
    (trackedTick Cat ws)^[k] ((a, [], n), z) = ((a, [], n), z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

variable {Cat ws}

theorem traced_stop {n : ℕ} {t : DTok P} {ts : List (DTok P)} {z : CupTrace}
    (he : ∀ b, (cupEdit Cat ws [] n t (ts ++ b)).2.1 = [])
    (hz : ∀ b, cupFragment Cat ws n t (ts ++ b) = z) :
    TracesTo Cat ws n (t :: ts) z := by
  rintro a b u j (_ | k) hk
  · simp at hk
  rw [Function.iterate_succ_apply, List.cons_append]
  simp only [trackedTick, cupTick, hz]
  generalize h : cupEdit Cat ws [] n t (ts ++ b) = c
  obtain ⟨out,v,i⟩ := c
  have h₁ := he b
  rw [h] at h₁
  change v = [] at h₁
  subst v
  rw [traced_halt]

theorem traced_step {n m : ℕ} {t : DTok P} {ts sub : List (DTok P)} {z : CupTrace} (add : List Step)
    (ih : TracesTo Cat ws m sub z)
    (h : sub.length ≤ ts.length)
    (he : ∀ b, (cupEdit Cat ws [] n t (ts ++ b)).2 = (sub ++ b, m))
    (hz : ∀ b, (cupFragment Cat ws n t (ts ++ b)).1 = add) :
    TracesTo Cat ws n (t :: ts) (add ++ z.1, z.2) := by
  rintro a b u j (_ | k) hk
  · simp at hk
  rw [List.length_cons] at hk
  rw [Function.iterate_succ_apply, List.cons_append]
  simp only [trackedTick, cupTick, hz, he]
  rw [ih _ _ _ _ k (by omega), List.append_assoc]

theorem TracesTo.more {n : ℕ} {src : List (DTok P)} {z : CupTrace} (h : TracesTo Cat ws n src z)
    (r : List (DTok P)) : TracesTo Cat ws n (src ++ r) z := by
  intro a b u j k hk
  rw [List.length_append] at hk
  rw [List.append_assoc]
  exact h a (r ++ b) u j k (by omega)

variable (Cat ws)

theorem traced_boundary (d : SDisc P) (n : ℕ) (hn : n = 0 ∨ sFrontLen Cat ws d ≤ n) :
    TracesTo Cat ws n (Disc.stoks Cat ws d) (sInsTrace Cat ws d n) := by
  have he : sInsTrace Cat ws d n = if n = 0 then ([], 0) else ([], 1) := by
    cases d with
    | «local» p l b => cases l <;> rw [sInsTrace] <;> split_ifs <;> first | rfl | omega
    | _ => rw [sInsTrace] <;> split_ifs <;> first | rfl | omega
  obtain ⟨t,ts,h,ht,_,hl⟩ := disc_prefix_data Cat ws d
  rw [he, h]
  apply traced_stop
  · intro b
    simp only [cupEdit, ht, hl, hn, ↓reduceIte, cupRim]
  · intro b
    simp only [cupFragment, ht, hl, ↓reduceIte]
    split_ifs <;> first | rfl | omega


end SymPlGH.Paper.Section14Record
