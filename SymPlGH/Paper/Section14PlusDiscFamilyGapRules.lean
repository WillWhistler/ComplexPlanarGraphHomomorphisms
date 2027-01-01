module

public import SymPlGH.Paper.Section14PlusDiscFamilyGapTest

/-! Deciding placeability along the descent of a cup (Lemma 14.36). -/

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


def GapDecides (n : ℕ) (src : List (DTok P)) (z : Bool) : Prop :=
  ∀ (a b : List (DTok P)) (u : Bool) (k : ℕ), src.length ≤ k →
    ((gapTick Cat ws)^[k] ((a, src ++ b, n), u)).2 = (u && z)

private theorem gap_halt (a : List (DTok P)) (n k : ℕ) (z : Bool) :
    (gapTick Cat ws)^[k] ((a, [], n), z) = ((a, [], n), z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

variable {Cat ws}

theorem gap_stop {n : ℕ} {t : DTok P} {ts : List (DTok P)} {z : Bool}
    (he : ∀ b, (cupEdit Cat ws [] n t (ts ++ b)).2.1 = [])
    (hz : ∀ b, gapPass Cat ws n t (ts ++ b) = z) :
    GapDecides Cat ws n (t :: ts) z := by
  rintro a b u (_ | k) hk
  · simp at hk
  rw [Function.iterate_succ_apply, List.cons_append]
  simp only [gapTick, cupTick, hz]
  generalize h : cupEdit Cat ws [] n t (ts ++ b) = c
  obtain ⟨out,v,i⟩ := c
  have h₁ := he b
  rw [h] at h₁
  change v = [] at h₁
  subst v
  rw [gap_halt]

theorem gap_step {n m : ℕ} {t : DTok P} {ts sub : List (DTok P)} {z : Bool} (pass : Bool)
    (ih : GapDecides Cat ws m sub z)
    (h : sub.length ≤ ts.length)
    (he : ∀ b, (cupEdit Cat ws [] n t (ts ++ b)).2 = (sub ++ b, m))
    (hz : ∀ b, gapPass Cat ws n t (ts ++ b) = pass) :
    GapDecides Cat ws n (t :: ts) (pass && z) := by
  rintro a b u (_ | k) hk
  · simp at hk
  rw [List.length_cons] at hk
  rw [Function.iterate_succ_apply, List.cons_append]
  simp only [gapTick, cupTick, hz, he]
  rw [ih _ _ _ k (by omega), Bool.and_assoc]

theorem gap_continue {n m : ℕ} {t : DTok P} {ts sub : List (DTok P)} {z : Bool}
    (ih : GapDecides Cat ws m sub z)
    (h : sub.length ≤ ts.length)
    (he : ∀ b, (cupEdit Cat ws [] n t (ts ++ b)).2 = (sub ++ b, m))
    (hz : ∀ b, gapPass Cat ws n t (ts ++ b) = true) :
    GapDecides Cat ws n (t :: ts) z := by
  simpa only [Bool.true_and] using gap_step true ih h he hz

theorem GapDecides.more {n : ℕ} {src : List (DTok P)} {z : Bool} (h : GapDecides Cat ws n src z)
    (r : List (DTok P)) : GapDecides Cat ws n (src ++ r) z := by
  intro a b u k hk
  rw [List.length_append] at hk
  rw [List.append_assoc]
  exact h a (r ++ b) u k (by omega)

variable (Cat ws)

theorem gap_boundary (d : SDisc P) (n : ℕ) (hn : n = 0 ∨ sFrontLen Cat ws d ≤ n) :
    GapDecides Cat ws n (Disc.stoks Cat ws d) (sPlaceable Cat ws d n) := by
  have he : sPlaceable Cat ws d n = true := by
    rcases hn with hn | hn <;> cases d <;> simp [sPlaceable, hn]
  obtain ⟨t,ts,h,ht,_,hl⟩ := disc_prefix_data Cat ws d
  rw [he, h]
  apply gap_stop
  · intro b
    simp only [cupEdit, ht, hl, hn, ↓reduceIte, cupRim]
  · intro b
    simp only [gapPass, hl, hn, ↓reduceIte]


end SymPlGH.Paper.Section14Record
