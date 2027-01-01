module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupMove
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontPeak
public import SymPlGH.Paper.Section14PlusDiscFamilyInsertCount

/-! Inserting a cup by descending a single path through the prefix encoding (Lemma 14.36). -/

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


variable (X : List SItem)

/-- For any prefix already emitted and any suffix after the subtree, the
machine finishes in at most the number of tokens of this subtree. -/
def CupWrites (n : ℕ) (src dst : List (DTok P)) : Prop :=
  ∀ (a b : List (DTok P)) (k : ℕ), src.length ≤ k →
    (cupTick Cat ws X)^[k] (a, src ++ b, n) = (a ++ (dst ++ b), [], 0)

theorem cupTick_done (a : List (DTok P)) (k : ℕ) :
    (cupTick Cat ws X)^[k] (a, [], 0) = (a, [], 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; rw [ih]; rfl

variable {Cat ws X}

theorem cupWrite_done {n : ℕ} {t : DTok P} {ts dst : List (DTok P)}
    (he : ∀ b, cupEdit Cat ws X n t (ts ++ b) = (dst ++ b, [], 0)) :
    CupWrites Cat ws X n (t :: ts) dst := by
  rintro a b (_ | k) hk
  · simp at hk
  rw [Function.iterate_succ_apply, List.cons_append]
  simp only [cupTick, he]
  exact cupTick_done Cat ws X _ _

theorem cupWrite_next {n m : ℕ} {t : DTok P} {ts sub out recs : List (DTok P)}
    (ih : CupWrites Cat ws X m sub recs)
    (h : sub.length ≤ ts.length)
    (he : ∀ b, cupEdit Cat ws X n t (ts ++ b) = (out, sub ++ b, m)) :
    CupWrites Cat ws X n (t :: ts) (out ++ recs) := by
  rintro a b (_ | k) hk
  · simp at hk
  rw [List.length_cons] at hk
  rw [Function.iterate_succ_apply, List.cons_append]
  simp only [cupTick, he]
  rw [ih _ _ k (by omega), List.append_assoc, List.append_assoc]

variable (Cat ws X)

theorem disc_prefix_data (d : SDisc P) :
    ∃ (t : DTok P) (ts : List (DTok P)), Disc.stoks Cat ws d = t :: ts ∧
      t.1 < 6 ∧ t.2.1.getD 0 [] = d.port ∧ t.2.2.2.2 = sFrontLen Cat ws d := by
  cases d with
  | «local» p l b => cases l <;> simp [Disc.stoks, Disc.port, sFrontLen]
  | _ => simp [Disc.stoks, Disc.port, sFrontLen]

theorem cup_disc_head (d : SDisc P) (b : List (DTok P)) :
    ((Disc.stoks Cat ws d ++ b).getD 0 cupBlank).2.2.2.2 = sFrontLen Cat ws d := by
  obtain ⟨t,ts,h,_,_,ht⟩ := disc_prefix_data Cat ws d
  rw [h]
  exact ht

theorem cup_body_head (r : SBody P) (b : List (DTok P)) :
    ((Body.stoks Cat ws r ++ b).getD 0 cupBlank).1 ≠ 7 ↔ r.headLeg := by
  cases r <;> simp [Body.stoks, Body.headLeg]

def cupRimDisc (d : SDisc P) (n : ℕ) : SDisc P :=
  if n = 0 then .local d.port none (.disc (.bend X) (.disc d .nil))
  else .local d.port none (.disc d (.disc (.bend X) .nil))

theorem cupWrite_rim (d : SDisc P) (n : ℕ) (hn : n = 0 ∨ sFrontLen Cat ws d ≤ n) :
    CupWrites Cat ws X n (Disc.stoks Cat ws d) (Disc.stoks Cat ws (cupRimDisc X d n)) := by
  obtain ⟨t,ts,h,ht,hp,hl⟩ := disc_prefix_data Cat ws d
  rw [h]
  apply cupWrite_done
  intro b
  have hz : takeDTrees (t :: (ts ++ b)) = (Disc.stoks Cat ws d,b) := by
    rw [← List.cons_append, ← h, takeDTrees_disc]
  simp only [cupEdit, ht, hl, hn, ↓reduceIte, cupRim, hz, hp, cupBlank, cupBendTok, cupRimDisc]
  split <;> simp only [Disc.stoks, Body.stoks, sBodyFrontLen, sFrontLen, Nat.add_zero, two_mul,
    List.cons_append, List.append_assoc, List.nil_append]
  simp only [add_comm]


theorem cupWrite_boundary (d : SDisc P) (n : ℕ) (hn : n = 0 ∨ sFrontLen Cat ws d ≤ n) :
    CupWrites Cat ws X n (Disc.stoks Cat ws d) (Disc.stoks Cat ws (sInsertCup Cat ws d n X)) := by
  have he : sInsertCup Cat ws d n X = cupRimDisc X d n := by
    cases d <;> rw [sInsertCup, cupRimDisc, Disc.port] <;> split_ifs <;> first | rfl | omega
  rw [he]
  exact cupWrite_rim Cat ws X d n hn

theorem CupWrites.more {n : ℕ} {src dst : List (DTok P)} (h : CupWrites Cat ws X n src dst)
    (r : List (DTok P)) : CupWrites Cat ws X n (src ++ r) (dst ++ r) := by
  intro a b k hk
  rw [List.length_append] at hk
  rw [List.append_assoc, List.append_assoc]
  exact h a (r ++ b) k (by omega)


variable {Cat ws X}

theorem cupWrite_cons {n m : ℕ} {t t' : DTok P} {sub recs : List (DTok P)}
    (ih : CupWrites Cat ws X m sub recs)
    (he : ∀ b, cupEdit Cat ws X n t (sub ++ b) = ([t'], sub ++ b, m)) :
    CupWrites Cat ws X n (t :: sub) (t' :: recs) :=
  cupWrite_next (out := [t']) ih le_rfl he

theorem cupWrite_skip {n m : ℕ} {t t' : DTok P} {sub recs : List (DTok P)}
    (ih : CupWrites Cat ws X m sub recs) (us : List (DTok P))
    (he : ∀ b, cupEdit Cat ws X n t (us ++ (sub ++ b)) = (t' :: us, sub ++ b, m)) :
    CupWrites Cat ws X n (t :: (us ++ sub)) (t' :: (us ++ recs)) := by
  refine cupWrite_next (out := t' :: us) ih (by simp) ?_
  intro b
  rw [List.append_assoc]
  exact he b

end SymPlGH.Paper.Section14Record
