module

public import SymPlGH.Decision.Branch.Of
public import SymPlGH.Decision.Branch.PrimaryData
public import SymPlGH.Decision.Branch.Rel

/-!
# The positive search with the reduction of (Section 45)

Lemma 45.1(c): if all odd moments vanish, the two preliminary checks
and the reduction to the sorted problem are used. At a code of the
branch `ordinaryEven` a certificate is a code `c'` of a sorted sheet, a
number `ν` and a certificate for `c'`. The search on these codes accepts
when a check relating `c` to `(c', ν)` (`rel`) passes and the search on the
other branches accepts `c'`; the two searches are joined by a switch on
the branch (`glue`).

* `PartialSearch A`: a computable search sound and complete on the codes
  satisfying `A`.
* `restrictedSearch`: the search of the shapes (`posOf`) on the branches
  other than `ordinaryEven`, from soundness and completeness there.
* `evenSearch`: the search on the branch `ordinaryEven`, from a check
  `rel` with the two properties `RelSound` (a passing check gives a sorted
  sheet whose FRT implies FRT of the ordinary sheet) and `RelComplete`
  (at FRT some sorted sheet with FRT passes).
* `glue`, `positiveSearchWithEven`: the positive search of the decision
  procedure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Compile.Bal

/-- A computable search for positive certificates, sound and complete on
the codes satisfying `A`. -/
structure PartialSearch (A : SheetCode → Prop) where
  /-- Whether the certificate with number `k` passes at a code. -/
  pos : SheetCode → ℕ → Bool
  computable : Computable₂ pos
  sound : ∀ c S k, A c → Denotes c S → S.IsSheet → pos c k = true → S.FRT
  complete : ∀ c S, A c → Denotes c S → S.IsSheet → S.FRT → ∃ k, pos c k = true

/-- **Two searches joined by a computable switch.** -/
def glue {a : SheetCode → Bool} (ha : Computable a) (P₁ : PartialSearch fun c => a c = true)
    (P₂ : PartialSearch fun c => a c = false) : Decision.Test.PositiveSearch where
  pos c k := bif a c then P₁.pos c k else P₂.pos c k
  computable := Computable.cond (ha.comp Computable.fst) P₁.computable P₂.computable
  sound c S k hd hs hk := by
    cases h : a c
    · rw [h] at hk; exact P₂.sound c S k h hd hs hk
    · rw [h] at hk; exact P₁.sound c S k h hd hs hk
  complete c S hd hs hf := by
    cases h : a c
    · obtain ⟨k, hk⟩ := P₂.complete c S h hd hs hf; exact ⟨k, hk⟩
    · obtain ⟨k, hk⟩ := P₁.complete c S h hd hs hf; exact ⟨k, hk⟩

/-- Whether the branch of a code is `ordinaryEven`. -/
def isEvenB (c : SheetCode) : Bool := decide (branchOf c = .ordinaryEven)

/-- The test whether a code is even is computable. -/
theorem isEvenB_computable : Computable isEvenB :=
  (Primrec.eq.decide.comp Primrec.id (Primrec.const Branch.ordinaryEven)).to_comp.comp
    branchOf_computable

section Restricted

variable (spec : Branch → BranchSpec)

/-- Whether the branch of a code is one of the two sorted branches. -/
def isSortedB (c : SheetCode) : Bool :=
  decide (branchOf c = .sortedOdd) || decide (branchOf c = .sortedEven)

/-- The function `isSortedB` is computable. -/
theorem isSortedB_computable : Computable isSortedB :=
  Primrec.or.to_comp.comp
    ((Primrec.eq.decide.comp Primrec.id (Primrec.const Branch.sortedOdd)).to_comp.comp branchOf_computable)
    ((Primrec.eq.decide.comp Primrec.id (Primrec.const Branch.sortedEven)).to_comp.comp branchOf_computable)

variable (pc : SheetCode → ℕ → Bool)

/-- The step of the search on the sorted branches: a certificate of Lemma 45.1
and a shape. -/
def sortedPos (c : SheetCode) (k : ℕ) : Bool :=
  ((Encodable.decode k : Option (ℕ × ℕ)).map fun e => pc c e.1 && posOf branchOf spec c e.2).getD false

/-- The step of the search on the branches other than `ordinaryEven`. -/
def restPos (c : SheetCode) (k : ℕ) : Bool :=
  bif isSortedB c then sortedPos spec pc c k else posOf branchOf spec c k

end Restricted

section Even


variable (rel : SheetCode → SheetCode → NumC → Bool)

/-- **Soundness of the reduction check** (Lemma 45.1(c) and Theorem 16.8, the reverse construction
and the reverse implication of finite type): at a code of the branch
`ordinaryEven` denoting a sheet, a passing check gives a sorted code `c'`
denoting a sheet whose FRT implies FRT of the denoted sheet. -/
def RelSound : Prop :=
  ∀ (c c' : SheetCode) (ν : NumC) (S : EdgeProblem), branchOf c = .ordinaryEven →
    Denotes c S → S.IsSheet → rel c c' ν = true →
      c'.ordinary = false ∧ ∃ S' : EdgeProblem, Denotes c' S' ∧ S'.IsSheet ∧ (S'.FRT → S.FRT)

/-- **Completeness of the reduction check** (Lemma 45.1(c) and Theorem 16.8, from ordinary finite type to
sorted finite type): at FRT some sorted code with a sheet of FRT passes. -/
def RelComplete : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem), branchOf c = .ordinaryEven →
    Denotes c S → S.IsSheet → S.FRT →
      ∃ (c' : SheetCode) (ν : NumC), rel c c' ν = true ∧ c'.ordinary = false ∧
        ∃ S' : EdgeProblem, Denotes c' S' ∧ S'.IsSheet ∧ S'.FRT

end Even

end SymPlGH.Decision.Branch
