module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryFiniteMarkPackets
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOddWordLookup

/-!
# Finite support-and-weight menus for the original discarded words
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

variable {A : Type*} [AddCommGroup A] (C : FixedAffineProductPresentation A)
  {d : ℕ} (Q : SymPlGH.Statement.Presentation d) (basis : Fin d ≃ A)

abbrev WordBits_twoPrimaryFiniteMarkMenu (l : ℕ) := listBitEncoding (finBitEncoding l)

/-- One finite menu of original word tables with their fixed local
equations. The selected table and its support are read from the same
framed mark word. -/
structure FiniteWordMarkMenu {labels : ℕ}
    (weight : List (Fin labels) → ℕ → Fin d → Q.K) where
  count : ℕ
  table : Fin count → Fin d → Q.K
  choose : Program (List (Fin labels)) (Fin count) (WordBits_twoPrimaryFiniteMarkMenu labels) (finBitEncoding count)
  rows : Fin count → List NumericRow
  exactWeight : ∀ word degree colour, table (choose.run word) colour = weight word degree colour
  validRows : ∀ tag row, row ∈ rows tag → RowValid C.commonModulus C.factorCount row
  support : ∀ tag colour, SystemSolution C.commonModulus (C.factorCount,rows tag)
    (C.stateRow (basis colour)) ↔ table tag colour ≠ 0

/-- Use the actual product of the finite mark word as the menu key.
Unreachable menu positions can be filled with the identically zero
table, so only the original words require quadratic support proofs. -/
theorem exists_finiteWordMarkMenu [Finite A] (wide : 1 < C.commonModulus)
    {q labels : ℕ} (embedding : Q.K →+* ℂ)
    (original : Fin labels → Fin q → Q.K) (discarded : Fin labels → Fin d → Q.K)
    (weight : List (Fin labels) → ℕ → Fin d → Q.K)
    (period : ℕ) (positive : 0 < period)
    (roots : ∀ mark i, original mark i = 0 ∨ original mark i ^ period = 1)
    (oddRoots : ∀ mark a, discarded mark a = 0 ∨ discarded mark a ^ period = 1)
    (reads : ∀ word degree a, weight word degree a =
      if ∀ i, (word.map (fun mark => original mark i)).prod = 0 then 0
      else (word.map (fun mark => discarded mark a)).prod)
    (easy : ∀ word, GroupCopyEasyMark (fun a => embedding (weight word 0 (basis.symm a)))) :
    Nonempty (FiniteWordMarkMenu C Q basis weight) := by
  obtain ⟨count, table, choose, selects⟩ :=
    exists_oddWordLookup_of_fixedMarks original discarded period positive roots oddRoots
  let reached (tag : Fin count) := ∃ word, choose.run word = tag
  let safeTable (tag : Fin count) := if reached tag then table tag else 0
  have exactWeight (word : List (Fin labels)) (degree : ℕ) (a : Fin d) :
      safeTable (choose.run word) a = weight word degree a := by
    dsimp only [safeTable]
    rw [ite_eq_left (show reached (choose.run word) from ⟨word,rfl⟩),selects,reads]
  have easyTag (tag : Fin count) : GroupCopyEasyMark (fun a => embedding (safeTable tag (basis.symm a))) := by
    by_cases used : reached tag
    · obtain ⟨word,rfl⟩ := used
      simpa only [exactWeight word 0] using easy word
    · left
      funext a
      simp only [safeTable,ite_eq_right used,Pi.zero_apply,map_zero]
  choose rows valid support using fun tag : Fin count =>
    exists_finiteVertexTableRows C Q wide (safeTable tag) basis embedding (easyTag tag)
  exact ⟨⟨count,safeTable,choose,rows,exactWeight,valid,support⟩⟩

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
