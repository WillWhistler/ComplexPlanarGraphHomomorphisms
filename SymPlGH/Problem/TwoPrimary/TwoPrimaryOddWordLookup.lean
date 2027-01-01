module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseOdd
public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductWordProgram

/-!
# A finite exact lookup for the discarded word factor
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

abbrev TwoPrimaryOddWordLookup.WordBits (labels : ℕ) := listBitEncoding (finBitEncoding labels)
open TwoPrimaryOddWordLookup

abbrev TwoPrimaryOddWordLookup.originalProduct {K : Type*} [Field K] {q labels : ℕ}
    (original : Fin labels → Fin q → K) (word : List (Fin labels)) (i : Fin q) :=
  (word.map (fun mark => original mark i)).prod

abbrev discardedProduct {K : Type*} [Field K] {m labels : ℕ}
    (discarded : Fin labels → Fin m → K) (word : List (Fin labels)) (a : Fin m) :=
  (word.map (fun mark => discarded mark a)).prod

/-- Use one finite table label to remember both the original
zero-product test and the exact product of the odd mark tables.
The caller can attach a fixed local packet to each label. -/
theorem exists_oddWordLookup_of_fixedMarks
    {K : Type} [Field K] {q m labels : ℕ}
    (original : Fin labels → Fin q → K) (discarded : Fin labels → Fin m → K)
    (period : ℕ) (positive : 0 < period)
    (originalRoot : ∀ mark i, original mark i = 0 ∨ original mark i ^ period = 1)
    (oddRoot : ∀ mark a, discarded mark a = 0 ∨ discarded mark a ^ period = 1) :
    ∃ (size : ℕ) (table : Fin size → Fin m → K)
      (choose : Program (List (Fin labels)) (Fin size) (WordBits labels) (finBitEncoding size)),
      ∀ word a, table (choose.run word) a =
        if ∀ i, originalProduct original word i = 0 then 0 else discardedProduct discarded word a := by
  let fields : List (Fin q ⊕ Fin m → K) :=
    List.ofFn (fun mark : Fin labels => Sum.elim (original mark) (discarded mark))
  have length : fields.length = labels := List.length_ofFn
  let encode := Fin.cast length.symm
  have atOriginal (mark : Fin labels) (i : Fin q) : fields.get (encode mark) (.inl i) = original mark i := by
    simp only [fields,List.get_ofFn,encode,Fin.cast_cast,Fin.cast_eq_self,Sum.elim_inl]
  have atDiscarded (mark : Fin labels) (a : Fin m) : fields.get (encode mark) (.inr a) = discarded mark a := by
    simp only [fields,List.get_ofFn,encode,Fin.cast_cast,Fin.cast_eq_self,Sum.elim_inr]
  have roots (mark : Fin fields.length) (x : Fin q ⊕ Fin m) :
      fields.get mark x = 0 ∨ fields.get mark x ^ period = 1 := by
    let source := Fin.cast length mark
    have back : encode source = mark := Fin.cast_cast ..
    cases x with
    | inl i =>
      rw [← back,atOriginal]
      exact originalRoot source i
    | inr a =>
      rw [← back,atDiscarded]
      exact oddRoot source a
  let grade : Fin fields.length → Fin 1 := fun _ => 0
  let tables := framedTableFieldList (gradedProductTableFinset fields 1 Nat.one_pos grade period positive roots)
  let fold := gradedProductWordFieldLabelProgram fields 1 Nat.one_pos grade period positive roots
  let rename := mapFramedList (ofFiniteDomain (finBitEncoding labels) (finBitEncoding fields.length) encode)
  let choose := fold.comp rename
  let table (label : Fin tables.length) (a : Fin m) :=
    if ∀ i, tables.get label (.inl i) = 0 then 0 else tables.get label (.inr a)
  refine ⟨tables.length,table,choose,?_⟩
  intro word a
  have read : tables.get (choose.run word) = gradedProductTable fields (word.map encode) := by
    change tables.get (fold.run (rename.run word)) = _
    rw [mapFramedList_run]
    exact (gradedProductWordFieldLabelProgram_spec fields 1 Nat.one_pos grade period positive roots _).2
  have left (i : Fin q) : tables.get (choose.run word) (.inl i) = originalProduct original word i := by
    rw [read,gradedProductTable_apply]
    simp only [List.map_map,Function.comp_def,atOriginal]
  have right : tables.get (choose.run word) (.inr a) = discardedProduct discarded word a := by
    rw [read,gradedProductTable_apply]
    simp only [List.map_map,Function.comp_def,atDiscarded]
  simp only [table,left,right]

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
