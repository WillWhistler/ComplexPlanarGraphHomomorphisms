module

public import SymPlGH.Decision.Primary.Datum

/-!
# The fields of the trivially framed product palette are the products of words

Lemma 45.1: the fields of the cyclic datum are the pairs generated under addition
of tags and pointwise multiplication, including `(0,1)`. In `primaryCyclic` they are the fields of the
trivial frame (`productTrivialFrame`) over the one-table product palette of the induced palette. This
file identifies them: a label of the frame carries the product of a word of base fields and the sum of
their grades modulo the order (`frameLeft_word`, `frameRight_word`), and every word of base fields is
carried by a label (`frameLeft_of_word`, `frameRight_of_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped Classical

section Generic

variable {α K : Type*} [Finite α] [Field K] (fields : List (α → K)) (o : ℕ) (ho : 0 < o)
  (grade : Fin fields.length → Fin o) (ro : ℕ) (hro : 0 < ro)
  (hroots : ∀ mark : Fin fields.length, ∀ x : α, fields.get mark x = 0 ∨ fields.get mark x ^ ro = 1)

/-- The product families of the one-table product palette on one shore. -/
abbrev prodFam : Fin o → Finset (α → K) := gradedProductTableFinset fields o ho grade ro hro hroots

/-- Every word in the fields of the framed product family expands to a word in the original fields
    with the same graded product. -/
theorem prodFam_expand (word : List (Fin (framedTableFieldList (prodFam fields o ho grade ro hro hroots)).length)) :
    ∃ ws : List (Fin fields.length),
      gradedProductTable (framedTableFieldList (prodFam fields o ho grade ro hro hroots)) word =
        gradedProductTable fields ws ∧
      (ws.map fun m => (grade m).val).sum % o =
        (word.map fun m => (framedTableFieldGrade (prodFam fields o ho grade ro hro hroots) m).val).sum % o := by
  induction word with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons m word ih =>
    obtain ⟨ws, hv, hg⟩ := ih
    have hmem := framedTableField_grade_mem (prodFam fields o ho grade ro hro hroots) m
    obtain ⟨wm, hwg, hwt⟩ := (mem_gradedProductTableFinset_iff fields o ho grade ro hro hroots _ _).mp hmem
    refine ⟨wm ++ ws, ?_, ?_⟩
    · rw [gradedProductTable_append, ← hv, hwt]
      change (((m :: word).map _).prod) = _ * ((word.map _).prod)
      rw [List.map_cons, List.prod_cons]
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, hg, ← congrArg Fin.val hwg]
      simp only [gradedProductResidue]
      rw [Nat.add_mod_mod]

variable (ro' : ℕ) (hro' : 0 < ro')
  (hroots' : ∀ mark : Fin (framedTableFieldList (prodFam fields o ho grade ro hro hroots)).length, ∀ x : α,
    (framedTableFieldList (prodFam fields o ho grade ro hro hroots)).get mark x = 0 ∨
      (framedTableFieldList (prodFam fields o ho grade ro hro hroots)).get mark x ^ ro' = 1)

/-- The families of the trivial frame of the product palette on one shore. -/
abbrev frameFam : Fin o → Finset (α → K) :=
  framedProductTableFinset (framedTableFieldList (prodFam fields o ho grade ro hro hroots)) o ho
    (framedTableFieldGrade (prodFam fields o ho grade ro hro hroots)) ro' hro' hroots' (fun _ => 1) o o

/-- **A frame label carries the product of a word of base fields**, with the sum of their grades. -/
theorem frame_word (μ : Fin (framedTableFieldList (frameFam fields o ho grade ro hro hroots ro' hro' hroots')).length) :
    ∃ ws : List (Fin fields.length),
      (framedTableFieldList (frameFam fields o ho grade ro hro hroots ro' hro' hroots')).get μ =
        gradedProductTable fields ws ∧
      (framedTableFieldGrade (frameFam fields o ho grade ro hro hroots ro' hro' hroots') μ).val =
        (ws.map fun m => (grade m).val).sum % o := by
  obtain ⟨degree, word, hdeg, hres, hval⟩ := framedProductFieldLabel_hasWordWitness
    (framedTableFieldList (prodFam fields o ho grade ro hro hroots)) o ho
    (framedTableFieldGrade (prodFam fields o ho grade ro hro hroots)) ro' hro' hroots' (fun _ => 1) o o μ
  obtain ⟨ws, hv, hg⟩ := prodFam_expand fields o ho grade ro hro hroots word
  refine ⟨ws, ?_, ?_⟩
  · rw [hval, ← hv]
    funext x
    simp [framedNormalizedTable]
  · rw [← hdeg, hg, Nat.mod_eq_of_lt degree.isLt]
    have := congrArg Fin.val hres
    simp only [gradedProductResidue] at this
    rw [this, Nat.mod_eq_of_lt degree.isLt]

/-- **Every word of base fields is carried by a frame label** at the sum of its grades. -/
theorem frame_of_word (ws : List (Fin fields.length)) :
    ∃ μ : Fin (framedTableFieldList (frameFam fields o ho grade ro hro hroots ro' hro' hroots')).length,
      (framedTableFieldList (frameFam fields o ho grade ro hro hroots ro' hro' hroots')).get μ =
        gradedProductTable fields ws ∧
      (framedTableFieldGrade (frameFam fields o ho grade ro hro hroots ro' hro' hroots') μ).val =
        (ws.map fun m => (grade m).val).sum % o := by
  set r : Fin o := ⟨(ws.map fun m => (grade m).val).sum % o, Nat.mod_lt _ ho⟩
  have hp : gradedProductTable fields ws ∈ prodFam fields o ho grade ro hro hroots r :=
    (mem_gradedProductTableFinset_iff fields o ho grade ro hro hroots _ _).mpr
      ⟨ws, by simp [gradedProductResidue, r], rfl⟩
  obtain ⟨lab, hlg, hlt⟩ := exists_framedTableFieldLabel (prodFam fields o ho grade ro hro hroots) r _ hp
  have hf : gradedProductTable fields ws ∈ frameFam fields o ho grade ro hro hroots ro' hro' hroots' r := by
    refine (mem_framedResidueTables_iff _ _ _ _ _ _ _ _).mpr ⟨⟨r.val, r.isLt⟩, Nat.mod_eq_of_lt r.isLt, ?_⟩
    refine ⟨gradedProductTable (framedTableFieldList (prodFam fields o ho grade ro hro hroots)) [lab], ?_, ?_⟩
    · refine (mem_gradedProductTableFinset_iff _ _ _ _ _ _ _ _ _).mpr ⟨[lab], ?_, rfl⟩
      apply Fin.ext
      simp [gradedProductResidue, hlg]
    · funext x
      rw [← hlt]
      simp [framedNormalizedTable, gradedProductTable]
  obtain ⟨μ, hμg, hμt⟩ := exists_framedTableFieldLabel _ r _ hf
  exact ⟨μ, hμt, by rw [hμg]⟩

end Generic

end SymPlGH.Decision.Branch
