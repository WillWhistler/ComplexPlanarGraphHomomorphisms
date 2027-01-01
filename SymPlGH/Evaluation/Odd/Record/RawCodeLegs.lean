module

public import SymPlGH.Evaluation.Odd.Record.LegRoot

/-!
# Code legs on the raw code alphabet

Lemma 13.27, Lemma 15.19 and Lemma 15.23. The support witness of Lemma 15.23 reads the record on
tuples of codes in `Fin d`: one
code for each label, a slot permutation `g` by `code g` and a reader slot `i` by `i`. The code legs
on this alphabet (`RecordCodeLegs.rawCode`) have one leg for every label: the labelled resolution is
`Π_g` at the code of `g` and zero at a value coding no permutation, the labelled reader of a letter is
`Θ_i` at the value `i < readerCount` and zero above.

With these legs the blocks of the labels have width one, so the block record of a record is the
record on tuples read along the projection of the legs onto the labels (`blockRecord_rawCode`), and
every record on tuples of a closed expression is zero or a member of the scaled family
(`tupleRecord_mem_rawFamily`). The family with the zero function adjoined
(`ClosedRecordFamily.withZero`) contains every such record (`tupleRecord_mem_rawFamilyZ`) and has the
finitely many rays of the family and one more.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

/-! ### The zero function adjoined to a closed family -/

namespace SymPlGH.Problem.CaiChen.ClosedRecordFamily

open SymPlGH.Core

variable {d : ℕ} {P : SymPlGH.Statement.Presentation d}

/-- **A closed family with the zero function adjoined**: still closed under products, reindexing
and last-leg sums. -/
def withZero (family : ClosedRecordFamily P) : ClosedRecordFamily P where
  functions n := family.functions n ∪ {0}
  one n := Or.inl (family.one n)
  mul := by
    rintro n f g (hf | hf) (hg | hg)
    · exact Or.inl (family.mul hf hg)
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact Or.inr (by funext a; simp)
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact Or.inr (by funext a; simp)
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact Or.inr (by funext a; simp)
  reindex := by
    rintro n m f (hf | hf) index
    · exact Or.inl (family.reindex hf index)
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact Or.inr rfl
  sumLast := by
    rintro n f (hf | hf)
    · exact Or.inl (family.sumLast hf)
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact Or.inr (by funext a; simp)

/-- Every scaled function of the family, or zero, is a scaled function of the family with zero. -/
theorem mem_withZero_scaled (family : ClosedRecordFamily P) {n : ℕ} {f : (Fin n → Fin d) → P.K}
    (h : f = 0 ∨ f ∈ family.scaled.functions n) : f ∈ family.withZero.scaled.functions n := by
  rcases h with rfl | ⟨c, hc, g, hg, rfl⟩
  · exact ⟨1, one_ne_zero, 0, Or.inr rfl, (smul_zero _).symm⟩
  · exact ⟨c, hc, g, Or.inl hg, rfl⟩

/-- Adding zero to a family keeps its set of projective rays finite. -/
theorem finite_withZero (family : ClosedRecordFamily P) {n : ℕ}
    (finite : (projectiveRay P.K '' family.functions n).Finite) :
    (projectiveRay P.K '' family.withZero.functions n).Finite := by
  change (projectiveRay P.K '' (family.functions n ∪ {0})).Finite
  rw [Set.image_union, Set.image_singleton]
  exact finite.union (Set.finite_singleton _)

end SymPlGH.Problem.CaiChen.ClosedRecordFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Core
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-! ### The raw code legs -/

namespace RecordCodeLegs

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

open Classical in
/-- **The code legs on the raw code alphabet** `Fin d`: one leg per label, carrying the code of a
slot permutation or the number of a reader slot. -/
def rawCode : RecordCodeLegs R laws d where
  CodeSort := Unit
  codeSize _ := d
  codeSize_le _ := le_rfl
  ptsOf _ := d
  ptsOf_le _ := le_rfl
  resWord := [()]
  resBlock g _ := code g
  resBlock_injective g g' h := code.injective (congrFun h 0)
  resBlock_lt g _ := (code g).isLt
  res t := if h : ∃ g, code g = t 0 then R.resolution h.choose else 0
  res_block g := by
    have h : ∃ g', code g' = (fun _ : Fin 1 => code g) 0 := ⟨g, rfl⟩
    simp only [h, ↓reduceDIte]
    rw [code.injective h.choose_spec]
  res_off t ht := by
    have : ¬ ∃ g, code g = t 0 := by
      rintro ⟨g, hg⟩
      exact ht g (funext fun i => by
        rcases i with ⟨_ | _, hi⟩
        · exact hg
        · simp at hi)
    simp only [this, ↓reduceDIte]
  rdWord _ := [()]
  rdBlock a i _ := Fin.castLE (hr a) i
  rdBlock_injective a i i' h := Fin.castLE_injective (hr a) (congrFun h 0)
  rdBlock_lt a i _ := (Fin.castLE (hr a) i).isLt
  rd a t := if h : (t 0).val < R.readerCount a then R.wordReader a ⟨(t 0).val, h⟩ else 0
  rd_block a i := by
    have h : ((fun _ : Fin 1 => Fin.castLE (hr a) i) 0).val < R.readerCount a := i.isLt
    simp only [h, ↓reduceDIte]
    rfl
  rd_off a t ht := by
    have : ¬ (t 0).val < R.readerCount a := by
      intro h
      exact ht ⟨(t 0).val, h⟩ (funext fun i => by
        rcases i with ⟨_ | _, hi⟩
        · exact Fin.ext rfl
        · simp at hi)
    simp only [this, ↓reduceDIte]

variable {R laws}

/-- The label of a leg: the position of the block containing it. -/
def legLabel (CL : RecordCodeLegs R laws d) (e : Expr R.signature [] []) :
    Fin (∑ j, CL.termWidth e j) → Fin (Expr.arity e) :=
  fun k => (finSigmaFinEquiv.symm k).1

end RecordCodeLegs

end SymPlGH.Evaluation.Odd.Record
