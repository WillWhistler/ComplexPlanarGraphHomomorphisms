module

public import SymPlGH.Problem.RouteSDyadicEntrance
public import SymPlGH.Evaluation.Odd.Entrance
public import SymPlGH.Paper.Section15LegsPerList
public import SymPlGH.Decision.Compile.Bal.OddCol.SortIota
public import SymPlGH.Paper.Section15FlatAtLegs
public import SymPlGH.Paper.OddWeightEveryInstanceTable

/-!
# Printed statements of Section 15, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_15_5_printed`: Lemma 15.5 (a weight of degree one).
* `lemma_15_6_printed`: Lemma 15.6 (the legs).
* `lemma_15_8_printed`: Lemma 15.8 (flatness).
* `lemma_15_18_printed`: Lemma 15.18 (the table).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

/-! ### Lemma 15.5 -/

section DegreeOne

open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Evaluation.Odd
open scoped Matrix BigOperators

/-- **Lemma 15.5 (a weight at degree one)**, as printed. Let the grade orders of the two sides
divide a power of two. If some product of weights at an odd degree is not the zero function, then
some product of weights of one side whose degrees add up to `1` is not the zero function; for such
a product `w` on the right side, `w` and `B w` are both nonzero (the block being invertible); and
so the support pair is not empty. -/
theorem lemma_15_5_printed {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) {exponent : ℕ}
    (positive : 0 < exponent) (leftDivides : R.leftOrder ∣ 2 ^ exponent)
    (rightDivides : R.rightOrder ∣ 2 ^ exponent)
    (regular : IsUnit (show Matrix (Fin q) (Fin q) P.field.K from P.block)) :
    (HasLocalLiveOddPlacement R → HasLocalTagOneWord R) ∧
    (∀ word : List (Fin P.rightFields.length), (word.map R.right_grade).sum ≡ 1 [MOD R.rightOrder] →
      gradedProductTable P.rightFields word ≠ 0 →
        gradedProductTable P.rightFields word ≠ 0 ∧
        (fun x => ∑ y, gradedProductTable P.rightFields word y * P.block x y) ≠ 0) ∧
    (HasLocalTagOneWord R → Nonempty (OddSupportPair R)) := by
  refine ⟨hasLocalTagOneWord_of_liveOdd R positive leftDivides rightDivides, fun word _ hw => ⟨hw, ?_⟩,
    exists_oddSupportPair R regular⟩
  intro h
  apply hw
  have hB : (show Matrix (Fin q) (Fin q) P.field.K from P.block) *ᵥ gradedProductTable P.rightFields word =
      (show Matrix (Fin q) (Fin q) P.field.K from P.block) *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext x
    have hx := congrFun h x
    simp only [Pi.zero_apply] at hx
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_congr rfl fun y _ => mul_comm _ _]
    exact hx
  exact Matrix.mulVec_injective_iff_isUnit.2 regular hB

end DegreeOne

/-! ### Lemma 15.6 -/

section Legs

open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.TwoSorted.FramedCyclicPresentation
open SymPlGH.Decision.Compile.Bal.OddCol
open Matrix SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch
open scoped Matrix

/-- **Lemma 15.6 (legs)**, as printed. (a) For every list of sides and degrees modulo the
period, the values of the gadgets with such terminals lie on finitely many lines if and only if
the vectors built on such legs do, and each of the two problems is computed from the other by one
query. (b) The encodings of the sorts, `e_x ↦ e_x^{⊗k}` on the left and `e_y ↦ (U e_y)^{⊗k}` on
the right, are isometries. -/
theorem lemma_15_6_printed_core :
    -- (a)
    (∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
      {entryPeriod : ℕ} (C : FramedCyclicPresentation D entryPeriod), type_of% C.legs_perList) ∧
    -- (b)
    (∀ (cc : CycCode) [NeZero cc.2.2.1],
      cexpTable cc * (cexpTable cc)ᴴ = (cc.2.2.1 : ℂ) • (1 : Matrix _ _ ℂ) →
      ∀ x : OddSort (2 ^ (cc.1 + 1)),
        fmul (litQ cc) (litQ cc ^ sortK cc x) (litQ cc)
          (fadj (litQ cc ^ sortK cc x) (litQ cc) (sortIota cc x)) (sortIota cc x) = fid (litQ cc)) :=
  ⟨fun C => C.legs_perList, fun _ _ hT x => sortIota_iso hT x⟩

end Legs

/-! ### Lemma 15.8 -/

section Flat

open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Evaluation.Odd

/-- **Lemma 15.8 (flatness; the support pair)**, as printed. Let `w` be the weight of degree one on the right and
`Hw` its partner on the left, and let the instance have finite type at one leg `R_{-1}` and at one
leg `L_1`. Then `w` and `Hw` are torsion on their supports: their normalised entries have modulus
one on the support and zero off it, the support indicators on legs of degree zero and the
conjugates are realisable, and the quotients of the nonzero entries of each are roots of unity. -/
theorem lemma_15_8_printed {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : OddSupportPair R)
    (right_grade : pair.right.grade = 1) (left_grade : pair.left.grade = -1)
    (finiteRight : FiniteTypeAtLeg R true (-1)) (finiteLeft : FiniteTypeAtLeg R false 1) :
    (pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources) ∧
    (∃ period : ℕ, 0 < period ∧ ∀ x,
      (pair.right.normalized x = 0 ↔ pair.right.gadget.tensor (fun _ => x.val) = 0) ∧
      (pair.right.normalized x = 0 ∨ pair.right.normalized x ^ period = 1)) ∧
    (∃ period : ℕ, 0 < period ∧ ∀ x,
      (pair.left.normalized x = 0 ↔ pair.left.gadget.tensor (fun _ => x.val) = 0) ∧
      (pair.left.normalized x = 0 ∨ pair.left.normalized x ^ period = 1)) :=
  ⟨pair.flatSupportResources_atLegs right_grade left_grade finiteRight finiteLeft,
    pair.exists_normalizedRoots_atLegs right_grade left_grade finiteRight finiteLeft⟩

end Flat

/-! ### Lemma 15.18 -/

section Table

open SymPlGH.TwoSorted SymPlGH.Paper.OddWeightEveryInstance
open scoped BigOperators

/-- **Lemma 15.18 (Table)**, as printed. For every instance, `Z(G, w) = √n^{|E|} ∑_z F(z)`,
`F` the table of the labelled expression of the instance; and `F(z) = 0` unless every label of
`z` belongs to its sort (is a block of its kind). -/
theorem lemma_15_18_printed_core {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {period : ℕ} (E : SymPlGH.Evaluation.Odd.Record.OddRecordEvaluation D period) (x : OddWeightEveryInstance.Instance E) :
    instanceValue E x = E.root ^ instanceEdges E x * ∑ z, everyInstanceTable E x z ∧
    ∀ z : Fin (everyInstanceArity E x) → Fin E.d, everyInstanceTable E x z ≠ 0 →
      ∀ j : Fin (everyInstanceArity E x), ∃ b, E.decode (everyInstanceKind E x j) (z j) = some b :=
  ⟨everyInstance_value E x, fun z hz j => everyInstanceTable_gate E x z hz j⟩

end Table

end SymPlGH.Paper.PrintedFirstB
