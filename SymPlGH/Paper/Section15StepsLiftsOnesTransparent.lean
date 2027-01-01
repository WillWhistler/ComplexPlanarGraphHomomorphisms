module

public import SymPlGH.Paper.Section15StepsLiftsRuleMaps

/-!
# Section 15.11, Lemma 15.43 (8b): the vector `𝟙` of a string passes every padded string

The vector `𝟙` on every letter of a string is the image of a map of `𝔉₁` from the empty string (the units of the
letters, and for a dual letter the cup followed by the counit), so by (15.passingnat) the passage of the string
through every padded string carries it across; compressed to an object of grade zero, so does the passage of the
object, for `v = ι^* 𝟙`.

* `onesInsString`, `fineMap_onesIns`: the insertion of `𝟙` is a map of `𝔉₁`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

variable (d) in
/-- **The insertion of `𝟙`** into a string. -/
def onesInsString (L : List FineLetter) : Matrix (stringWire d L) (stringWire d []) ℂ := Matrix.of fun _ _ => 1

theorem fineMap_onesIns_letter (l : FineLetter) : FineMap M d sort pc FP [] [l] (onesInsString d [l]) := by
  obtain ⟨b, df⟩ := l
  cases df
  · exact FineMap.unit b
  · have hB : FineMap M d sort pc FP [(b, true), (b, false)] [(b, true)]
        ((((1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) ⊗ₖ (strUnit d b)ᴴ).submatrix
          (stringAppendEquiv d [(b, true)] []) (stringAppendEquiv d [(b, true)] [(b, false)]))) :=
      FineMap.juxt (FineMap.id [(b, true)]) (FineMap.adjoint (FineMap.unit b))
    have hA : FineMap M d sort pc FP [] [(b, true), (b, false)] (strCup d b true) := FineMap.cup b true
    have h := FineMap.comp hA hB
    convert h using 1
    ext ⟨x, u⟩ u'
    have hone : ∀ y z : fineWire d b, (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (y, ()) (z, ()) =
        if y = z then 1 else 0 := by
      intro y z
      by_cases h : y = z
      · subst h; simp
      · rw [Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e)), if_neg h]
    have hterm : ∀ y : fineWire d b × (fineWire d b × Unit),
        ((((1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) ⊗ₖ (strUnit d b)ᴴ).submatrix
          (stringAppendEquiv d [(b, true)] []) (stringAppendEquiv d [(b, true)] [(b, false)])) (x, u) y) *
          strCup d b true y u' = (if x = y.1 then 1 else 0) * (if y.1 = y.2.1 then 1 else 0) := by
      rintro ⟨y₁, y₂, w⟩
      change (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (x, ()) (y₁, ()) *
          star ((1 : ℂ)) * (if y₁ = y₂ then (1 : ℂ) else 0) = _
      rw [hone, star_one, mul_one]
    change (1 : ℂ) = ∑ y : fineWire d b × (fineWire d b × Unit), _ * _
    rw [Finset.sum_congr rfl fun y _ => hterm y, Fintype.sum_prod_type,
      Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun z _ => by rw [if_neg (Ne.symm hy), zero_mul])
        (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    simp

theorem fineMap_onesIns : ∀ L : List FineLetter, FineMap M d sort pc FP [] L (onesInsString d L)
  | [] => by
      convert FineMap.id (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] using 1
      ext u u'
      exact (Matrix.one_apply_eq (α := ℂ) u).symm
  | l :: L => by
      have h : FineMap M d sort pc FP [] (l :: L)
          ((onesInsString d [l] ⊗ₖ onesInsString d L).submatrix (stringAppendEquiv d [l] L) (stringAppendEquiv d [] [])) :=
        FineMap.juxt (fineMap_onesIns_letter l) (fineMap_onesIns L)
      convert h using 1
      ext x u
      simp [onesInsString]

end SymPlGH.Paper.Section15Steps
