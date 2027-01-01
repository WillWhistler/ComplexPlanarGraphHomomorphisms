module

public import SymPlGH.Paper.Section15BundlesLabelsActStringRead

/-!
# Lemma 15.17(a), `J′`: the splitting of the strings `T V Vᵛ` and the units at the letters

The action of the bundle of `J′` on the doubled wire is read on the string of legs `V Vᵛ` (Lemma 15.17(a), `J′`;
Lemma 15.68 with the two legs in the other order). The units of the string `T V Vᵛ` are those of `T V` and then of the
letter `Vᵛ` (`strConcat_unitIns_splitTF`), and at a point of `𝒪` the product over `𝒪` with `𝒪 ⊗ Vᵛ` read at the unit
splits (`point_balance_unitInsF`).

Paper: Lemma 15.17(a); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- The doubled wire `V Vᵛ` beside a wire, read as the letter `V` and then the letter `Vᵛ`. -/
def legSplitTF (Z : Type) : Z × strType q [true, false] → (Z × strType q [true]) × strType q [false] :=
  fun p => ((p.1, (p.2.1, ())), (p.2.2.1, ()))

/-- **The units of `T V Vᵛ` are those of `T V` and then of `Vᵛ`**:
`ε_{T, V Vᵛ} (A ⊗ 𝟙) = ε_{T V, Vᵛ} (ε_{T, V} (A ⊗ 𝟙) ⊗ 𝟙)`. -/
theorem strConcat_unitIns_splitTF (T : List Bool) {Z : Type} [Fintype Z] (A : Matrix (G × strType q T) Z ℂ) :
    strConcat (shoreKindCharts M) bundleSort T [true, false] *
        (A ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false])) =
      (strConcatTo (shoreKindCharts M) bundleSort (T ++ [true]) [false] (T ++ [true, false]) (by simp) *
        ((strConcat (shoreKindCharts M) bundleSort T [true] *
            (A ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]))) ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [false]))).submatrix id (legSplitTF Z) := by
  rw [strConcatTo_eq_submatrix', submatrix_id_mul_left', strConcat_mul_kron_unitIns, strConcat_mul_kron_unitIns,
    strConcat_mul_kron_unitIns]
  ext ⟨g, u⟩ ⟨z, ⟨x, ⟨m, ⟨⟩⟩⟩⟩
  simp only [Matrix.submatrix_apply, id, Matrix.of_apply, legSplitTF]
  generalize_proofs h1
  set u' := cast h1 u with hu'
  have hsp := strAppendEquiv_assoc (q := q) T [true] [false] (List.append_assoc _ _ _) u'
  have hc : cast (congrArg (strType q) (List.append_assoc T [true] [false])) u' = u := by
    rw [hu', cast_cast, cast_eq]
  rw [hc] at hsp
  have hsp' : strAppendEquiv T [true, false] u = _ := hsp
  rw [hsp']
  generalize strAppendEquiv (T ++ [true]) [false] u' = a
  generalize strAppendEquiv T [true] a.1 = c
  obtain ⟨c1, ⟨x', ⟨⟩⟩⟩ := c
  obtain ⟨a1, ⟨m', ⟨⟩⟩⟩ := a
  have e : (strAppendEquiv (q := q) [true] [false]).symm ((x', ()), (m', ())) = (x', (m', ())) := rfl
  erw [e]
  by_cases hx : x' = x
  · subst hx
    by_cases hm : m' = m
    · subst hm
      simp only [ite_true]
    · have h1 : ¬ ((x', (m', ())) : strType q [true, false]) = (x', (m, ())) :=
        fun h => hm (congrArg (fun p => p.2.1) h)
      have h2 : ¬ ((m', ()) : strType q [false]) = (m, ()) := fun h => hm (congrArg Prod.fst h)
      simp only [h1, h2, ite_false]
  · have h1 : ¬ ((x', (m', ())) : strType q [true, false]) = (x, (m, ())) := fun h => hx (congrArg Prod.fst h)
    have h2 : ¬ ((x', ()) : strType q [true]) = (x, ()) := fun h => hx (congrArg Prod.fst h)
    simp only [h1, h2, ite_false, ite_self]

/-- **At a point of `𝒪`, the product over `𝒪` with `𝒪 ⊗ Vᵛ` read at the unit**:
`(1 ⊗ l(e_c)) B (X ⊗ 𝟙) = r(e_c) X ⊗ l(e_c) 𝟙`. -/
theorem point_balance_unitInsF {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] (r : (G → ℂ) → Matrix A A ℂ)
    (c₀ : G) (X : Matrix A Z ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (Pi.single c₀ 1)) *
        balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (X ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) =
      (r (Pi.single c₀ 1) * X) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (Pi.single c₀ 1) *
        unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hl := isLeftActionOf_adjLeft (F := shoreFamily M) (sort := bundleSort) (Y := strType q [false])
  rw [balanceWith_bundle hM, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single c₀]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, leftAct_single_mul hM hl c₀ c₀,
      if_pos rfl]
  · intro g _ hg
    rw [← Matrix.mul_kronecker_mul, leftAct_single_mul hM hl c₀ g, if_neg (Ne.symm hg), Matrix.kronecker_zero,
      Matrix.zero_mul]
  · simp

end SymPlGH.Paper.Section15Steps
