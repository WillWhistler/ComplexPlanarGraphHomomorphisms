module

public import SymPlGH.Paper.Section15StepsBundlesEqual
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjections

/-!
# Section 15.11, group D10: equal labels are a realisable central projection (Lemma 15.58)

At the matrices of the shores the two coarse codes pass each other by the exchange (`shoreFamily_mixedLiteral`), so
`𝒪` is the algebra of the functions on the pairs of coarse classes and its product `m_𝒪` is the copying product. Read
on `𝒪 ⊗ 𝒪'` through the coordinates `pairJoin`, the left multiplication by `Δ` is `m_𝒪^* m_𝒪`, realisable from the
product of the list algebra and its adjoint.

* `shoreFamily_mixedLiteral`: the crossing of the two coarse codes of the shores is the exchange.
* `pairJoin`, `listLeft_equalLabels_join`: `L_Δ = m_𝒪^* m_𝒪` in the coordinates `𝒪 ⊗ 𝒪'`.
* `realisableCentralProjection_equalLabels` (Lemma 15.58): `Δ`, "the two pairs of labels are equal", is a realisable
  central projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Join

variable {F : CodeFamily Bool}

local notation "PP" => pairPairSort

/-- **The coordinates `𝒪 ⊗ 𝒪' = 𝒪 × 𝒪`** of the list algebra with two numbers of each kind. -/
def pairJoinFun (p : F.Tup bundleSort × F.Tup bundleSort) : F.Tup PP
  | ⟨0, _⟩ => p.1 0
  | ⟨1, _⟩ => p.1 1
  | ⟨2, _⟩ => p.2 0
  | ⟨3, _⟩ => p.2 1

/-- The tuple of `𝒪'` read at the second pair of numbers. -/
def secondPair (z : F.Tup PP) : F.Tup bundleSort
  | ⟨0, _⟩ => z 2
  | ⟨1, _⟩ => z 3

/-- **The coordinates `𝒪 ⊗ 𝒪' = 𝒪 × 𝒪`.** -/
def pairJoin : F.Tup bundleSort × F.Tup bundleSort ≃ F.Tup PP where
  toFun := pairJoinFun
  invFun z := (firstPair z, secondPair z)
  left_inv p := Prod.ext (bundleTup_ext _ _ rfl rfl) (bundleTup_ext _ _ rfl rfl)
  right_inv z := by
    funext i
    fin_cases i <;> rfl

theorem pairCopyTup_eq_join (u : F.Tup bundleSort) : pairCopyTup u = pairJoin (u, u) := by
  funext i
  fin_cases i <;> rfl

/-- **`L_Δ = m_𝒪^* m_𝒪`** in the coordinates `𝒪 ⊗ 𝒪'`, the two coarse codes passing each other by the exchange. -/
theorem listLeft_equalLabels_join (hM : MixedLiteral F) :
    listLeft F PP (equalLabels (F := F)) =
      ((F.frameMul bundleSort)ᴴ * F.frameMul bundleSort).submatrix pairJoin.symm pairJoin.symm := by
  rw [listLeft_equalLabels_range hM]
  ext z z'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyIncl, Matrix.of_apply, submatrix_apply,
    frameMul_bundleSort hM, apply_ite star, star_one, star_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ∀ w : F.Tup PP, (w = pairCopyTup u) ↔ ((pairJoin.symm w).1 = u ∧ (pairJoin.symm w).2 = u) := by
    intro w
    rw [pairCopyTup_eq_join]
    constructor
    · rintro rfl
      simp
    · intro h
      rw [← Equiv.apply_symm_apply pairJoin w]
      exact congrArg pairJoin (Prod.ext h.1 h.2)
  by_cases h1 : z = pairCopyTup u
  · by_cases h2 : z' = pairCopyTup u
    · rw [if_pos h1, if_pos h2, if_pos ((e z).1 h1), if_pos ((e z').1 h2)]
    · rw [if_neg h2, if_neg fun h => h2 ((e z').2 h), mul_zero, mul_zero]
  · rw [if_neg h1, if_neg fun h => h1 ((e z).2 h), zero_mul, zero_mul]

end Join

theorem relabel_sandwich {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (A : Matrix α α ℂ) :
    (1 : Matrix β β ℂ).submatrix id e * A * (1 : Matrix β β ℂ).submatrix e id = A.submatrix e.symm e.symm := by
  rw [Matrix.mul_assoc]
  ext b b'
  simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply]
  rw [Fintype.sum_eq_single (e.symm b)]
  · rw [Fintype.sum_eq_single (e.symm b')]
    · simp
    · intro a ha
      rw [if_neg, mul_zero]
      intro h
      exact ha ((Equiv.eq_symm_apply e).2 h)
  · intro a ha
    rw [if_neg, zero_mul]
    intro h
    exact ha ((Equiv.eq_symm_apply e).2 h.symm)

section Shores

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The two coarse codes of the shores pass each other by the exchange.** -/
theorem shoreFamily_mixedLiteral : MixedLiteral (shoreFamily M) := by
  intro s t hst a b
  cases s <;> cases t
  · exact absurd rfl hst
  · exact coordinateCodeExchange_block a b
  · exact coordinateCodeExchange_block a b
  · exact absurd rfl hst

local notation "PP" => pairPairSort

include xfer in
/-- The coordinates `𝒪 ⊗ 𝒪' = 𝒪 × 𝒪` are realisable, from the list wire to the two list wires. -/
theorem pairJoin_realisable :
    ((shoreKindCharts M).listChart pairPairSort).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).listChart bundleSort)) ((1 : Matrix (CodeFamily.Tup (shoreFamily M) PP)
      (CodeFamily.Tup (shoreFamily M) PP) ℂ).submatrix pairJoin id) := by
  have w := kindList_one_realisable M xfer (N := 3) PP
  refine (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts w rfl rfl rfl ?_ rfl ?_
    (Equiv.refl _) pairJoin ?_ ?_
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · ext w' z
    rfl
  · ext w' p
    show (∏ i : Fin (3 + 1), (shoreKindCharts M).kindChart (PP i) (fun _ => w' (Fin.cast rfl i)) (pairJoin p i)) =
      (∏ i : Fin (1 + 1), (shoreKindCharts M).kindChart (bundleSort i) (fun _ => w' (Fin.castAdd 2 i)) (p.1 i)) *
      (∏ j : Fin (1 + 1), (shoreKindCharts M).kindChart (bundleSort j) (fun _ => w' (Fin.natAdd 2 j)) (p.2 j))
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
    rfl

include xfer in
/-- The coordinates `𝒪 × 𝒪 = 𝒪 ⊗ 𝒪'` are realisable, from the two list wires to the list wire. -/
theorem pairJoin_symm_realisable :
    (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).listChart bundleSort)).Realisable
      ((shoreKindCharts M).listChart pairPairSort) ((1 : Matrix (CodeFamily.Tup (shoreFamily M) PP)
      (CodeFamily.Tup (shoreFamily M) PP) ℂ).submatrix id pairJoin) := by
  have w := kindList_one_realisable M xfer (N := 3) PP
  refine (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts w rfl rfl ?_ rfl ?_ rfl
    pairJoin (Equiv.refl _) ?_ ?_
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · ext w' p
    show (∏ i : Fin (3 + 1), (shoreKindCharts M).kindChart (PP i) (fun _ => w' (Fin.cast rfl i)) (pairJoin p i)) =
      (∏ i : Fin (1 + 1), (shoreKindCharts M).kindChart (bundleSort i) (fun _ => w' (Fin.castAdd 2 i)) (p.1 i)) *
      (∏ j : Fin (1 + 1), (shoreKindCharts M).kindChart (bundleSort j) (fun _ => w' (Fin.natAdd 2 j)) (p.2 j))
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
    rfl
  · ext w' z
    rfl

include xfer roots conj keep in
/-- **The left multiplication by `Δ` is realisable**, as `m_𝒪^* m_𝒪` read through the coordinates `𝒪 ⊗ 𝒪'`. -/
theorem listLeft_equalLabels_realisable :
    ((shoreKindCharts M).listChart pairPairSort).Realisable ((shoreKindCharts M).listChart pairPairSort) (listLeft (shoreFamily M) PP (equalLabels (F := shoreFamily M))) := by
  have hm := kindList_mul_realisable M xfer roots (N := 1) bundleSort
  have hma := hm.adjoint C conj keep
  have h := (pairJoin_realisable M xfer).comp ((hm.comp hma).comp (pairJoin_symm_realisable M xfer))
  refine h.of_eq ?_
  rw [listLeft_equalLabels_join (shoreFamily_mixedLiteral M), relabel_sandwich]

include xfer roots conj keep in
/-- **Lemma 15.58: equal labels are a realisable central projection.** On the list algebra `𝒪 ⊗ 𝒪'` with two numbers
of each kind, `Δ` ("the two pairs of labels are equal") is central and idempotent, its left multiplication is
self-adjoint, and `L_Δ ⊗ 1` on `𝒩 ⊗ ∅` is realisable; its range is `𝒪`, embedded by the copying
(`listLeft_equalLabels_range`). -/
theorem realisableCentralProjection_equalLabels (positive : 0 < q) :
    RealisableCentralProjection M PP (equalLabels (F := shoreFamily M)) := by
  have hM := shoreFamily_mixedLiteral M
  refine ⟨fun η => equalLabels_central hM η, equalLabels_idem hM, listLeft_equalLabels_herm hM, ?_⟩
  exact (listLeft_equalLabels_realisable M xfer roots conj keep).tensor (legString_wire (M := M) C positive [])

end Shores

end SymPlGH.Paper.Section15Steps
