module

public import SymPlGH.Paper.Section15Lemma1572WholeListPlaceRule
public import SymPlGH.Paper.Section15Lemma1572WholeListPresentedPass
public import SymPlGH.Paper.Section15StepsBundlesBraidPlace
public import SymPlGH.Paper.Section15Lemma1572WholeListPresentedBundle

/-!
# Lemma 15.72(iii): the projection rule with the larger numbering, at a place of the adjoined frame

At a place `c = (𝔩, 𝔯)` of a list algebra with at least three numbers, the passage `K_c = (1_A ⊗ R̲_{X,T})(Θ_c τ^* ⊗ 1)`
of the bundle through `A ⊗ T` commutes with every realisable idempotent of `A ⊗ T` commuting with the two actions:
the numbers of `c` are moved to the front (`placeFront_exists`), `Θ_c = W_c W_c^*` (Lemma 15.59), and (L4) holds at the
lift at `c` (`placeLiftK_natural`, `placeLiftK_eq`).

* `thetaPass_natural_place`: **(L4) at a place, read on the bundle.**

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.43 (L4), 15.59; Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf adjoinedThetaPass)
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **(L4) at a place, read on the bundle** (Lemma 15.67): at a place `c = (𝔩, 𝔯)` of a list algebra with at least
three numbers, `K_c = (1_A ⊗ R̲_{X,T})(Θ_c τ^* ⊗ 1_T)` commutes with every realisable idempotent of `A ⊗ T` that
commutes with the two actions. -/
theorem thetaPass_natural_place (lxfer : LocalToFine D period M.X hl hr) {n k' : ℕ} (h : n = k' + 1)
    (s : Fin (n + 2) → Bool) (l r : Fin (n + 2)) (hls : s l = false) (hrs : s r = true) (T : List Bool)
    (E : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ)
    (hEreal : (shoreKindCharts M).Realisable s T T E) (hEE : E * E = E) (hEc : ActsCommute M s T T E) :
    adjoinedThetaPass (bundleTheta s l r hls hrs (partBim M xfer roots conj keep positive d B))
        ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) s)
        (bundlePassB M xfer roots conj keep positive d B T) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        adjoinedThetaPass (bundleTheta s l r hls hrs (partBim M xfer roots conj keep positive d B))
          ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) s)
          (bundlePassB M xfer roots conj keep positive d B T) := by
  subst h
  obtain ⟨rest, β0, h1, h2, h3, h4, h5⟩ := placeFront_exists M xfer conj keep positive s l r hls hrs
  let β : Matrix ((shoreFamily M).Tup s) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ := β0
  have h1' : ListIso β := h1
  have h2' : ListPassNatural β := h2
  have h3' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
      ((shoreKindCharts M).listChart s) β := h3
  have sA : ∀ (a₁ : (shoreFamily M).X false) (a' : (shoreFamily M).X (s l)), HEq a₁ a' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a₁) =
        slotPoint (shoreFamily M) s l a' := fun a₁ a' h => h4 a₁ a' h
  have sB : ∀ (b₁ : (shoreFamily M).X true) (b' : (shoreFamily M).X (s r)), HEq b₁ b' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b₁) =
        slotPoint (shoreFamily M) s r b' := fun b₁ b' h => h5 b₁ b' h
  have hpB : IsPlace M s (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc) := by
    obtain ⟨l0, r0, hl0, hr0, a, b, ha, hb, hpc'⟩ := id hpc
    have el : l0 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨l0, rfl⟩ with e | e <;> subst e
      · rfl
      · exact absurd hl0 (by decide)
    have er : r0 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨r0, rfl⟩ with e | e <;> subst e
      · exact absurd hr0 (by decide)
      · rfl
    subst el er
    let a' : (shoreFamily M).X (s l) := cast (congrArg (shoreFamily M).X hls.symm) a
    let b' : (shoreFamily M).X (s r) := cast (congrArg (shoreFamily M).X hrs.symm) b
    have ha' : HEq a a' := (cast_heq _ _).symm
    have hb' : HEq b b' := (cast_heq _ _).symm
    refine ⟨l, r, hls, hrs, a', b', ha'.symm.trans ha, hb'.symm.trans hb, ?_⟩
    rw [hpc']
    show β *ᵥ (shoreFamily M).appendedConst rest bundleSort ((shoreFamily M).frameProd bundleSort
        (slotPoint (shoreFamily M) bundleSort 0 a) (slotPoint (shoreFamily M) bundleSort 1 b)) =
      (shoreFamily M).frameProd s (slotPoint (shoreFamily M) s l a') (slotPoint (shoreFamily M) s r b')
    rw [← frameProd_appendedConst, brd_listIso_frameProd h1', sA a a' ha', sB b b' hb']
  have hΘ := (bundlePart_place_bimodule M xfer roots conj keep positive d B s rest h1' h2' h3'
    (h3'.adjoint C conj keep) hpB l r hls hrs sA sB).2.1
  have hK := placeLiftK_eq M xfer roots conj keep positive d B s rest h1' h2' h3' (h3'.adjoint C conj keep) hpB T
  have hN := placeLiftK_natural M xfer roots conj keep positive d B s rest h1' h2' h3' (h3'.adjoint C conj keep) hpB
    lxfer T E hEreal hEE hEc
  rw [hK, hΘ] at hN
  exact hN

/-- **The passages at the old places, summed, commute with a realisable idempotent of the adjoined frame** (Lemma
15.67). -/
theorem oldPlaceThetaPass_sum_natural (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (O : OuterOpening (shoreFamily M)) {k' : ℕ}
    (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1)
    (E : Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ)
    (hEreal : (shoreKindCharts M).Realisable (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) E)
    (hEE : E * E = E)
    (hEc : ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) E) :
    (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
        oldPlaceThetaPass M xfer roots conj keep positive d lxfer W B O l r) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer W B O l r) := by
  refine (Matrix.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun l _ => ?_).trans (Matrix.mul_sum _ _ _).symm)
  refine (Matrix.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun r _ => ?_).trans (Matrix.mul_sum _ _ _).symm)
  unfold oldPlaceThetaPass
  split_ifs with hc
  · exact thetaPass_natural_place M xfer roots conj keep positive d B lxfer h _ _ _ _ _ _ E hEreal hEE hEc
  · rw [Matrix.zero_mul, Matrix.mul_zero]

/-- **From a compressed natural passage to the passage of `𝒩`**: if `(J^* ⊗ 1) K (1 ⊗ J) = p^*` for an
isometry `J` and `K` commutes with `E = J L J^*`, `L` self-adjoint, then `p` is natural for `L`. -/
theorem passNatural_of_compressed {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k : ℕ}
    (p : Matrix (Y × Fin k) (Fin k × Y) ℂ) (J : Matrix X (Fin k) ℂ) (K : Matrix (X × Y) (Y × X) ℂ)
    (Lz : Matrix (Fin k) (Fin k) ℂ) (hJ : Jᴴ * J = 1) (hL : Lzᴴ = Lz)
    (hc : (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ J) = pᴴ)
    (hK : K * ((1 : Matrix Y Y ℂ) ⊗ₖ (J * Lz * Jᴴ)) = ((J * Lz * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * K) :
    MatrixPassNatural p p Lz := by
  have hEJ : J * Lz * Jᴴ * J = J * Lz := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hJE : Jᴴ * (J * Lz * Jᴴ) = Lz * Jᴴ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have key : pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Lz) = (Lz ⊗ₖ (1 : Matrix Y Y ℂ)) * pᴴ := by
    rw [← hc]
    calc (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ J) * ((1 : Matrix Y Y ℂ) ⊗ₖ Lz)
        = (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (K * ((1 : Matrix Y Y ℂ) ⊗ₖ (J * Lz * Jᴴ))) *
            ((1 : Matrix Y Y ℂ) ⊗ₖ J) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ, Matrix.mul_one]
      _ = ((Jᴴ * (J * Lz * Jᴴ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ J) := by
          rw [hK, ← Matrix.mul_assoc (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = _ := by
          rw [hJE, show (Lz * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) = (Lz ⊗ₖ (1 : Matrix Y Y ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
          simp only [Matrix.mul_assoc]
  unfold MatrixPassNatural
  have k2 := congrArg Matrix.conjTranspose key
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, hL] at k2
  exact k2.symm

end SymPlGH.Paper.Section15Steps
