module

public import SymPlGH.Paper.Section13DiagramsCentralMapsStates
public import SymPlGH.Paper.Section15CentreInPairsLaws
public import SymPlGH.Paper.Section15CentreScaleAtFineCut
public import SymPlGH.Paper.Section15PairsOfLoopsCore
public import SymPlGH.Paper.Section15CentreInPairsCentral

/-!
# Lemma 15.66: the labels of `J` over the pairs of summands

The scalar `κ = c_J / c_Z²` of the count of the two insertions of the centre in `J` is `|Γ₀|`
(`centreInsertScale_eq_card`). For two arrows `φ_L, φ_R` from the centre to `J` in diagrams with central maps of the
family of `J` that keep the units and the products, with the count `η_J^* m_J (φ_L ⊗ φ_R) = κ p^*` for a state `p` of
the pair of centres idempotent under the product of the pair, the labels of `J` in coordinates lie over the pairs of
labels of the centre, with `|Γ₀|` of them over each pair of a class read from `p` and none over the other pairs
(`pairLoops_labels_over_pairs`).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Paper.Section15
open CategoryTheory MonoidalCategory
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

/-- **The scalar of the count of the two insertions is `|Γ₀|`**: `c_J / c_Z² = |Γ_a|` for every fine cut and every
summand `a` of its cut refined by the numbered centre. -/
theorem centreInsertScale_eq_card (hpc : IsPlace M bundleSort pc) (c : FineCut d)
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt c)).r) :
    centreInsertScale M xfer roots conj keep positive d hpc =
      (Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a) : ℂ) :=
  pairLoopsScale_div_centreScale_sq M xfer roots conj keep positive d hpc true c a

/-- The scalar of the count of the two insertions is nonzero. -/
theorem centreInsertScale_ne_zero (hpc : IsPlace M bundleSort pc) :
    centreInsertScale M xfer roots conj keep positive d hpc ≠ 0 := by
  unfold centreInsertScale
  have h1 : ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pairLoopsScale_pos M xfer roots conj keep positive d hpc true).ne'
  have h2 : ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (centreScale_pos M xfer roots conj keep positive d hpc).ne'
  exact div_ne_zero h1 (pow_ne_zero 2 h2)

set_option quotPrecheck false

set_option hygiene false in
local notation "Fj" => pairLoopsFamily M xfer roots conj keep positive d hpc lxfer

set_option hygiene false in
local notation "Ej" => centreInsertCentral M xfer roots conj keep positive d hpc lxfer

set_option hygiene false in
local notation "fL" => centreLeftWord M xfer roots conj keep positive d hpc lxfer

set_option hygiene false in
local notation "fR" => centreRightWord M xfer roots conj keep positive d hpc lxfer

set_option maxHeartbeats 2000000 in
/-- The left insertion of the centre in `J` is a diagram with central maps. -/
theorem centreLeftWord_isDiag (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    FrobCodeFamily.CentralMaps.IsDiag (Ej) (fL) :=
  FrobCodeFamily.CentralMaps.IsDiag.gen (E := Ej) true

set_option maxHeartbeats 2000000 in
/-- The right insertion of the centre in `J` is a diagram with central maps. -/
theorem centreRightWord_isDiag (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    FrobCodeFamily.CentralMaps.IsDiag (Ej) (fR) :=
  FrobCodeFamily.CentralMaps.IsDiag.gen (E := Ej) false

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.66, the labels of `J` over the pairs of summands**: let `f, g` be the two insertions of the centre `Z`
in `J`, central maps of the family of `J` keeping the units and the products, and let `p` be a state of `Z ⊗ Z` with
the count `η_J^* m_J (f ⊗ g) = κ p^*`, `κ = c_J / c_Z²`, idempotent under the product of the pair (the products of `Z`
after the exchange of the middle letters). Then in every coordinates of the diagrams with central maps (which restrict
to coordinates of the code diagrams of the family) the labels of `J` lie over the pairs `(π_L x, π_R x)` of labels of
`Z`, `f` and `g` being read as the indicators of `π_L` and `π_R`; there is a relation `R` on the labels of `Z` (the
classes read from `p`) with `|Γ₀|` labels of `J` over each pair in `R` and none over the other pairs, at every fine
cut and every summand `a` of its refined cut (`Γ₀ = Γ_a`). -/
theorem pairLoops_labels_over_pairs (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (p : Matrix ((Fj).word [centreSort, centreSort]) ((Fj).word []) ℂ)
    (hD : HMul.hMul (HMul.hMul ((Fj).unitGen (pairLoopsSort true))ᴴ ((Fj).mulGen (pairLoopsSort true)))
        (id (wordKron (fL) (fR)) :
          Matrix ((Fj).word [pairLoopsSort true, pairLoopsSort true]) ((Fj).word [centreSort, centreSort]) ℂ) =
      centreInsertScale M xfer roots conj keep positive d hpc • pᴴ)
    (hp : HMul.hMul (HMul.hMul
        (id (wordKron ((Fj).mulGen centreSort) ((Fj).mulGen centreSort)) :
          Matrix ((Fj).word [centreSort, centreSort])
            ((Fj).word [centreSort, centreSort, centreSort, centreSort]) ℂ)
        (id (wordKron ((Fj).wordProj [centreSort])
            (wordKron ((Fj).crossGen centreSort centreSort) ((Fj).wordProj [centreSort]))) :
          Matrix ((Fj).word [centreSort, centreSort, centreSort, centreSort])
            ((Fj).word [centreSort, centreSort, centreSort, centreSort]) ℂ))
        (id (wordKron p p) : Matrix ((Fj).word [centreSort, centreSort, centreSort, centreSort])
          ((Fj).word []) ℂ) = p)
    (Cd : FrobCodeFamily.CentralMaps.Coords (Ej)) (c : FineCut d)
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt c)).r) :
    ∃ πL πR : Cd.X (pairLoopsSort true) → Cd.X centreSort,
      (∀ x i, Cd.entry (FrobCodeFamily.CentralMaps.Diag.ofDiagram (fL) (centreLeftWord_isDiag M xfer roots conj keep
        positive d hpc lxfer)) x i = if πL x = i then 1 else 0) ∧
      (∀ x i, Cd.entry (FrobCodeFamily.CentralMaps.Diag.ofDiagram (fR) (centreRightWord_isDiag M xfer roots conj keep
        positive d hpc lxfer)) x i = if πR x = i then 1 else 0) ∧
      ∃ R : Cd.X centreSort → Cd.X centreSort → Prop, ∀ i j,
        (R i j ∧ (Finset.univ.filter fun x => πL x = i ∧ πR x = j).card =
            Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
              (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a)) ∨
          (¬ R i j ∧ (Finset.univ.filter fun x => πL x = i ∧ πR x = j).card = 0) := by
  obtain ⟨πL, πR, hL, hR, R, hc⟩ := Cd.read_pairCount_classes_of_matrices
    (FrobCodeFamily.CentralMaps.Diag.ofDiagram (fL) (centreLeftWord_isDiag M xfer roots conj keep positive d hpc lxfer))
    (FrobCodeFamily.CentralMaps.Diag.ofDiagram (fR) (centreRightWord_isDiag M xfer roots conj keep positive d hpc lxfer))
    (centreLeftWord_unit M xfer roots conj keep positive d hpc lxfer)
    (centreLeftWord_mul M xfer roots conj keep positive d hpc lxfer)
    (centreRightWord_unit M xfer roots conj keep positive d hpc lxfer)
    (centreRightWord_mul M xfer roots conj keep positive d hpc lxfer)
    (centreInsertScale_ne_zero M xfer roots conj keep positive d hpc) p hD hp
  refine ⟨πL, πR, hL, hR, R, fun i j => ?_⟩
  rw [centreInsertScale_eq_card M xfer roots conj keep positive d hpc c a] at hc
  rcases hc i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
  · exact Or.inr ⟨h1, by exact_mod_cast h2⟩

end SymPlGH.Paper.Section15Steps
