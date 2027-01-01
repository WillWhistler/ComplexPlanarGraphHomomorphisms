module

public import SymPlGH.Paper.Section15PairsOfLoopsCore
public import SymPlGH.Paper.Section15PairsOfLoopsOverSummands
public import SymPlGH.Paper.Section15PairsOfLoopsLabelsOverPairs
public import SymPlGH.Paper.Section15CentreInPairsClassState
public import SymPlGH.Paper.Section15CentreInPairsPrimeCopyReading
public import SymPlGH.Paper.Section15CentreInPairsPrimeCarrier
public import SymPlGH.Paper.Section15CentreInPairsCoarse
public import SymPlGH.Paper.Section15ConjPrintedJPrime

/-!
# Lemma 15.66 ((5b) the pairs of loops are an even equality structure)

All the clauses of Lemma 15.66 for the object `J` of the pairs of loops of opposite grades, with the product
`m_J = ρ^{-1/2} ι^* v (ι ⊗ ι)` and the unit `u_J = ρ^{1/2} ι^* 𝟙`, and for its conjugate `J′ = J̄`:

* the laws and the signed coordinates (`lemma_15_66_printed_core`, `lemma_15_66_printed_core_conj`): special dagger
  Frobenius, commutative, the codes of their sorts, and in signed coordinates even and commutative, an equality
  structure on its labels;
* the same for `J′ = J̄`, with its printed count (`lemma_15_66_conj_printed_closed`);
* the pairs of summands, at the cut of every fine cut refined by the numbered centre (where the
  summands of the grade-zero algebra are the copies `c_i` of the centre): `J` is the range of the pairs of loops
  before the end cuts there, the realization of the range of `E_J`; the pairs `u_ij = √ρ (c_i ⊗ c_j)` are orthogonal
  idempotents of `m_J` summing to the unit, with `u_ij u_ij^* = |Γ₀|`;
  `Γ₀ = Γ_a`, the grades with a loop at a summand `a`, is the same group for every summand, the group of the grades
  fixing it, and `ρ (d_B k²)² = |Γ₀|`;
* the bundle form of the count for `J` (Lemmas 15.58, 15.67): the labels of the bundle `J̲` lie over the pairs of
  labels of the bundle `Z̲` of the centre, `|Γ₀|` of them over each pair at one point of `𝒪 = 𝒞_L ⊗ 𝒞_R` and none over
  the other pairs (`pairLoops_labels_over_coarse`). The printed count, over the summands of the grade-zero algebra, is
  `lemma_15_66_labels_of_copyReading`.
* `lemma_15_66_labels_of_copyReading`: in a COPY reading of `J` at the refined cut, the labels are the summands of
  `J`, each over exactly one pair `(i, j)`, `|Γ₀|` of them over each pair;
* `lemma_15_66_printed_at_datum`: the same at the datum of the odd branch, at every place of `𝒪`.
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
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Selection SymPlGH.Paper.Section15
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

set_option quotPrecheck false

set_option hygiene false in
local notation "KC" => FineCut.centreCornerAt c

set_option hygiene false in
local notation "HB" => (FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)

set_option hygiene false in
local notation "EC" => FineCut.centreCutCopiesAt c

set_option hygiene false in
local notation "ρJ" => pairLoopsScale M xfer roots conj keep positive d hpc true

set_option hygiene false in
local notation "hρJ" => pairLoopsScale_pos M xfer roots conj keep positive d hpc true

set_option hygiene false in
local notation "hGJ" => pairLoopsScale_gram M xfer roots conj keep positive d hpc true

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure), for `J` and for its conjugate
`J′ = J̄`, with `ρ` the scale of the product of `J`:
(1) `J` and `J′`, with their products and units, are special dagger Frobenius with `m m^* = 1`, commutative (the
product unchanged by the self-passage), the codes of their sorts in the family of the label wires, and in every signed
coordinates even and commutative, equality structures whose labels are their summands, as many as the squared norm of
the unit (`lemma_15_66_printed_core`, `lemma_15_66_printed_core_conj`);
(2) the same holds for `J′ = J̄`, formed from the conjugate algebra: the relations of `J′` for every isometry onto its
range, `J′` as the member of the family with the inclusion `ῑ`, the product `conj(m_J)` and the unit `conj(u_J)`, and
the printed count: at every fine cut refined by the numbered centre, in every COPY reading of `J′` the labels are its
summands, `|Γ₀|` of them over each pair of summands of the grade-zero algebra (`lemma_15_66_conj_printed_closed`);
(3) at every fine cut `c`, refined by the numbered centre (the summands of the grade-zero algebra being the copies
`c_i` of the centre there): the projection `E_J` and the cut product of pairs are the carrier readings of the range
of the pairs of loops before the end cuts and of its product, and these are carried to the refined cut;
(4) there the pairs `u_ij = √ρ (c_i ⊗ c_j)` lie in `J`, are orthogonal idempotents of `m_J` summing to the unit
`√ρ (η ⊗ η)`, with the Gram `u_ij u_kl^* = δ_ik δ_jl ρ (d_B k²)²`, the common counts `|Γ_a ∩ Γ_b| = ρ (d_B k²)²`, and
`m_J m_J^* = 1` (`copyPairs_laws`);
(5) `Γ₀ = Γ_a` is one group for all summands, the group of the grades fixing a summand, and `ρ (d_B k²)² = |Γ₀|`;
(6) the printed count for `J`: in every COPY reading at the refined cut the labels are the summands, each over exactly
one pair `(i, j)` of summands of the grade-zero algebra, `|Γ₀|` of them over each pair (`refined_copyPairs_labels`);
(7) the bundle form of the count for `J` (Lemmas 15.58, 15.67; the printed count is in (6)): in every coordinates of
the diagrams with the insertions `f, g` of the bundle `Z̲` of the centre in the bundle `J̲` and the maps `ι_L, ι_R` from
the coarse label wires to `Z̲` (`α ↦ α · u̲`, `centreCoarseCentral`), the labels of `J̲` lie over the pairs
`(π_L x, π_R x)` of labels of `Z̲`, every label of `Z̲` lies over one point `π₀` of `𝒪 = 𝒞_L ⊗ 𝒞_R`, and over a pair
`(i, j)` there are `|Γ₀|` labels of `J̲` when `π₀ i = π₀ j` and none otherwise (`pairLoops_labels_over_coarse`). -/
theorem lemma_15_66_printed (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    type_of% (lemma_15_66_printed_core M xfer roots conj keep positive d hpc lxfer) ∧
    type_of% (lemma_15_66_printed_core_conj M xfer roots conj keep positive d hpc lxfer) ∧
    type_of% (lemma_15_66_conj_printed_closed M xfer roots conj keep positive d hpc) ∧
    ∀ c : FineCut d,
      (pairLoopsProj d true = (PassedCarrier.mat c.cJRange).submatrix (pairCoords d) (pairCoords d) ∧
        pairsMulCut d true = (PassedCarrier.mat c.cJMulR).submatrix (pairCoords d)
          ((pairCoords d).prodCongr (pairCoords d)) ∧
        type_of% c.opens_jUncutRange ∧
        type_of% (FineCut.carried_jUncutRange HB (KC).hmin) ∧
        type_of% (FineCut.carried_pairMulRaw HB (KC).hmin)) ∧
      type_of% (refined_copyPairs_laws c hρJ hGJ) ∧
      (∀ a a', gradesWithLoopFull (centreCutBlocks_mem_loop EC) (centreCut_fullLoops EC) a =
        gradesWithLoopFull (centreCutBlocks_mem_loop EC) (centreCut_fullLoops EC) a') ∧
      (∀ a, gradesWithLoopFull (centreCutBlocks_mem_loop EC) (centreCut_fullLoops EC) a =
        summandStabilizer (centreCutBlocks EC) a) ∧
      (∀ a, ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) *
          ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2 =
        (Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop EC) (centreCut_fullLoops EC) a) : ℂ)) ∧
      type_of% (refined_copyPairs_labels c hρJ hGJ) ∧
      ∀ (Cd : FrobCodeFamily.CentralMaps.Coords (centreCoarseCentral M xfer roots conj keep positive d hpc lxfer))
        (a : Fin (centreCutBlocks EC).r),
        type_of% (pairLoops_labels_over_coarse M xfer roots conj keep positive d hpc lxfer Cd c a) :=
  ⟨lemma_15_66_printed_core M xfer roots conj keep positive d hpc lxfer,
    lemma_15_66_printed_core_conj M xfer roots conj keep positive d hpc lxfer,
    lemma_15_66_conj_printed_closed M xfer roots conj keep positive d hpc,
    fun c => ⟨⟨pairLoopsProj_eq_cJRange c, pairsMulCut_eq_cJMulR d c, c.opens_jUncutRange,
        FineCut.carried_jUncutRange HB (KC).hmin, FineCut.carried_pairMulRaw HB (KC).hmin⟩,
      refined_copyPairs_laws c hρJ hGJ,
      gradesWithLoop_eq_of_gram c hρJ hGJ, loops_gradesWithLoop_eq_stabilizer c,
      fun a => pairLoopsScale_mul_sq_eq_card_gradesWithLoop M xfer roots conj keep positive d hpc true c a,
      refined_copyPairs_labels c hρJ hGJ,
      fun Cd a => pairLoops_labels_over_coarse M xfer roots conj keep positive d hpc lxfer Cd c a⟩⟩

/-- **Lemma 15.66, the labels over the pairs of summands in a COPY reading**: at every fine cut `c`, refined by the
numbered centre, in every COPY reading of `J` (a linear bijection of its states onto the functions on a finite set
`X` reading `m_J` as the pointwise product, the unit as `1` and the inner product as that of `ℂ^X`), the states read
as the labels are the summands of `J`: nonzero orthogonal idempotents summing to the unit, each under exactly one
`u_ij`, `u_ij` the sum of those under it, and `|Γ_a|` of them over each pair (`copyPairs_labels`). -/
theorem lemma_15_66_labels_of_copyReading (hpc : IsPlace M bundleSort pc) (c : FineCut d) :
    type_of% (refined_copyPairs_labels c hρJ hGJ) :=
  refined_copyPairs_labels c hρJ hGJ

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure) at the datum of the odd
branch at the odd replica of an outcome of Lemma 45.1, at every place of `𝒪`, for `J` and `J′`. -/
theorem lemma_15_66_printed_at_datum {P : SymPlGH.Decision.Branch.PrimaryData F B} (X : OddRNatDatum P)
    {pc : (shoreFamily X.M).Tup bundleSort → ℂ} (hpc : IsPlace X.M bundleSort pc) :
    type_of% (lemma_15_66_printed X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer) :=
  lemma_15_66_printed X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer

end SymPlGH.Paper.Section15Steps
