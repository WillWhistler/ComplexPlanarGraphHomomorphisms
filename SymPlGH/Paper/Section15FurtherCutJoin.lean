module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector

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
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Family

open SymPlGH.Evaluation.Odd.Codes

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

variable (hper : 2 < period)
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "A" => frobRegAlg R
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R
local notation "RealNum" => NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option maxHeartbeats 2500000 in
/-- Join the realisable restrictions of a central numbering to the two
endpoints. The common part must be counted only once. -/
theorem furtherCut_join_supports (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (g z z' : Fin k → ℂ) (hg : NC O g)
    (hz : z = regAlgProd A g (LE (GG x))) (hz' : z' = regAlgProd A g (RE (GG x)))
    (hr : RealNum (leftMulR A z)) (hr' : RealNum (leftMulR A z')) :
    ∃ h : Fin k → ℂ, RegAlgCentral A h ∧
      Lf [] h ∈ Submodule.span ℂ {t : Matrix (LL []) (LL []) ℂ | IW t} ∧
      NL h * GG x = NL g * GG x ∧ NR h * GG x = NR g * GG x := by
  let s := LE (GG x)
  let t := RE (GG x)
  let w := regAlgProd A z t
  have hsC := realisableCentralProj_inNumberedC M xfer roots conj keep positive d lxfer hpc hper R O
    (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have ht := rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
  have htC := realisableCentralProj_inNumberedC M xfer roots conj keep positive d lxfer hpc hper R O ht
  have mulC := (inNumberedC_algebra M xfer roots conj keep positive d lxfer Wc R O).2.2.2.2.1
  have hzC : NC O z := hz.symm ▸ mulC g s hg hsC
  have hz'C : NC O z' := hz'.symm ▸ mulC g t hg htC
  have hwC : NC O w := mulC z t hzC htC
  have hwr : RealNum (leftMulR A w) := by
    rw [show w = regAlgProd A z t from rfl, leftMulR_regAlgProd _ (frobRegAlg_assoc R)]
    exact numberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hr ht.2.2.2
  refine ⟨z - (w - z'), ?_, ?_, ?_, ?_⟩
  · unfold RegAlgCentral
    rw [leftMulR_sub', leftMulR_sub', rightMulR_sub', rightMulR_sub', hzC.1, hwC.1, hz'C.1]
  · have hsub : ∀ u v : Fin k → ℂ, Lf [] (u - v) = Lf [] u - Lf [] v := by
      intro u v
      unfold wordLeft
      rw [leftMulR_sub']
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [sub_mul]
    have mem : ∀ u, NC O u → RealNum (leftMulR A u) →
        Lf [] u ∈ Submodule.span ℂ {t : Matrix (LL []) (LL []) ℂ | IW t} :=
      fun _ hu hu' => Submodule.subset_span
        (wordLeft_nil_isWordLiftMap_of_numbering M xfer roots conj keep positive d lxfer hpc hper R O hu hu')
    rw [hsub, hsub]
    exact Submodule.sub_mem _ (mem z hzC hr) (Submodule.sub_mem _ (mem w hwC hwr) (mem z' hz'C hr'))
  · have hs : NL s * GG x = GG x :=
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1
    have hzL : NL z * GG x = NL g * GG x := by
      rw [hz, numLeft_prod, Matrix.mul_assoc, hs]
    have hwL : NL w * GG x = NL z' * GG x := by
      unfold w
      rw [← regAlgProd_comm_of_central (z := z) htC.1, numLeft_prod, Matrix.mul_assoc, hzL,
        hz', ← regAlgProd_comm_of_central (z := g) htC.1, numLeft_prod, Matrix.mul_assoc]
    rw [numLeft_sub, numLeft_sub, Matrix.sub_mul, Matrix.sub_mul, hwL, sub_self, sub_zero, hzL]
  · have hfix : NR t * GG x = GG x := by
      rw [← pieceProj_numRight_comm]
      exact (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1
    have hcut : ∀ y, NR (regAlgProd A y t) * GG x = NR y * GG x := by
      intro y
      rw [← regAlgProd_comm_of_central (z := y) htC.1, numRight_prod, Matrix.mul_assoc, hfix]
    have hwR : NR w * GG x = NR z * GG x := hcut z
    have hzR : NR z' * GG x = NR g * GG x := by rw [hz']; exact hcut g
    rw [numRight_sub, numRight_sub, Matrix.sub_mul, Matrix.sub_mul, hwR, sub_sub_cancel, hzR]


end Family

end SymPlGH.Paper.Section15Steps
