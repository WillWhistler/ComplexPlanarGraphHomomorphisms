module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport

/-! # A cut at the left end of a piece reaches a cut at the right end -/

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false
set_option hygiene false

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "G₇" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "spL" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "spR" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

include hper in
/-- Take the end projections themselves as the pair of matching projections.
They lie in the algebra of the numbered cuts by realisability. -/
theorem wordChain_singleton_of_end (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hleft : LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    {e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit e)
    (hle : regAlgProd (frobRegAlg R) e (spL (G₇ x)) = e) :
    ∃ f, WordChain M xfer roots conj keep positive d lxfer hpc R O [x] e f := by
  let G := G₇ x
  let S := printedCuts M xfer roots conj keep positive d lxfer hpc R
  let Cc := IsCProj M xfer roots conj keep positive d lxfer hpc R O
  have hL := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R G
  have hR := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R G
  have hin {z : Fin k → ℂ} (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :=
    realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
  have hLC := hin (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hRC := hin (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  have he' : S.IsCCut Cc (spL G) e :=
    (hcut _ _).2 ⟨he.1, he.2.1, he.2.2.1, hle, he.2.2.2.2⟩
  have hstar := fun z hz hzz => centralIdem_star M xfer roots conj keep positive d lxfer hpc R (z := z) hz hzz
  obtain ⟨f, hf, hef, _⟩ := CutAlgebra.cut_reach (S := S) (Cc := Cc) (G := G)
    (spa := spL G) (spb := spR G) (k₀ := spL G) (k := spR G)
    (printedCuts_laws M xfer roots conj keep positive d lxfer hpc R)
    (fun z hz => isCProj_central_idem M xfer roots conj keep positive d lxfer hpc R O hz)
    (fun y z hy hz => isCProj_prod M xfer roots conj keep positive d lxfer hpc R O hy hz)
    (fun f hf => isCProj_sum_cuts M xfer roots conj keep positive d lxfer hpc R O hf)
    (fun y hy hyy hys h0 => isLeftEndProj_faithful M xfer roots conj keep positive d lxfer hpc R hL y hy hyy hys h0)
    (fun y z hy hyy hz hzz hyz hzs h =>
      isRightEndProj_eq_of_le M xfer roots conj keep positive d lxfer hpc R hR hy hyy hz hzz hyz hzs h)
    (fun y hy hyy hys h0 => isRightEndProj_faithful M xfer roots conj keep positive d lxfer hpc R hR y hy hyy hys h0)
    (fun z z' hz hz' hzz hzs h =>
      ⟨carry_right_printed M xfer roots conj keep positive d lxfer hpc R O x hR hRC hz hz' hzz hzs h,
        hstar z' hz' hzz, hzz⟩)
    (fun z z' hz hz' hzz hzs h =>
      ⟨carry_left_printed M xfer roots conj keep positive d lxfer hpc R O x hL hLC hz hz' hzz hzs h,
        hstar z' hz' hzz, hzz⟩)
    ⟨hLC, hL.1.2.2, hL.1.2.1⟩ ⟨hRC, hR.1.2.2, hR.1.2.1⟩ hL.1.2.1 (hL.2.1.trans hR.2.1.symm)
    (fun z hz => by
      have hz' := (hcut _ _).1 hz
      have hn : leftCut M xfer roots conj keep positive d lxfer hpc R z G ≠ 0 :=
        fun h0 => hz'.2.2.2.2.1 (hL.2.2 z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.2.2.2.1 h0)
      obtain ⟨b, hb, hbs, heq⟩ := hleft z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.1
        (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hz') hz'.2.2.2.1 hn
      exact ⟨b, hb.1, hb.2.1, hbs, heq⟩)
    (fun z hz => by
      have hz' := (hcut _ _).1 hz
      have hn : rightCut M xfer roots conj keep positive d lxfer hpc R z G ≠ 0 :=
        fun h0 => hz'.2.2.2.2.1 (hR.2.2 z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.2.2.2.1 h0)
      obtain ⟨b, hb, hbs, heq⟩ := hright z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.1
        (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hz') hz'.2.2.2.1 hn
      exact ⟨b, hb.1, hb.2.1, hbs, heq⟩)
    he'
  have hf' := (hcut _ _).1 hf
  exact ⟨f, f, ⟨hf'.1.1, hf'.2.2.1, hf'.2.1⟩, hf'.2.2.2.1, hef, he.1, hle, he,
    ⟨hf'.1, hf'.2.1, hf'.2.2.1, regAlgProd_unit_right (frobRegAlg_mul_unit R) f, hf'.2.2.2.2⟩, rfl⟩

end SymPlGH.Paper.Section15Steps
