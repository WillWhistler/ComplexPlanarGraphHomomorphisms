module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# Left cuts as sums of right atoms
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "InC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R O
set_option quotPrecheck false in
set_option hygiene false in
local notation "AtC" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit
set_option quotPrecheck false in
set_option hygiene false in
local notation "MulN" => regAlgProd (frobRegAlg R)

/-- A central right cut by a projection in 𝒞 contains each right atom or misses it. -/
theorem mirror_right_block (x : Cs.X pieceSort) {f j : Fin k → ℂ}
    (hf : IsCProj M xfer roots conj keep positive d lxfer hpc R O f) (hj : AtC j) :
    RC f (G₀ x) * RC j (G₀ x) = 0 ∨ RC f (G₀ x) * RC j (G₀ x) = RC j (G₀ x) := by
  have hm := isCProj_prod M xfer roots conj keep positive d lxfer hpc R O
    (x := j) ⟨hj.1, hj.2.1, hj.2.2.1⟩ hf
  have hle : MulN (MulN j f) j = MulN j f :=
    CutAlgebra.p_le_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc R)
      (printedCuts_laws M xfer roots conj keep positive d lxfer hpc R) hj.1.1 hf.1.1 hj.2.2.1
  have hh := hj.2.2.2.2.2 _ hm.1 hm.2.1 hm.2.2 hle
  have hprod : RC f (G₀ x) * RC j (G₀ x) = RC (MulN j f) (G₀ x) := by
    unfold rightCut
    rw [numRight_prod, ← Matrix.mul_assoc, Matrix.mul_assoc (G₀ x) _ (G₀ x),
      ← pieceProj_numRight_comm, ← Matrix.mul_assoc (G₀ x), pieceProj_idem, Matrix.mul_assoc]
  rw [hprod]
  rcases hh with h | h
  · left
    rw [h]
    unfold rightCut
    rw [numRight_zero, Matrix.mul_zero]
  · right
    rw [h]

/-- Transport of a left atom makes it a union of right atoms at the same label. -/
theorem mirror_left_block (x : Cs.X pieceSort)
    (hlr : LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hr : InC (RE (G₀ x))) {i j : Fin k → ℂ} (hi : AtC i) (hj : AtC j)
    (hle : LC i (G₀ x) ≠ 0 → MulN i (LE (G₀ x)) = i) :
    LC i (G₀ x) * RC j (G₀ x) = 0 ∨ LC i (G₀ x) * RC j (G₀ x) = RC j (G₀ x) := by
  by_cases h0 : LC i (G₀ x) = 0
  · exact Or.inl (by rw [h0, Matrix.zero_mul])
  obtain ⟨f,hf,hsub,hcut⟩ := hlr i ⟨hi.1.1, hi.2.2.1, hi.2.1⟩ hi.1
    (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hi) (hle h0) h0
  have hcf := carry_right_printed M xfer roots conj keep positive d lxfer hpc R O x
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R _) hr
    (z := i) ⟨hi.1,hi.2.1,hi.2.2.1⟩ hf.1 hf.2.1 hsub hcut
  rw [hcut]
  exact mirror_right_block M xfer roots conj keep positive d lxfer hpc R O x ⟨hcf,hf.2.2,hf.2.1⟩ hj
end SymPlGH.Paper.Section15Steps

