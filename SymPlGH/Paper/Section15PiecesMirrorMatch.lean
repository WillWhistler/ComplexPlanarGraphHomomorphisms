module

public import SymPlGH.Paper.Section15PiecesMirrorBlocks
public import SymPlGH.Paper.Section15PiecesMirrorCount
public import SymPlGH.Paper.Section15PiecesMirrorPartition
public import SymPlGH.Paper.Section15PiecesMirrorAtom
public import SymPlGH.Paper.Section15PiecesChart1572

/-!
# Transport of right cuts by simultaneous counting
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

/-- Simultaneous counting over all pieces recovers the reverse cut. -/
theorem mirror_of_degrees
    (hlr : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hr : ∀ x, InC (RE (G₀ x)))
    (hle : ∀ i, AtC i → ∀ x, LC i (G₀ x) ≠ 0 → MulN i (LE (G₀ x)) = i)
    (hc : ∀ i, AtC i → Nat.card {x // LC i (G₀ x) ≠ 0} = Nat.card {x // RC i (G₀ x) ≠ 0}) :
    ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x := by
  obtain ⟨T,hT,hs,ho⟩ := mirror_partition M xfer roots conj keep positive d lxfer hpc R O
  let A := fun (x : Cs.X pieceSort) (i : ↥T) => LC i.val (G₀ x)
  let B := fun (x : Cs.X pieceSort) (i : ↥T) => RC i.val (G₀ x)
  have atT (i : ↥T) : AtC i.val := (hT _).mp i.property
  have hi (x) (i : ↥T) : A x i * A x i = A x i := by
    have ha := atT i
    exact leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R
      ⟨ha.1.1, ha.2.2.1, ha.2.1⟩ x
  have hab (x) (i j : ↥T) : A x i * B x j = 0 ∨ A x i * B x j = B x j :=
    mirror_left_block M xfer roots conj keep positive d lxfer hpc R O x (hlr x) (hr x)
      (atT i) (atT j) (hle _ (atT i) x)
  intro x f hf hC hdiag _ hn
  have hfn : f ≠ 0 := by
    intro h
    apply hn
    unfold rightCut
    rw [h, numRight_zero, Matrix.mul_zero]
  have hcut := mirror_atom M xfer roots conj keep positive d lxfer hpc R O hf hC hdiag hfn
  obtain ⟨i,hi'⟩ := mirror_of_equal_counts A B hi ho hs hab (fun i => hc _ (atT i)) x
    ⟨f,(hT f).mpr hcut⟩ hn
  have he := atT i
  refine ⟨i.val, ⟨he.1.1,he.2.2.1,he.2.1⟩, hle _ he x ?_, hi'.symm⟩
  exact fun h => hn (hi'.symm.trans h)
end SymPlGH.Paper.Section15Steps

