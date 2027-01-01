module

public import SymPlGH.Paper.Section15PiecesT2_1572OnePieceAll
public import SymPlGH.Paper.Section15Lemma1575ReadingAssembly

/-!
# Lemma 15.75 (T2b): every piece is onto at its cut, in the setting of (T2)

* `onePieceOnto_of_setting`: **in the setting of (T2), the transport through every piece at the lifts of words is onto
  at every edge between atoms of `𝒞`**, from (15.leftright) at every piece, the two closures `d L_{sp′}`, `d L_{sp}`
  with one `d ≠ 0`, and the transport through every piece at every edge.

Paper: Lemma 15.75 (T2b), the proof, *properties* (v), the counting.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable {M xfer roots conj keep positive d lxfer hpc hper R}

/-- **In the setting of (T2), every piece is onto at its cut** (Lemma 15.75 (T2b), (v)): every map of the calculus at
the cut `ẽ` reached through the piece is the transport of a map of the calculus at `e`. -/
theorem onePieceOnto_of_setting {O : OuterOpening (shoreFamily M)} {L : List (Cs.X pieceSort × (Fin k → ℂ))}
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O := by
  obtain ⟨dd, hdd, hcl⟩ := h.2.2.1
  intro B B'
  exact onePieceW_onto_of_closures M xfer roots conj keep positive d lxfer hpc hper R O B B' h.1 dd hdd
    (fun x => (hcl x).1) (fun x => (hcl x).2) (onePieceAtoms_of_setting h B B')

end SymPlGH.Paper.Section15Steps
