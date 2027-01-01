module

public import SymPlGH.Paper.Section15PiecesChartStringClose

/-!
# The physical trace pairing under insertion and closure

A chart for the insertion of a suffix operator pairs with any chart on
the full string by closing the prefix of the latter.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Hs" => fun (xs : List (Cs.X pieceSort)) => Fin k × strType q (doubledWord xs.length)
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "LA" => leftMulR (frobRegAlg R)
local notation "MV" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R
local notation "IdW" => fun n => (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)

/-- The unnormalised pairing for any insertion and closed suffix operator. -/
theorem chart_close_pairing {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (xs ys : List (Cs.X pieceSort))
    {u v : LL (zw (xs ++ ys).length) → ℂ} {X Y : Matrix ((Hs) ys) ((Hs) ys) ℂ}
    (hins : Ch e (xs ++ ys) u =
      (LA e ⊗ₖ (IdW) (xs ++ ys).length) * Ps (xs ++ ys) * Ot ys xs X * Ps (xs ++ ys))
    (hclose : Y = Cl ys xs (Ch e (xs ++ ys) v)) :
    Matrix.trace ((Ch e (xs ++ ys) u)ᴴ * Ch e (xs ++ ys) v) = Matrix.trace (Xᴴ * Y) := by
  rw [hins, hclose]
  exact chart_string_close_cut_trace M xfer roots conj keep positive d lxfer hpc R hc ys xs X v

/-- The same pairing evaluated on columns at the unit of the numbering algebra. -/
theorem chart_close_pairing_maps {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (xs ys : List (Cs.X pieceSort)) {f : Fin k → ℂ}
    {ins z : Matrix (LL (zw (xs ++ ys).length)) (LL []) ℂ}
    {b n : Matrix (LL (zw ys.length)) (LL []) ℂ}
    (hins : Ch e (xs ++ ys) (MV ins) =
      (LA e ⊗ₖ (IdW) (xs ++ ys).length) * Ps (xs ++ ys) *
        Ot ys xs (Ch f ys (MV b)) * Ps (xs ++ ys))
    (hclose : Ch f ys (MV n) = Cl ys xs (Ch e (xs ++ ys) (MV z))) :
    Matrix.trace ((Ch e (xs ++ ys) (MV ins))ᴴ * Ch e (xs ++ ys) (MV z)) =
      Matrix.trace ((Ch f ys (MV b))ᴴ * Ch f ys (MV n)) :=
  chart_close_pairing M xfer roots conj keep positive d lxfer hpc R hc xs ys hins hclose

end SymPlGH.Paper.Section15Steps
