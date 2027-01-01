module

public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Problem.Native.NativeNeutralProbeFamily
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Core.MixedProbeCableSuccessive
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# The actual endomorphism cable of a fine probe

Both COPY laws imply reflection symmetry of the four-port
exchange. Consequently the two consecutive passages in its
endomorphism cable use the same placed exchange.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (F : NativeNeutralProbeFamily R V)

local notation "site[" i "]" => (fun _ : Fin 1 => F.shore i)
local notation "host[" i "]" => neutralChannelWord (F.shore i)
local notation "chart[" i "]" => F.chart i
local notation "pair[" i "]" => orderedProductChart (F.chart i) (F.chart i)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)

private theorem zero_append (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- Cable one original probe through two consecutive occupied
carriers, with both physical passages in their specified order. -/
theorem paid_consecutivePassage (probe left right : Z) :
    let A := (F.exchange probe left).exchange
    let B := (F.exchange probe right).exchange
    successiveCarrierPassage A B ∈ R.currentCodeMapBank
      (Fin.append site[probe] (Fin.append site[left] site[right]))
      (Fin.append (Fin.append site[left] site[right]) site[probe]) 0 0
      (orderedProductChart chart[probe] (orderedProductChart chart[left] chart[right]))
      (orderedProductChart (orderedProductChart chart[left] chart[right]) chart[probe]) := by
  intro A B
  let X := F.exchange probe left
  let Y := F.exchange probe right
  simpa only [zero_append] using R.currentCodeMapBank_successiveCarrierPassage
    (F.isometry probe) (F.isometry left) (F.isometry right)
    X.mem_currentCodeMapBank Y.mem_currentCodeMapBank (F.wire left) (F.wire right)

/-- The reflected exchange is the second leg of the actual
endomorphism cable on one occupied carrier. -/
theorem paid_endomorphismPassage (probe carrier : Z) :
    let A := (F.exchange probe carrier).exchange
    mixedProbePassage A A ∈ R.currentCodeMapBank
      (Fin.append site[probe] host[carrier]) (Fin.append host[carrier] site[probe]) 0 0
      (orderedProductChart chart[probe] pair[carrier]) (orderedProductChart pair[carrier] chart[probe]) := by
  intro A
  let X := F.exchange probe carrier
  have flip : oppositeProbePassage A = A := by
    ext u v
    exact (probeExchange_reflection A X.iso X.coiso X.copyLeft X.copyRight u v).symm
  have read : mixedProbePassage A A = successiveCarrierPassage A A := by
    rw [mixedProbePassage,flip,successiveCarrierPassage]
  exact read.symm ▸ F.paid_consecutivePassage probe carrier carrier

include F in
/-- Both carrier units pass the endomorphism cable, with the
literal vectorized identity on the two host sites. -/
theorem endomorphismPassage_flips (probe carrier : Z) :
    let A := (F.exchange probe carrier).exchange
    let T := mixedProbePassage A A
    (∀ x : V probe → ℂ, T *ᵥ (fun p => x p.1 * entries (1 : Matrix (V carrier) (V carrier) ℂ) p.2) =
      fun p => entries (1 : Matrix (V carrier) (V carrier) ℂ) p.1 * x p.2) ∧
    (∀ x : V carrier × V carrier → ℂ, T *ᵥ (fun p => (1 : ℂ) * x p.2) = fun p => x p.1 * (1 : ℂ)) := by
  intro A T
  let X := F.exchange probe carrier
  have rows (a : V probe) : ∑ i, passageBlock A a i = 1 := by
    ext x y
    simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using X.units.first x a y
  have blocks := checkerboardBlockProjections_of_copyNatural A X.iso X.coiso X.copyLeft rows
  exact ⟨probePassage_flip_point T _ (fun j i => mixedProbePassage_transparentIdentity A X.iso blocks.hermitian i j),
    probePassage_flip_uniformUnit T (mixedProbePassage_probeUnit A A blocks.rowSum blocks.columnSum)⟩

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
