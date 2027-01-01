module

public import SymPlGH.Core.TwoCurrentChartProjection
public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Problem.NativeFine.NativeFineCodeTransport

/-!
# Paid compression of a mixed fine cable

The common code of one carrier is transported through the other
carrier by the original cable. The two occupied cuts use the same
atom chart, and the return placement uses the genuine adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Nonempty (V j)]
  (F : NativeNeutralProbeFamily R V) (probe carrier : Z)

local notation "emb" => P.field.complexEmbedding
local notation "J" => F.chart probe
local notation "K" => orderedProductChart (F.chart carrier) (F.chart carrier)
local notation "site" => (fun _ : Fin 1 => F.shore probe)
local notation "word" => neutralChannelWord (F.shore carrier)
local notation "Id" => (1 : Matrix (V probe) (V probe) ℂ)

private theorem zeroAppend (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- Restrict the paid original cable to the common fine atoms of
its typed carrier. Both directions keep their original marked cuts. -/
theorem paid_fineMixedCodePassage
    {E : Matrix (V carrier × V carrier) (V carrier × V carrier) ℂ}
    (D : SplitExpectationModel (V carrier) E) (root : Fin D.blockCount)
    (rankOne : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0 K K)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let B := D.uniformAtomChart root
    let H := K * B
    let X := (F.exchange probe carrier).exchange
    let T := mixedProbePassage X X
    let C := restrictBetweenCurrentCharts B B T
    C ∈ R.currentCodeMapBank (Fin.append site word) (Fin.append word site) 0 0
      (orderedProductChart J H) (orderedProductChart H J) ∧
      Cᴴ ∈ R.currentCodeMapBank (Fin.append word site) (Fin.append site word) 0 0
        (orderedProductChart H J) (orderedProductChart J H) ∧
      Cᴴ * C = 1 ∧ C * Cᴴ = 1 ∧
      T * (Id ⊗ₖ B) = (B ⊗ₖ Id) * C ∧ MatrixPassNatural Cᴴ Tᴴ B := by
  intro B H X T C
  let Q := F.exchange probe carrier
  have bIso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root rankOne uniform
  have kIso := orderedProductChart_isometry (F.chart carrier) (F.chart carrier)
    (F.isometry carrier) (F.isometry carrier)
  have chart : B * Bᴴ = D.commutantChannel := D.uniformAtomChart_projection root rankOne uniform
  have projection : B * Bᴴ ∈ R.currentCodeMapBank word word 0 0 K K := chart.symm ▸ code
  have transport := F.endomorphismPassage_transports_code probe carrier D code M edge left right conj keep finite
  have tUnit := (mixedProbePassage_unitary X X Q.iso Q.coiso Q.iso Q.coiso).1
  obtain ⟨forward,iso,coiso,back⟩ := restrictBetweenCurrentCharts_of_projection B B
    (by convert bIso) (by convert bIso) T tUnit (by simpa only [chart] using transport)
  have placed := R.currentCodeMapBank_restrictCarrier (F.isometry probe) (by convert kIso) B T
    (F.wire probe) projection (by simpa only [zeroAppend] using F.paid_endomorphismPassage probe carrier)
  have paid : C ∈ R.currentCodeMapBank (Fin.append site word) (Fin.append word site) 0 0
      (orderedProductChart J H) (orderedProductChart H J) := by
    simpa only [zeroAppend] using placed
  exact ⟨paid,R.currentCodeMapBank_adjoint M edge left right conj keep paid,iso,coiso,forward,back⟩

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
