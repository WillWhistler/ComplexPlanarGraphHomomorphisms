module

public import SymPlGH.Paper.Section15PiecesChartPieceComm
public import SymPlGH.Paper.Section15PiecesChartLinearity

/-!
# The numbered chart commutes with the projection of a piece
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker
open SymPlGH.Even.Record (PassReaderNatural)
open SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition

variable {σ Y H : Type} [Fintype σ] [DecidableEq σ] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ}

/-- Naturality in the slots suffices at any frame resolution, when the
line carrying the action indices is itself a carrier. -/
theorem carrierPass_chart_natural (R : Cs.FrameResolution k) (V : F.Carrier Y)
    (U : F.Carrier H) (B : H → Matrix Y Y ℂ)
    (hn : ∀ s, PassReaderNatural (V.pass s) (U.pass s) B) :
    PassReaderNatural (R.carrierPass V) (R.carrierPass U) B := by
  have hw (w : List σ) : PassReaderNatural (V.cable w) (U.cable w) B := by
    induction w with
    | nil =>
      change PassReaderNatural (unitCarrierPassage (H := Y)) (unitCarrierPassage (H := H)) B
      intro a c x
      have hyp (a b : Unit) : passageBlock (unitCarrierPassage (H := Y)) a b = 1 := rfl
      have hup (a b : Unit) : passageBlock (unitCarrierPassage (H := H)) a b = 1 := rfl
      simp [hyp, hup, Matrix.one_apply]
    | cons s w ih =>
      rw [V.cable_cons, U.cable_cons]
      exact successiveCablePassage_readerNatural (hn s) ih
  exact SymPlGH.Even.Record.compressed_passReaderNatural (Cs.framePass V) (Cs.framePass U) R.ι B R.iso
    (by rw [R.range]; exact Cs.framePass_regular V) (hw Cs.frameWord)

/-- The action preserves an opened projection once the unnumbered slices have
the exchange law with the reader defining the projection. -/
theorem liftChart_comm_opened (R : Cs.FrameResolution k) (V : F.Carrier Y)
    (U : F.Carrier H) (B : H → Matrix Y Y ℂ)
    (hn : ∀ s, PassReaderNatural (V.pass s) (U.pass s) B)
    (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : Cs.X s)
    (hz : ∀ t, (R.carrierPass U)ᴴ * ((1 : Matrix H H ℂ) ⊗ₖ (R.z s t x)ᴴ) * R.carrierPass U =
      ∑ u, (R.z s u x)ᴴ ⊗ₖ passageBlock (U.pass s) t u)
    (hb : ∀ u b, placeSlice ρ u * B b =
      ∑ t, ∑ j, passageBlock (U.pass s) t u j b • (B j * placeSlice ρ t))
    (hg : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)))
    (a : Fin k × H → ℂ) :
    R.openedProj s ρ x * liftChart (frobRegAlg R) (frobRefPass R V) B a =
      liftChart (frobRegAlg R) (frobRefPass R V) B a * R.openedProj s ρ x := by
  refine balancedCore_chartSliceSum_comm (frobRegAlg R) (frobRegAlg_assoc R)
    (frobRegAlg_mul_unit R) (frobRefPass R V)
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R V)) (frobRefPass_unit R V) B _ hg ?_ a
  intro l
  apply (passedSlice_comm_iff _ _ _).mp
  exact passedSlice_comm_opened (frobRefPass R V) (frobRefPass R U) B
    (carrierPass_chart_natural R V U B hn) (fun t => (R.z s t x)ᴴ) (placeSlice ρ)
    (passageBlock (U.pass s)) hz hb l

end SymPlGH.Paper.Section15Steps

