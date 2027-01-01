module

public import SymPlGH.Evaluation.Odd.Record.FullPowerRep
public import SymPlGH.Evaluation.Odd.Record.MergedRootPieces
public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordShape
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The full-power representative at the bend datum of the fused datum with the wire of a shore

Lemma 15.17 (the projection rule for actual `R`-bimodule projections, full powers being used
inside), Section 15 (the wire `V` of a shore and its dual), Lemma 13.19.

The member frame of the datum with the wire with other coupons does not involve the coupons, so an idempotent `J` of
the opening of a word, realized by a member there and a bimodule map of the regular part for the left
multiplications and the right action through the passage of the frame through the carrier of the word, has a
full-power representative that is a member (`CodeRanges.wireCoupons_fullPowerRep`), as at the datum with the wire:
the representative of Lemma 15.17 for the idempotents realized at the member frame placement of the bend datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section FrobFrame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin qP)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k) {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool) (Cp : FramedCyclicPresentation D period) (positive : 0 < qP)
  (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ j, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout j))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin j)) X.L.K)

open scoped Notation.Dc_bent Notation.WFPc

set_option maxHeartbeats 500000 in
/-- **The full-power representative at the datum with the wire with other coupons** (Lemmas 13.19 and 15.17):
an idempotent `J` of the opening of a word `u`, a bimodule map of the regular part realized at the member frame, has
a full-power representative that is a member of the member frame: zero when `J = 0`, else a power `T^n`, `n ≥ 1`, of
`T = L(R(M))` for the realizing member `M`. -/
theorem wireCoupons_fullPowerRep (adj : (Lp).AdjointClosed) (finite : Cp.HasFiniteRawType)
    (u : List (Fin (Dc).letters))
    {J : Matrix (Fin k × WordIdx (Dc).letterDim u) (Fin k × WordIdx (Dc).letterDim u) ℂ}
    (hJ : (WFPc).Realized R.ι (.prod .ref (.word u)) (.prod .ref (.word u)) J) (hJ2 : J * J = J)
    (hJL : ∀ a, (basisLeftMul (Cd.compMul R.ι) a ⊗ₖ
        (1 : Matrix (WordIdx (Dc).letterDim u) (WordIdx (Dc).letterDim u) ℂ)) *
        J = J * (basisLeftMul (Cd.compMul R.ι) a ⊗ₖ
          (1 : Matrix (WordIdx (Dc).letterDim u) (WordIdx (Dc).letterDim u) ℂ)))
    (hJR : ∀ a, J * basisRightAct (Cd.compMul R.ι) (R.carrierPass (X.adjoinWireWordCarrier R E s u)) a =
      basisRightAct (Cd.compMul R.ι) (R.carrierPass (X.adjoinWireWordCarrier R E s u)) a * J) :
    ∃ G, (WFPc).ShapeMem (.prod .ref (.word u)) (.prod .ref (.word u)) G ∧
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R E s u)) R.ι J G := by
  obtain ⟨M, hM, hMJ, -⟩ := hJ
  by_cases hJ0 : J = 0
  · subst hJ0
    exact ⟨0, (WFPc).shapeMem_zero _ _, fullPowerRep_zero _ _ _⟩
  have passF := bank_congr_besideWord ((WFPc).realize_lettersWord R.toMergedFrameFull
    (mergedSlotPlace (Dc) R.toMergedFrameFull)
    (mergedSlotPlace_typed (Dc) R.toMergedFrameFull)
    (mergedSlotPlace_injective (Dc) R.toMergedFrameFull) (WFPc).ZeroMem u)
    ((WFPc).lettersWordChart_heq R.toMergedFrameFull (mergedSlotPlace (Dc) R.toMergedFrameFull)
      (mergedSlotPlace_typed (Dc) R.toMergedFrameFull)
      (mergedSlotPlace_injective (Dc) R.toMergedFrameFull) (WFPc).ZeroMem u)
    (Cr.wireCoupons_passF full ew Cd R X E s Cp positive n cin cout cp u)
  have hT := (WFPc).shapeMem_fullRepOp adj (Cr.fullMul_mem ew Cd) u passF hM
  obtain ⟨d, hd, hG⟩ := frame_fullPowerRepPow R (X.adjoinWireWordCarrier R E s u) M J hMJ hJ2 hJL hJR hJ0
    ((WFPc).powerRays_finite (fun {_} word => Cp.finite_markedRays_of_rawType finite word) hT)
  exact ⟨_, (WFPc).shapeMem_pow hT d hd, hG⟩

end CodeRanges

end FrobFrame

end SymPlGH.Evaluation.Odd.Record
