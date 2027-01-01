module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReal
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# Members at the word shapes of the member frame of the datum with the wire with other coupons

Lemmas 13.28, 15.7 and 15.16.

The member frame of the datum with the wire with other coupons (`CodeRanges.wireCouponsFramePlacement`) places the
words of letters as the member frame of the datum with the wire (`CodeRanges.adjoinWireFramePlacement`): a nonzero
member between two word shapes beside the frame word is a scaled member at the charts of the words at the datum with
the wire (`CodeRanges.wireCouponsFramePlacement_scaledMem_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct isometry_submatrix)
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobFrameParts

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Record.Direct (emptyChart isometry_submatrix)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw Notation.cwi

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

variable (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ j, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout j))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin j)) X.L.K)

local notation "Dc" => RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp

open scoped Notation.WFP

/-- **A nonzero member between the word shapes of the datum with the wire with other coupons is a scaled member at
the charts of the words at the datum with the wire** (Lemma 17.24): the frame word and the words of letters, with their
charts, are placed alike at the two member frames, which differ only in the coupons. -/
theorem wireCouponsFramePlacement_scaledMem_word (w : List (Fin (X.adjoinWireDatum E s).letters))
    {G : Matrix (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E s).letterDim w)
      (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E s).letterDim w) ℂ}
    (h : (Cr.wireCouponsFramePlacement full ew Cd R X E s Cp positive n cin cout cp).ShapeMem
      (.prod .ref (.word w)) (.prod .ref (.word w)) G) (hG : G ≠ 0) :
    G ∈ (Lp).ScaledMem (shores (.tensor (Cr.wordAmb Cd.frameWord) ((WFP).wordW w)))
      (shores (.tensor (Cr.wordAmb Cd.frameWord) ((WFP).wordW w)))
      (currents (.tensor (Cr.wordAmb Cd.frameWord) ((WFP).wordW w)))
      (currents (.tensor (Cr.wordAmb Cd.frameWord) ((WFP).wordW w)))
      (orderedProductChart (Cr.wordChart Cd.frameWord) ((WFP).wordCh w))
      (orderedProductChart (Cr.wordChart Cd.frameWord) ((WFP).wordCh w)) := by
  have h2 := h.resolve_left hG
  simp only [LinePlacement.shapeWord, LinePlacement.shapeChart] at h2
  have e3 : ∀ v : List (Fin (X.adjoinWireDatum E s).letters),
      (Cr.wireCouponsFramePlacement full ew Cd R X E s Cp positive n cin cout cp).wordW v = (WFP).wordW v ∧
        HEq ((Cr.wireCouponsFramePlacement full ew Cd R X E s Cp positive n cin cout cp).wordCh v)
          ((WFP).wordCh v) := by
    intro v
    induction v with
    | nil => exact ⟨rfl, HEq.rfl⟩
    | cons a v ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨congrArg (Word.tensor _) h1, ?_⟩
      show HEq (orderedProductChart _ _) (orderedProductChart _ _)
      congr 1
      exact congrArg len h1
  have key : ∀ (W₁ W₂ : Word (Letter (FramedCyclicPresentation.localPalette D period)))
      (C₁ : Matrix (Fin (len W₁) → Fin qP ⊕ Fin qP) (WordIdx (X.adjoinWireDatum E s).letterDim w) ℂ)
      (C₂ : Matrix (Fin (len W₂) → Fin qP ⊕ Fin qP) (WordIdx (X.adjoinWireDatum E s).letterDim w) ℂ),
      W₁ = W₂ → HEq C₁ C₂ →
      G ∈ (Lp).ScaledMem (shores (.tensor (Cr.wordAmb Cd.frameWord) W₁)) (shores (.tensor (Cr.wordAmb Cd.frameWord) W₁))
        (currents (.tensor (Cr.wordAmb Cd.frameWord) W₁)) (currents (.tensor (Cr.wordAmb Cd.frameWord) W₁))
        (orderedProductChart (Cr.wordChart Cd.frameWord) C₁) (orderedProductChart (Cr.wordChart Cd.frameWord) C₁) →
      G ∈ (Lp).ScaledMem (shores (.tensor (Cr.wordAmb Cd.frameWord) W₂)) (shores (.tensor (Cr.wordAmb Cd.frameWord) W₂))
        (currents (.tensor (Cr.wordAmb Cd.frameWord) W₂)) (currents (.tensor (Cr.wordAmb Cd.frameWord) W₂))
        (orderedProductChart (Cr.wordChart Cd.frameWord) C₂) (orderedProductChart (Cr.wordChart Cd.frameWord) C₂) := by
    intro W₁ W₂ C₁ C₂ hW hC hm
    subst hW
    cases hC
    exact hm
  exact key _ _ _ _ (e3 w).1 (e3 w).2 h2

end CodeRanges

end FrobFrameParts

end SymPlGH.Evaluation.Odd.Record
