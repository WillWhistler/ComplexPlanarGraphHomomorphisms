module

public import SymPlGH.Paper.Section15CentreReaderFlip
public import SymPlGH.Paper.Section15CentreBridgeReaders

/-!
# The slot projections of the fine strands are realizable along the centre chain (Lemma 15.17(b))

At a corner `K` of the numbered centre-refined reference, the slot projections of the two fine strands are
realizable along the column chain of the fine reference into the centre-refined reference
(`FineCut.centre_projR`, `FineCut.centre_projL`): the extended slot reader is good at the base of the centre tower
(`FineCut.reader_good`), hence its realization at the top commutes with every right action through the strand
(`CentreTowerData.readerGood_readerAt`, `CentreTowerData.readerAt_eq_indMat`), also in numbered coordinates
(`numbered_indMat_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCut

/-- **The realized slot reader of a fine strand commutes with the right actions of the numbered centre-refined
reference** through the numbered passage of the strand. -/
theorem centre_reader_natural (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    (FineCut.centreWire c).centreChain.Natural
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c (some p)))
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c (some p)))
      (FineCut.readerExt c p a) := by
  set W := FineCut.centreWire c
  have hg := reader_good c p a
  have hn := CentreTowerData.readerGood_readerAt hg W.z
  have he := CentreTowerData.readerAt_eq_indMat hg W.z
  intro t
  exact numbered_indMat_comm c.R.specialDaggerFrobenius W.centreRef.laws W.centreRef.chain finNumbering_iso
    finNumbering_iso' hg.left _ (fun b => by have e := hn.right b; rw [he] at e; exact e) W.centreChain.laws t t.2

/-- The slot projections of a fine strand, realizable along the centre chain at the corner `K`. -/
theorem centre_proj (K : FineCut.CentreCorner c) (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    extNat (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.bridgeLetters d.strandCarrier c.pass
      (FineCut.readerW c p a) := by
  have key : ExtCutNatural (FineCut.centreWire c).centreChain K.V' (K.bridgeLetters p).c (K.bridgeLetters p).c
      (FineCut.readerExt c p a) :=
    extCutNatural_of_natural (FineCut.centreWire c).centreChain K.hV K.hp (centre_reader_natural p a)
  have hm : (cornerExtend c.V (fmat (openHom (FineCut.readerW c p a))) :
      Matrix (Fin c.k × (K.bridgeLetters p).Y) (Fin c.k × (K.bridgeLetters p).Y) ℂ) = FineCut.readerExt c p a :=
    readerW_mat c p a
  exact (congrArg (fun f => ExtCutNatural (FineCut.centreWire c).centreChain K.V' (K.bridgeLetters p).c
    (K.bridgeLetters p).c f) hm).mpr key

/-- **The slot projections of the right fine strand are realizable along the centre chain** (Lemma 15.17(b)). -/
theorem centre_projR (K : FineCut.CentreCorner c) (a : c.strands.KR.ι) :
    extNat (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.bridgeLetters d.strandCarrier c.pass
      (c.strands.KR.proj a) :=
  centre_proj K true a

/-- **The slot projections of the left fine strand are realizable along the centre chain** (Lemma 15.17(b)). -/
theorem centre_projL (K : FineCut.CentreCorner c) (a : c.strands.KL.ι) :
    extNat (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.bridgeLetters d.strandCarrier c.pass
      (c.strands.KL.proj a) :=
  centre_proj K false a

/-- **The slot projections of both fine strands are realizable along the centre chain.** -/
theorem readersRealizable (K : FineCut.CentreCorner c) : K.ReadersRealizable :=
  ⟨fun a => centre_projR K a, fun a => centre_projL K a⟩

end FineCut

end SymPlGH.Paper.Section15
