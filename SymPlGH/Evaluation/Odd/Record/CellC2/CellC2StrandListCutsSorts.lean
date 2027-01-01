module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossSortsD
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsMergedCode
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The code inputs of the cut of the lists of codes for a strand, at the codes of the cell with the comparison codes
on their sub-codes (Section 15)

See Section 15 and Lemma 15.17.

At the codes of the cell at the sorts with the comparison codes on their sub-codes (`sortsLeftD`), the inputs of the
cell-level cut that concern the codes only hold beside the base word of every word over the alphabet of the cell:

* `sorts_mergedCode_at_beside`, `sortsD_mergedCode_at_beside`: **the merged code of a code at every position pair**,
  beside any word: the `α`-conjugate of the transported projection of the code fixes the merged inclusion of the code
  (at a comparison sort, of the sub-code);
* `sortsLeftD_strandCodePart_inputs`: **the inputs of the naturality of the code part at the record word of a word**:
  the passage of each code through the record word is carried by its opened passage, is half-braided with the old
  codes, and the opened coordinates of each code are natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

open scoped Notation.WuS Notation.AD

set_option hygiene false in
local notation "eS[" t "]" => Y.sortsCoords hper sc t

set_option hygiene false in
local notation "EmS[" t "]" => (cellCodes Y (Y.sortsLeft hper sc) t).emb

/-- **The merged code of a code at the sorts at every position pair, beside any word** (Lemma 15.17): `A_d J_d = J_d`
with `A_d` the `α`-conjugate of the transported projection of the code beside the word. -/
theorem sorts_mergedCode_at_beside (Xc : Type) [Fintype Xc] [DecidableEq Xc] (t : RNatSort)
    (d : PositionPair S.outer Y.O) :
    ((AD[d] ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) * openWhiskerRight Xc ((CTY) (sc t).e) *
        ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ))) *
      (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × Xc) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × Xc) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  have h0 : openWhiskerRight Xc ((CTY) (sc t).e) *
      (((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × Xc) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × Xc) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
    cases t
    · have hMR := stepOne_cellPair_read Y (g := (sc .grade).e) (sc .grade).K.he
      have hv := sortCode_readE_fix Y (sc .grade)
      have h := codeFactor_fix_algebra (Xc := Xc) _ _ _ _ hMR hv
      exact h
    · have hMR := stepOne_cellPair_read Y (g := (sc .centre).e) (sc .centre).K.he
      have hv := sortCode_readE_fix Y (sc .centre)
      have h := codeFactor_fix_algebra (Xc := Xc) _ _ _ _ hMR hv
      exact h
    · rename_i j
      have hMR := stepOne_cellPair_read Y (g := (sc (.comp j)).e) (sc (.comp j)).K.he
      have hv := sortCode_readE_fix Y (sc (.comp j))
      have h := codeFactor_fix_algebra (Xc := Xc) _ _ _ _ hMR hv
      exact h
  have hst := stepOne_slotTwist S.outer Y.O (pairSwap Y (cellPair₀ Y) d) d (cellPair₀ Y)
    (pairSwap_slot_false Y (cellPair₀ Y) d) (pairSwap_slot_true Y (cellPair₀ Y) d)
  have hα : (AD[d])ᴴ * AD[d] = 1 := mul_eq_one_comm.mp (Y.O.res.α_unitary _)
  have key := Fine.mergedFix_of_conj (T := Fin Y.O.k) (P := S.outer.X false × S.outer.X true)
    (Yo := WuS[t] × Xc) (AD[d]) hα (stepOne S.outer Y.O d) (stepOne S.outer Y.O (cellPair₀ Y)) hst
    ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ (1 : Matrix Xc Xc ℂ)) (fun q => ((q.1, q.2.1), q.2.2))
    (openWhiskerRight Xc ((CTY) (sc t).e)) h0
  exact key

variable (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

open scoped Notation.NYD

set_option hygiene false in
local notation "EmD[" t "]" => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

set_option hygiene false in
local notation "eD[" t "]" => Y.sortsCoordsD hper sc kc Dd t

/-- **The merged code of a code with the comparison codes on their sub-codes at every position pair, beside any
word** (Lemma 15.17): the transported projection of the code fixes the merged inclusion of the code, and at a
comparison sort it fixes the merged inclusion of the sub-code, which is the merged inclusion of the code after `v`. -/
theorem sortsD_mergedCode_at_beside (Xc : Type) [Fintype Xc] [DecidableEq Xc] (t : RNatSort)
    (d : PositionPair S.outer Y.O) :
    ((AD[d] ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) * openWhiskerRight Xc ((CTY) (sc t).e) *
        ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ))) *
      (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ
          (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × Xc) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Xc) (WuS[t] × Xc) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ
          (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × Xc) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  cases t with
  | grade => exact sorts_mergedCode_at_beside Y hper sc Xc .grade d
  | centre => exact sorts_mergedCode_at_beside Y hper sc Xc .centre d
  | comp j =>
    exact mergedFix_mul_right (stepOne S.outer Y.O d)
      ((AD[d] ⊗ₖ (1 : Matrix (WuS[.comp j] × Xc) (WuS[.comp j] × Xc) ℂ)) *
        openWhiskerRight Xc ((CTY) (sc (.comp j)).e) *
        ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[.comp j] × Xc) (WuS[.comp j] × Xc) ℂ)))
      (Y.sortsCoords hper sc (.comp j)) (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb (Dd j).v
      (sorts_mergedCode_at_beside Y hper sc Xc (.comp j) d)

variable (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

/-- **The inputs of the naturality of the code part at the record word of a word, at the codes with the comparison
codes on their sub-codes** (Lemma 15.17): the passage of each code through the record word of a word over the
alphabet of the cell is carried by its opened passage, is half-braided with the old codes, and the opened coordinates
of each code are natural. -/
theorem sortsLeftD_strandCodePart_inputs {Cd : (NYD).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NYD).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NYD).charged) (NYD).letterSort
      (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (A : Detectors.Alpha.AWords (LObjY)) (t : RNatSort) :
    MatrixPassNatural ((strandRecordCar Y (NYD) R' X E A).pass (Sum.inr t))
      (Y.sortsOwnPassD hper sc kc Dd L A t) (EmD[t]) ∧
    (∀ s, ProbeHalfBraid (((NYD).newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) A)).pass s)
      ((strandRecordCar Y (NYD) R' X E A).pass (Sum.inr t))) ∧
    CodeFamily.Carrier.Hom ((NYD).newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (sc t).U)))
      (ofEquiv (eD[t]) * EmD[t]) := by
  refine ⟨?_, fun s => ?_,
    relMixOpened_hom (Y.sortsLeftD_relMixOpened hper sc kc Dd L) t ((NYD).newCodeCarrier t) (fun _ => rfl)⟩
  · kernel_exact ownWire_natural_of_passW Y (NYD) R' X E
      (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
      (fun t => EmD[t]) (Y.sortsLetterTqD hper sc kc Dd)
      (fun b t => Y.sortsLeftD_passW_emb hper sc kc Dd L b t) ((AlphY).rword A) t
  · have b := (strandRecordCar Y (NYD) R' X E A).braid (Sum.inl s) (Sum.inr t)
    have hp : (strandRecordCar Y (NYD) R' X E A).pass (Sum.inl s) = (Fine.wordCar (PcY) ((CBaseY) A)).pass s := by
      kernel_exact relPassYOld_cell Y (NYD) R' X E ((AlphY).rword A) s
    exact (congrArg (fun P => ProbeHalfBraid ((NYD).mixed.mix s t) P
      ((strandRecordCar Y (NYD) R' X E A).pass (Sum.inr t))) hp).mp b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
