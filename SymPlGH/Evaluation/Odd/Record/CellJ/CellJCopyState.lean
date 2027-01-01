module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyCoords
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CodeImageStar
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The cut twist of the copy of a comparison code on the record word of `H H` (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

Recast onto the record word of `H H` (`RecordDatum.unitValC_ocast_sum_kron`), the cut by `z` of the twist by `g` of
the copy of the comparison code at a slot is the sum over the pins `t`, the points `h` and `h'` of the twisted pin
`F_t = R(α_g (K p_t))` times the cut twisted image `L_z α_g R(γ_i(e_h)) α_g⁻¹`, beside the column
`r cup(h, h') emb((t, w), h')` read at the opened coordinate `w` of `H H` (`RNatCell.unitValC_jCopy_legsState`): the
state of the slice identity `hsl` with the weights `hEc` of `RNatCell.legsSlice_zero` and `RNatCell.legsSlice_one`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The value at the unit of a state recast onto an equal word**, for a sum of Kronecker forms. -/
theorem unitValC_ocast_sum_kron {v v' : List (Fin R.letters)} (h : v = v') (f : R.OMap [] v) {ι : Type}
    [Fintype ι] (A : ι → Matrix R.Reg R.Reg ℂ) (B : ι → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim []) ℂ)
    (hf : R.unitValC laws f = ∑ i, A i ⊗ₖ B i) :
    R.unitValC laws (ocast R rfl h f) =
      ∑ i, A i ⊗ₖ (B i).submatrix (Equiv.cast (congrArg (WordIdx R.letterDim) h.symm)) id := by
  subst h
  rw [show R.unitValC laws (ocast R rfl rfl f) = R.unitValC laws f from rfl, hf]
  rfl

include laws in
/-- **A cut twisted right multiplication is the right multiplication by the cut twisted element** (Lemma 13.19):
`L_z α_g R(v) α_g⁻¹ = R(z (α_g v))` for a central `z`. -/
theorem leftMulC_twist_rightMul {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b)) (g : R.Perms) {z : R.Reg → L.K}
    (hz : R.IsCentral z) (v : R.Reg → L.K) :
    R.leftMulC z * ((R.slotAction g).map L.complexEmbedding * (R.rightMul v).map L.complexEmbedding *
        (R.slotAction g⁻¹).map L.complexEmbedding) =
      (R.rightMul (R.prod z (R.slotAction g *ᵥ v))).map L.complexEmbedding := by
  have h1 : (R.slotAction g).map L.complexEmbedding * (R.rightMul v).map L.complexEmbedding *
      (R.slotAction g⁻¹).map L.complexEmbedding = (R.rightMul (R.slotAction g *ᵥ v)).map L.complexEmbedding := by
    rw [map_rightMul m' hm v, R.slotAction_conj_rightMulM laws g hm, map_rightMul m' hm]
    congr 1
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rw [h1, leftMulC, hz, ← Matrix.map_mul, rightMul_mul_rightMul laws, IsCentral.prod_comm R hz]

end RecordDatum

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Notation.LObjY Notation.YB Notation.AlphY Notation.Rn Notation.RLaws Notation.Cfc

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.DtD Notation.ND_cellJ

variable {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}

variable (L : CrossLaws (DtD)) {Cd : (ND).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((ND).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (ND).charged) (ND).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (j : Fin 2)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)


set_option hygiene false in
local notation "Cfc" => FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R'

set_option hygiene false in
local notation "WHH" => cellWord Y (ND) R' X E H ++ cellWord Y (ND) R' X E H

set_option maxHeartbeats 300000 in
/-- **The cut twist of the copy of a comparison code on the record word of `H H`** (Lemmas 15.17 and 13.19):
the twisted pins times the cut twisted images beside the columns `r cup(h, h') emb((t, w), h')`. -/
theorem unitValC_jCopy_legsState {H : Detectors.Alpha.AWords (LObjY)}
    (hw : ∀ j, ((DtD) (RNatSort.comp j)).word = keptWord Y (H ⊗ H))
    (hF : SortCopyField Y (ND) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X)
    (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j))))) (g : (Rn).Perms)
    (z : (Rn).Reg → X.L.K) (hUW : cellWord Y (ND) R' X E (sc (.comp j)).U = WHH) :
    (Rn).unitValC (RLaws) (RecordDatum.ocast (Rn) rfl hUW
        (RecordDatum.ocut (Rn) z (RecordDatum.otwist (RLaws) g (jCopy E hK hO hF root i)))) =
      ∑ p : (oneSlotPt S × (cellDiagCode (Dd j)).H) × (cellDiagCode (Dd j)).H,
        (rightMulM (show Matrix (Rn).Reg ((Rn).Reg × (Rn).Reg) ℂ from Cd.compMul R'.ι)
            (((Rn).slotAction g).map X.L.complexEmbedding *ᵥ
              fun t => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y p.1.1)) t ()) *
          ((Rn).leftMulC z * (((Rn).slotAction g).map X.L.complexEmbedding *
            ((Rn).rightMul (fun t => (hF.image i p.1.2 t).choose)).map X.L.complexEmbedding *
            ((Rn).slotAction g⁻¹).map X.L.complexEmbedding))) ⊗ₖ
        (Matrix.of fun (w : WordIdx (Rn).letterDim (WHH)) (_ : WordIdx (Rn).letterDim []) =>
          X.L.complexEmbedding root * (cellDiagCode (Dd j)).cup p.1.2 p.2 *
            ((DtD) (RNatSort.comp j)).emb (cast (congrArg (openedIdx S) (hw j)).symm (p.1.1,
              (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
                (cellWordEquiv Y (ND) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (ND) R' X E H)
                  (cellWord Y (ND) R' X E H) w).1,
                cellWordEquiv Y (ND) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (ND) R' X E H)
                  (cellWord Y (ND) R' X E H) w).2)))) p.2) := by
  have h0 := unitValC_ocut_otwist_sortCopy Y (ND) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j)
    X E hK hO hF root i g z
  have h1 := RecordDatum.unitValC_ocast_sum_kron (RLaws) hUW _ _ _ h0
  refine h1.trans ?_
  have hT := cellWord_tensor Y (ND) R' X E H H
  refine (Fintype.sum_equiv (((cellPairEquiv Y).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) _ _
    fun p => ?_).symm
  obtain ⟨⟨t, h⟩, h'⟩ := p
  have hconj := (Rn).slotAction_conj_frobRight (RLaws) g (realize_hm (ND) R' X E)
    (show Matrix (Rn).Reg Unit ℂ from (Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y t))
  have hfr : frobRight (Cd.compMul R'.ι) (((Rn).slotAction g).map X.L.complexEmbedding *
      (show Matrix (Rn).Reg Unit ℂ from (Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y t))) =
      rightMulM (show Matrix (Rn).Reg ((Rn).Reg × (Rn).Reg) ℂ from Cd.compMul R'.ι)
        (((Rn).slotAction g).map X.L.complexEmbedding *ᵥ
          fun t' => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y t)) t' ()) := by
    have hv : ((Rn).slotAction g).map X.L.complexEmbedding *
        (show Matrix (Rn).Reg Unit ℂ from (Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y t)) =
        Matrix.of fun k (_ : Unit) => (((Rn).slotAction g).map X.L.complexEmbedding *ᵥ
          fun t' => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y t)) t' ()) k := by
      ext k u
      rfl
    rw [hv]
    rfl
  have hB : (X.L.complexEmbedding (root * (hF.vec h h').choose) •
      (Matrix.of fun z _ => (Dd j).Dm (cellPairEquiv Y t,
        wireEquiv Y (ND) R' X E ((AlphY).rword (sc (.comp j)).U) z) h' :
        Matrix (WordIdx (Rn).letterDim (((AlphY).rword (sc (.comp j)).U).map (X.cellWireLetter R' E)))
          (WordIdx (Rn).letterDim []) ℂ)).submatrix
        (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hUW.symm)) id =
      Matrix.of fun (w : WordIdx (Rn).letterDim (WHH)) (_ : WordIdx (Rn).letterDim []) =>
          X.L.complexEmbedding root * (cellDiagCode (Dd j)).cup h h' *
            ((DtD) (RNatSort.comp j)).emb (cast (congrArg (openedIdx S) (hw j)).symm (t,
              (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
                (cellWordEquiv Y (ND) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (ND) R' X E H)
                  (cellWord Y (ND) R' X E H) w).1,
                cellWordEquiv Y (ND) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (ND) R' X E H)
                  (cellWord Y (ND) R' X E H) w).2)))) h' := by
    ext w u
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul,
      (hF.vec h h').choose_spec, Equiv.cast_apply, id_eq]
    have hUW2 : cellWord Y (ND) R' X E (sc (.comp j)).U = cellWord Y (ND) R' X E (H ⊗ H) := hUW.trans hT
    have e1 := jCopy_Dm_eq_emb Y L R' X E j hw hUW2 t h' (cast (congrArg (WordIdx (Rn).letterDim) hT) w)
    have e2 := cellWordEquiv_cast_append_apply Y (ND) R' X E (U := H) (U' := H) rfl rfl hT
      (appendEquiv (Rn).letterDim (cellWord Y (ND) R' X E H) (cellWord Y (ND) R' X E H) w).1
      (appendEquiv (Rn).letterDim (cellWord Y (ND) R' X E H) (cellWord Y (ND) R' X E H) w).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, cast_eq] at e2
    have e0 : cast (congrArg (WordIdx (Rn).letterDim) hUW.symm) w =
        cast (congrArg (WordIdx (Rn).letterDim) hUW2.symm) (cast (congrArg (WordIdx (Rn).letterDim) hT) w) :=
      (cast_cast _ _ w).symm
    have hD := (congrArg (fun v => (Dd j).Dm (cellPairEquiv Y t,
      wireEquiv Y (ND) R' X E ((AlphY).rword (sc (.comp j)).U) v) h') e0).trans <| e1.trans
      (congrArg (fun v => ((DtD) (RNatSort.comp j)).emb (cast (congrArg (openedIdx S) (hw j)).symm
      (t, (cellKeptEquiv Y (H ⊗ H)).symm v)) h') e2)
    kernel_exact congrArg (fun b => X.L.complexEmbedding root * (cellDiagCode (Dd j)).cup h h' * b) hD
  exact congrArg₂ (fun A B => A ⊗ₖ B) (congrArg (fun A => A * ((Rn).leftMulC z *
    (((Rn).slotAction g).map X.L.complexEmbedding *
      ((Rn).rightMul (fun t => (hF.image i h t).choose)).map X.L.complexEmbedding *
      ((Rn).slotAction g⁻¹).map X.L.complexEmbedding))) (hfr.symm.trans hconj.symm)) hB.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
