module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinStateTransport
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldAbsorb
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transported identity of the word of the pins beside the copy word passes the chain of the cut caps
(Section 15)

Lemma 15.17 (the pins of the points of positive rank beside the copy word; the passage through
the juxtaposition uses the passage through each factor), Lemma 15.17.

At the cell of a support pair (`RNatCell`), on the coordinates `cellPinUEquiv` of `U = pins ⊗ X` and `cellPinKappa`
of the copy word `X` of the rule:

* `cellPin_id_mul_chain`: **the transported identity of `U` after the chain of the cut coevaluations beside the
  identity is the chain after the transported identity of `X`** (the interchange law, `copyTransport_id_mul_rtensor`,
  with the chain the transported cut caps, `copyTransport_pinStateAt_apply`);
* `pinCopyOld_absorb`: the old cable through `X` on the coordinates `κ` absorbs the transported identity of `X` on its
  target;
* `cellPinU_old_absorb`: the old cable through `U` on the coordinates of `U` absorbs the transported identity of `U` on
  its source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.GW Notation.PPY_cellPin


section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

set_option maxHeartbeats 1600000 in
/-- **The transported identity of `U` passes the chain of the cut caps** (Section 15): on the coordinates
`cellPinUEquiv` and `cellPinKappa`, `T(1_U) · (chain ⊗ 1) = (chain ⊗ 1) · T(1_X)`. -/
theorem cellPin_id_mul_chain (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    (cs : List PPY) {p : ℕ} (h : cs.length = p) :
    (copyTransport Y (𝟙 (cellPinU Y N Sw' p c V))).submatrix (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)
        (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) *
        ((midPinChain (Y.M.wireCut Y.O 1) p (fun i => cs.get (Fin.cast h.symm i))).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id =
      ((midPinChain (Y.M.wireCut Y.O 1) p (fun i => cs.get (Fin.cast h.symm i))).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id *
        (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
          (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) := by
  subst h
  have hI := copyTransport_id_mul_rtensor Y (pinStateAt Y cs rfl) (cellPinX Y N Sw' c V)
  replace hI := hI.trans (congrArg (rtensorMat (copyTransport Y (pinStateAt Y cs rfl)) FYw[cellPinX Y N Sw' c V] * ·)
    (ltensorMat_unitPass _ (copy_compPass_unit Y) _))
  have hs : ∀ (t t₀ : Fin Y.O.k) (w : Fine.wordTy (YB) (pinWord cs.length)),
      copyTransport Y (pinStateAt Y cs rfl) (t, (pinCopyEquiv Y cs.length).symm w) (t₀, ()) =
        midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get i) (t, pinWordEquiv Y _ w) t₀ :=
    fun t t₀ w => (congrArg (fun z => copyTransport Y (pinStateAt Y cs rfl) (t, (pinCopyEquiv Y cs.length).symm z)
      (t₀, ())) (Equiv.symm_apply_apply (pinWordEquiv Y cs.length) w)).symm.trans
      (copyTransport_pinStateAt_apply Y cs t t₀ (pinWordEquiv Y cs.length w))
  ext ⟨t, ⟨w, τ⟩, v⟩ ⟨t₀, τ₀, v₀⟩
  have e' := (interchange_entry hI () (fun _ _ => rfl) t ((pinCopyEquiv Y cs.length).symm w)
    ((cellPinKappa Y N Sw Sw' c V hr).symm (τ, v)) t₀ ((cellPinKappa Y N Sw Sw' c V hr).symm (τ₀, v₀))).trans
    (Finset.sum_congr rfl fun t₁ _ => congrArg₂ (· * ·) (hs t t₁ w) rfl)
  have e'' := (Finset.sum_congr rfl fun t₁ _ =>
    (Fintype.sum_equiv (pinCopyEquiv Y cs.length).symm _ _ fun w₁ => congrArg₂ (· * ·) rfl (hs t₁ t₀ w₁).symm)).trans e'
  refine (mul_chain_kron_apply ((copyTransport Y (𝟙 (cellPinU Y N Sw' cs.length c V))).submatrix
      (Prod.map id (cellPinUEquiv Y N Sw Sw' cs.length c V hr).symm)
      (Prod.map id (cellPinUEquiv Y N Sw Sw' cs.length c V hr).symm))
    (midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get (Fin.cast rfl i))) (pinWordEquiv Y cs.length)
    (t, ((w, τ), v)) t₀ τ₀ v₀).trans (Eq.trans ?_ (chain_kron_mul_apply
    (midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get (Fin.cast rfl i))) (pinWordEquiv Y cs.length)
    ((copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix
      (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm))
    t w τ v t₀ τ₀ v₀).symm)
  kernel_exact e''

/-- **`cellPin_id_mul_chain` at any function equal to the entries of the list.** -/
theorem cellPin_id_mul_chain_fun (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    (cs : List PPY) {p : ℕ} (h : cs.length = p) (g : Fin p → PPY) (hg : (fun i => cs.get (Fin.cast h.symm i)) = g) :
    (copyTransport Y (𝟙 (cellPinU Y N Sw' p c V))).submatrix (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)
        (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) *
        ((midPinChain (Y.M.wireCut Y.O 1) p g).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id =
      ((midPinChain (Y.M.wireCut Y.O 1) p g).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id *
        (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
          (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) := by
  subst hg
  exact cellPin_id_mul_chain Y N Sw Sw' c V hr cs h

/-- **The old cable through `X` on the coordinates `κ` absorbs the transported identity of `X` on its target.** -/
theorem strandPinCopyOld_absorb (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    ((copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
        (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) *
        strandPinCopyOld Y N Sw Sw' A g Z eZ p V c hr = strandPinCopyOld Y N Sw Sw' A g Z eZ p V c hr := by
  unfold strandPinCopyOld
  kernel_exact (kron_one_submatrix_mul _ _ (cellPinKappa Y N Sw Sw' c V hr).symm (eZ).symm _).trans
    (congrArg (fun M => M.submatrix (Prod.map (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
      (eZ).symm)
      (Prod.map (eZ).symm (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)))
      (strandCopyOld_absorb_left Y Z p (cellPinX Y N Sw' c V)))

/-- **The old cable through `X` on the coordinates `κ` absorbs the transported identity of `X` on its target.** -/
theorem pinCopyOld_absorb (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    ((copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
        (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) *
        pinCopyOld Y N Sw Sw' x V c hr = pinCopyOld Y N Sw Sw' x V c hr :=
  by kernel_exact strandPinCopyOld_absorb (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (c := c) (hr := hr) (N := N) (Sw := Sw) (Sw' := Sw') ..

/-- **The old cable through `U` on the coordinates of `U` absorbs the transported identity of `U` on its source.** -/
theorem strandPinU_old_absorb (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY)) (pn : ℕ)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    (strandCopyOld Y Z p (cellPinU Y N Sw' pn c V)).submatrix
        (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm) (eZ).symm)
        (Prod.map (eZ).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)) *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ (copyTransport Y (𝟙 (cellPinU Y N Sw' pn c V))).submatrix
          (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)
          (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)) =
      (strandCopyOld Y Z p (cellPinU Y N Sw' pn c V)).submatrix
        (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm) (eZ).symm)
        (Prod.map (eZ).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)) := by
  kernel_exact (mul_one_kron_submatrix _ _ (cellPinUEquiv Y N Sw Sw' pn c V hr).symm (eZ).symm _).trans
    (congrArg (fun M => M.submatrix (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)
      (eZ).symm)
      (Prod.map (eZ).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)))
      (strandCopyOld_absorb_right Y Z p (cellPinU Y N Sw' pn c V)))

/-- **The old cable through `U` on the coordinates of `U` absorbs the transported identity of `U` on its source.** -/
theorem cellPinU_old_absorb (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) (p : ℕ)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    (copyOld Y x (cellPinU Y N Sw' p c V)).submatrix
        (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (liftBaseEquiv Y x).symm)
        (Prod.map (liftBaseEquiv Y x).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)) *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ (copyTransport Y (𝟙 (cellPinU Y N Sw' p c V))).submatrix
          (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)
          (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)) =
      (copyOld Y x (cellPinU Y N Sw' p c V)).submatrix
        (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (liftBaseEquiv Y x).symm)
        (Prod.map (liftBaseEquiv Y x).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)) :=
  by kernel_exact strandPinU_old_absorb (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (c := c) (hr := hr) (pn := p) (N := N) (Sw := Sw) (Sw' := Sw') ..

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
