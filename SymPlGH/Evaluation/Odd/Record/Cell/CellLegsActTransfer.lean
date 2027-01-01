module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartLam
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActWhisker
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action by the legs of a chart after a map of its source, on a code fixed by the map (Lemma 15.17)

Lemma 15.17 (`J` lies in the range of `Λ ⊗ Λ`), Lemma 15.17 (the two legs of `J` act on the
pair in the middle).

The action of a code on a pair depends on the actions of the coordinates of its opened word only through the actions
of its points `Σ_w emb_(w x) A_w` (`openedPointAction_congr_middle`). If the actions `A'` are mixed from `A` by a matrix
`G` fixing the columns of `emb`, the actions of the points agree (`middleAction_mix`). At the cell (`RNatCell`), the
action by the legs of `f ≫ χ` for an actual map `f` of the source of `χ` is so mixed from the action by the legs of `χ`
by the reading of `f ⊗ f` (`cellPinAct_legs_comp`); so the two actions of the comparison codes agree when the reading of
`f ⊗ f` fixes the columns of the codes (`openedPointAction_legs_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

section Generic

variable {X H Z : Type} [Fintype X] [DecidableEq X]

/-- **Actions mixed by a matrix fixing the columns of an isometry act equally at the points** (Lemma 15.17): if
`A'_w = Σ_w' G_(w' w) A_w'` and `Σ_w G_(x' w) emb_(w h) = emb_(x' h)`, then `Σ_w emb_(w h) A'_w = Σ_w emb_(w h) A_w`. -/
theorem middleAction_mix [Fintype Z] [DecidableEq Z] (emb : Matrix X H ℂ) (A A' : X → Matrix Z Z ℂ) (G : X → X → ℂ)
    (hA : ∀ w, A' w = ∑ w', G w' w • A w') (hfix : ∀ x' h, ∑ w, G x' w * emb w h = emb x' h) :
    ∀ h, ∑ w, emb w h • A' w = ∑ w, emb w h • A w := by
  intro h
  simp only [hA, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [← Finset.sum_smul, ← hfix w' h]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The action of a comparison code on its pair depends on the actions of the coordinates only through the actions
of its points** (Lemma 15.17). -/
theorem openedPointAction_congr_middle {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    (A A' : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (h : ∀ j, middleAction (Dt (RNatSort.comp j)).emb (A' j) = middleAction (Dt (RNatSort.comp j)).emb (A j)) :
    openedPointAction Dt L A' = openedPointAction Dt L A := by
  funext j
  have e : middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (A' j) =
      middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (A j) := h j
  unfold openedPointAction CodeOpening.pointAction CodeOpening.pointTheta
  rw [e]

namespace RNatCell

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)



open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY

variable {Y}

set_option maxHeartbeats 750000
/-- **The action by the legs of `f ≫ χ` is mixed from the action by the legs of `χ` by the reading of `f ⊗ f`**
(Lemma 15.17), on the coordinates of an opened word equal to that of `H H`. -/
theorem cellPinAct_legs_precomp {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) {f : H ⟶ H} (hf : f.hom ∈ (EActY).actual) {w : List (Fin (Charged.dLetters period))}
    (hw : w = keptWord Y (H ⊗ H)) (x : openedIdx S w) :
    cellPinAct Y (cellLegR Y (f ≫ χ)) (cellLegL Y (f ≫ χ)) (cast (congrArg (openedIdx S) hw) x) =
      ∑ x', rhat Y (f ⊗ₘ f) (cast (congrArg (openedIdx S) hw) x') (cast (congrArg (openedIdx S) hw) x) •
        cellPinAct Y (cellLegR Y χ) (cellLegL Y χ) (cast (congrArg (openedIdx S) hw) x') := by
  subst hw
  rw [cellLegR_comp, cellLegL_comp]
  exact cellPinAct_legs_comp (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hf hf _

set_option maxHeartbeats 450000
/-- **The actions of the comparison codes by the legs of `f ≫ χ` and of `χ` agree** (Lemma 15.17) when the reading
of `f ⊗ f` fixes the columns of the codes, on opened words equal to that of `H H`. -/
theorem openedPointAction_legs_comp {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y} (hχ : χ.hom ∈ (EActY).actual) {f : H ⟶ H}
    (hf : f.hom ∈ (EActY).actual) (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H))
    (hfix : ∀ j x' h, ∑ x, rhat Y (f ⊗ₘ f) (cast (congrArg (openedIdx S) (hw j)) x')
        (cast (congrArg (openedIdx S) (hw j)) x) * (Dt (RNatSort.comp j)).emb x h = (Dt (RNatSort.comp j)).emb x' h) :
    openedPointAction Dt L (Y.cellLegsAct Dt (f ≫ χ) hw) = openedPointAction Dt L (Y.cellLegsAct Dt χ hw) := by
  refine openedPointAction_congr_middle L _ _ fun j => funext fun h => ?_
  simp only [middleAction]
  refine middleAction_mix (Dt (RNatSort.comp j)).emb _ _
    (fun x' x => rhat Y (f ⊗ₘ f) (cast (congrArg (openedIdx S) (hw j)) x') (cast (congrArg (openedIdx S) (hw j)) x))
    (fun x => ?_) (hfix j) h
  by_cases hj : j = 0
  · subst hj
    simp only [cellLegsAct]
    exact cellPinAct_legs_precomp hχ hf (hw 0) x
  · simp only [cellLegsAct, hj, ite_false, openedActOne]
    rw [cellPinAct_legs_precomp hχ hf (hw j) x, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
