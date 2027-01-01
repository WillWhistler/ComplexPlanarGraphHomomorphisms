module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The parts of the action of the comparison codes of a cell from scaled legs of a chart (Lemma 15.17)

Lemma 15.17 (the special-product scale of the action of `J` by the two legs; it is kept in
the action and not inserted a second time in the projection).

* `CodeOpening.pointTheta_smul`, `openedPointAction_smul`: the passed partitions and the action matrix of `c` times an
  action are `c` times those of the action;
* `passReaderNatural_smul`: a natural reader stays natural when scaled;
* `RNatCell.cellReadersActionParts_of_scaledLegs`: **the parts of the action of the comparison codes from `c` times
  the legs of a chart**, `c` a real value of a nonzero element of the field: the entries stay algebraic, the adjoint
  slices stay in the bank (a bank member scaled by the value of a nonzero element of the field is a member), the slices
  stay natural, and the action is by legs at the scale `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A natural reader scaled by `c` is natural.** -/
theorem passReaderNatural_smul {U : Type} [Fintype U] {pass : Matrix (Y × U) (U × Y) ℂ}
    {line : Matrix (Z × U) (U × Z) ℂ} {ρ : Z → Matrix Y Y ℂ} (h : PassReaderNatural pass line ρ) (c : ℂ) :
    PassReaderNatural pass line (fun x => c • ρ x) := by
  intro a b x
  rw [Matrix.mul_smul, h a b x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.smul_mul, smul_comm]

end SymPlGH.Even.Record

namespace SymPlGH.Evaluation.Odd.Codes

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Opening

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The passed partition of `c` times an action is `c` times its passed partition.** -/
theorem CodeOpening.pointTheta_smul (O : CodeOpening N J X) (j : Fin 2) (c : ℂ)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (h : (N.family.code (Sum.inr J)).H) :
    O.pointTheta j (fun w => c • Act w) h = c • O.pointTheta j Act h := by
  change refPassedPartition _ id (middleAction O.emb fun w => c • Act w) h =
    c • refPassedPartition _ id (middleAction O.emb Act) h
  unfold refPassedPartition middleAction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.smul_mul, Finset.smul_sum]
  refine congrArg (· * _) ?_
  exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, mul_comm]

end Opening

/-- **The action matrix of `c` times the actions of the points is `c` times the action matrix.** -/
theorem openedPointAction_smul (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) (c : ℂ)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2) :
    openedPointAction Dt L (fun j x => c • Act j x) j = c • openedPointAction Dt L Act j := by
  ext y hy
  exact congrFun (congrFun ((openedCodeOpening Dt L (RNatSort.comp j)).pointTheta_smul j c (Act j) hy.1) y) hy.2

namespace RNatCell

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

open scoped Notation.Lp Notation.LObjY Notation.EActY Notation.AlphY

section Scaled

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {H : Detectors.Alpha.AWords (LObjY)}
  {χ : H ⟶ cellW Y ⊗ cellWv Y} (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ)

/-- **`c` times the action by the legs of an actual chart has algebraic entries**, `c` the value of an element of
the field. -/
theorem scaledLegs_algebraic (hχ : χ.hom ∈ (EActY).actual)
    (hcF : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = c) :
    ∀ j w u v, IsAlgebraic ℚ ((fun j x => c • Y.cellLegsAct Dt χ hw j x) j w u v) := by
  have hA : ∀ j w u v, IsAlgebraic ℚ (Y.cellLegsAct Dt χ hw j w u v) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact cellLegsOn_algebraic hχ (hw 0) (Y.cellLegsAct Dt χ hw) (Y.cellLegsAct_zero Dt χ hw)
    · exact cellLegsOne_algebraic hχ (hw 1) (Y.cellLegsAct Dt χ hw) (Y.cellLegsAct_one Dt χ hw)
  obtain ⟨t, -, rfl⟩ := hcF
  intro j w u v
  beta_reduce
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (isAlgebraic_complexEmbedding_record _ t).mul (hA j w u v)

/-- **The adjoint slices of `c` times the action by the legs of an actual chart have an actual coaction**, `c` a
real value of a nonzero element of the field: a bank member scaled by such a value is a member. -/
theorem scaledLegs_actualAdj (hχ : χ.hom ∈ (EActY).actual)
    (hcF : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = c) (hcR : star c = c) :
    ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) y =>
        (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) j) cy.1)ᴴ cy.2 y) ∈
      (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
        (pairPinChart D period j)) := by
  obtain ⟨t, ht, rfl⟩ := hcF
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h0 := cellLegsOn_actualAdj (L := L) hχ (hw 0) (Y.cellLegsAct Dt χ hw) (Y.cellLegsAct_zero Dt χ hw)
    refine Set.mem_of_eq_of_mem ?_ (currentCodeMapBank_smul (Lp) h0 ht)
    ext cy y
    rw [openedPointAction_smul]
    change star (D.presentation.field.complexEmbedding t * _) = D.presentation.field.complexEmbedding t * star _
    rw [star_mul', hcR]
    rfl
  · have h1 := cellLegsOne_actualAdj (L := L) hχ (hw 1) (Y.cellLegsAct Dt χ hw) (Y.cellLegsAct_one Dt χ hw)
    refine Set.mem_of_eq_of_mem ?_ (currentCodeMapBank_smul (Lp) h1 ht)
    ext cy y
    rw [openedPointAction_smul]
    change star (D.presentation.field.complexEmbedding t * _) = D.presentation.field.complexEmbedding t * star _
    rw [star_mul', hcR]
    rfl

/-- **The slices of `c` times the action by the legs of an actual chart carrying its slot conjugates are natural**,
every new code realized and bridged with its half-passages read along the source. -/
theorem scaledLegs_natural (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom))
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) :
    ∀ j t, PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j)))
      (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) j)) := by
  refine Fin.forall_fin_two.mpr ⟨fun t => ?_, fun t => ?_⟩
  · have h0 := cellLegsOn_sliceNatural (L := L) hχ hχE Xr hbr (hw 0) (Y.cellLegsAct Dt χ hw)
      (Y.cellLegsAct_zero Dt χ hw)
    convert passReaderNatural_smul (h0 t) c using 1
    funext h
    rw [openedPointAction_smul]
    rfl
  · have h1 := cellLegsOne_sliceNatural (L := L) hV hχ hχE Xr hbr (hw 1) (Y.cellLegsAct Dt χ hw)
      (Y.cellLegsAct_one Dt χ hw)
    convert passReaderNatural_smul (h1 t) c using 1
    funext h
    rw [openedPointAction_smul]
    rfl

end Scaled

end RNatCell

end SymPlGH.Evaluation.Odd.Record
