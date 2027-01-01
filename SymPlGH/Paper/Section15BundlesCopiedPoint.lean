module

public import SymPlGH.Paper.Section15BundlesKeptMates
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma
public import SymPlGH.Paper.Section15StepsBundlesPairLong
public import SymPlGH.Paper.Section15StepsBundlesCoarseWirePass
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjections

/-!
# Section 15.11, Lemma 15.67: the copied points pass the bundles literally

The copied point `p` of the coarse code `b` passes every bundle literally: the column of the passage `τ_b` of `b`
through the bundle at the input `p` is `[x = p]` (`bundleMixed_copied`). The further number of the kind `b` at its point
`p` is a realisable central projection of the longer list algebra (`copiedTail_central`), so by Lemma 15.45 it acts in
the same way from the left and from the right on the lift over the longer lists (Lemma 15.56); from the left it acts
through `τ_b`, from the right by the multiplication.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

/-- **The further number of the kind `b` at its point `p`** is the projection `γ_2(e_p)` of the longer list algebra. -/
theorem tailVec_single_eq (b : Bool) (p : (shoreFamily M).X b) :
    tailVec (shoreFamily M) bundleSort ![b] (Pi.single ((oneTupEquiv b).symm p) 1) =
      listGamma (shoreFamily M) (CodeFamily.appendSort ![b] bundleSort) 2 p := by
  have key : ∀ w : (shoreFamily M).Tup ![b], (w = (oneTupEquiv b).symm p) ↔ w 0 = p := fun w => by
    rw [Equiv.eq_symm_apply]; rfl
  funext z
  show (Pi.single ((oneTupEquiv b).symm p) 1 : (shoreFamily M).Tup ![b] → ℂ)
      ((shoreFamily M).tupSplit ![b] bundleSort z).2 = if z 2 = p then 1 else 0
  rw [Pi.single_apply, if_congr (key _) rfl rfl]
  rfl

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- The copied point of the kind `b` carries the point flips, at the further number. -/
theorem copiedPoint_flips (b : Bool) :
    (shoreFamily M).PointFlips (CodeFamily.appendSort ![b] bundleSort 2) (outerCopiedPoint S.charts b) := by
  cases b
  · exact shore_flipsL M rfl HEq.rfl
  · exact shore_flipsR M rfl HEq.rfl

include M in
/-- The copied point of the kind `b` is the distinguished class of its kind, at the further number. -/
theorem copiedPoint_kindRef (b : Bool) :
    KindRef M (CodeFamily.appendSort ![b] bundleSort 2) (outerCopiedPoint S.charts b) := by
  cases b
  · exact Or.inl ⟨rfl, HEq.rfl⟩
  · exact Or.inr ⟨rfl, HEq.rfl⟩

/-- **The further number of the kind `b` at the copied point is a realisable central projection** of the longer
list algebra. -/
theorem copiedTail_central (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q) (b : Bool) :
    RealisableCentralProjection M (CodeFamily.appendSort ![b] bundleSort)
      (tailVec (shoreFamily M) bundleSort ![b] (Pi.single ((oneTupEquiv b).symm (outerCopiedPoint S.charts b)) 1)) := by
  rw [tailVec_single_eq]
  have f := copiedPoint_flips M b
  have hγ : place (shoreFamily M) (CodeFamily.appendSort ![b] bundleSort) 2 2 (outerCopiedPoint S.charts b)
      (outerCopiedPoint S.charts b) =
      listGamma (shoreFamily M) (CodeFamily.appendSort ![b] bundleSort) 2 (outerCopiedPoint S.charts b) := by
    rw [place, listGamma_mul, if_pos rfl]
  refine ⟨fun η => ?_, ?_, ?_, ?_⟩
  · rw [← hγ]; exact place_central _ f f η
  · rw [listGamma_mul, if_pos rfl]
  · rw [← hγ]; exact listLeft_place_herm _ f f
  · exact (kindList_listLeft_realisable M xfer roots (N := 2) (CodeFamily.appendSort ![b] bundleSort) _
      (kindList_slotPoint_realisable M xfer roots (N := 2) (CodeFamily.appendSort ![b] bundleSort) 2 _
        (copiedPoint_kindRef M b))).tensor (legString_wire (M := M) C positive [])

/-- **A reader at a point crossed literally is natural** (Lemma 13.19): if the crossing `C` of the code of the point
`p₀` through the new code is literal at the input `p₀`, the half-braid of `Cᴴ` with a new passage `Rn` and an old
passage `Ro` makes the block of `Ro` at the output `p₀` natural for `Rn`. -/
theorem reader_of_copiedBraid {Xs L Y : Type} [Fintype Xs] [DecidableEq Xs] [Fintype L] [DecidableEq L] [Fintype Y]
    [DecidableEq Y] (Cm : Matrix (L × Xs) (Xs × L) ℂ) (Rn : Matrix (Y × L) (L × Y) ℂ) (Ro : Matrix (Y × Xs) (Xs × Y) ℂ)
    (p₀ : Xs) (hb : ProbeHalfBraid Cmᴴ Rn Ro) (hcol : ∀ l x l', Cm (l, x) (p₀, l') = if l = l' ∧ x = p₀ then 1 else 0)
    (b d : L) (x : Xs) :
    passageBlock Rn b d * passageBlock Ro p₀ x =
      ∑ b', ∑ x', passageBlock Cmᴴ b' d x' x • (passageBlock Ro p₀ x' * passageBlock Rn b b') := by
  have h := hb d b x p₀
  rw [Finset.sum_eq_single (b, p₀) (fun i _ hi => by
      rw [Matrix.conjTranspose_apply, hcol, if_neg (fun e => hi (Prod.ext e.1 e.2)), star_zero, zero_smul])
    (by simp), Matrix.conjTranspose_apply, hcol, if_pos ⟨rfl, rfl⟩, star_one, one_smul] at h
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

section Kept

variable {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The copied points pass the bundles literally** (Lemma 15.67, from Lemmas 15.45 and 15.56): the passage of the
coarse code `b` through a bundle, at the input of its copied point `p`, is `[l = l'] [x = p]`. -/
theorem bundleMixed_copied (b : Bool) (j : ι) (l : (W j).B.L) (x : (shoreFamily M).X b) (l' : (W j).B.L) :
    (bundleMixed lxfer W).mix b j (l, x) (outerCopiedPoint S.charts b, l') =
      if l = l' ∧ x = outerCopiedPoint S.charts b then 1 else 0 := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![b] hpc (W j).B.X
  have hpl := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d (N := 2)
    (sort := CodeFamily.appendSort ![b] bundleSort) (isPlace_appended M bundleSort ![b] hpc)
    (X := GradeZeroRange.longer M d ![b] (W j).B.X (fun T => Corner.bothSidesFP (N := 1 + (0 + 1)) M xfer roots conj
      keep positive d (CodeFamily.appendSort ![b] bundleSort) (isPlace_appended M bundleSort ![b] hpc) (padded T)))
    (longerPlaceLift M xfer roots conj keep positive d bundleSort ![b] hpc (W j).B.X hk' (W j).B.i (W j).B.hi
      (W j).B.hii)).1 _ (copiedTail_central M xfer roots positive b)
  obtain ⟨hR, hL, -, -⟩ := longer_actions M xfer roots conj keep positive d bundleSort ![b] hpc (W j).B.X hk'
    (W j).B.i (W j).B.hi (W j).B.hii
  rw [hL, hR] at hpl
  have e := congrArg (fun Z : Matrix ((W j).B.L × (shoreFamily M).Tup ![b]) ((W j).B.L × (shoreFamily M).Tup ![b]) ℂ =>
    Z * pairOnesIns (F := shoreFamily M) ![b] (W j).B.L) hpl
  rw [passLeftAct_pairOnesIns, listRight_pairOnesIns,
    bundleTau_eq_framePassage M xfer roots conj keep positive d (W j).B (Pt := 0) ![b], framePassage_one] at e
  have e2 := congrFun (congrFun e (l, (oneTupEquiv b).symm x)) l'
  simp only [tauCol, Matrix.of_apply, Matrix.submatrix_apply, Prod.map_apply, id, Equiv.apply_symm_apply] at e2
  refine e2.trans ?_
  congr 1
  exact propext (and_congr Iff.rfl ((oneTupEquiv b).symm.injective.eq_iff.trans (by rfl)))

/-- **The readers of the letters of charge `±1` are natural for the passages of the bundles** (Lemma 15.17, with
Lemma 13.19): the field `readerNew` of the new codes of Lemma 13.14 and Lemma 13.19 at the bundles. -/
theorem bundle_readerNew (a : Fin (2 * period)) (ha : Charged.IsKept period a) (t : ι) (b d : (W t).B.L)
    (x : S.outer.X (chargedShore period a)) :
    passageBlock ((Charged.keptSel period (bundlePassV M lxfer W) (bundlePassW M lxfer W) a ha).pass t) b d *
        (S.rd a).proj x =
      ∑ b', ∑ x', passageBlock ((bundleMixed lxfer W).mix (chargedShore period a) t)ᴴ b' d x' x •
        ((S.rd a).proj x' *
          passageBlock ((Charged.keptSel period (bundlePassV M lxfer W) (bundlePassW M lxfer W) a ha).pass t) b b') := by
  simp only [S.reader a]
  cases hs : (Charged.letterEquiv period a).1
  · rw [Charged.keptSel_false period _ _ a ha hs]
    have hc : chargedCarrier period S.V S.W a = S.W (Charged.letterEquiv period a).2.val := by
      unfold chargedCarrier; rw [hs]; rfl
    rw [hc]
    generalize hsh : chargedShore period a = o at x ⊢
    have ho : o = false := hsh.symm.trans hs
    subst ho
    exact reader_of_copiedBraid _ _ _ _
      (bundle_braidW_no M lxfer W ⟨_, Charged.isKeptGrade_val period ha⟩ false t) (bundleMixed_copied M lxfer W false t)
      b d x
  · rw [Charged.keptSel_true period _ _ a ha hs]
    have hc : chargedCarrier period S.V S.W a = S.V (Charged.grade period (Charged.letterEquiv period a).2) := by
      unfold chargedCarrier; rw [hs]; rfl
    rw [hc]
    generalize hsh : chargedShore period a = o at x ⊢
    have ho : o = true := hsh.symm.trans hs
    subst ho
    exact reader_of_copiedBraid _ _ _ _
      (bundle_braidV_no M lxfer W ⟨_, Charged.isKeptGrade_grade period ha⟩ true t) (bundleMixed_copied M lxfer W true t)
      b d x

end Kept

end SymPlGH.Paper.Section15Steps
