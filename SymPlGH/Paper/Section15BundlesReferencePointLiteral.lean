module

public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjections
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange

/-!
# Lemma 15.67: the reference classes pass every bundle literally, and the place projections are central

The place `p_c = γ_𝔩(e_a) γ_𝔯(e_b)` of the distinguished classes at the two further numbers of the longer list
`𝒩' = 𝒪 ⊗ 𝒪` is a realisable central projection, so it acts alike from the two sides of the lift of a bundle over
`𝒩'` (Lemma 15.45). From the left it acts through the passage `τ` of `𝒪` through the bundle and from the right by its
product on the factor `𝒪` (Lemma 15.56), so `τ` carries `e_c ⊗ x` to `x ⊗ e_c`; the passage of `𝒪` is that of the
two coarse codes in turn, so each coarse code passes the bundle literally at its distinguished class. With the point
flips of the outer codes, the copied points cross every code of the joint family literally, and the copied-point
pattern, the place projection of `𝒩`, is central (Lemma 15.67, last clause).

* `passageBlock_literal_of_passLeftAct`: a passage through which the left action of a point is its right action is
  literal at the point;
* `passageBlock_literal_of_framePassage_pair`: a cable of two codes literal at a pair passes each code literally;
* `bundle_refPoint_block`: **the coarse code `b` passes a bundle literally at its distinguished class**;
* `bundle_refPair_literal`: **`τ` of `𝒪` passes a bundle literally at the pair of the distinguished classes**;
* `bundleMixed_refPoint_literal`: the same for each coarse code, in the form of the mixed point flips of the joint
  family, the hypotheses of `FrobNewCodes.Placement.copiedPointPattern_central_of_mix` (the copied-point pattern is
  central in the algebra of numberings of the joint family).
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

section Generic

/-- **A passage through which the left action of a point is its right action is literal at the point**: for a
product `m` copying its points, if `ρ = e_p` acts through `Ψ` as on the right (`passLeftAct m Ψ e_p = 1 ⊗ R_{e_p}`),
then `Ψ (e_p ⊗ x) = x ⊗ e_p`. -/
theorem passageBlock_literal_of_passLeftAct {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
    (m : Matrix R (R × R) ℂ) (hm : ∀ z x y : R, m z (x, y) = if x = z ∧ y = z then 1 else 0)
    (Ψ : Matrix (W × R) (R × W) ℂ) (p : R)
    (h : passLeftAct m Ψ (Pi.single p 1) = (1 : Matrix W W ℂ) ⊗ₖ rightMulM m (Pi.single p 1)) (g : R) :
    passageBlock Ψ g p = if g = p then 1 else 0 := by
  ext w w'
  have e := congrFun (congrFun h (w, g)) (w', g)
  rw [passLeftAct_single_apply] at e
  simp only [hm, Matrix.kroneckerMap_apply, rightMulM, Matrix.of_apply, Matrix.one_apply, and_true, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply] at e
  change Ψ (w, g) (p, w') = _
  rw [e]
  by_cases hg : g = p
  · subst hg; simp [Matrix.one_apply]
  · simp [hg]

variable {F : CodeFamily Bool}

/-- The list of two numbers with the labels `x` and `y`. -/
def bundleTupOf (x : F.X false) (y : F.X true) : F.Tup bundleSort :=
  Fin.cons (α := fun i => F.X (bundleSort i)) x (Fin.cons (α := fun i : Fin 1 => F.X (bundleSort i.succ)) y
    (fun i => i.elim0))

theorem bundleTupOf_eq_iff (x x' : F.X false) (y y' : F.X true) : bundleTupOf x y = bundleTupOf x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The blocks of the passage of the lists of two numbers are the products of the blocks of the two codes. -/
theorem passageBlock_framePassage_pair {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (g c : F.Tup bundleSort) :
    passageBlock (F.framePassage P bundleSort) g c =
      passageBlock (P.pass false) (g 0) (c 0) * passageBlock (P.pass true) (g 1) (c 1) := by
  ext y y'
  simp only [CodeFamily.framePassage, Opened.cablePass, Opened.cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Matrix.mul_one, passageBlock]
  rfl

/-- **A cable of two codes literal at a pair passes each code literally at its label.** -/
theorem passageBlock_literal_of_framePassage_pair {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (a : F.X false) (c : F.X true)
    (h : ∀ g, passageBlock (F.framePassage P bundleSort) g (bundleTupOf a c) = if g = bundleTupOf a c then 1 else 0) :
    (∀ x, passageBlock (P.pass false) x a = if x = a then 1 else 0) ∧
      ∀ y, passageBlock (P.pass true) y c = if y = c then 1 else 0 := by
  constructor
  · intro x
    calc passageBlock (P.pass false) x a
        = passageBlock (P.pass false) x a * ∑ y, passageBlock (P.pass true) y c := by
          rw [(P.magic true).columnSum c, Matrix.mul_one]
      _ = ∑ y, (if bundleTupOf x y = bundleTupOf a c then (1 : Matrix Y Y ℂ) else 0) := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← h, passageBlock_framePassage_pair]
          rfl
      _ = if x = a then 1 else 0 := by
          simp only [bundleTupOf_eq_iff]
          by_cases hx : x = a
          · subst hx; simp
          · simp [hx]
  · intro y
    calc passageBlock (P.pass true) y c
        = (∑ x, passageBlock (P.pass false) x a) * passageBlock (P.pass true) y c := by
          rw [(P.magic false).columnSum a, Matrix.one_mul]
      _ = ∑ x, (if bundleTupOf x y = bundleTupOf a c then (1 : Matrix Y Y ℂ) else 0) := by
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← h, passageBlock_framePassage_pair]
          rfl
      _ = if y = c then 1 else 0 := by
          simp only [bundleTupOf_eq_iff]
          by_cases hy : y = c
          · subst hy; simp
          · simp [hy]

end Generic

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- The pair of the distinguished classes, a list of two numbers. -/
abbrev bundleRefPair : (shoreFamily M).Tup bundleSort :=
  bundleTupOf (F := shoreFamily M) S.charts.left.referenceClass S.charts.right.referenceClass

/-- The place of the distinguished classes at the two further numbers of `𝒪 ⊗ 𝒪` is the point of `bundleRefPair` on the
further numbers. -/
theorem isPlace_tail_bundleRefPair :
    IsPlace M bundleSort4
      (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single (bundleRefPair M) (1 : ℂ))) := by
  refine ⟨2, 3, rfl, rfl, S.charts.left.referenceClass, S.charts.right.referenceClass, HEq.rfl, HEq.rfl, ?_⟩
  funext z
  rw [place_apply (shoreFamily M) bundleSort4 (l := 2) (r := 3) (by decide) _ _ z]
  have e : ((shoreFamily M).tupSplit bundleSort bundleSort z).2 = bundleTupOf (F := shoreFamily M) (z 2) (z 3) :=
    bundleTup_ext _ _ rfl rfl
  simp only [tailVec, e, Pi.single_apply, bundleTupOf_eq_iff]
  by_cases h2 : z 2 = S.charts.left.referenceClass <;> by_cases h3 : z 3 = S.charts.right.referenceClass <;>
    simp [h2, h3]

include lxfer in
/-- **The two coarse numbers pass a bundle literally at the pair of the distinguished classes** (Lemmas 15.45, 15.56):
over `𝒪 ⊗ 𝒪`, the place of the distinguished classes at the further numbers acts alike from the two sides of the
lift of the bundle; from the left it acts through the passage `τ` of `𝒪`, from the right by its product. -/
theorem bundle_refPair_literal (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (g : (shoreFamily M).Tup bundleSort) :
    passageBlock ((shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort) g
        (bundleRefPair M) = if g = bundleRefPair M then 1 else 0 := by
  have hcp := realisableCentralProjection_place M xfer roots conj keep positive (isPlace_tail_bundleRefPair M)
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort bundleSort hpc B.X
  have hY := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d
    (isPlace_appended M bundleSort bundleSort hpc)
    (X := GradeZeroRange.longer M d bundleSort B.X (fun T => Corner.bothSidesFP (N := 2 + (0 + 1)) M xfer roots conj
      keep positive d (CodeFamily.appendSort bundleSort bundleSort) (isPlace_appended M bundleSort bundleSort hpc)
      (padded T)))
    (longerPlaceLift M xfer roots conj keep positive d bundleSort bundleSort hpc B.X hk' B.i B.hi B.hii)).1 _ hcp
  obtain ⟨hr, hlt, -, -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X hk' B.i
    B.hi B.hii
  have h := (hlt _).symm.trans (hY.trans (hr _))
  rw [bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort] at h
  exact passageBlock_literal_of_passLeftAct _ (frameMul_bundleSort (shoreFamily_mixedLiteral M)) _ _ h g

include lxfer in
/-- **The coarse code `b` passes a bundle literally at its distinguished class** (Lemma 15.67): the block of `τ_b`
into the distinguished class is `[x = a] 1`. -/
theorem bundle_refPoint_block (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    (∀ x, passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass false) x
        S.charts.left.referenceClass = if x = S.charts.left.referenceClass then 1 else 0) ∧
      ∀ y, passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass true) y
        S.charts.right.referenceClass = if y = S.charts.right.referenceClass then 1 else 0 :=
  passageBlock_literal_of_framePassage_pair _ _ _ (bundle_refPair_literal M lxfer xfer roots conj keep positive d B)

/-- A passage literal at a point in the form of the mixed point flips: `T (e_p ⊗ 1) = (1 ⊗ e_p)` read through the
exchange. -/
theorem mixFlip_of_block {X L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    (T : Matrix (L × X) (X × L) ℂ) (p : X) (h : ∀ x, passageBlock T x p = if x = p then 1 else 0) :
    T * (Matrix.single p () (1 : ℂ) ⊗ₖ (1 : Matrix L L ℂ)) =
      ((1 : Matrix L L ℂ) ⊗ₖ Matrix.single p () (1 : ℂ)).submatrix id (Equiv.prodComm _ _) := by
  ext ⟨y, x⟩ ⟨u, h'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p
    (fun j _ hj => Finset.sum_eq_zero fun j₂ _ => by simp [Ne.symm hj])
    (fun hp => absurd (Finset.mem_univ p) hp), Finset.sum_eq_single h'
    (fun j _ hj => by simp [hj]) (fun hp => absurd (Finset.mem_univ h') hp)]
  have e := congrFun (congrFun (h x) y) h'
  change T (y, x) (p, h') = _ at e
  simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, Matrix.submatrix_apply, id,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_self, and_true, ite_true, mul_one]
  rw [e]
  by_cases hx : x = p
  · subst hx
    by_cases hy : y = h' <;> simp [hy, Matrix.one_apply]
  · have hx' : ¬p = x := fun e' => hx e'.symm
    by_cases hy : y = h' <;> simp [hx, hx', hy]

variable {M xfer roots conj keep positive d} in
include lxfer in
/-- **The copied points cross the bundles literally** (Lemma 15.67): the mixed point flips of the joint family at the
distinguished classes of the two sides, in the form of the hypotheses of
`FrobNewCodes.Placement.copiedPointPattern_central_of_mix`. -/
theorem bundleMixed_refPoint_literal {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (t : ι) :
    (bundleMixed lxfer W).mix false t * (Matrix.single (id (oneSlotRefPt S).1 : (S.outer.toFrob.code false).H) ()
        (1 : ℂ) ⊗ₖ ((bundleFamily lxfer W).code t).P) = (((bundleFamily lxfer W).code t).P ⊗ₖ
        Matrix.single (id (oneSlotRefPt S).1 : (S.outer.toFrob.code false).H) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _) ∧
      (bundleMixed lxfer W).mix true t * (Matrix.single (id (oneSlotRefPt S).2 : (S.outer.toFrob.code true).H) ()
        (1 : ℂ) ⊗ₖ ((bundleFamily lxfer W).code t).P) = (((bundleFamily lxfer W).code t).P ⊗ₖ
        Matrix.single (id (oneSlotRefPt S).2 : (S.outer.toFrob.code true).H) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _) := by
  obtain ⟨hF, hT⟩ := bundle_refPoint_block M lxfer xfer roots conj keep positive d (W t).B
  exact ⟨mixFlip_of_block _ _ hF, mixFlip_of_block _ _ hT⟩

end Bundles

end SymPlGH.Paper.Section15Steps
