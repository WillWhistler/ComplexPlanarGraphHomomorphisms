module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Frame
public import SymPlGH.Paper.Section15StepsStringsAppend
public import SymPlGH.Paper.Section15StepsShoreChartsGluing

/-!
# Lemma 15.76 (T3): the restriction projection beside a string of legs

The paragraph *The projection rule with the larger numbering* of Lemma 15.67 (Lemma 15.72(iii)), beside a string of
legs `T`: the restriction projection `P″ ⊗ 1_T` of the adjoined frame commutes with the two actions of the list
algebra and its padding commutes with the passage of the object of every bundle renumbered at a place.

* `kronBesideStr S T E`: a map `E` of `𝒩 ⊗ S` beside the identity of the string `T`, on `𝒩 ⊗ S T`; it composes
  factorwise, is linear, commutes with the two actions when `E` does, and is realisable when `E` is;
* `stringRegProj_eq`: `P″ ⊗ 1_T` is the restriction projection `P″` beside `T`;
* `stringRegProjRules_holds`: the target `StringRegProjRules`.

Paper: Lemma 15.76 (T3); Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.43, 15.60,
15.72(iii); Section 15.11, (L1), (L4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure WordChart
open SymPlGH.Evaluation.Odd.Codes.FrameChain (newCellWord)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### A map beside the identity of a string -/

section Beside

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The coordinates of `𝒩 ⊗ S T` split as those of `(𝒩 ⊗ S) ⊗ T`. -/
abbrev besideSplit (S' T : List Bool) : G × strType q (S' ++ T) ≃ (G × strType q S') × strType q T :=
  ((Equiv.refl _).prodCongr (strAppendEquiv S' T)).trans (Equiv.prodAssoc _ _ _).symm

/-- **A map `E` of `𝒩 ⊗ S` beside the identity of the string `T`**, on `𝒩 ⊗ S T`. -/
def kronBesideStr (S' T : List Bool) (E : Matrix (G × strType q S') (G × strType q S') ℂ) :
    Matrix (G × strType q (S' ++ T)) (G × strType q (S' ++ T)) ℂ :=
  (E ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix (besideSplit M sort S' T) (besideSplit M sort S' T)

theorem kronBesideStr_apply (S' T : List Bool) (E : Matrix (G × strType q S') (G × strType q S') ℂ)
    (g : G) (y : strType q (S' ++ T)) (g' : G) (y' : strType q (S' ++ T)) :
    kronBesideStr M sort S' T E (g, y) (g', y') =
      E (g, (strAppendEquiv S' T y).1) (g', (strAppendEquiv S' T y').1) *
        if (strAppendEquiv S' T y).2 = (strAppendEquiv S' T y').2 then 1 else 0 := by
  simp only [kronBesideStr, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply]

/-- Maps beside the identity compose factorwise. -/
theorem kronBesideStr_mul (S' T : List Bool) (E E' : Matrix (G × strType q S') (G × strType q S') ℂ) :
    kronBesideStr M sort S' T E * kronBesideStr M sort S' T E' = kronBesideStr M sort S' T (E * E') := by
  unfold kronBesideStr
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- A map beside the identity is linear. -/
theorem kronBesideStr_sum {α : Type} (s : Finset α) (c : α → ℂ) (S' T : List Bool)
    (X : α → Matrix (G × strType q S') (G × strType q S') ℂ) :
    kronBesideStr M sort S' T (∑ a ∈ s, c a • X a) = ∑ a ∈ s, c a • kronBesideStr M sort S' T (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x y
    simp [kronBesideStr, Matrix.kroneckerMap_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext x y
    simp [kronBesideStr, Matrix.kroneckerMap_apply, add_mul, mul_assoc]

/-- The left action on `𝒩 ⊗ S T` is the left action on `𝒩 ⊗ S` beside `T`. -/
theorem adjLeft_append_beside (S' T : List Bool) (η : G → ℂ) :
    adjLeft (Y := strType q (S' ++ T)) (shoreFamily M) sort η =
      kronBesideStr M sort S' T (adjLeft (Y := strType q S') (shoreFamily M) sort η) := by
  ext ⟨g, y⟩ ⟨g', y'⟩
  rw [kronBesideStr_apply]
  simp only [adjLeft, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp
  · have h' : ¬ ((strAppendEquiv S' T y).1 = (strAppendEquiv S' T y').1 ∧
        (strAppendEquiv S' T y).2 = (strAppendEquiv S' T y').2) := fun hh =>
      h ((strAppendEquiv S' T).injective (Prod.ext hh.1 hh.2))
    by_cases h1 : (strAppendEquiv S' T y).1 = (strAppendEquiv S' T y').1
    · have h2 : ¬ (strAppendEquiv S' T y).2 = (strAppendEquiv S' T y').2 := fun h2 => h' ⟨h1, h2⟩
      simp [h, h1, h2]
    · simp [h, h1]

/-- **A map beside the identity commutes with the right action on `𝒩 ⊗ S T`** when the map commutes with every
right action on `𝒩 ⊗ S`: the right action on `𝒩 ⊗ S T` is, in the coordinates of `T`, the right action on `𝒩 ⊗ S`
of the element carried back through `T`. -/
theorem kronBesideStr_adjRight_comm (S' T : List Bool) (E : Matrix (G × strType q S') (G × strType q S') ℂ)
    (hE : ∀ η, E * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S') η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S') η * E) (η : G → ℂ) :
    kronBesideStr M sort S' T E * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S' ++ T)) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S' ++ T)) η * kronBesideStr M sort S' T E := by
  ext ⟨g, y⟩ ⟨g', y'⟩
  set e := besideSplit M sort S' T with he
  set β := backThrough (shoreKindCharts M) sort T (strAppendEquiv S' T y).2 (strAppendEquiv S' T y').2 η with hβ
  have key := congrFun (congrFun (hE β) (g, (strAppendEquiv S' T y).1)) (g', (strAppendEquiv S' T y').1)
  rw [Matrix.mul_apply, Matrix.mul_apply] at key
  rw [Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hs : ∀ (p : G × strType q S') (t : strType q T),
      e.symm (p, t) = (p.1, (strAppendEquiv S' T).symm (p.2, t)) := fun _ _ => rfl
  simp only [hs, kronBesideStr_apply, adjRight_append_apply, Equiv.apply_symm_apply]
  simp only [Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at key ⊢
  exact key

/-- **A map beside the identity commutes with the two actions** when the map does. -/
theorem kronBesideStr_acts (S' T : List Bool) (E : Matrix (G × strType q S') (G × strType q S') ℂ)
    (hE : ActsCommute M sort S' S' E) :
    ActsCommute M sort (S' ++ T) (S' ++ T) (kronBesideStr M sort S' T E) := by
  intro η
  refine ⟨?_, kronBesideStr_adjRight_comm M sort S' T E (fun η => (hE η).2) η⟩
  rw [adjLeft_append_beside M sort S' T η, kronBesideStr_mul, kronBesideStr_mul, (hE η).1]

/-- **A map beside the identity of a realisable map is realisable**: it is the map beside the identity of the wire
`T`, read through the regroupings of the strings of legs. -/
theorem kronBesideStr_realisable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q) (S' T : List Bool)
    (E : Matrix (G × strType q S') (G × strType q S') ℂ) (hE : (shoreKindCharts M).Realisable sort S' S' E) :
    (shoreKindCharts M).Realisable sort (S' ++ T) (S' ++ T) (kronBesideStr M sort S' T E) := by
  have hL := listChart_wire (M := M) xfer positive sort
  have hS := legString_wire (M := M) C positive S'
  have hT := legString_wire (M := M) C positive T
  have hin := (hL.tensor (legString_split_realisable M positive S' T)).comp (Realisable.assocL hL hS hT)
  have hout := (Realisable.assocR hL hS hT).comp (hL.tensor (legString_join_realisable M positive S' T))
  have hm : (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString S')).tensor
      ((shoreKindCharts M).legString T) |>.Realisable
      ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString S')).tensor
        ((shoreKindCharts M).legString T)) (E ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := hE.tensor hT
  refine ((hin.comp hm).comp hout).of_eq ?_
  rw [one_kron_coordRelabel, one_kron_coordRelabel, coordRelabel_mul_coordRelabel, coordRelabel_mul_coordRelabel,
    mul_coordRelabel, coordRelabel_mul]
  ext ⟨g, y⟩ ⟨g', y'⟩
  rfl

end Beside

/-! ### The restriction projection beside a string of legs -/

section Final

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "sA" => adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs

/-- **The lift of a map of the frame word beside `T` is the lift of the map, beside `T`**:
`(i ⊗ 1)(F ⊗ 1_T)(i ⊗ 1)ᴴ = i F iᴴ ⊗ 1_T`. -/
theorem stringPresentLift_beside (T : List Bool) (Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) :
    stringPresentLift M xfer roots conj keep positive d lxfer hpc O T
        (Fm ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      kronBesideStr M sA TA T (restrLift M xfer roots conj keep positive d lxfer Wc O Fm) := by
  unfold stringPresentLift
  rw [adjoinedLift_beside]
  ext ⟨a, y⟩ ⟨a', y'⟩
  rw [kronBesideStr_apply]
  simp only [restrLift, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, frameStrEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm]
  rfl

/-- **`P″ ⊗ 1_T` is the restriction projection `P″ = i P iᴴ` beside `T`.** -/
theorem stringRegProj_eq (T : List Bool) :
    stringRegProj M xfer roots conj keep positive d lxfer hpc R O T =
      kronBesideStr M sA TA T (restrLift M xfer roots conj keep positive d lxfer Wc O (R.ι * R.ιᴴ)) :=
  stringPresentLift_beside M xfer roots conj keep positive d lxfer hpc O T _

/-- **`P″ ⊗ 1_T` is the signed sum of the lifts of the products of the tests, beside `T`.** -/
theorem stringRegProj_eq_sum (T : List Bool) :
    stringRegProj M xfer roots conj keep positive d lxfer hpc R O T =
      ∑ Sp ∈ (samePairs Cs.frameWord).powerset, ((-1 : ℂ) ^ Sp.card) •
        kronBesideStr M sA TA T (restrLift M xfer roots conj keep positive d lxfer Wc O (testsMat Cs Sp.toList)) := by
  rw [stringRegProj_eq, restrLift_reg_eq_sum M xfer roots conj keep positive d lxfer Wc R O, kronBesideStr_sum]

/-- **`P″ ⊗ 1_T` commutes with the two actions of the list algebra of the adjoined frame** (Lemma 15.72(iii)). -/
theorem stringRegProj_acts_comm (T : List Bool) :
    ActsCommute M sA (TA ++ T) (TA ++ T) (stringRegProj M xfer roots conj keep positive d lxfer hpc R O T) := by
  rw [stringRegProj_eq]
  exact kronBesideStr_acts M sA TA T _ (adjoinedRestriction_acts_comm M xfer roots conj keep positive d lxfer Wc R O)

include hper in
/-- **The padding of `P″ ⊗ 1_T` commutes with the passage of every object of grade zero at a place of the adjoined
frame through `T_A T`** (Lemma 15.72(iii); the projection rule (L4), Lemma 15.43): `P″ ⊗ 1_T` is the signed sum of
the realisable idempotents `i T_S iᴴ ⊗ 1_T` commuting with the two actions, whose paddings the passages commute
with. -/
theorem stringRegProj_pass_comm_range (T : List Bool) {pc' : (shoreFamily M).Tup sA → ℂ} (hpc' : IsPlace M sA pc')
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sA (shoreFineWires M d) pc' (padded T)}
    (X : GradeZeroRange M d sA pc' FP) :
    X.pass (TA ++ T) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ padStringMap (K := shoreKindCharts M) (pc := pc') (TA ++ T)
        (TA ++ T) (stringRegProj M xfer roots conj keep positive d lxfer hpc R O T)) =
      (padStringMap (K := shoreKindCharts M) (pc := pc') (TA ++ T) (TA ++ T)
        (stringRegProj M xfer roots conj keep positive d lxfer hpc R O T) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        X.pass (TA ++ T) := by
  rw [stringRegProj_eq_sum]
  refine Finset.sum_induction _ (fun E => X.pass (TA ++ T) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ
      padStringMap (K := shoreKindCharts M) (pc := pc') (TA ++ T) (TA ++ T) E) =
    (padStringMap (K := shoreKindCharts M) (pc := pc') (TA ++ T) (TA ++ T) E ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
      X.pass (TA ++ T)) ?_ ?_ ?_
  · intro a b ha hb
    rw [padStringMap_add', Matrix.kronecker_add, Matrix.mul_add, ha, hb, Matrix.add_kronecker, Matrix.add_mul]
  · rw [padStringMap_zero', Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  · intro Sp hS
    have hlt : ∀ pr ∈ Sp.toList, pr.1 < pr.2 := fun pr hpr => (mem_samePairs_toList hS pr hpr).1
    have hc := kronBesideStr_acts M sA TA T _
      (restrLift_tests_actsCommute M xfer roots conj keep positive d lxfer Wc R O Sp.toList hlt)
    have hEE : kronBesideStr M sA TA T (restrLift M xfer roots conj keep positive d lxfer Wc O (testsMat Cs Sp.toList)) *
        kronBesideStr M sA TA T (restrLift M xfer roots conj keep positive d lxfer Wc O (testsMat Cs Sp.toList)) =
        kronBesideStr M sA TA T (restrLift M xfer roots conj keep positive d lxfer Wc O (testsMat Cs Sp.toList)) := by
      rw [kronBesideStr_mul, restrLift_tests_idem M xfer roots conj keep positive d lxfer Wc R O Sp.toList hlt]
    have hEr := kronBesideStr_realisable M sA xfer positive TA T _
      (restrLift_tests_realisable M xfer roots conj keep positive d lxfer hpc hper R O Sp.toList
        (mem_samePairs_toList hS))
    have key := GradeZeroRange.pass_comm_of_idem lxfer xfer roots conj keep positive hpc' X (TA ++ T) _
      (padIdem_realisable xfer roots conj keep positive hpc' (TA ++ T) _ hEr)
      (padIdem_idem hpc' (TA ++ T) _ hEE (fun η => (hc η).1) (fun η => (hc η).2))
      (returning_padIdem hpc' (TA ++ T) _) (padIdem_returning hpc' (TA ++ T) _)
    rw [padStringMap_smul, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun Y => ((-1 : ℂ) ^ Sp.card) • Y) key

include hper in
/-- **Lemma 15.72(iii) beside a string of legs `T`**: the restriction projection `P″ ⊗ 1_T` commutes with the two
actions of the adjoined frame, and its padding with the passages of the objects of every bundle renumbered at a
place (the target `StringRegProjRules`). -/
theorem stringRegProjRules_holds (T : List Bool) :
    StringRegProjRules M xfer roots conj keep positive d lxfer hpc R O T := by
  refine ⟨stringRegProj_acts_comm M xfer roots conj keep positive d lxfer hpc R O T, fun B => ?_⟩
  intro rest β hpB
  exact stringRegProj_pass_comm_range M xfer roots conj keep positive d lxfer hpc hper R O T hpB _

end Final

end SymPlGH.Paper.Section15Steps
