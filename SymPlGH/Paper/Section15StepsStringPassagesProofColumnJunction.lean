module

public import SymPlGH.Paper.Section15StepsStringPassagesProofJunction
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGluing
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnTransferInsert

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): a junction at the place

The two sides exchanged: for mirror strings `S` and `S'` the passage of the fine classes of columns through
`(S S')^p` is, on the part `S^p ⊗_𝒩 S'^p` cut by `p = γ_𝔩(e_{rsup})` at the junction (the image of the
concatenation `ε (R_S ⊗ R_{S'})`), the passage through `S^p` followed by that through `S'^p`. For nonempty strings
the inclusion is `x ⊗ x' ↦ Θ_{S,S'} (x ⊗ w̃_𝒥' ⊗ x')`, and `w̃_𝒥'` is transparent; when one of the strings is
empty the concatenation is an action of `𝒩`, which commutes with the passages.

* `transferInsert_eq_vecInsColumn`, `transferInsert_commutesColumn`: inserting `w̃_𝒥'` commutes with the passages;
* `stringPass_junction_consColumn`: the junction of two nonempty mirror strings;
* `concNilL_commColumn`, `stringPass_junction_nil_leftColumn`: `S` empty;
* `concNilR_eq_sumColumn`, `stringPass_junction_nil_rightColumn`: `S'` empty;
* `stringPass_junctionColumn`: the junction clause of Lemma 15.38 on the other side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "T'" => pair.leftSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-! ### Two nonempty strings -/

theorem transferInsert_eq_vecInsColumn (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    transferInsertColumn M k r S₀ b b' S₁ =
      vecInsR (X := ListTupC M k × strType q (S₀ ++ [b])) (transferSeedColumn M k r) ⊗ₖ
        (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) (ListTupC M k × strType q (b' :: S₁)) ℂ) := by
  ext ⟨⟨x, j⟩, y⟩ ⟨x', y'⟩
  simp only [transferInsertColumn, vecInsR, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]

/-- **Inserting `w̃_𝒥'` commutes with the passages.** -/
theorem transferInsert_commutesColumn (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)
    (cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ)
    (cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ) :
    CommutesPass (successiveCarrierPassage cX cY)
      (successiveCarrierPassage (successiveCarrierPassage cX (transferPassC M k r)) cY)
      (transferInsertColumn M k r S₀ b b' S₁) := by
  rw [transferInsert_eq_vecInsColumn]
  exact (commutesPass_vecInsR (transferSeed_transparentC M k r)).passKron CommutesPass.passOne

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

include hfin in
/-- **The junction of two nonempty mirror strings.** -/
theorem stringPass_junction_consColumn (hk : 0 < k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    stringPassColumn M k r ((S₀ ++ [b]) ++ (b' :: S₁)) * ((1 : Matrix T' T' ℂ) ⊗ₖ
        (strConcat (mirrorKindCharts M) (listL k) (S₀ ++ [b]) (b' :: S₁) *
          (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) ⊗ₖ
            returning (mirrorKindCharts M) (listL k) pR (b' :: S₁)))) =
      ((strConcat (mirrorKindCharts M) (listL k) (S₀ ++ [b]) (b' :: S₁) *
          (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) ⊗ₖ
            returning (mirrorKindCharts M) (listL k) pR (b' :: S₁))) ⊗ₖ (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [b])) (stringPassColumn M k r (b' :: S₁)) := by
  have hg := stringPass_gluingColumn M k r hfin hk S₀ b b' S₁
  have hI := transferInsert_commutesColumn M k r S₀ b b' S₁ (stringPassColumn M k r (S₀ ++ [b])) (stringPassColumn M k r (b' :: S₁))
  unfold CommutesPass at hI
  rw [← gluing_transferInsertColumn, ← oneKron_mul_oneKron, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hI,
    ← Matrix.mul_assoc, kronOne_mul_kronOne]

/-! ### The empty string -/

theorem emptyPass_blockColumn (a b : T') :
    passageBlock (emptyPassColumn M k r) a b =
      if a = b then returning (mirrorKindCharts M) (listL k) pR [] else 0 := by
  rw [emptyPassColumn]
  erw [passageBlock_thetaPass, emptyLetterPass_blockColumn M k a b]
  rw [inv_one, one_smul]
  split_ifs
  · change returning (mirrorKindCharts M) (listL k) pR [] *
        (1 : Matrix (ListTupC M k × strType q []) (ListTupC M k × strType q []) ℂ) *
        (returning (mirrorKindCharts M) (listL k) pR [])ᴴ = _
    rw [Matrix.mul_one, returning_empty_hermColumn M k r, returning_empty_idemColumn M k r]
  · change returning (mirrorKindCharts M) (listL k) pR [] *
        (0 : Matrix (ListTupC M k × strType q []) (ListTupC M k × strType q []) ℂ) *
        (returning (mirrorKindCharts M) (listL k) pR [])ᴴ = _
    rw [Matrix.mul_zero, Matrix.zero_mul]

/-- The concatenation with the empty string on the left, in the coordinates of `U`. -/
abbrev concNilLColumn (U : List Bool) :
    Matrix (ListTupC M k × strType q U) ((ListTupC M k × strType q []) × (ListTupC M k × strType q U)) ℂ :=
  strConcat (mirrorKindCharts M) (listL k) [] U

theorem concNilL_applyColumn (U : List Bool) (p : ListTupC M k × strType q U)
    (w : (ListTupC M k × strType q []) × (ListTupC M k × strType q U)) :
    concNilLColumn M k U p w = (OF).frameMul (listL k) p.1 (w.1.1, w.2.1) * (if p.2 = w.2.2 then 1 else 0) := by
  simp only [concNilLColumn, strConcatTo, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single w.2.1]
  · have h := framePassage_unitC_apply (F := OF) (sort := listL k) () () w.2.1 w.2.1
    change (OF).frameMul (listL k) p.1 (w.1.1, w.2.1) *
        star ((OF).framePassage (CodeFamily.Carrier.unitC (OF)) (listL k) ((), w.2.1) (w.2.1, ())) *
          (if p.2 = w.2.2 then 1 else 0) = _
    rw [h, if_pos rfl, star_one, mul_one]
  · intro z _ hz
    have h := framePassage_unitC_apply (F := OF) (sort := listL k) () () w.2.1 z
    change (OF).frameMul (listL k) p.1 (w.1.1, z) *
        star ((OF).framePassage (CodeFamily.Carrier.unitC (OF)) (listL k) ((), w.2.1) (z, ())) *
          (if p.2 = w.2.2 then 1 else 0) = 0
    rw [h, if_neg (Ne.symm hz), star_zero, mul_zero, zero_mul]
  · simp

/-- The selection of the first list, `(x ⊗ ∅) ⊗ y ↦ y` when the list is `x`. -/
def selLColumn (U : List Bool) (x : ListTupC M k) :
    Matrix (ListTupC M k × strType q U) ((ListTupC M k × strType q []) × (ListTupC M k × strType q U)) ℂ :=
  Matrix.of fun p w => (if w.1.1 = x then 1 else 0) * (if p = w.2 then 1 else 0)

theorem concNilL_eq_sumColumn (U : List Bool) :
    concNilLColumn M k U = ∑ x, adjLeft (Y := strType q U) (OF) (listL k) (Pi.single x 1) * selLColumn M k U x := by
  ext p w
  rw [concNilL_applyColumn, Matrix.sum_apply, Finset.sum_eq_single w.1.1]
  · rw [Matrix.mul_apply, Finset.sum_eq_single w.2]
    · simp only [selLColumn, Matrix.of_apply, if_true, mul_one, adjLeft, kroneckerMap_apply, listLeft, leftMulM,
        Pi.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single w.1.1]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro p' _ hp'; simp [selLColumn, hp']
    · simp
  · intro x _ hx
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p' _ => ?_
    simp [selLColumn, Ne.symm hx]
  · simp

theorem selL_commColumn (U : List Bool) (x : ListTupC M k)
    (B : Matrix (ListTupC M k × strType q U) (ListTupC M k × strType q U) ℂ) :
    selLColumn M k U x * ((1 : Matrix (ListTupC M k × strType q []) (ListTupC M k × strType q []) ℂ) ⊗ₖ B) =
      B * selLColumn M k U x := by
  ext p w
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (w.1, p), Finset.sum_eq_single w.2]
  · simp [selLColumn, kroneckerMap_apply, Matrix.one_apply]
  · intro p' _ hp'; simp [selLColumn, hp']
  · simp
  · rintro ⟨w1, w2⟩ _ h
    simp only [selLColumn, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : w1 = w.1
    · have h2 : p ≠ w2 := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

/-- **Beside the empty string the concatenation is the left action**, which commutes with every map commuting
with the left actions. -/
theorem concNilL_commColumn (U : List Bool)
    (B : Matrix (ListTupC M k × strType q U) (ListTupC M k × strType q U) ℂ)
    (hB : ∀ η, B * adjLeft (OF) (listL k) η = adjLeft (OF) (listL k) η * B) :
    concNilLColumn M k U * ((1 : Matrix (ListTupC M k × strType q []) (ListTupC M k × strType q []) ℂ) ⊗ₖ B) =
      B * concNilLColumn M k U := by
  rw [concNilL_eq_sumColumn, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_assoc, selL_commColumn, ← Matrix.mul_assoc, ← hB, Matrix.mul_assoc]

include hfin in
/-- **The junction with the empty string on the left.** -/
theorem stringPass_junction_nil_leftColumn (hk : 0 < k) (U : List Bool) :
    stringPassColumn M k r ([] ++ U) * ((1 : Matrix T' T' ℂ) ⊗ₖ
        (strConcat (mirrorKindCharts M) (listL k) [] U *
          (returning (mirrorKindCharts M) (listL k) pR [] ⊗ₖ returning (mirrorKindCharts M) (listL k) pR U))) =
      ((strConcat (mirrorKindCharts M) (listL k) [] U *
          (returning (mirrorKindCharts M) (listL k) pR [] ⊗ₖ returning (mirrorKindCharts M) (listL k) pR U)) ⊗ₖ
          (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (stringPassColumn M k r []) (stringPassColumn M k r U) := by
  have hon := stringPass_onRangeColumn M k r hfin hk U
  have hact := stringPass_actionsColumn M k r hfin hk U
  change CommutesPass (successiveCarrierPassage (emptyPassColumn M k r) (stringPassColumn M k r U)) (stringPassColumn M k r U)
    (concNilLColumn M k U * (returning (mirrorKindCharts M) (listL k) pR [] ⊗ₖ returning (mirrorKindCharts M) (listL k) pR U))
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_successiveCarrierPassage]
  simp only [emptyPass_blockColumn, ite_kronecker', zero_kronecker, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, returning_empty_idemColumn M k r, (hon.2.2.1 a b).2,
    ← Matrix.mul_assoc, ← concNilL_commColumn M k U _ (fun η => (hact η a b).1), Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, (hon.2.2.1 a b).1]

/-! ### The empty string on the right -/

/-- The relabelling of the coordinates of two equal strings. -/
def relStrColumn {U T : List Bool} (h : U = T) : Matrix (ListTupC M k × strType q U) (ListTupC M k × strType q T) ℂ :=
  Matrix.of fun p p' => (if p.1 = p'.1 then 1 else 0) * (if cast (congrArg (strType q) h) p.2 = p'.2 then 1 else 0)

theorem stringPass_block_relStrColumn {U T : List Bool} (h : U = T) (a b : T') :
    passageBlock (stringPassColumn M k r U) a b * relStrColumn M k h = relStrColumn M k h * passageBlock (stringPassColumn M k r T) a b := by
  subst h
  have e : relStrColumn M k (rfl : U = U) = 1 := by
    ext p p'
    simp only [relStrColumn, Matrix.of_apply, cast_eq, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]
  rw [e, Matrix.mul_one, Matrix.one_mul]

/-- The concatenation with the empty string on the right. -/
abbrev concNilRColumn (T : List Bool) :
    Matrix (ListTupC M k × strType q (T ++ [])) ((ListTupC M k × strType q T) × (ListTupC M k × strType q [])) ℂ :=
  strConcat (mirrorKindCharts M) (listL k) T []

/-- The selection of the second list, `x ⊗ (y ⊗ ∅) ↦ x` when the list is `y`. -/
def selRColumn (T : List Bool) (y : ListTupC M k) :
    Matrix (ListTupC M k × strType q T) ((ListTupC M k × strType q T) × (ListTupC M k × strType q [])) ℂ :=
  Matrix.of fun p w => (if w.2.1 = y then 1 else 0) * (if p = w.1 then 1 else 0)

theorem concNilR_eq_sumColumn (T : List Bool) :
    concNilRColumn M k T = relStrColumn M k (List.append_nil T) *
      ∑ y, adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier T) (Pi.single y 1) * selRColumn M k T y := by
  ext p w
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, cast (congrArg (strType q) (List.append_nil T)) p.2)]
  · rw [Matrix.sum_apply, Finset.sum_eq_single w.2.1]
    · rw [Matrix.mul_apply, Finset.sum_eq_single w.1]
      · simp only [relStrColumn, selRColumn, Matrix.of_apply, if_true, one_mul, mul_one]
        simp only [concNilRColumn, strConcatTo, Matrix.of_apply, adjRight, Evaluation.Odd.Structure.rightActM,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [strAppendEquiv_nil_fst]
        have hu : (strAppendEquiv T [] (Equiv.cast (congrArg (strType q) (rfl : T ++ [] = T ++ []).symm) p.2)).2 =
            w.2.2 := Subsingleton.elim _ _
        simp only [hu, if_true, mul_one]
        rfl
      · intro p' _ hp'; simp [selRColumn, hp']
      · simp
    · intro y _ hy
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp [selRColumn, Ne.symm hy]
    · simp
  · rintro ⟨g, t⟩ _ h
    simp only [relStrColumn, Matrix.of_apply]
    by_cases h1 : p.1 = g
    · have h2 : ¬ cast (congrArg (strType q) (List.append_nil T)) p.2 = t := fun h2 => h (by rw [← h1, h2])
      simp [h2]
    · simp [h1]
  · simp

theorem selR_commColumn (T : List Bool) (y : ListTupC M k)
    (B : Matrix (ListTupC M k × strType q T) (ListTupC M k × strType q T) ℂ) :
    selRColumn M k T y * (B ⊗ₖ (1 : Matrix (ListTupC M k × strType q []) (ListTupC M k × strType q []) ℂ)) =
      B * selRColumn M k T y := by
  ext p w
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (p, w.2), Finset.sum_eq_single w.1]
  · simp [selRColumn, kroneckerMap_apply, Matrix.one_apply]
  · intro p' _ hp'; simp [selRColumn, hp']
  · simp
  · rintro ⟨w1, w2⟩ _ h
    simp only [selRColumn, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : w2 = w.2
    · have h2 : p ≠ w1 := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

include hfin in
/-- **The junction with the empty string on the right.** -/
theorem stringPass_junction_nil_rightColumn (hk : 0 < k) (T : List Bool) :
    stringPassColumn M k r (T ++ []) * ((1 : Matrix T' T' ℂ) ⊗ₖ
        (strConcat (mirrorKindCharts M) (listL k) T [] *
          (returning (mirrorKindCharts M) (listL k) pR T ⊗ₖ returning (mirrorKindCharts M) (listL k) pR []))) =
      ((strConcat (mirrorKindCharts M) (listL k) T [] *
          (returning (mirrorKindCharts M) (listL k) pR T ⊗ₖ returning (mirrorKindCharts M) (listL k) pR [])) ⊗ₖ
          (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (stringPassColumn M k r T) (stringPassColumn M k r []) := by
  have hon := stringPass_onRangeColumn M k r hfin hk T
  have hact := stringPass_actionsColumn M k r hfin hk T
  change CommutesPass (successiveCarrierPassage (stringPassColumn M k r T) (emptyPassColumn M k r)) (stringPassColumn M k r (T ++ []))
    (concNilRColumn M k T * (returning (mirrorKindCharts M) (listL k) pR T ⊗ₖ returning (mirrorKindCharts M) (listL k) pR []))
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_successiveCarrierPassage]
  simp only [emptyPass_blockColumn, kronecker_ite', kronecker_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hB : passageBlock (stringPassColumn M k r (T ++ [])) a b * concNilRColumn M k T =
      concNilRColumn M k T * (passageBlock (stringPassColumn M k r T) a b ⊗ₖ
        (1 : Matrix (ListTupC M k × strType q []) (ListTupC M k × strType q []) ℂ)) := by
    rw [concNilR_eq_sumColumn, ← Matrix.mul_assoc, stringPass_block_relStrColumn, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_assoc, (hact (Pi.single y 1) a b).2, Matrix.mul_assoc, Matrix.mul_assoc, selR_commColumn]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, returning_empty_idemColumn M k r, (hon.2.2.1 a b).2,
    ← Matrix.mul_assoc, hB, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, (hon.2.2.1 a b).1]

include hfin in
/-- **A junction at the place** (Lemma 15.39, 7g on the other side): on the part of `(S S')^p` cut by `p` at the
junction, the passage of the fine classes of columns through `(S S')^p` is the passage through `S^p` followed by
that through `S'^p`. -/
theorem stringPass_junctionColumn (hk : 0 < k) : StringPassagesJunctionC M k r (stringPassColumn M k r) := by
  intro T U
  dsimp only
  rcases U with _ | ⟨b', S₁⟩
  · exact stringPass_junction_nil_rightColumn M k r hfin hk T
  rcases T.eq_nil_or_concat with hT | ⟨S₀, b, hT⟩
  · subst hT
    exact stringPass_junction_nil_leftColumn M k r hfin hk (b' :: S₁)
  · rw [List.concat_eq_append] at hT
    subst hT
    exact stringPass_junction_consColumn M k r hfin hk S₀ b b' S₁

end Corner

end SymPlGH.Paper.Section15Steps
