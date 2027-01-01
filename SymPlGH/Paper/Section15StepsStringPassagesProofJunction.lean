module

public import SymPlGH.Paper.Section15StepsStringPassagesProofHost
public import SymPlGH.Paper.Section15StepsStringPassagesProofGluing
public import SymPlGH.Paper.Section15StepsLiftsEmpty

/-!
# Section 15.11, Lemma 15.38 (7g): a junction at the place

For strings `S` and `S'` the passage through `(S S')^p` is, on the part `S^p ⊗_𝒩 S'^p` cut by `p` at the
junction (the image of the concatenation `ε (R_S ⊗ R_{S'})`), the passage through `S^p` followed by that
through `S'^p`. For nonempty strings the inclusion is `x ⊗ x' ↦ Θ_{S,S'} (x ⊗ w̃_𝒥 ⊗ x')`, and `w̃_𝒥` is
transparent; when one of the strings is empty the concatenation is an action of `𝒩`, which commutes with the
passages.

* `transferInsert_eq_vecIns`, `transferInsert_commutes`: inserting `w̃_𝒥` commutes with the passages;
* `stringPass_junction_cons`: the junction of two nonempty strings;
* `strConcat_nil_left_apply`, `strConcat_nil_left_comm`, `stringPass_junction_nil_left`: `S` empty;
* `strConcat_nil_right_apply`, `stringPass_junction_nil_right`: `S'` empty;
* `stringPass_junction`: the junction clause of Lemma 15.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Casts

theorem cast_prod_mk {X A B : Type} (e : A = B) (h : (X × A) = (X × B)) (x : X) (a : A) :
    cast h (x, a) = (x, cast e a) := by
  subst e; rfl

theorem strAppendEquiv_nil_fst {q : ℕ} : ∀ (T : List Bool) (y : strType q (T ++ [])),
    (strAppendEquiv T [] y).1 = cast (congrArg (strType q) (List.append_nil T)) y
  | [], _ => rfl
  | b :: T, y => by
    obtain ⟨y1, y'⟩ := y
    change (y1, (strAppendEquiv T [] y').1) = _
    rw [strAppendEquiv_nil_fst T y']
    exact (cast_prod_mk (X := Fin q) (congrArg (strType q) (List.append_nil T)) _ y1 y').symm

end Casts

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-! ### Two nonempty strings -/

theorem transferInsert_eq_vecIns (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    transferInsert M k r S₀ b b' S₁ =
      vecInsR (X := ListTup M k × strType q (S₀ ++ [b])) (transferSeed M k r) ⊗ₖ
        (1 : Matrix (ListTup M k × strType q (b' :: S₁)) (ListTup M k × strType q (b' :: S₁)) ℂ) := by
  ext ⟨⟨x, j⟩, y⟩ ⟨x', y'⟩
  simp only [transferInsert, vecInsR, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]

/-- **Inserting `w̃_𝒥` commutes with the passages.** -/
theorem transferInsert_commutes (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)
    (cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ)
    (cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ) :
    CommutesPass (successiveCarrierPassage cX cY)
      (successiveCarrierPassage (successiveCarrierPassage cX (transferPass M k r)) cY)
      (transferInsert M k r S₀ b b' S₁) := by
  rw [transferInsert_eq_vecIns]
  exact (commutesPass_vecInsR (transferSeed_transparent M k r)).passKron CommutesPass.passOne

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r)))

include hfin in
/-- **The junction of two nonempty strings.** -/
theorem stringPass_junction_cons (hk : 0 < k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    stringPass M k r ((S₀ ++ [b]) ++ (b' :: S₁)) * ((1 : Matrix S S ℂ) ⊗ₖ
        (strConcat (shoreKindCharts M) (listR k) (S₀ ++ [b]) (b' :: S₁) *
          (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) ⊗ₖ
            returning (shoreKindCharts M) (listR k) pR (b' :: S₁)))) =
      ((strConcat (shoreKindCharts M) (listR k) (S₀ ++ [b]) (b' :: S₁) *
          (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) ⊗ₖ
            returning (shoreKindCharts M) (listR k) pR (b' :: S₁))) ⊗ₖ (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (stringPass M k r (S₀ ++ [b])) (stringPass M k r (b' :: S₁)) := by
  have hg := stringPass_gluing M k r hfin hk S₀ b b' S₁
  have hI := transferInsert_commutes M k r S₀ b b' S₁ (stringPass M k r (S₀ ++ [b])) (stringPass M k r (b' :: S₁))
  unfold CommutesPass at hI
  rw [← gluing_transferInsert, ← oneKron_mul_oneKron, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hI,
    ← Matrix.mul_assoc, kronOne_mul_kronOne]

/-! ### The empty string -/

theorem emptyPass_block (a b : S) :
    passageBlock (emptyPass M k r) a b =
      if a = b then returning (shoreKindCharts M) (listR k) pR [] else 0 := by
  rw [emptyPass]
  erw [passageBlock_thetaPass, emptyLetterPass_block M k a b]
  rw [inv_one, one_smul]
  split_ifs
  · change returning (shoreKindCharts M) (listR k) pR [] *
        (1 : Matrix (ListTup M k × strType q []) (ListTup M k × strType q []) ℂ) *
        (returning (shoreKindCharts M) (listR k) pR [])ᴴ = _
    rw [Matrix.mul_one, returning_empty_herm M k r, returning_empty_idem M k r]
  · change returning (shoreKindCharts M) (listR k) pR [] *
        (0 : Matrix (ListTup M k × strType q []) (ListTup M k × strType q []) ℂ) *
        (returning (shoreKindCharts M) (listR k) pR [])ᴴ = _
    rw [Matrix.mul_zero, Matrix.zero_mul]

/-- The concatenation with the empty string on the left, in the coordinates of `T'`. -/
abbrev concNilL (T' : List Bool) :
    Matrix (ListTup M k × strType q T') ((ListTup M k × strType q []) × (ListTup M k × strType q T')) ℂ :=
  strConcat (shoreKindCharts M) (listR k) [] T'

theorem concNilL_apply (T' : List Bool) (p : ListTup M k × strType q T')
    (w : (ListTup M k × strType q []) × (ListTup M k × strType q T')) :
    concNilL M k T' p w = (OF).frameMul (listR k) p.1 (w.1.1, w.2.1) * (if p.2 = w.2.2 then 1 else 0) := by
  simp only [concNilL, strConcatTo, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single w.2.1]
  · have h := framePassage_unitC_apply (F := OF) (sort := listR k) () () w.2.1 w.2.1
    change (OF).frameMul (listR k) p.1 (w.1.1, w.2.1) *
        star ((OF).framePassage (CodeFamily.Carrier.unitC (OF)) (listR k) ((), w.2.1) (w.2.1, ())) *
          (if p.2 = w.2.2 then 1 else 0) = _
    rw [h, if_pos rfl, star_one, mul_one]
  · intro z _ hz
    have h := framePassage_unitC_apply (F := OF) (sort := listR k) () () w.2.1 z
    change (OF).frameMul (listR k) p.1 (w.1.1, z) *
        star ((OF).framePassage (CodeFamily.Carrier.unitC (OF)) (listR k) ((), w.2.1) (z, ())) *
          (if p.2 = w.2.2 then 1 else 0) = 0
    rw [h, if_neg (Ne.symm hz), star_zero, mul_zero, zero_mul]
  · simp

/-- The selection of the first list, `(x ⊗ ∅) ⊗ y ↦ y` when the list is `x`. -/
def selL (T' : List Bool) (x : ListTup M k) :
    Matrix (ListTup M k × strType q T') ((ListTup M k × strType q []) × (ListTup M k × strType q T')) ℂ :=
  Matrix.of fun p w => (if w.1.1 = x then 1 else 0) * (if p = w.2 then 1 else 0)

theorem concNilL_eq_sum (T' : List Bool) :
    concNilL M k T' = ∑ x, adjLeft (Y := strType q T') (OF) (listR k) (Pi.single x 1) * selL M k T' x := by
  ext p w
  rw [concNilL_apply, Matrix.sum_apply, Finset.sum_eq_single w.1.1]
  · rw [Matrix.mul_apply, Finset.sum_eq_single w.2]
    · simp only [selL, Matrix.of_apply, if_true, mul_one, adjLeft, kroneckerMap_apply, listLeft, leftMulM,
        Pi.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single w.1.1]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro p' _ hp'; simp [selL, hp']
    · simp
  · intro x _ hx
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p' _ => ?_
    simp [selL, Ne.symm hx]
  · simp

theorem selL_comm (T' : List Bool) (x : ListTup M k)
    (B : Matrix (ListTup M k × strType q T') (ListTup M k × strType q T') ℂ) :
    selL M k T' x * ((1 : Matrix (ListTup M k × strType q []) (ListTup M k × strType q []) ℂ) ⊗ₖ B) =
      B * selL M k T' x := by
  ext p w
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (w.1, p), Finset.sum_eq_single w.2]
  · simp [selL, kroneckerMap_apply, Matrix.one_apply]
  · intro p' _ hp'; simp [selL, hp']
  · simp
  · rintro ⟨w1, w2⟩ _ h
    simp only [selL, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : w1 = w.1
    · have h2 : p ≠ w2 := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

/-- **Beside the empty string the concatenation is the left action**, which commutes with every map commuting
with the left actions. -/
theorem concNilL_comm (T' : List Bool)
    (B : Matrix (ListTup M k × strType q T') (ListTup M k × strType q T') ℂ)
    (hB : ∀ η, B * adjLeft (OF) (listR k) η = adjLeft (OF) (listR k) η * B) :
    concNilL M k T' * ((1 : Matrix (ListTup M k × strType q []) (ListTup M k × strType q []) ℂ) ⊗ₖ B) =
      B * concNilL M k T' := by
  rw [concNilL_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_assoc, selL_comm, ← Matrix.mul_assoc, ← hB, Matrix.mul_assoc]

include hfin in
/-- **The junction with the empty string on the left.** -/
theorem stringPass_junction_nil_left (hk : 0 < k) (T' : List Bool) :
    stringPass M k r ([] ++ T') * ((1 : Matrix S S ℂ) ⊗ₖ
        (strConcat (shoreKindCharts M) (listR k) [] T' *
          (returning (shoreKindCharts M) (listR k) pR [] ⊗ₖ returning (shoreKindCharts M) (listR k) pR T'))) =
      ((strConcat (shoreKindCharts M) (listR k) [] T' *
          (returning (shoreKindCharts M) (listR k) pR [] ⊗ₖ returning (shoreKindCharts M) (listR k) pR T')) ⊗ₖ
          (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (stringPass M k r []) (stringPass M k r T') := by
  have hon := stringPass_onRange M k r hfin hk T'
  have hact := stringPass_actions M k r hfin hk T'
  change CommutesPass (successiveCarrierPassage (emptyPass M k r) (stringPass M k r T')) (stringPass M k r T')
    (concNilL M k T' * (returning (shoreKindCharts M) (listR k) pR [] ⊗ₖ returning (shoreKindCharts M) (listR k) pR T'))
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_successiveCarrierPassage]
  simp only [emptyPass_block, ite_kronecker', zero_kronecker, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, returning_empty_idem M k r, (hon.2.2.1 a b).2,
    ← Matrix.mul_assoc, ← concNilL_comm M k T' _ (fun η => (hact η a b).1), Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, (hon.2.2.1 a b).1]

/-! ### The empty string on the right -/

/-- The relabelling of the coordinates of two equal strings. -/
def relStr {U T : List Bool} (h : U = T) : Matrix (ListTup M k × strType q U) (ListTup M k × strType q T) ℂ :=
  Matrix.of fun p p' => (if p.1 = p'.1 then 1 else 0) * (if cast (congrArg (strType q) h) p.2 = p'.2 then 1 else 0)

theorem stringPass_block_relStr {U T : List Bool} (h : U = T) (a b : S) :
    passageBlock (stringPass M k r U) a b * relStr M k h = relStr M k h * passageBlock (stringPass M k r T) a b := by
  subst h
  have e : relStr M k (rfl : U = U) = 1 := by
    ext p p'
    simp only [relStr, Matrix.of_apply, cast_eq, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]
  rw [e, Matrix.mul_one, Matrix.one_mul]

/-- The concatenation with the empty string on the right. -/
abbrev concNilR (T : List Bool) :
    Matrix (ListTup M k × strType q (T ++ [])) ((ListTup M k × strType q T) × (ListTup M k × strType q [])) ℂ :=
  strConcat (shoreKindCharts M) (listR k) T []

/-- The selection of the second list, `x ⊗ (y ⊗ ∅) ↦ x` when the list is `y`. -/
def selR (T : List Bool) (y : ListTup M k) :
    Matrix (ListTup M k × strType q T) ((ListTup M k × strType q T) × (ListTup M k × strType q [])) ℂ :=
  Matrix.of fun p w => (if w.2.1 = y then 1 else 0) * (if p = w.1 then 1 else 0)

theorem concNilR_eq_sum (T : List Bool) :
    concNilR M k T = relStr M k (List.append_nil T) *
      ∑ y, adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier T) (Pi.single y 1) * selR M k T y := by
  ext p w
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, cast (congrArg (strType q) (List.append_nil T)) p.2)]
  · rw [Matrix.sum_apply, Finset.sum_eq_single w.2.1]
    · rw [Matrix.mul_apply, Finset.sum_eq_single w.1]
      · simp only [relStr, selR, Matrix.of_apply, if_true, one_mul, mul_one]
        simp only [concNilR, strConcatTo, Matrix.of_apply, adjRight, Evaluation.Odd.Structure.rightActM,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [strAppendEquiv_nil_fst]
        have hu : (strAppendEquiv T [] (Equiv.cast (congrArg (strType q) (rfl : T ++ [] = T ++ []).symm) p.2)).2 =
            w.2.2 := Subsingleton.elim _ _
        simp only [hu, if_true, mul_one]
        rfl
      · intro p' _ hp'; simp [selR, hp']
      · simp
    · intro y _ hy
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp [selR, Ne.symm hy]
    · simp
  · rintro ⟨g, t⟩ _ h
    simp only [relStr, Matrix.of_apply]
    by_cases h1 : p.1 = g
    · have h2 : ¬ cast (congrArg (strType q) (List.append_nil T)) p.2 = t := fun h2 => h (by rw [← h1, h2])
      simp [h2]
    · simp [h1]
  · simp

theorem selR_comm (T : List Bool) (y : ListTup M k)
    (B : Matrix (ListTup M k × strType q T) (ListTup M k × strType q T) ℂ) :
    selR M k T y * (B ⊗ₖ (1 : Matrix (ListTup M k × strType q []) (ListTup M k × strType q []) ℂ)) =
      B * selR M k T y := by
  ext p w
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (p, w.2), Finset.sum_eq_single w.1]
  · simp [selR, kroneckerMap_apply, Matrix.one_apply]
  · intro p' _ hp'; simp [selR, hp']
  · simp
  · rintro ⟨w1, w2⟩ _ h
    simp only [selR, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : w2 = w.2
    · have h2 : p ≠ w1 := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

include hfin in
/-- **The junction with the empty string on the right.** -/
theorem stringPass_junction_nil_right (hk : 0 < k) (T : List Bool) :
    stringPass M k r (T ++ []) * ((1 : Matrix S S ℂ) ⊗ₖ
        (strConcat (shoreKindCharts M) (listR k) T [] *
          (returning (shoreKindCharts M) (listR k) pR T ⊗ₖ returning (shoreKindCharts M) (listR k) pR []))) =
      ((strConcat (shoreKindCharts M) (listR k) T [] *
          (returning (shoreKindCharts M) (listR k) pR T ⊗ₖ returning (shoreKindCharts M) (listR k) pR [])) ⊗ₖ
          (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (stringPass M k r T) (stringPass M k r []) := by
  have hon := stringPass_onRange M k r hfin hk T
  have hact := stringPass_actions M k r hfin hk T
  change CommutesPass (successiveCarrierPassage (stringPass M k r T) (emptyPass M k r)) (stringPass M k r (T ++ []))
    (concNilR M k T * (returning (shoreKindCharts M) (listR k) pR T ⊗ₖ returning (shoreKindCharts M) (listR k) pR []))
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_successiveCarrierPassage]
  simp only [emptyPass_block, kronecker_ite', kronecker_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hB : passageBlock (stringPass M k r (T ++ [])) a b * concNilR M k T =
      concNilR M k T * (passageBlock (stringPass M k r T) a b ⊗ₖ
        (1 : Matrix (ListTup M k × strType q []) (ListTup M k × strType q []) ℂ)) := by
    rw [concNilR_eq_sum, ← Matrix.mul_assoc, stringPass_block_relStr, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_assoc, (hact (Pi.single y 1) a b).2, Matrix.mul_assoc, Matrix.mul_assoc, selR_comm]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, returning_empty_idem M k r, (hon.2.2.1 a b).2,
    ← Matrix.mul_assoc, hB, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, (hon.2.2.1 a b).1]

include hfin in
/-- **A junction at the place** (Lemma 15.38, 7g): on the part of `(S S')^p` cut by `p` at the junction, the
passage through `(S S')^p` is the passage through `S^p` followed by that through `S'^p`. -/
theorem stringPass_junction (hk : 0 < k) : StringPassagesJunction M k r (stringPass M k r) := by
  intro T T'
  dsimp only
  rcases T' with _ | ⟨b', S₁⟩
  · exact stringPass_junction_nil_right M k r hfin hk T
  rcases T.eq_nil_or_concat with hT | ⟨S₀, b, hT⟩
  · subst hT
    exact stringPass_junction_nil_left M k r hfin hk (b' :: S₁)
  · rw [List.concat_eq_append] at hT
    subst hT
    exact stringPass_junction_cons M k r hfin hk S₀ b b' S₁

end Corner

end SymPlGH.Paper.Section15Steps
