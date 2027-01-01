module

public import SymPlGH.Paper.Section15StepsStringPassagesProofStep
public import SymPlGH.Paper.Section15StepsStringsTransferIota
public import SymPlGH.Paper.Section15StepsLegCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.38 (7g): the strings of one letter

For one letter `V` or `Vᵛ` the passage of the fine classes of rows through the string returning to the
place `p` is the passage of the corner wire (Lemma 15.33): `V^p = p𝒩 ⊗ Y`, read through the map
`Θ_b = L_p ⊗ U_b` from `𝒩 ⊗ Y` (`U_true = U_m`, `U_false = Ū_m`), passed by `1 ⊗ c` (by `1 ⊗ c̄` for
`Vᵛ`), carried across `Θ_b` (`thetaPass`).

* `strRightUnit`, `hom_strRightUnit`: the identification `Y ⊗ ℂ = Y` is natural for the codes;
  `returnProj_hom`: a natural unitary carries the projection of a string returning to a place.
* `legTheta`, `legTheta_data`: `Θ_b Θ_b^* = l(p) r(p)` on `𝒩 ⊗ b` and `Θ_b^* Θ_b = l(p)`.
* `legPass`: the passage through `b^p`; `legPass_onRange`, `legPass_actions`, `legPass_seed`: it is a
  passage on the range of `l(p) r(p)` commuting with the two actions, with the transparent seed `w̃_b`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A passage whose entries are a magic array of projections is a passage on the whole space.** -/
theorem passageOnRange_one_of_blocks {c : Matrix (X × D) (D × X) ℂ} (hb : CheckerboardBlockProjections c) :
    PassageOnRange (1 : Matrix X X ℂ) c := by
  obtain ⟨u1, u2⟩ := hb.unitary
  refine ⟨?_, ?_, fun a b => ⟨Matrix.mul_one _, Matrix.one_mul _⟩, fun x a b => hb.columnProduct x a b,
    hb.rowSum, hb.columnSum⟩
  · rw [Matrix.one_kronecker_one]; convert u1
  · rw [Matrix.one_kronecker_one]; convert u2

/-- The identification `Y ⊗ ℂ = Y`, as a map `Y → Y ⊗ ℂ`. -/
def strRightUnit (Y : Type) [DecidableEq Y] : Matrix (Y × Unit) Y ℂ :=
  Matrix.of fun p y => if p.1 = y then 1 else 0

theorem strRightUnit_iso : (strRightUnit Y)ᴴ * strRightUnit Y = 1 := by
  ext y y'
  by_cases h : y = y'
  · subst h; simp [strRightUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · simp [strRightUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h, Ne.symm h]

theorem strRightUnit_coiso : strRightUnit Y * (strRightUnit Y)ᴴ = 1 := by
  ext ⟨y, u⟩ ⟨y', u'⟩
  cases u; cases u'
  simp [strRightUnit, Matrix.mul_apply, Matrix.one_apply]

theorem strRightUnit_mulVec (v : Y → ℂ) (y : Y) (u : Unit) : (strRightUnit Y *ᵥ v) (y, u) = v y := by
  simp [strRightUnit, Matrix.mulVec, dotProduct]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The identification `Y ⊗ ℂ = Y` is natural for the codes.** -/
theorem hom_strRightUnit (P : F.Carrier Y) : Carrier.Hom P (P.tensor (Carrier.unitC F)) (strRightUnit Y) := by
  intro s a b
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single a]
  · ext ⟨y, u⟩ y'
    rw [Carrier.unitC_block, if_pos rfl]
    simp [strRightUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · intro h _ h'
    rw [Carrier.unitC_block, if_neg (Ne.symm h'), Matrix.kronecker_zero]
  · simp

end Generic

section Return

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **A natural unitary carries the projection of a string returning to a place.** -/
theorem returnProj_hom (P : F.Carrier Y) (Q : F.Carrier Y') (f : Matrix Y' Y ℂ) (hf : Carrier.Hom P Q f)
    (hco : f * fᴴ = 1) (p : F.Tup sort → ℂ) :
    returnProj F sort Q p = ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) * returnProj F sort P p *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ fᴴ) := by
  have h := adjRight_carrierHom sort P Q f hf p
  have hl : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) * adjLeft F sort p =
      adjLeft F sort p * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [returnProj, returnProj, ← Matrix.mul_assoc, hl, Matrix.mul_assoc (adjLeft F sort p), h,
    Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hco, Matrix.one_kronecker_one,
    Matrix.mul_one]

theorem listLeft_mulVec {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (η ξ : F.Tup sort → ℂ) :
    listLeft F sort η *ᵥ ξ = F.frameProd sort η ξ := by
  funext z
  simp only [listLeft, leftMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
  rw [Finset.sum_comm]

end Return

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- The isometry onto the corner wire on the letter `b`: `U_m` on `V`, `Ū_m` on `Vᵛ`. -/
def legU (b : Bool) : Matrix (Fin q) S ℂ := cond b charts.right.maskedSource (charts.right.maskedSource.map star)

/-- The projection onto the corner wire on the letter `b`: `Z₀` on `V`, `Z₀ᵀ` on `Vᵛ`. -/
def legZ (b : Bool) : Matrix (Fin q) (Fin q) ℂ := cond b (cornerZ charts) (cornerZ charts)ᵀ

/-- The passage through the corner wire on the letter `b`: `c` on `Y`, its mate `c̄` on `Ȳ`. -/
def legC (b : Bool) : Matrix (S × S) (S × S) ℂ := cond b (cornerPass M) (SymPlGH.Paper.StepsDualYB.mate (cornerPass M))

/-- The seed of the corner wire on the letter `b`: `w̃` on `Y`, `w̃̄` on `Ȳ`. -/
def legW (b : Bool) : S → ℂ := cond b (cornerSeed M) (star (cornerSeed M))

include M in
theorem legU_iso (b : Bool) : (legU (charts := charts) b)ᴴ * legU (charts := charts) b = 1 := by
  have h := (maskedSource_laws M).1
  cases b
  · have e : (charts.right.maskedSource.map star)ᴴ * charts.right.maskedSource.map star =
        (charts.right.maskedSourceᴴ * charts.right.maskedSource).map star := by
      ext s t
      simp [Matrix.mul_apply, star_sum, mul_comm]
    change (charts.right.maskedSource.map star)ᴴ * charts.right.maskedSource.map star = 1
    rw [e, h]
    ext s t
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  · exact h

theorem legU_coiso (b : Bool) : legU (charts := charts) b * (legU (charts := charts) b)ᴴ = legZ (charts := charts) b := by
  cases b
  · ext i j
    simp only [legU, legZ, cond_false, cornerZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.transpose_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rfl

include M in
theorem legZ_U (b : Bool) : legZ (charts := charts) b * legU (charts := charts) b = legU (charts := charts) b := by
  rw [← legU_coiso, Matrix.mul_assoc, legU_iso M, Matrix.mul_one]

include M in
/-- **The string of one letter returning to `p`** is `L_p ⊗ Z_b` on `𝒩 ⊗ b` (Lemma 15.33). -/
theorem returnProj_leg (b : Bool) :
    returnProj (OF) (listR k) ((shoreKindCharts M).legCarrier b) (placeOne (OF) (listR k) r charts.right.referenceClass) =
      listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ legZ (charts := charts) b := by
  have h := corner_wire M k r
  cases b
  · exact h.2.2.2.2.1
  · exact h.2.1.1

include M r in
/-- **On the corner wire the right action is the right multiplication of the lists.** -/
theorem adjRight_leg (b : Bool) (η : (OF).Tup (listR k) → ℂ) :
    adjRight (OF) (listR k) ((shoreKindCharts M).legCarrier b) η *
        ((1 : Matrix ((OF).Tup (listR k)) _ ℂ) ⊗ₖ legZ (charts := charts) b) =
      listRight (OF) (listR k) η ⊗ₖ legZ (charts := charts) b := by
  cases b
  · exact (corner_wire M k r).2.2.2.2.2.1 η
  · exact adjRight_corner M k η

include M in
theorem legC_blocks (b : Bool) : CheckerboardBlockProjections (legC M b) := by
  cases b
  · exact (corner_wire M 1 0).2.2.2.2.2.2.1
  · exact (cornerPass_laws M).1

include M in
theorem legW_transparent (b : Bool) : Transparent (legC M b) (legW M b) := by
  cases b
  · exact (corner_wire M 1 0).2.2.2.2.2.2.2
  · exact (cornerPass_laws M).2.2.2.1

include M in
theorem legW_ne (b : Bool) : legW M b ≠ 0 := by
  have h := (cornerPass_laws M).2.2.2.2
  cases b
  · intro e
    apply h
    have e' := congrArg star e
    simpa [legW] using e'
  · exact h

/-! ### The place projection -/

include M in
theorem listLeft_pR :
    listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) = Matrix.diagonal fun z => if z r = charts.right.referenceClass then 1 else 0 :=
  placeOne_listLeft (OF) (listR k) r _ M.flipsR

include M in
theorem listLeft_pR_herm : (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass))ᴴ = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  rw [listLeft_pR M k r, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

include M in
theorem listLeft_pR_idem : listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) * listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  rw [listLeft_pR M k r, Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  split_ifs <;> simp

include M in
theorem pR_central (η : (OF).Tup (listR k) → ℂ) :
    (OF).frameProd (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) η = (OF).frameProd (listR k) η (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  have h := placeOne_central (OF) (listR k) r charts.right.referenceClass M.flipsR
  funext z
  have e := congrFun (congrArg (· *ᵥ η) h) z
  simp only [listLeft, listRight, leftMulM, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply] at e
  simp only [CodeFamily.frameProd]
  calc ∑ x, ∑ y, (OF).frameMul (listR k) z (x, y) * (placeOne (OF) (listR k) r charts.right.referenceClass) x * η y
      = ∑ y, (∑ x, (OF).frameMul (listR k) z (x, y) * (placeOne (OF) (listR k) r charts.right.referenceClass) x) * η y := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ y, (∑ s, (OF).frameMul (listR k) z (y, s) * (placeOne (OF) (listR k) r charts.right.referenceClass) s) * η y := e
    _ = _ := by simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

include M in
theorem pR_idem : (OF).frameProd (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) (placeOne (OF) (listR k) r charts.right.referenceClass) = (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  exact (frameProd_listGamma_placeOne (OF) (listR k) r _ _ M.flipsR).trans (if_pos rfl)

include M in
include M in
theorem listLeft_pR_mulVec : listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *ᵥ (placeOne (OF) (listR k) r charts.right.referenceClass) = (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  exact (listLeft_mulVec (F := OF) (listR k) _ _).trans (pR_idem M k r)

include M in
theorem pR_ne : (placeOne (OF) (listR k) r charts.right.referenceClass) ≠ 0 := by
  intro h
  let z' : (OF).Tup (listR k) := fun _ => charts.right.referenceClass
  have e2 := congrFun (congrFun (listLeft_pR M k r) z') z'
  rw [Matrix.diagonal_apply_eq, if_pos rfl, h] at e2
  simp [listLeft, leftMulM] at e2

/-! ### The map `Θ_b` and the passage through `b^p` -/

/-- **`Θ_b = L_p ⊗ U_b`**, from `𝒩 ⊗ Y` (or `𝒩 ⊗ Ȳ`) onto the string of one letter returning to `p`. -/
def legTheta (b : Bool) : Matrix (ListTup M k × strType q [b]) (ListTup M k × S) ℂ :=
  listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)

/-- **The passage of the fine classes of rows through the string of one letter returning to `p`.** -/
def legPass (b : Bool) : Matrix ((ListTup M k × strType q [b]) × S) (S × (ListTup M k × strType q [b])) ℂ :=
  thetaPass 1 (legTheta M k r b) (listPass (OF) (listR k) (legC M b))

theorem returning_leg (b : Bool) :
    returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b] =
      listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legZ (charts := charts) b * (strRightUnit (Fin q))ᴴ) := by
  have h := returnProj_hom (listR k) ((shoreKindCharts M).legCarrier b)
    (((shoreKindCharts M).legCarrier b).tensor (Carrier.unitC _)) (strRightUnit (Fin q))
    (hom_strRightUnit _) strRightUnit_coiso (placeOne (OF) (listR k) r charts.right.referenceClass)
  change returnProj (OF) (listR k) (((shoreKindCharts M).legCarrier b).tensor (Carrier.unitC _)) (placeOne (OF) (listR k) r charts.right.referenceClass) = _
  rw [h, returnProj_leg M k r, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem legTheta_coiso' (b : Bool) :
    (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) *
        (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b))ᴴ =
      listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legZ (charts := charts) b * (strRightUnit (Fin q))ᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_herm M k r, listLeft_pR_idem M k r,
    conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (strRightUnit (Fin q)), legU_coiso]

theorem legTheta_coiso (b : Bool) :
    legTheta M k r b * (legTheta M k r b)ᴴ = returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b] := by
  rw [returning_leg]
  exact legTheta_coiso' M k r b

theorem legTheta_iso' (b : Bool) :
    (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b))ᴴ *
        (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) =
      adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_herm M k r, listLeft_pR_idem M k r,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (strRightUnit (Fin q))ᴴ, strRightUnit_iso, Matrix.one_mul,
    legU_iso M]

theorem legTheta_iso (b : Bool) :
    (legTheta M k r b)ᴴ * legTheta M k r b = adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) :=
  legTheta_iso' M k r b

theorem legTheta_mul_E' (b : Bool) :
    (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) *
        adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) =
      listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b) := by
  rw [adjLeft, ← mul_kronecker_mul, listLeft_pR_idem M k r, Matrix.mul_one]

theorem legTheta_mul_E (b : Bool) :
    legTheta M k r b * adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) = legTheta M k r b :=
  legTheta_mul_E' M k r b

/-- **The data of the step for one letter**: `Θ_b Θ_b^* = l(p) r(p)`, `Θ_b^* Θ_b = l(p)`. -/
theorem legTheta_data (b : Bool) :
    ThetaData 1 (legTheta M k r b) (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b])
      (adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass)) 1 := by
  have hE : (adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass))ᴴ = adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
    rw [adjLeft, conjTranspose_kronecker, conjTranspose_one, listLeft_pR_herm M k r]
  refine ⟨one_ne_zero, star_one ℂ, by rw [one_smul, legTheta_coiso], by rw [one_smul, legTheta_iso], ?_, ?_, hE,
    ?_, conjTranspose_one, Matrix.mul_one _⟩
  · rw [← legTheta_coiso, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [← legTheta_coiso, Matrix.mul_assoc, ← Matrix.mul_assoc (legTheta M k r b)ᴴ, legTheta_iso,
      ← Matrix.mul_assoc, legTheta_mul_E]
  · rw [adjLeft, ← mul_kronecker_mul, listLeft_pR_idem M k r, Matrix.mul_one]

theorem listPass_legC_onRange (b : Bool) :
    PassageOnRange (1 : Matrix (ListTup M k × S) _ ℂ) (listPass (OF) (listR k) (legC M b)) :=
  passageOnRange_one_of_blocks (listPass_magic _ _ (legC_blocks M b))

theorem listPass_legC_comm (b : Bool) (A : Matrix (ListTup M k) (ListTup M k) ℂ) (a a' : S) :
    passageBlock (listPass (OF) (listR k) (legC M b)) a a' * (A ⊗ₖ (1 : Matrix S S ℂ)) =
      (A ⊗ₖ (1 : Matrix S S ℂ)) * passageBlock (listPass (OF) (listR k) (legC M b)) a a' := by
  rw [passageBlock_listPass, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

theorem listPass_legC_commE (b : Bool) :
    CommutesPass (listPass (OF) (listR k) (legC M b)) (listPass (OF) (listR k) (legC M b))
      (adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass)) :=
  (commutesPass_iff_block _ _ _).2 fun a a' => listPass_legC_comm M k b _ a a'

/-- **The passage through `b^p` is a passage on the range of `l(p) r(p)`.** -/
theorem legPass_onRange (b : Bool) :
    PassageOnRange (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b]) (legPass M k r b) :=
  (legTheta_data M k r b).onRange (listPass_legC_onRange M k b) (listPass_legC_commE M k r b)

/-- **`Θ_b` commutes with the passages.** -/
theorem legPass_commutes (b : Bool) :
    CommutesPass (listPass (OF) (listR k) (legC M b)) (legPass M k r b) (legTheta M k r b) :=
  (legTheta_data M k r b).commutes (listPass_legC_commE M k r b)

/-! ### The two actions -/

theorem legTheta_adjRight' (b : Bool) (η : (OF).Tup (listR k) → ℂ) :
    adjRight (OF) (listR k) (((shoreKindCharts M).legCarrier b).tensor (Carrier.unitC _)) η *
        (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) =
      (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) *
        (listRight (OF) (listR k) η ⊗ₖ (1 : Matrix S S ℂ)) := by
  have hh := adjRight_carrierHom (listR k) ((shoreKindCharts M).legCarrier b)
    (((shoreKindCharts M).legCarrier b).tensor (Carrier.unitC _)) (strRightUnit (Fin q)) (hom_strRightUnit _) η
  have split : listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b) =
      ((1 : Matrix ((OF).Tup (listR k)) _ ℂ) ⊗ₖ strRightUnit (Fin q)) *
        ((1 : Matrix ((OF).Tup (listR k)) _ ℂ) ⊗ₖ legZ (charts := charts) b) *
          (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ legU (charts := charts) b) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc,
      legZ_U M]
  rw [split, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hh, Matrix.mul_assoc _ (adjRight _ _ _ η),
    adjRight_leg M k r]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, legZ_U M]
  rw [listLeft_listRight_comm]

theorem legTheta_adjLeft' (b : Bool) (η : (OF).Tup (listR k) → ℂ) :
    adjLeft (OF) (listR k) η *
        (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) =
      (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (strRightUnit (Fin q) * legU (charts := charts) b)) *
        (listLeft (OF) (listR k) η ⊗ₖ (1 : Matrix S S ℂ)) := by
  rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    placeOne_central (OF) (listR k) r _ M.flipsR, listLeft_listRight_comm]

/-- **The passage through `b^p` commutes with the two actions of the list algebra.** -/
theorem legPass_actions (b : Bool) (η : (OF).Tup (listR k) → ℂ) (a a' : S) :
    passageBlock (legPass M k r b) a a' * adjLeft (OF) (listR k) η =
        adjLeft (OF) (listR k) η * passageBlock (legPass M k r b) a a' ∧
      passageBlock (legPass M k r b) a a' * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier [b]) η =
        adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier [b]) η * passageBlock (legPass M k r b) a a' := by
  have h := legTheta_data M k r b
  have cen := pR_central M k r
  have hgE : ∀ A : Matrix ((OF).Tup (listR k)) ((OF).Tup (listR k)) ℂ,
      A * listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) * A →
      (A ⊗ₖ (1 : Matrix S S ℂ)) * adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) =
        adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) * (A ⊗ₖ (1 : Matrix S S ℂ)) := by
    intro A hA
    rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, hA]
  constructor
  · refine h.actions_of_comm ((legTheta_adjLeft' M k r b η).symm)
      ((returning_comm (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b] cen η).1.symm) (hgE _ ?_)
      (fun x y => listPass_legC_comm M k b _ x y) a a'
    rw [placeOne_central (OF) (listR k) r _ M.flipsR, listLeft_listRight_comm]
  · refine h.actions_of_comm ((legTheta_adjRight' M k r b η).symm)
      ((returning_comm (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b] cen η).2.symm) (hgE _ ?_)
      (fun x y => listPass_legC_comm M k b _ x y) a a'
    exact (listLeft_listRight_comm _ _ _ _).symm

/-! ### The seed -/

theorem legSeed_eq (b : Bool) :
    stringSeed M k r [b] = legTheta M k r b *ᵥ tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (legW M b) := by
  have e : legTheta M k r b *ᵥ tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (legW M b) =
      tensorVec (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *ᵥ (placeOne (OF) (listR k) r charts.right.referenceClass)) ((strRightUnit (Fin q) * legU (charts := charts) b) *ᵥ legW M b) :=
    kronecker_mulVec_tensorVec' _ _ _ _
  rw [e, listLeft_pR_mulVec M k r]
  funext ⟨z, y, u⟩
  simp only [stringSeed, strSeed, Evaluation.Frames.tensorVec, mul_one]
  congr 1
  rw [← Matrix.mulVec_mulVec]
  erw [strRightUnit_mulVec]
  cases b
  · simp [legU, legW, legSeed, Matrix.mulVec, dotProduct, star_sum]
  · rfl

theorem legW_tensor_E (b : Bool) :
    adjLeft (Y := S) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *ᵥ tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (legW M b) = tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (legW M b) := by
  rw [adjLeft, kronecker_mulVec_tensorVec', listLeft_pR_mulVec M k r, Matrix.one_mulVec]

theorem legW_tensor_transparent (b : Bool) :
    Transparent (listPass (OF) (listR k) (legC M b)) (tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (legW M b)) := by
  intro a a'
  rw [passageBlock_listPass, kronecker_mulVec_tensorVec', Matrix.one_mulVec, legW_transparent M b a a']
  split_ifs
  · rfl
  · funext x; simp [Evaluation.Frames.tensorVec]

/-- **The seed `w̃_b = p ⊗ w̃` (`p ⊗ w̃̄`)**: it lies in `b^p`, is not zero, and is transparent. -/
theorem legPass_seed (b : Bool) :
    returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [b] *ᵥ stringSeed M k r [b] = stringSeed M k r [b] ∧
      stringSeed M k r [b] ≠ 0 ∧ Transparent (legPass M k r b) (stringSeed M k r [b]) := by
  have h := legTheta_data M k r b
  have hv := legW_tensor_E M k r b
  rw [legSeed_eq]
  refine ⟨?_, ?_, h.transparent hv (legW_tensor_transparent M k r b)⟩
  · rw [← legTheta_coiso, Matrix.mulVec_mulVec, Matrix.mul_assoc, legTheta_iso, legTheta_mul_E]
  · intro h0
    have e := congrArg (fun v => (legTheta M k r b)ᴴ *ᵥ v) h0
    simp only [Matrix.mulVec_mulVec, legTheta_iso, hv, Matrix.mulVec_zero] at e
    have hp := pR_ne M k r
    have hw := legW_ne M b
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hp
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hw
    have := congrFun e (z, s)
    simp only [Evaluation.Frames.tensorVec, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact hz h1
    · exact hs h1

end Corner

end SymPlGH.Paper.Section15Steps
