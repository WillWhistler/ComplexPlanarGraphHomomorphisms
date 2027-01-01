module

public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15StepsStringsMaps
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsListStar
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsConcatRulesGen
public import SymPlGH.Paper.Section15StepsLiftsJunctionsGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.46, last sentence: the lifts pass the realised units, for charts with either leg

The declarations of `Section15StepsLiftsRealUnitPass` that depend on the charts of the wires, restated for any
charts `K` over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged,
Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  (L : LegPlaceLaws K sort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-! ### Passing under maps -/

/-- The passages respect the identity. -/
theorem anchor_oneGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    anchorRuleGen (K := K) Y T T (1 : Matrix (G × strType q T) (G × strType q T) ℂ) := by
  unfold anchorRuleGen
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **A map that the passages respect carries a map passed unchanged to a map passed unchanged.** -/
theorem passes_of_anchorGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) {T T' : List Bool}
    {f : Matrix (G × strType q T') (G × strType q T) ℂ} {g : Matrix (G × strType q T) G ℂ}
    (hf : anchorRuleGen (K := K) Y T T' f) (hg : LiftPassesUnchangedGen (K := K) Y T g) : LiftPassesUnchangedGen (K := K) Y T' (f * g) := by
  unfold LiftPassesUnchangedGen at hg ⊢
  unfold anchorRuleGen at hf
  rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (f * g) = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    show (f * g) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) = (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hf, Matrix.mul_assoc _ (Y.R T), Matrix.mul_assoc, hg]
  simp only [Matrix.mul_assoc]

/-- **The projection rule carries a map passed unchanged to a map passed unchanged.** -/
theorem passes_of_relRuleGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) {T : List Bool}
    {E : Matrix (G × strType q T) (G × strType q T) ℂ} {g : Matrix (G × strType q T) G ℂ}
    (hE : relRuleGen (K := K) Y T E) (hg : LiftPassesUnchangedGen (K := K) Y T g) : LiftPassesUnchangedGen (K := K) Y T (E * g) :=
  passes_of_anchorGen (K := K) Y hE hg

/-! ### The cup inside a cup -/

include L in
theorem cupInner_eqGen :
    strConcat K sort [true, false] [true] *
        (((1 : Matrix G G ℂ) ⊗ₖ ((legCapVec q)ᴴ : Matrix (strType q [true, false]) (strType q []) ℂ)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        (strConcat K sort [] [true])ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q)) := by
  rw [← strConcat_mapFirst K sort [true] _ (L.legCap'_hom).adjoint, Matrix.mul_assoc,
    strConcatTo_coisometry, Matrix.mul_one]
  rfl

theorem nestedString_eqGen :
    strConcat K sort [false] ([true, false] ++ [true]) *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q)))) *
        (strConcat K sort [false] ([] ++ [true]))ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q)) := by
  rw [← strConcat_mapSecond K sort [false] (cupInner (q := q)), Matrix.mul_assoc,
    strConcatTo_coisometry, Matrix.mul_one]
  rfl

set_option maxHeartbeats 1600000 in
include L in
/-- **The passages respect the inner cup** `1 ⊗ cup' ⊗ 1` (by (L1), the lift passing `cup'`). -/
theorem anchor_nestedStringGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1Gen (K := K) Y)
    (hR0 : liftPassage_empty_statementGen (K := K) Y)
    (hcup' : LiftPassesUnchangedGen (K := K) Y [true, false] (cupMap' (shoreFamily M) sort)) :
    anchorRuleGen (K := K) Y [false, true] [false, true, false, true] ((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) := by
  set c' : Matrix (strType q [true, false]) (strType q []) ℂ := (legCapVec q)ᴴ with hc'
  have hhom : CodeFamily.Carrier.Hom (K.strCarrier []) (K.strCarrier [true, false]) c' :=
    (L.legCap'_hom).adjoint
  have hcupE : cupMap' (shoreFamily M) sort * (emptyIns (M := M) (sort := sort) (q := q))ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ c' := by
    ext ⟨g, ⟨y, z, v⟩⟩ ⟨g', u⟩
    simp only [cupMap', insertVec, legCupVec, emptyIns, hc', Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [legCapVec_conj_apply]
  have a₁ := anchor_of_passesGen (K := K) Y hR0 (cupMap' (shoreFamily M) sort) (fun η => cupMap'_adjLeft sort η) hcup'
  rw [hcupE] at a₁
  have inner := anchor_concatGen (K := K) Y hL1 ((1 : Matrix G G ℂ) ⊗ₖ c')
    (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) a₁ (anchor_oneGen (K := K) Y [true])
    (fun a => adjRight_carrierHom sort _ _ c' hhom _) (fun a => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [cupInner_eqGen (K := K) (L := L)] at inner
  have outer := anchor_concatGen (K := K) Y hL1 (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
    ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) (anchor_oneGen (K := K) Y [false]) inner
    (fun a => by rw [Matrix.one_mul, Matrix.mul_one]) (fun a => adjLeft_kron_comm sort _ _)
  rw [nestedString_eqGen (K := K)] at outer
  exact outer

include L in
/-- **The lift passes the cup inside a cup** (by (L1), the lift passing the two cups of the leg). -/
theorem nestedCup_passedGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1Gen (K := K) Y)
    (hR0 : liftPassage_empty_statementGen (K := K) Y)
    (hcup : LiftPassesUnchangedGen (K := K) Y [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchangedGen (K := K) Y [true, false] (cupMap' (shoreFamily M) sort)) :
    LiftPassesUnchangedGen (K := K) Y realString (nestedCup (shoreFamily M) sort) := by
  have h := passes_of_anchorGen (K := K) Y (anchor_nestedStringGen (K := K) (L := L) Y hL1 hR0 hcup') hcup
  rw [nestedString_cup] at h
  exact h

include L in
/-- **Lemma 15.46, last sentence: the lift passes the realised unit `𝗎_{c'}` unchanged**, for every realisable
central projection `p_{c'}`: the cup inside a cup is passed by (L1), and the actions of `p_{c'}` at the junctions
by Lemma 15.45. -/
theorem realUnit_passedGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1Gen (K := K) Y)
    (hL4 : rule_L4Gen (K := K) Y) (hR0 : liftPassage_empty_statementGen (K := K) Y)
    (hcup : LiftPassesUnchangedGen (K := K) Y [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchangedGen (K := K) Y [true, false] (cupMap' (shoreFamily M) sort))
    (y : G → ℂ) (hy : RealisableCentralProjectionGen (K := K) M sort y) :
    LiftPassesUnchangedGen (K := K) Y realString (realUnit K sort y) := by
  have j₁ : relRuleGen (K := K) Y realString (junctionAt K sort [false] [true, false, true] (T := realString) rfl y) :=
    lift_junctionsGen (K := K) Y hL1 hL4 hR0 y hy [false] [true, false, true]
  have j₃ : relRuleGen (K := K) Y realString (junctionAt K sort [false, true, false] [true] (T := realString) rfl y) :=
    lift_junctionsGen (K := K) Y hL1 hL4 hR0 y hy [false, true, false] [true]
  have j₁₃ : relRuleGen (K := K) Y realString (junctionAt K sort [false] [true, false, true] (T := realString) rfl y *
      junctionAt K sort [false, true, false] [true] (T := realString) rfl y) := by
    unfold relRuleGen at j₁ j₃ ⊢
    rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (junctionAt K sort [false] [true, false, true] (T := realString) rfl y *
        junctionAt K sort [false, true, false] [true] (T := realString) rfl y) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ junctionAt K sort [false] [true, false, true] (T := realString) rfl y) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ junctionAt K sort [false, true, false] [true] (T := realString) rfl y) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, j₁, Matrix.mul_assoc, j₃, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact passes_of_relRuleGen (K := K) Y j₁₃ (nestedCup_passedGen (K := K) (L := L) Y hL1 hR0 hcup hcup')

/-! ### The realised units are maps of bimodules, and their products are passed -/

/-- **The adjoint of the concatenation carries the right action**: `ε^* r_{SS'}(η) = (1 ⊗ r_{S'}(η)) ε^*`. -/
theorem strConcat_adjoint_adjRightGen (S S' : List Bool) (η : G → ℂ) :
    (strConcat K sort S S')ᴴ *
        adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) η =
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier S') η) *
        (strConcat K sort S S')ᴴ := by
  obtain ⟨η', h⟩ := listRight_star (shoreFamily M) sort η
  have h' : (listRight (shoreFamily M) sort η')ᴴ = listRight (shoreFamily M) sort η := by
    rw [← h, conjTranspose_conjTranspose]
  have e := congrArg conjTranspose (strConcat_adjRight K sort S S' η')
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, adjRight_conj_of _ h',
    adjRight_conj_of _ h'] at e
  exact e.symm

/-- **A map of the first string, conjugated by the concatenations, commutes with the right action.** -/
theorem concat_left_adjRightGen {S₁ S₁' S₂ : List Bool} (X : Matrix (G × strType q S₁') (G × strType q S₁) ℂ)
    (η : G → ℂ) :
    strConcat K sort S₁' S₂ * (X ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) *
        (strConcat K sort S₁ S₂)ᴴ *
        adjRight (shoreFamily M) sort (K.strCarrier (S₁ ++ S₂)) η =
      adjRight (shoreFamily M) sort (K.strCarrier (S₁' ++ S₂)) η *
        (strConcat K sort S₁' S₂ * (X ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) *
          (strConcat K sort S₁ S₂)ᴴ) := by
  rw [Matrix.mul_assoc, strConcat_adjoint_adjRightGen (K := K), ← Matrix.mul_assoc, Matrix.mul_assoc _ (X ⊗ₖ _),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    show X ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier S₂) η =
      ((1 : Matrix (G × strType q S₁') (G × strType q S₁') ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier S₂) η) *
        (X ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, strConcat_adjRight]
  simp only [Matrix.mul_assoc]

/-- **A map of the second string that carries the right action, conjugated by the concatenations, commutes with
the right action.** -/
theorem concat_right_adjRightGen {S S₂ S₂' : List Bool} (Yt : Matrix (G × strType q S₂') (G × strType q S₂) ℂ)
    (hY : ∀ η, Yt * adjRight (shoreFamily M) sort (K.strCarrier S₂) η =
      adjRight (shoreFamily M) sort (K.strCarrier S₂') η * Yt) (η : G → ℂ) :
    strConcat K sort S S₂' * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ Yt) *
        (strConcat K sort S S₂)ᴴ *
        adjRight (shoreFamily M) sort (K.strCarrier (S ++ S₂)) η =
      adjRight (shoreFamily M) sort (K.strCarrier (S ++ S₂')) η *
        (strConcat K sort S S₂' * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ Yt) *
          (strConcat K sort S S₂)ᴴ) := by
  rw [Matrix.mul_assoc, strConcat_adjoint_adjRightGen (K := K), ← Matrix.mul_assoc, Matrix.mul_assoc _ (_ ⊗ₖ Yt),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hY, ← Matrix.mul_one (1 : Matrix (G × strType q S) (G × strType q S) ℂ),
    Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, strConcat_adjRight]
  simp only [Matrix.mul_assoc]

/-- **The action of a central element at a junction commutes with the right action.** -/
theorem junctionAction_adjRight_commGen (S S' : List Bool) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) (η : G → ℂ) :
    junctionAction K sort S S' y *
        adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) η =
      adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) η *
        junctionAction K sort S S' y := by
  have hJ := strConcat_junction (K := K) S S' y hy
  have hco := strConcatTo_coisometry (K := K) (sort := sort) S S' (S ++ S') rfl
  calc junctionAction K sort S S' y *
        adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) η
      = junctionAction K sort S S' y *
          (adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) η *
            strConcat K sort S S') * (strConcat K sort S S')ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [hco, Matrix.mul_one]
    _ = strConcat K sort S S' *
          ((adjRight (shoreFamily M) sort (K.strCarrier S) y ⊗ₖ
            (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) *
          ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
            adjRight (shoreFamily M) sort (K.strCarrier S') η)) *
          (strConcat K sort S S')ᴴ := by
        rw [← strConcat_adjRight, ← Matrix.mul_assoc, hJ]
        simp only [Matrix.mul_assoc]
    _ = adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) η *
          (junctionAction K sort S S' y * strConcat K sort S S') *
          (strConcat K sort S S')ᴴ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          show adjRight (shoreFamily M) sort (K.strCarrier S) y ⊗ₖ
              adjRight (shoreFamily M) sort (K.strCarrier S') η =
            ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
              adjRight (shoreFamily M) sort (K.strCarrier S') η) *
              (adjRight (shoreFamily M) sort (K.strCarrier S) y ⊗ₖ
                (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
          ← Matrix.mul_assoc (strConcat K sort S S'), strConcat_adjRight,
          Matrix.mul_assoc _ (strConcat K sort S S'), ← hJ]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [hco, Matrix.mul_one]

include L in
/-- The cup of `Vᵛ V` commutes with the right action. -/
theorem cupMap_listRightGen (η : G → ℂ) :
    cupMap (shoreFamily M) (q := q) sort * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort (K.strCarrier [false, true]) η * cupMap (shoreFamily M) sort := by
  set c : Matrix (strType q [false, true]) (strType q []) ℂ := (legCapVec q)ᴴ with hc
  have hhom : CodeFamily.Carrier.Hom (K.strCarrier []) (K.strCarrier [false, true]) c :=
    (L.legCap_hom).adjoint
  have hcup : cupMap (shoreFamily M) (q := q) sort = ((1 : Matrix G G ℂ) ⊗ₖ c) * emptyIns (M := M) (sort := sort) (q := q) := by
    ext ⟨g, ⟨y, z, v⟩⟩ g'
    simp only [cupMap, insertVec, legCupVec, emptyIns, hc, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Fintype.sum_unique]
    rw [legCapVec_conj_apply]
    by_cases h : g = g' <;> simp [h]
  have hn := nilIns_listRight (K := K) (sort := sort) η
  change emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort η =
    adjRight (shoreFamily M) sort (K.strCarrier []) η * emptyIns (M := M) (sort := sort) (q := q) at hn
  rw [hcup, Matrix.mul_assoc, hn, ← Matrix.mul_assoc, adjRight_carrierHom sort _ _ c hhom η, Matrix.mul_assoc]

include L in
/-- The inner cup `1 ⊗ cup' ⊗ 1` commutes with the right action. -/
theorem nestedString_adjRightGen (η : G → ℂ) :
    (((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) :
        Matrix (G × strType q realString) (G × strType q [false, true]) ℂ) *
        adjRight (shoreFamily M) sort (K.strCarrier [false, true]) η =
      adjRight (shoreFamily M) sort (K.strCarrier realString) η *
        (((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) :
          Matrix (G × strType q realString) (G × strType q [false, true]) ℂ) := by
  have hin : ∀ η, ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) *
      adjRight (shoreFamily M) sort (K.strCarrier ([] ++ [true])) η =
      adjRight (shoreFamily M) sort (K.strCarrier ([true, false] ++ [true])) η *
        ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) := fun η => by
    rw [← cupInner_eqGen (K := K) (L := L)]
    exact concat_left_adjRightGen (K := K) _ η
  have h := concat_right_adjRightGen (K := K) (S := [false]) ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) hin η
  rw [nestedString_eqGen (K := K)] at h
  exact h

include L in
/-- The cup inside a cup commutes with the right action. -/
theorem nestedCup_listRightGen (η : G → ℂ) :
    nestedCup (shoreFamily M) (q := q) sort * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort (K.strCarrier realString) η * nestedCup (shoreFamily M) sort := by
  rw [← nestedString_cup, Matrix.mul_assoc, cupMap_listRightGen (K := K) (L := L), ← Matrix.mul_assoc, nestedString_adjRightGen (K := K) (L := L),
    Matrix.mul_assoc]

include L in
/-- **The realised unit is a map of bimodules**: it commutes with the right action, the place being central. -/
theorem realUnit_listRightGen (y : G → ℂ) (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (η : G → ℂ) :
    realUnit K sort y * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort (K.strCarrier realString) η * realUnit K sort y := by
  have j₁ : junctionAt K sort [false] [true, false, true] (T := realString) rfl y *
      adjRight (shoreFamily M) sort (K.strCarrier realString) η =
      adjRight (shoreFamily M) sort (K.strCarrier realString) η *
        junctionAt K sort [false] [true, false, true] (T := realString) rfl y :=
    junctionAction_adjRight_commGen (K := K) [false] [true, false, true] y hy η
  have j₃ : junctionAt K sort [false, true, false] [true] (T := realString) rfl y *
      adjRight (shoreFamily M) sort (K.strCarrier realString) η =
      adjRight (shoreFamily M) sort (K.strCarrier realString) η *
        junctionAt K sort [false, true, false] [true] (T := realString) rfl y :=
    junctionAction_adjRight_commGen (K := K) [false, true, false] [true] y hy η
  unfold realUnit
  rw [Matrix.mul_assoc, nestedCup_listRightGen (K := K) (L := L), ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (adjRight _ _ _ _), j₃,
    ← Matrix.mul_assoc, j₁]
  simp only [Matrix.mul_assoc]

/-- The product over `𝒩` of two maps out of `𝒩`, as a matrix product. -/
theorem concatMaps_eqGen {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ) (g₂ : Matrix (G × strType q T₂) G ℂ) :
    concatMapsGen (K := K) g₁ g₂ = strConcat K sort T₁ T₂ *
      ((g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c)) *
        Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) := by
  ext a η
  simp only [concatMapsGen, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The product over `𝒩` of two maps out of `𝒩` commutes with the left action**, when the first does. -/
theorem concatMaps_listLeftGen {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ)
    (g₂ : Matrix (G × strType q T₂) G ℂ)
    (hl₁ : ∀ η, g₁ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₁) (η : G → ℂ) :
    concatMapsGen (K := K) g₁ g₂ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * concatMapsGen (K := K) g₁ g₂ := by
  have hι : (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) * listLeft (shoreFamily M) sort η =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0 := by
    ext ⟨g, u⟩ g'
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [concatMaps_eqGen (K := K), Matrix.mul_assoc, Matrix.mul_assoc, hι,
    ← Matrix.mul_assoc (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hl₁, show (adjLeft (shoreFamily M) sort η * g₁) ⊗ₖ
      (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c) =
      (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)) *
        (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, strConcat_adjLeft]
  simp only [Matrix.mul_assoc]

/-- The products of the realised units commute with the left action. -/
theorem realUnitPow_listLeftGen (y : G → ℂ) : ∀ (n : ℕ) (η : G → ℂ),
    realUnitPowGen M K sort y n * listLeft (shoreFamily M) sort η =
      adjLeft (shoreFamily M) sort η * realUnitPowGen M K sort y n
  | 0, η => emptyIns_listLeft η
  | n + 1, η => concatMaps_listLeftGen (K := K) (realUnit K sort y) (realUnitPowGen M K sort y n)
      (fun η => realUnit_adjLeft K sort y η) η

include L in
/-- **Lemma 15.46, last sentence, for the products of the realised units**: a lift whose passages are made letter
by letter (L1), which passes the empty string by the identification and the realised unit `𝗎_{c'}` of a central
projection, passes every product `𝗎_{c'} ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_{c'}` unchanged. -/
theorem realUnitPow_passedGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1Gen (K := K) Y)
    (hR0 : liftPassage_empty_statementGen (K := K) Y) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (h1 : LiftPassesUnchangedGen (K := K) Y realString (realUnit K sort y)) :
    ∀ n : ℕ, LiftPassesUnchangedGen (K := K) Y (realPow n) (realUnitPowGen M K sort y n)
  | 0 => hR0
  | n + 1 => passes_concatGen (K := K) Y hL1 hR0 (realUnit K sort y) (realUnitPowGen M K sort y n)
      (fun η => realUnit_adjLeft K sort y η) (fun η => realUnit_listRightGen (K := K) (L := L) y hy η)
      (realUnitPow_listLeftGen (K := K) y n) h1 (realUnitPow_passedGen Y hL1 hR0 y hy h1 n)

end Shores

end SymPlGH.Paper.Section15Steps
