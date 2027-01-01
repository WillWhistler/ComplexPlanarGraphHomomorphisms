module

public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15StepsStringsMaps
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsListStar
public import SymPlGH.Paper.Section15StepsLiftsLetterString

/-!
# Section 15.11, Lemma 15.46, last sentence: the lifts pass the realised units and their products

The realised unit `𝗎_c = r₁(p_c) r₃(p_c) (1 ⊗ cup' ⊗ 1) cup` is a cup inside a cup, cut by the place at the
first and the third junction. A lift whose passages are made letter by letter (L1), with the projection rule
(L4), that passes the cups of the leg (Lemma 15.45, (15.cuppass)) and the empty string by the identification,
passes the cup inside a cup (the inner cup inserted by (L1)) and the actions of a realisable central projection
at the junctions (Lemma 15.45): so it passes `𝗎_c` unchanged (`realUnit_passed`). The realised unit is a map of
bimodules, and a lift that passes it passes the products `𝗎_c ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_c` of every length, by (L1)
(`realUnitPow_passed`).

* `anchor_one`, `passes_of_anchor`, `passes_of_relRule`.
* `cupInner`, `nestedString`, `anchor_nestedString`, `nestedString_cup`, `nestedCup_passed`, `realUnit_passed`.
* `strConcat_adjoint_adjRight`, `concat_left_adjRight`, `concat_right_adjRight`, `junctionAction_adjRight_comm`,
  `realUnit_listRight`, `concatMaps_listLeft`, `realUnitPow_listLeft`, `realUnitPow_passed`.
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
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-! ### Passing under maps -/

/-- The passages respect the identity. -/
theorem anchor_one (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    anchorRule Y T T (1 : Matrix (G × strType q T) (G × strType q T) ℂ) := by
  unfold anchorRule
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **A map that the passages respect carries a map passed unchanged to a map passed unchanged.** -/
theorem passes_of_anchor (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {T T' : List Bool}
    {f : Matrix (G × strType q T') (G × strType q T) ℂ} {g : Matrix (G × strType q T) G ℂ}
    (hf : anchorRule Y T T' f) (hg : LiftPassesUnchanged Y T g) : LiftPassesUnchanged Y T' (f * g) := by
  unfold LiftPassesUnchanged at hg ⊢
  unfold anchorRule at hf
  rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (f * g) = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    show (f * g) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) = (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hf, Matrix.mul_assoc _ (Y.R T), Matrix.mul_assoc, hg]
  simp only [Matrix.mul_assoc]

/-- **The projection rule carries a map passed unchanged to a map passed unchanged.** -/
theorem passes_of_relRule (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {T : List Bool}
    {E : Matrix (G × strType q T) (G × strType q T) ℂ} {g : Matrix (G × strType q T) G ℂ}
    (hE : relRule Y T E) (hg : LiftPassesUnchanged Y T g) : LiftPassesUnchanged Y T (E * g) :=
  passes_of_anchor Y hE hg

/-! ### The cup inside a cup -/

theorem one_strSingle_apply (w w' : Fin q) (v v' : strType q []) :
    (1 : Matrix (Fin q × strType q []) (Fin q × strType q []) ℂ) (w, v) (w', v') = if w = w' then 1 else 0 := by
  rw [Matrix.one_apply]
  by_cases h : w = w'
  · subst h; rw [Subsingleton.elim v v', if_pos rfl, if_pos rfl]
  · rw [if_neg (fun e => h (congrArg Prod.fst e)), if_neg h]

theorem legCapVec_conj_apply {b₁ b₂ : Bool} (y z : Fin q) (v u : strType q []) :
    ((legCapVec q)ᴴ : Matrix (strType q [b₁, b₂]) (strType q []) ℂ) (y, z, v) u = if y = z then 1 else 0 := by
  show star (if y = z then (1 : ℂ) else 0) = _
  split_ifs <;> simp

/-- The inner cup `cup' ⊗ 1 : V → V Vᵛ V`, `t ↦ ∑ₓ eₓ ⊗ ēₓ ⊗ t`. -/
def cupInner : Matrix (strType q ([true, false] ++ [true])) (strType q ([] ++ [true])) ℂ :=
  appendLeftMap (q := q) [true] ((legCapVec q)ᴴ : Matrix (strType q [true, false]) (strType q []) ℂ)

/-- **The cup inside**: `1 ⊗ cup' ⊗ 1 : Vᵛ V → Vᵛ V Vᵛ V`. -/
def nestedString :
    Matrix (strType q ([false] ++ ([true, false] ++ [true]))) (strType q ([false] ++ ([] ++ [true]))) ℂ :=
  appendRightMap (q := q) [false] (cupInner (q := q))

theorem cupInner_eq :
    strConcat (shoreKindCharts M) sort [true, false] [true] *
        (((1 : Matrix G G ℂ) ⊗ₖ ((legCapVec q)ᴴ : Matrix (strType q [true, false]) (strType q []) ℂ)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        (strConcat (shoreKindCharts M) sort [] [true])ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q)) := by
  rw [← strConcat_mapFirst (shoreKindCharts M) sort [true] _ (legCap'_hom M).adjoint, Matrix.mul_assoc,
    strConcatTo_coisometry, Matrix.mul_one]
  rfl

theorem nestedString_eq :
    strConcat (shoreKindCharts M) sort [false] ([true, false] ++ [true]) *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q)))) *
        (strConcat (shoreKindCharts M) sort [false] ([] ++ [true]))ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q)) := by
  rw [← strConcat_mapSecond (shoreKindCharts M) sort [false] (cupInner (q := q)), Matrix.mul_assoc,
    strConcatTo_coisometry, Matrix.mul_one]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The passages respect the inner cup** `1 ⊗ cup' ⊗ 1` (by (L1), the lift passing `cup'`). -/
theorem anchor_nestedString (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hR0 : liftPassage_empty_statement Y)
    (hcup' : LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort)) :
    anchorRule Y [false, true] [false, true, false, true] ((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) := by
  set c' : Matrix (strType q [true, false]) (strType q []) ℂ := (legCapVec q)ᴴ with hc'
  have hhom : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).strCarrier [true, false]) c' :=
    (legCap'_hom M).adjoint
  have hcupE : cupMap' (shoreFamily M) sort * (emptyIns (M := M) (sort := sort) (q := q))ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ c' := by
    ext ⟨g, ⟨y, z, v⟩⟩ ⟨g', u⟩
    simp only [cupMap', insertVec, legCupVec, emptyIns, hc', Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [legCapVec_conj_apply]
  have a₁ := anchor_of_passes Y hR0 (cupMap' (shoreFamily M) sort) (fun η => cupMap'_adjLeft sort η) hcup'
  rw [hcupE] at a₁
  have inner := anchor_concat Y hL1 ((1 : Matrix G G ℂ) ⊗ₖ c')
    (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) a₁ (anchor_one Y [true])
    (fun a => adjRight_carrierHom sort _ _ c' hhom _) (fun a => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [cupInner_eq] at inner
  have outer := anchor_concat Y hL1 (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
    ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) (anchor_one Y [false]) inner
    (fun a => by rw [Matrix.one_mul, Matrix.mul_one]) (fun a => adjLeft_kron_comm sort _ _)
  rw [nestedString_eq] at outer
  exact outer

theorem nestedString_apply (x y z w : Fin q) (u : strType q []) (a b : Fin q) (u' : strType q []) :
    nestedString (q := q) (x, y, z, w, u) (a, b, u') =
      (if x = a then 1 else 0) * ((if y = z then 1 else 0) * (if w = b then 1 else 0)) := by
  change ((1 : Matrix (Fin q × strType q []) (Fin q × strType q []) ℂ) ⊗ₖ cupInner (q := q)) ((x, u), (y, z, w, u))
    ((a, u'), (b, u')) = _
  rw [Matrix.kroneckerMap_apply]
  change _ * (((legCapVec q)ᴴ : Matrix (strType q [true, false]) (strType q []) ℂ) ⊗ₖ
    (1 : Matrix (Fin q × strType q []) (Fin q × strType q []) ℂ)) ((y, z, u), (w, u)) (u', (b, u')) = _
  rw [Matrix.kroneckerMap_apply, legCapVec_conj_apply, one_strSingle_apply, one_strSingle_apply]

/-- `1 ⊗ f` carries an insertion to the insertion of the image. -/
theorem one_kron_mul_insertVec {Yt Zt : Type} [Fintype Yt] [DecidableEq Yt] [Fintype Zt] [DecidableEq Zt]
    (f : Matrix Zt Yt ℂ) (v : Yt → ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ f) * insertVec (shoreFamily M) sort v = insertVec (shoreFamily M) sort (f *ᵥ v) := by
  ext ⟨g, z⟩ g'
  simp only [insertVec, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : g = g' <;> simp [h]

/-- `1 ⊗ cup' ⊗ 1` carries the cup of `Vᵛ V` to the cup inside a cup. -/
theorem nestedString_cup :
    ((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) * cupMap (shoreFamily M) sort =
      nestedCup (shoreFamily M) sort := by
  unfold cupMap nestedCup
  rw [one_kron_mul_insertVec]
  congr 1
  funext t
  obtain ⟨x, y, z, w, u⟩ := t
  simp only [Matrix.mulVec, dotProduct]
  change ∑ s : Fin q × (Fin q × strType q []), nestedString (q := q) (x, y, z, w, u) s *
    legCupVec (q := q) [false, true] rfl s = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (show nestedString (q := q) (x, y, z, w, u) (a, b, default) * legCupVec (q := q) [false, true] rfl (a, b, default) =
      (if x = a then (1 : ℂ) else 0) * ((if y = z then 1 else 0) * (if w = b then 1 else 0)) *
        (if a = b then 1 else 0) by erw [nestedString_apply]; rfl)) ?_
  change _ = if x = w ∧ y = z then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_const_zero]
  by_cases h1 : x = w <;> by_cases h2 : y = z <;> simp [h1, h2]

/-- **The lift passes the cup inside a cup** (by (L1), the lift passing the two cups of the leg). -/
theorem nestedCup_passed (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hR0 : liftPassage_empty_statement Y)
    (hcup : LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort)) :
    LiftPassesUnchanged Y realString (nestedCup (shoreFamily M) sort) := by
  have h := passes_of_anchor Y (anchor_nestedString Y hL1 hR0 hcup') hcup
  rw [nestedString_cup] at h
  exact h

/-- **Lemma 15.46, last sentence: the lift passes the realised unit `𝗎_{c'}` unchanged**, for every realisable
central projection `p_{c'}`: the cup inside a cup is passed by (L1), and the actions of `p_{c'}` at the junctions
by Lemma 15.45. -/
theorem realUnit_passed (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hL4 : rule_L4 Y) (hR0 : liftPassage_empty_statement Y)
    (hcup : LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort))
    (y : G → ℂ) (hy : RealisableCentralProjection M sort y) :
    LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y) := by
  have j₁ : relRule Y realString (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y) :=
    lift_junctions Y hL1 hL4 hR0 y hy [false] [true, false, true]
  have j₃ : relRule Y realString (junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) :=
    lift_junctions Y hL1 hL4 hR0 y hy [false, true, false] [true]
  have j₁₃ : relRule Y realString (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
      junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) := by
    unfold relRule at j₁ j₃ ⊢
    rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
        junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, j₁, Matrix.mul_assoc, j₃, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact passes_of_relRule Y j₁₃ (nestedCup_passed Y hL1 hR0 hcup hcup')

/-! ### The realised units are maps of bimodules, and their products are passed -/

/-- The adjoint of the right action, through the adjoint in the list algebra. -/
theorem adjRight_conj_of {Yt : Type} [Fintype Yt] [DecidableEq Yt] (Pc : (shoreFamily M).Carrier Yt)
    {η η' : G → ℂ} (h : (listRight (shoreFamily M) sort η)ᴴ = listRight (shoreFamily M) sort η') :
    (adjRight (shoreFamily M) sort Pc η)ᴴ = adjRight (shoreFamily M) sort Pc η' := by
  rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

/-- **The adjoint of the concatenation carries the right action**: `ε^* r_{SS'}(η) = (1 ⊗ r_{S'}(η)) ε^*`. -/
theorem strConcat_adjoint_adjRight (S S' : List Bool) (η : G → ℂ) :
    (strConcat (shoreKindCharts M) sort S S')ᴴ *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) η =
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S') η) *
        (strConcat (shoreKindCharts M) sort S S')ᴴ := by
  obtain ⟨η', h⟩ := listRight_star (shoreFamily M) sort η
  have h' : (listRight (shoreFamily M) sort η')ᴴ = listRight (shoreFamily M) sort η := by
    rw [← h, conjTranspose_conjTranspose]
  have e := congrArg conjTranspose (strConcat_adjRight (shoreKindCharts M) sort S S' η')
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, adjRight_conj_of _ h',
    adjRight_conj_of _ h'] at e
  exact e.symm

/-- **A map of the first string, conjugated by the concatenations, commutes with the right action.** -/
theorem concat_left_adjRight {S₁ S₁' S₂ : List Bool} (X : Matrix (G × strType q S₁') (G × strType q S₁) ℂ)
    (η : G → ℂ) :
    strConcat (shoreKindCharts M) sort S₁' S₂ * (X ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) *
        (strConcat (shoreKindCharts M) sort S₁ S₂)ᴴ *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S₁ ++ S₂)) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S₁' ++ S₂)) η *
        (strConcat (shoreKindCharts M) sort S₁' S₂ * (X ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) *
          (strConcat (shoreKindCharts M) sort S₁ S₂)ᴴ) := by
  rw [Matrix.mul_assoc, strConcat_adjoint_adjRight, ← Matrix.mul_assoc, Matrix.mul_assoc _ (X ⊗ₖ _),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    show X ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S₂) η =
      ((1 : Matrix (G × strType q S₁') (G × strType q S₁') ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S₂) η) *
        (X ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, strConcat_adjRight]
  simp only [Matrix.mul_assoc]

/-- **A map of the second string that carries the right action, conjugated by the concatenations, commutes with
the right action.** -/
theorem concat_right_adjRight {S S₂ S₂' : List Bool} (Yt : Matrix (G × strType q S₂') (G × strType q S₂) ℂ)
    (hY : ∀ η, Yt * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S₂) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S₂') η * Yt) (η : G → ℂ) :
    strConcat (shoreKindCharts M) sort S S₂' * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ Yt) *
        (strConcat (shoreKindCharts M) sort S S₂)ᴴ *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S₂)) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S₂')) η *
        (strConcat (shoreKindCharts M) sort S S₂' * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ Yt) *
          (strConcat (shoreKindCharts M) sort S S₂)ᴴ) := by
  rw [Matrix.mul_assoc, strConcat_adjoint_adjRight, ← Matrix.mul_assoc, Matrix.mul_assoc _ (_ ⊗ₖ Yt),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hY, ← Matrix.mul_one (1 : Matrix (G × strType q S) (G × strType q S) ℂ),
    Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, strConcat_adjRight]
  simp only [Matrix.mul_assoc]

/-- **The action of a central element at a junction commutes with the right action.** -/
theorem junctionAction_adjRight_comm (S S' : List Bool) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) (η : G → ℂ) :
    junctionAction (shoreKindCharts M) sort S S' y *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) η *
        junctionAction (shoreKindCharts M) sort S S' y := by
  have hJ := strConcat_junction (K := shoreKindCharts M) S S' y hy
  have hco := strConcatTo_coisometry (K := shoreKindCharts M) (sort := sort) S S' (S ++ S') rfl
  calc junctionAction (shoreKindCharts M) sort S S' y *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) η
      = junctionAction (shoreKindCharts M) sort S S' y *
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) η *
            strConcat (shoreKindCharts M) sort S S') * (strConcat (shoreKindCharts M) sort S S')ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [hco, Matrix.mul_one]
    _ = strConcat (shoreKindCharts M) sort S S' *
          ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) y ⊗ₖ
            (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) *
          ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
            adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S') η)) *
          (strConcat (shoreKindCharts M) sort S S')ᴴ := by
        rw [← strConcat_adjRight, ← Matrix.mul_assoc, hJ]
        simp only [Matrix.mul_assoc]
    _ = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) η *
          (junctionAction (shoreKindCharts M) sort S S' y * strConcat (shoreKindCharts M) sort S S') *
          (strConcat (shoreKindCharts M) sort S S')ᴴ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          show adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) y ⊗ₖ
              adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S') η =
            ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
              adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S') η) *
              (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) y ⊗ₖ
                (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
          ← Matrix.mul_assoc (strConcat (shoreKindCharts M) sort S S'), strConcat_adjRight,
          Matrix.mul_assoc _ (strConcat (shoreKindCharts M) sort S S'), ← hJ]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [hco, Matrix.mul_one]

/-- The cup of `Vᵛ V` commutes with the right action. -/
theorem cupMap_listRight (η : G → ℂ) :
    cupMap (shoreFamily M) (q := q) sort * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false, true]) η * cupMap (shoreFamily M) sort := by
  set c : Matrix (strType q [false, true]) (strType q []) ℂ := (legCapVec q)ᴴ with hc
  have hhom : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).strCarrier [false, true]) c :=
    (legCap_hom M).adjoint
  have hcup : cupMap (shoreFamily M) (q := q) sort = ((1 : Matrix G G ℂ) ⊗ₖ c) * emptyIns (M := M) (sort := sort) (q := q) := by
    ext ⟨g, ⟨y, z, v⟩⟩ g'
    simp only [cupMap, insertVec, legCupVec, emptyIns, hc, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Fintype.sum_unique]
    rw [legCapVec_conj_apply]
    by_cases h : g = g' <;> simp [h]
  have hn := nilIns_listRight (K := shoreKindCharts M) (sort := sort) η
  change emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort η =
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η * emptyIns (M := M) (sort := sort) (q := q) at hn
  rw [hcup, Matrix.mul_assoc, hn, ← Matrix.mul_assoc, adjRight_carrierHom sort _ _ c hhom η, Matrix.mul_assoc]

/-- The inner cup `1 ⊗ cup' ⊗ 1` commutes with the right action. -/
theorem nestedString_adjRight (η : G → ℂ) :
    (((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) :
        Matrix (G × strType q realString) (G × strType q [false, true]) ℂ) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false, true]) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η *
        (((1 : Matrix G G ℂ) ⊗ₖ (nestedString (q := q))) :
          Matrix (G × strType q realString) (G × strType q [false, true]) ℂ) := by
  have hin : ∀ η, ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) *
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier ([] ++ [true])) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier ([true, false] ++ [true])) η *
        ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) := fun η => by
    rw [← cupInner_eq]
    exact concat_left_adjRight _ η
  have h := concat_right_adjRight (S := [false]) ((1 : Matrix G G ℂ) ⊗ₖ (cupInner (q := q))) hin η
  rw [nestedString_eq] at h
  exact h

/-- The cup inside a cup commutes with the right action. -/
theorem nestedCup_listRight (η : G → ℂ) :
    nestedCup (shoreFamily M) (q := q) sort * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η * nestedCup (shoreFamily M) sort := by
  rw [← nestedString_cup, Matrix.mul_assoc, cupMap_listRight, ← Matrix.mul_assoc, nestedString_adjRight,
    Matrix.mul_assoc]

/-- **The realised unit is a map of bimodules**: it commutes with the right action, the place being central. -/
theorem realUnit_listRight (y : G → ℂ) (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (η : G → ℂ) :
    realUnit (shoreKindCharts M) sort y * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η * realUnit (shoreKindCharts M) sort y := by
  have j₁ : junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η *
        junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y :=
    junctionAction_adjRight_comm [false] [true, false, true] y hy η
  have j₃ : junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y *
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier realString) η *
        junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y :=
    junctionAction_adjRight_comm [false, true, false] [true] y hy η
  unfold realUnit
  rw [Matrix.mul_assoc, nestedCup_listRight, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (adjRight _ _ _ _), j₃,
    ← Matrix.mul_assoc, j₁]
  simp only [Matrix.mul_assoc]

/-- The product over `𝒩` of two maps out of `𝒩`, as a matrix product. -/
theorem concatMaps_eq {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ) (g₂ : Matrix (G × strType q T₂) G ℂ) :
    concatMaps g₁ g₂ = strConcat (shoreKindCharts M) sort T₁ T₂ *
      ((g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c)) *
        Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) := by
  ext a η
  simp only [concatMaps, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The product over `𝒩` of two maps out of `𝒩` commutes with the left action**, when the first does. -/
theorem concatMaps_listLeft {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ)
    (g₂ : Matrix (G × strType q T₂) G ℂ)
    (hl₁ : ∀ η, g₁ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₁) (η : G → ℂ) :
    concatMaps g₁ g₂ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * concatMaps g₁ g₂ := by
  have hι : (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) * listLeft (shoreFamily M) sort η =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0 := by
    ext ⟨g, u⟩ g'
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [concatMaps_eq, Matrix.mul_assoc, Matrix.mul_assoc, hι,
    ← Matrix.mul_assoc (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hl₁, show (adjLeft (shoreFamily M) sort η * g₁) ⊗ₖ
      (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c) =
      (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)) *
        (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => (g₂ *ᵥ (shoreFamily M).frameUnit sort) c)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, strConcat_adjLeft]
  simp only [Matrix.mul_assoc]

/-- The products of the realised units commute with the left action. -/
theorem realUnitPow_listLeft (y : G → ℂ) : ∀ (n : ℕ) (η : G → ℂ),
    realUnitPow M sort y n * listLeft (shoreFamily M) sort η =
      adjLeft (shoreFamily M) sort η * realUnitPow M sort y n
  | 0, η => emptyIns_listLeft η
  | n + 1, η => concatMaps_listLeft (realUnit (shoreKindCharts M) sort y) (realUnitPow M sort y n)
      (fun η => realUnit_adjLeft (shoreKindCharts M) sort y η) η

/-- **Lemma 15.46, last sentence, for the products of the realised units**: a lift whose passages are made letter
by letter (L1), which passes the empty string by the identification and the realised unit `𝗎_{c'}` of a central
projection, passes every product `𝗎_{c'} ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_{c'}` unchanged. -/
theorem realUnitPow_passed (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hR0 : liftPassage_empty_statement Y) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (h1 : LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y)) :
    ∀ n : ℕ, LiftPassesUnchanged Y (realPow n) (realUnitPow M sort y n)
  | 0 => hR0
  | n + 1 => passes_concat Y hL1 hR0 (realUnit (shoreKindCharts M) sort y) (realUnitPow M sort y n)
      (fun η => realUnit_adjLeft (shoreKindCharts M) sort y η) (fun η => realUnit_listRight y hy η)
      (realUnitPow_listLeft y n) h1 (realUnitPow_passed Y hL1 hR0 y hy h1 n)

end Shores

end SymPlGH.Paper.Section15Steps
