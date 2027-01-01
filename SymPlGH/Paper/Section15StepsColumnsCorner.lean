module

public import SymPlGH.Paper.Section15StepsColumnsEdgeCharts
public import SymPlGH.Paper.Section15StepsStringsCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.33 (7b) on the other side: the corner wire of the mirror leg

The two sides exchanged (Lemma 15.39, the paragraph on the fine classes of columns): the lists are those of the coarse
classes of rows (`listL k`, all `k` numbers of the left kind), `p = γ_𝔩(e_{rsup})` the projection at a number `𝔩`, the
leg is `V_(R,-1)` and the corner wire `Y' ⊆ V_(R,-1)` is the range of the conjugate masked source `Ū'_m` of the left
chart, with the projection `Z' = Ū'_m Ū'_m^*`. The fine classes of columns pass `Y'` by the corner passage of the
mirror shore `c' = cornerPassR`, with the transparent seed `f_L`.

* `cornerProjR_block`: the entry of the passage of `C_L` through `V_(R,-1)` at `(rsup, rsup)` is `Z'`, and every entry
  fixes or kills `Z'` from either side;
* `returnProj_cornerR`: `V_(R,-1)^p = p𝒩 ⊗ Y'`, `l(p) r(p) = L_p ⊗ Z'`;
* `cornerYR_block`: the coarse classes of rows pass `Y'` by the exchange;
* `cornerPassR_laws`: `c'` is a unitary with a magic array of projections, and `f_L` is transparent and not zero;
* `corner_wireR`: **Lemma 15.33 on the other side**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The sorts of a list of the coarse classes of rows alone**, `k` numbers of the left kind. -/
abbrev listL (k : ℕ) : Fin k → Bool := fun _ => false

section Conj

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- **The entrywise conjugate of a passage with a magic array of projections has one.** -/
theorem checkerboard_map_star {c : Matrix (X × D) (D × X) ℂ} (h : CheckerboardBlockProjections c) :
    CheckerboardBlockProjections (c.map star) := by
  have e : ∀ a b, passageBlock (c.map star) a b = (passageBlock c a b).map star := fun _ _ => rfl
  refine ⟨fun a x => ?_, fun a x z => ?_, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · rw [e]
    change ((passageBlock c a x).map star)ᴴ = (passageBlock c a x).map star
    rw [← starMap_conjTranspose, (h.hermitian a x).eq]
  · simp only [e]
    rw [← starMap_mul, h.rowProduct a x z]
    split_ifs <;> simp
  · simp only [e]
    rw [← starMap_mul, h.columnProduct x a b]
    split_ifs <;> simp
  · ext i j
    have h1 := congrFun (congrFun (h.rowSum a) i) j
    simp only [e, Matrix.sum_apply, Matrix.map_apply] at h1 ⊢
    rw [← star_sum, h1]
    simp [Matrix.one_apply, apply_ite (star : ℂ → ℂ)]
  · ext i j
    have h1 := congrFun (congrFun (h.columnSum x) i) j
    simp only [e, Matrix.sum_apply, Matrix.map_apply] at h1 ⊢
    rw [← star_sum, h1]
    simp [Matrix.one_apply, apply_ite (star : ℂ → ℂ)]

end Conj

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- The conjugate masked source `Ū'_m` of the left chart, the isometry onto the corner wire of the mirror leg. -/
abbrev cornerUR (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (Fin q) pair.leftSupport ℂ :=
  charts.left.maskedSource.map star

/-- The projection `Z' = Ū'_m Ū'_m^*` onto the corner wire of the mirror leg. -/
abbrev cornerZR (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (Fin q) (Fin q) ℂ :=
  cornerUR charts * (cornerUR charts)ᴴ

include M in
theorem cornerUR_iso : (cornerUR charts)ᴴ * cornerUR charts = 1 :=
  conjMap_isometry _ (charts.left.maskedSource_isometry M.hadamard.transpose)

include M in
/-- **The entries of the passage of `C_L` through `V_(R,-1)` at the corner**: the entry at `(rsup, rsup)` is `Z'`, and
every entry fixes or kills `Z'` from either side; `Z'` is a projection. -/
theorem cornerProjR_block :
    passageBlock (M.R1.pass false) charts.left.referenceClass charts.left.referenceClass = cornerZR charts ∧
      cornerZR charts * cornerZR charts = cornerZR charts ∧ (cornerZR charts)ᴴ = cornerZR charts ∧
      (∀ a b, passageBlock (M.R1.pass false) a b * cornerZR charts = if a = b then cornerZR charts else 0) ∧
      (∀ a b, cornerZR charts * passageBlock (M.R1.pass false) a b = if a = b then cornerZR charts else 0) := by
  have := M.nonemptyT
  have iso := cornerUR_iso M
  have hB : ∀ a b : Fin (Fintype.card (Fin q) / pair.leftSupport.card), passageBlock (M.R1.pass false) a b =
      (passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)
        charts.left.chargedPassage) b a)ᵀ := by
    intro a b
    rw [M.R1_falseBlock a b, ← transportCodePassage_block]
  have key1 : ∀ a b : Fin (Fintype.card (Fin q) / pair.leftSupport.card),
      passageBlock (M.R1.pass false) a b * cornerZR charts = if a = b then cornerZR charts else 0 := by
    intro a b
    rw [hB a b, cornerZR, M.cornerT_conj, ← Matrix.transpose_mul, (M.transportedT_comm b a).2]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have key2 : ∀ a b : Fin (Fintype.card (Fin q) / pair.leftSupport.card),
      cornerZR charts * passageBlock (M.R1.pass false) a b = if a = b then cornerZR charts else 0 := by
    intro a b
    rw [hB a b, cornerZR, M.cornerT_conj, ← Matrix.transpose_mul, (M.transportedT_comm b a).1]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨M.R1_pointBlock, ?_, ?_, fun a b => key1 a b, fun a b => key2 a b⟩
  · calc cornerZR charts * cornerZR charts
        = cornerUR charts * ((cornerUR charts)ᴴ * cornerUR charts) * (cornerUR charts)ᴴ := by
          simp only [cornerZR, Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.mul_one]
  · rw [cornerZR, conjTranspose_mul, conjTranspose_conjTranspose]

include M in
/-- **`V_(R,-1)^p = p𝒩 ⊗ Y'`**: with lists of `C_L` adjoined, the projection of the string of one mirror letter
returning to `p = γ_𝔩(e_{rsup})` is `l(p) r(p) = L_p ⊗ Z'`. -/
theorem returnProj_cornerR (k : ℕ) (r : Fin k) :
    returnProj (OF) (listL k) M.R1 (placeOne (OF) (listL k) r charts.left.referenceClass) =
      listLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) ⊗ₖ cornerZR charts := by
  obtain ⟨hpt, -, hZh, -, -⟩ := cornerProjR_block M
  rw [returnProj_place (listL k) M.R1 r charts.left.referenceClass M.flipsL]
  congr 1
  exact (congrArg conjTranspose hpt).trans hZh

include M in
/-- **On `𝒩 ⊗ Y'` the two actions are the two multiplications of the first factor.** -/
theorem actions_cornerR (k : ℕ) (η : (OF).Tup (listL k) → ℂ) :
    adjRight (OF) (listL k) M.R1 η * ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ cornerZR charts) =
        listRight (OF) (listL k) η ⊗ₖ cornerZR charts ∧
      adjLeft (OF) (listL k) η * ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ cornerZR charts) =
        listLeft (OF) (listL k) η ⊗ₖ cornerZR charts := by
  obtain ⟨-, -, hZh, -, hleft⟩ := cornerProjR_block M
  exact ⟨adjRight_flip (listL k) M.R1 _ hZh (fun i a b => hleft a b) η,
    by rw [adjLeft, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]⟩

include M in
/-- **The coarse classes of rows pass the corner wire of the mirror leg by the exchange.** -/
theorem cornerYR_block (a b : (OF).X false) :
    passageBlock (M.rightCorner.Y.pass false) a b = if a = b then 1 else 0 := by
  obtain ⟨-, -, -, hright, -⟩ := cornerProjR_block M
  have iso := cornerUR_iso M
  have hZU : cornerZR charts * cornerUR charts = cornerUR charts := by
    rw [cornerZR, Matrix.mul_assoc, iso, Matrix.mul_one]
  change (cornerUR charts)ᴴ * passageBlock (M.R1.pass false) a b * cornerUR charts = _
  rw [Matrix.mul_assoc, ← hZU, ← Matrix.mul_assoc (passageBlock _ a b), hright]
  split_ifs
  · rw [hZU, iso]
  · simp

/-- **The corner passage of the mirror shore**, in the coordinates `T` of `Y'`. -/
abbrev cornerPassC (M : pair.ShoreMatrices C finite charts) :
    Matrix (pair.leftSupport × pair.leftSupport) (pair.leftSupport × pair.leftSupport) ℂ :=
  M.cornerPassR

/-- **The seed of the corner wire of the mirror leg**, in the coordinates `T` of `Y'`: the left field `f_L`. -/
abbrev cornerSeedR (M : pair.ShoreMatrices C finite charts) : pair.leftSupport → ℂ := M.fieldRefL

include M in
/-- **The corner passage of the mirror shore is a passage**: its entries form a magic array of projections, it is
unitary, and the seed `f_L` is transparent for it and not zero. -/
theorem cornerPassR_laws :
    CheckerboardBlockProjections (cornerPassC M) ∧
      (cornerPassC M)ᴴ * cornerPassC M = 1 ∧ cornerPassC M * (cornerPassC M)ᴴ = 1 ∧
      Transparent (cornerPassC M) (cornerSeedR M) ∧ cornerSeedR M ≠ 0 := by
  have := M.nonemptyT
  have unit : ∀ t, star ((star M.fieldRefL) t) * (star M.fieldRefL) t = 1 := by
    intro t
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]
    exact M.fieldRefL_unit t
  have blocks := charts.leftForm.chargedFineCrossing_blocks (star M.fieldRefL) unit
  have tr := (charts.leftForm.chargedFineCrossing_units (star M.fieldRefL) unit).1
  refine ⟨checkerboard_map_star blocks, M.rightCorner.cm_iso, M.rightCorner.cm_coiso, ?_, fun h0 => ?_⟩
  · have h := Transparent.map_star tr
    rwa [star_star] at h
  · obtain ⟨t⟩ := (inferInstance : Nonempty pair.leftSupport)
    have := M.fieldRefL_unit t
    rw [show M.fieldRefL = 0 from h0] at this
    simp at this

include M in
/-- **The dual corner**: the entries of the passage of `C_L` through `V_(R,1)` fix or kill `Z'ᵀ` from either side, and
the entry at `(rsup, rsup)` is `Z'ᵀ`. -/
theorem cornerProjR_block_dual :
    passageBlock (M.Rv.pass false) charts.left.referenceClass charts.left.referenceClass = (cornerZR charts)ᵀ ∧
      ((cornerZR charts)ᵀ)ᴴ = (cornerZR charts)ᵀ ∧
      (∀ a b, (cornerZR charts)ᵀ * passageBlock (M.Rv.pass false) a b = if a = b then (cornerZR charts)ᵀ else 0) := by
  obtain ⟨hpt, -, hZh, hright, -⟩ := cornerProjR_block M
  have mate : ∀ a c, passageBlock (M.Rv.pass false) a c = (passageBlock (M.R1.pass false) c a)ᵀ := by
    intro a c
    rw [mirror_legMate M false, SymPlGH.Paper.StepsDualYB.passageBlock_mate]
    ext i j
    have hh := congrFun (congrFun ((M.R1.magic false).hermitian c a).eq i) j
    rw [Matrix.conjTranspose_apply] at hh
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    rw [← hh, star_star]
  refine ⟨(mate _ _).trans (congrArg transpose hpt), ?_, fun a b => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have := congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => A j i) hZh
    simpa [Matrix.conjTranspose_apply] using this
  · rw [mate, ← Matrix.transpose_mul, hright b a]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

/-- **Lemma 15.33 (7b) on the other side, the corner wire of the mirror leg.** With lists of the coarse classes of
rows adjoined and `p = γ_𝔩(e_{rsup})`:
(1) `Y'`, the range of the isometry `Ū'_m`, has the projection `Z' = Ū'_m Ū'_m^*`;
(2) `V_(R,-1)^p = p𝒩 ⊗ Y'`: `l(p) r(p) = L_p ⊗ Z'`, and on `𝒩 ⊗ Y'` the two actions of `𝒩` are the two
multiplications of the first factor;
(3) the coarse classes of rows pass `Y'` by the exchange, and the fine classes of columns pass `Y'` by the passage
`c'` (`cornerPassR`), a unitary with a magic array of projections, so that they pass `𝒩 ⊗ Y'` by `1 ⊗ c'` commuting
with both actions and with `l(p) r(p) = L_p ⊗ 1`;
(4) the seed `f_L` is transparent for `c'` and not zero, and the mirror seed is `a Ū'_m f_L`;
(5) likewise `V_(R,1)^p = p𝒩 ⊗ Ȳ'`, with `l(p) r(p) = L_p ⊗ Z'ᵀ`, the right action the multiplication of the first
factor, passed by the mate `c̄'` with the transparent conjugate seed. -/
theorem corner_wireR (k : ℕ) (r : Fin k) :
    let p := placeOne (OF) (listL k) r charts.left.referenceClass
    -- (1) the corner wire `Y'`
    ((cornerUR charts)ᴴ * cornerUR charts = 1 ∧ cornerZR charts * cornerZR charts = cornerZR charts ∧
      (cornerZR charts)ᴴ = cornerZR charts) ∧
    -- (2) `V_(R,-1)^p = p𝒩 ⊗ Y'`, and the two actions there
    (returnProj (OF) (listL k) M.R1 p = listLeft (OF) (listL k) p ⊗ₖ cornerZR charts ∧
      ∀ η, adjRight (OF) (listL k) M.R1 η * ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ cornerZR charts) =
          listRight (OF) (listL k) η ⊗ₖ cornerZR charts ∧
        adjLeft (OF) (listL k) η * ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ cornerZR charts) =
          listLeft (OF) (listL k) η ⊗ₖ cornerZR charts) ∧
    -- (3) the passages through `Y'`
    ((∀ a b : (OF).X false, passageBlock (M.rightCorner.Y.pass false) a b = if a = b then 1 else 0) ∧
      CheckerboardBlockProjections (cornerPassC M) ∧
      (cornerPassC M)ᴴ * cornerPassC M = 1 ∧ cornerPassC M * (cornerPassC M)ᴴ = 1 ∧
      returnProj (OF) (listL k) M.rightCorner.Y p = listLeft (OF) (listL k) p ⊗ₖ (1 : Matrix pair.leftSupport _ ℂ) ∧
      ∀ (a b : pair.leftSupport) η,
        passageBlock (listPass (OF) (listL k) (cornerPassC M)) a b * adjLeft (OF) (listL k) η =
            adjLeft (OF) (listL k) η * passageBlock (listPass (OF) (listL k) (cornerPassC M)) a b ∧
          passageBlock (listPass (OF) (listL k) (cornerPassC M)) a b * adjRight (OF) (listL k) M.rightCorner.Y η =
            adjRight (OF) (listL k) M.rightCorner.Y η * passageBlock (listPass (OF) (listL k) (cornerPassC M)) a b) ∧
    -- (4) the seed
    (Transparent (cornerPassC M) (cornerSeedR M) ∧ cornerSeedR M ≠ 0 ∧
      ∃ a : ℂ, M.wR = a • (cornerUR charts * Matrix.of fun t (_ : Unit) => cornerSeedR M t)) ∧
    -- (5) the dual corner wire
    (returnProj (OF) (listL k) M.Rv p = listLeft (OF) (listL k) p ⊗ₖ (cornerZR charts)ᵀ ∧
      (∀ η, adjRight (OF) (listL k) M.Rv η * ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ (cornerZR charts)ᵀ) =
        listRight (OF) (listL k) η ⊗ₖ (cornerZR charts)ᵀ) ∧
      CheckerboardBlockProjections (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)) ∧
      Transparent (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)) (star (cornerSeedR M))) := by
  intro p
  obtain ⟨-, hidem, hZh, -, -⟩ := cornerProjR_block M
  obtain ⟨hptv, hZhv, hleftv⟩ := cornerProjR_block_dual M
  obtain ⟨hmagic, hu1, hu2, htrans, hne⟩ := cornerPassR_laws M
  have commY : ∀ i (x y : (OF).X (listL k i)) (a b : pair.leftSupport),
      passageBlock (M.rightCorner.Y.pass (listL k i)) x y * passageBlock (cornerPassC M) a b =
        passageBlock (cornerPassC M) a b * passageBlock (M.rightCorner.Y.pass (listL k i)) x y := by
    intro i x y a b
    change passageBlock (M.rightCorner.Y.pass false) x y * _ = _ * passageBlock (M.rightCorner.Y.pass false) x y
    rw [cornerYR_block M]
    split_ifs <;> simp
  refine ⟨⟨cornerUR_iso M, hidem, hZh⟩, ⟨returnProj_cornerR M k r, fun η => actions_cornerR M k η⟩,
    ⟨cornerYR_block M, hmagic, hu1, hu2, ?_,
      fun a b η => listPass_comm_of_blocks (listL k) M.rightCorner.Y hmagic commY a b η⟩,
    ⟨htrans, hne, ?_⟩, ⟨?_, fun η => adjRight_flip (listL k) M.Rv _ hZhv (fun i a b => hleftv a b) η, ?_, ?_⟩⟩
  · rw [returnProj_place (listL k) M.rightCorner.Y r _ M.flipsL]
    congr 1
    refine (congrArg conjTranspose (cornerYR_block M charts.left.referenceClass charts.left.referenceClass)).trans ?_
    split_ifs with h
    · exact conjTranspose_one
    · exact absurd rfl h
  · obtain ⟨a, ha⟩ := M.seedT_masked
    refine ⟨star a, ?_⟩
    rw [← M.seedT_map_star, ha]
    ext x u
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Matrix.mul_apply, star_sum,
      Matrix.of_apply, star_star]
  · rw [returnProj_place (listL k) M.Rv r _ M.flipsL]
    congr 1
    exact (congrArg conjTranspose hptv).trans hZhv
  · exact (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (SymPlGH.Paper.StepsDualYB.mate_isPassage
      ((SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (cornerPassC M)).2
        ⟨hmagic.hermitian, hmagic.idempotent, hmagic.rowSum, hmagic.columnSum⟩)))
  · exact htrans.star_mate

end Corner

end SymPlGH.Paper.Section15Steps
