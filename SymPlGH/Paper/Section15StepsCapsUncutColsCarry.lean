module

public import SymPlGH.Paper.Section15StepsCapsUncutColsStrip
public import SymPlGH.Paper.Section15StepsRangeLemmaOnRange
public import SymPlGH.Paper.Section15StepsBothSidesColumnsContraction
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnCut

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of columns: from the mirror strings to the strings

The uncut cap of a leg is kept by the edge, `F_{S S'} cap = cap F_{S (b, !b) S'}` (the cap of `V` and `Vᵛ` is
invariant under `U ⊗ Ū`), and by the diagonal blocks `B_L` of the coarse classes of rows (it is a map of carriers). So
the statement for the passages of the fine classes of columns through the mirror strings at one number of rows, carried
by the edge to `colCut` and across `Θ_T = B_L J^*`, is the statement for the passages `u'_T` of the strings without
lists.

* `edgeStr_append_apply`, `edgeLeg_star`, `legCap_edgeStr`, `edgeStr_capStr`: the edge keeps the uncut cap;
* `commutesPass_carryPass`, `commutesPass_theta_one`: carrying a map that commutes with the passages;
* `Corner.stripUncut_of_mirror`: the statement on the strings from that on the mirror strings at one number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X₁ X₂ Y₁ Y₂ : Type} [Fintype D] [DecidableEq D] [Fintype X₁] [DecidableEq X₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **A map commuting with two passages, carried along isometries.** -/
theorem commutesPass_carryPass {c₁ : Matrix (X₁ × D) (D × X₁) ℂ} {c₂ : Matrix (X₂ × D) (D × X₂) ℂ}
    {f : Matrix X₂ X₁ ℂ} {E₁ : Matrix Y₁ X₁ ℂ} {E₂ : Matrix Y₂ X₂ ℂ} (i₁ : E₁ᴴ * E₁ = 1) (i₂ : E₂ᴴ * E₂ = 1)
    (h : CommutesPass c₁ c₂ f) : CommutesPass (carryPass E₁ c₁) (carryPass E₂ c₂) (E₂ * f * E₁ᴴ) := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  rw [passageBlock_carryPass, passageBlock_carryPass]
  calc E₂ * passageBlock c₂ a b * E₂ᴴ * (E₂ * f * E₁ᴴ) = E₂ * (passageBlock c₂ a b * (E₂ᴴ * E₂) * f) * E₁ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = E₂ * (f * passageBlock c₁ a b) * E₁ᴴ := by rw [i₂, Matrix.mul_one, h a b]
    _ = E₂ * f * E₁ᴴ * (E₁ * passageBlock c₁ a b * E₁ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc E₁ᴴ E₁, i₁, Matrix.one_mul]

/-- **A map commuting with two passages, carried across maps `Θ`**: with `Θᵢ^* Θᵢ = Eᵢ`, the first passage commuting
with `E₁` and `E₂ f = f`, the map `Θ₂ f Θ₁^*` commutes with the carried passages. -/
theorem commutesPass_theta_one {c₁ : Matrix (X₁ × D) (D × X₁) ℂ} {c₂ : Matrix (X₂ × D) (D × X₂) ℂ}
    {f : Matrix X₂ X₁ ℂ} {Θ₁ : Matrix Y₁ X₁ ℂ} {Θ₂ : Matrix Y₂ X₂ ℂ} {Q₁ : Matrix Y₁ Y₁ ℂ} {Q₂ : Matrix Y₂ Y₂ ℂ}
    {E₁ P₁ : Matrix X₁ X₁ ℂ} {E₂ P₂ : Matrix X₂ X₂ ℂ}
    (d₁ : ThetaData 1 Θ₁ Q₁ E₁ P₁) (d₂ : ThetaData 1 Θ₂ Q₂ E₂ P₂)
    (h₁ : CommutesPass c₁ c₁ E₁) (hf : E₂ * f = f) (h : CommutesPass c₁ c₂ f) :
    CommutesPass (thetaPass 1 Θ₁ c₁) (thetaPass 1 Θ₂ c₂) (Θ₂ * f * Θ₁ᴴ) := by
  rw [commutesPass_iff_block] at h h₁ ⊢
  intro a b
  have i₂ : Θ₂ᴴ * Θ₂ = E₂ := by rw [d₂.iso, one_smul]
  have k₁ : Θ₁ᴴ * Θ₁ * passageBlock c₁ a b * Θ₁ᴴ = passageBlock c₁ a b * Θ₁ᴴ := by
    rw [d₁.iso, one_smul, ← h₁ a b, Matrix.mul_assoc, d₁.E_mul_adj]
  simp only [passageBlock_thetaPass, inv_one, one_smul]
  calc Θ₂ * passageBlock c₂ a b * Θ₂ᴴ * (Θ₂ * f * Θ₁ᴴ)
      = Θ₂ * (passageBlock c₂ a b * (Θ₂ᴴ * Θ₂) * f) * Θ₁ᴴ := by simp only [Matrix.mul_assoc]
    _ = Θ₂ * (f * passageBlock c₁ a b) * Θ₁ᴴ := by rw [i₂, Matrix.mul_assoc (passageBlock c₂ a b), hf, h a b]
    _ = Θ₂ * f * (Θ₁ᴴ * Θ₁ * passageBlock c₁ a b * Θ₁ᴴ) := by rw [k₁]; simp only [Matrix.mul_assoc]
    _ = Θ₂ * f * Θ₁ᴴ * (Θ₁ * passageBlock c₁ a b * Θ₁ᴴ) := by simp only [Matrix.mul_assoc]

end Generic

namespace Corner

section Edge

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}

theorem edgeStr_append_apply : ∀ (S T : List Bool) (t t' : strType q (S ++ T)),
    edgeStr (q := q) D (S ++ T) t t' =
      edgeStr D S (strAppendEquiv S T t).1 (strAppendEquiv S T t').1 *
        edgeStr D T (strAppendEquiv S T t).2 (strAppendEquiv S T t').2
  | [], T, t, t' => by
      change edgeStr D T t t' = (1 : Matrix Unit Unit ℂ) () () * edgeStr D T t t'
      rw [Matrix.one_apply_eq, one_mul]
  | b :: S, T, ⟨x, t⟩, ⟨x', t'⟩ => by
      change edgeLeg D b x x' * edgeStr D (S ++ T) t t' =
        (edgeLeg D b x x' * edgeStr D S (strAppendEquiv S T t).1 (strAppendEquiv S T t').1) *
          edgeStr D T (strAppendEquiv S T t).2 (strAppendEquiv S T t').2
      rw [edgeStr_append_apply S T t t', mul_assoc]

/-- A map of the first string commuting with the edges commutes with the edges beside a second string. -/
theorem edgeStr_appendLeftMap (U : List Bool) {X X' : List Bool} (f : Matrix (strType q X') (strType q X) ℂ)
    (hf : edgeStr D X' * f = f * edgeStr D X) :
    edgeStr D (X' ++ U) * appendLeftMap U f = appendLeftMap U f * edgeStr D (X ++ U) := by
  rw [edgeStr_append, edgeStr_append, appendLeftMap, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf, Matrix.mul_one, Matrix.one_mul]

/-- A map of the second string commuting with the edges commutes with the edges beside a first string. -/
theorem edgeStr_appendRightMap (U : List Bool) {X X' : List Bool} (f : Matrix (strType q X') (strType q X) ℂ)
    (hf : edgeStr D X' * f = f * edgeStr D X) :
    edgeStr D (U ++ X') * appendRightMap U f = appendRightMap U f * edgeStr D (U ++ X) := by
  rw [edgeStr_append, edgeStr_append, appendRightMap, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf, Matrix.mul_one, Matrix.one_mul]

theorem edgeLeg_star (b : Bool) (x x' : Fin q) : edgeLeg D b x x' = star (edgeLeg D (!b) x x') := by
  cases b
  · rfl
  · change edgeU D x x' = star (((edgeU D).map star) x x')
    rw [Matrix.map_apply, star_star]

end Edge

/-- The cap of a leg, on the strings `(b, !b)` and `∅`. -/
abbrev capLeg (q : ℕ) (b : Bool) : Matrix (strType q []) (strType q [b, !b]) ℂ := legCapVec q

section Cols

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

include M in
/-- **The edge keeps the cap of a leg.** -/
theorem legCap_edgeStr (b : Bool) :
    capLeg q b * edgeStr D [b, !b] =
      capLeg q b := by
  have hu := (edgeLeg_unitary M (D := D) (!b)).1
  ext u ⟨x', y', v⟩
  erw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  have e1 : ∀ x : Fin q, ∑ yw : Fin q × Unit, capLeg q b u (x, yw) *
      edgeStr (q := q) D [b, !b] (x, yw) (x', y', v) = edgeLeg D b x x' * edgeLeg D (!b) x y' := by
    intro x
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_unique]
      change (if x = x then (1 : ℂ) else 0) * (edgeLeg D b x x' * (edgeLeg D (!b) x y' *
        (1 : Matrix Unit Unit ℂ) default v)) = _
      rw [if_pos rfl, one_mul, Subsingleton.elim v default]
      erw [Matrix.one_apply_eq]
      rw [mul_one]
    · intro y _ hy
      refine Finset.sum_eq_zero fun w _ => ?_
      change (if x = y then (1 : ℂ) else 0) * _ = 0
      rw [if_neg (Ne.symm hy), zero_mul]
    · simp
  refine (Finset.sum_congr rfl fun x _ => e1 x).trans ?_
  simp only [edgeLeg_star (D := D) b, Bool.not_not]
  have h := congrFun (congrFun hu x') y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  rw [h]
  change _ = if x' = y' then (1 : ℂ) else 0
  rfl

include M in
/-- **The edge keeps the uncut cap.** -/
theorem edgeStr_capStr (S₁ S₂ : List Bool) (b : Bool) :
    edgeStr D (S₁ ++ S₂) * capStr (q := q) S₁ S₂ b = capStr (q := q) S₁ S₂ b * edgeStr D (S₁ ++ ([b, !b] ++ S₂)) := by
  have h0 : edgeStr D ([] : List Bool) * capLeg q b =
      capLeg q b * edgeStr D [b, !b] := by
    rw [legCap_edgeStr M b]
    exact Matrix.one_mul _
  exact edgeStr_appendRightMap S₁ _ (edgeStr_appendLeftMap S₂ _ h0)


variable (hfinC : FinitePowerRays (transportedProjection (transferAmbPassC M 1) (transferRangeProjC M 1 0)))

include hfinC in
/-- **The uncut cap on the strings without lists from the mirror strings at one number of rows**: if the uncut cap
commutes with the passages of the fine classes of columns through the mirror strings returning to the place at one
number of rows, it commutes with the passages `u'_T` through the strings. -/
theorem stripUncut_of_mirror (S₁ S₂ : List Bool) (b : Bool)
    (hmir : CommutesPass (stringPassColumn M 1 0 (S₁ ++ ([b, !b] ++ S₂))) (stringPassColumn M 1 0 (S₁ ++ S₂))
      (((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ capStr (q := q) S₁ S₂ b) *
        returning (mirrorKindCharts M) (listL 1) (placeC M 1 0) (S₁ ++ ([b, !b] ++ S₂)))) :
    CommutesPass (stripPassC M (S₁ ++ ([b, !b] ++ S₂))) (stripPassC M (S₁ ++ S₂)) (capStr (q := q) S₁ S₂ b) := by
  set T₁ := S₁ ++ ([b, !b] ++ S₂) with hT₁
  set T₂ := S₁ ++ S₂ with hT₂
  set cap := capStr (q := q) S₁ S₂ b with hcap
  set E₁ := edgeList M (listL 1) T₁ with hE₁
  set E₂ := edgeList M (listL 1) T₂ with hE₂
  set R₁ := returning (shoreKindCharts M) (listL 1) (p1C M) T₁ with hR₁
  set R₂ := returning (shoreKindCharts M) (listL 1) (p1C M) T₂ with hR₂
  -- carried by the edge
  have hcut := commutesPass_carryPass (edgeList_unitary M (listL 1) T₁).1 (edgeList_unitary M (listL 1) T₂).1 hmir
  have hEc : E₂ * ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) =
      ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) * E₁ := by
    rw [hE₁, hE₂, edgeList, edgeList, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      edgeStr_capStr M S₁ S₂ b]
  have hRe : R₁ = E₁ * returning (mirrorKindCharts M) (listL 1) (placeC M 1 0) T₁ * E₁ᴴ := by
    rw [hR₁, returning_edge M (listL 1) (p1C M) T₁]
    change _ = E₁ * returnProj (outerCodeFamily _ _ M.hL M.hR) (listL 1) ((mirrorKindCharts M).strCarrier T₁)
      (placeC M 1 0) * E₁ᴴ
    rw [mirror_strCarrier]
  have eF : E₂ * (((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) *
      returning (mirrorKindCharts M) (listL 1) (placeC M 1 0) T₁) * E₁ᴴ =
      ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) * R₁ := by
    rw [hRe, ← Matrix.mul_assoc, hEc]
    simp only [Matrix.mul_assoc]
  rw [eF] at hcut
  -- carried across `Θ_T`
  have hRU : R₂ * ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) =
      ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) * R₁ := by
    have h := uncutCap_returning M (listL 1) (p1C M) S₁ S₂ b
    rwa [uncutCap_eq] at h
  have d₁ := stripThetaC_data M T₁
  have d₂ := stripThetaC_data M T₂
  have hf : R₂ * (((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) * R₁) =
      ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) * R₁ := by
    rw [← Matrix.mul_assoc, hRU, Matrix.mul_assoc, d₁.E_idem]
  have hs := commutesPass_theta_one d₁ d₂ (colCut_laws M hfinC T₁).1.commutesPass_proj hf hcut
  -- `Θ₂ (1 ⊗ cap) R₁ Θ₁^* = cap B_L`
  have hB : refBlockL M T₂ * cap = cap * refBlockL M T₁ := by
    rw [refBlockL_eq, refBlockL_eq]
    exact capStr_hom M S₁ S₂ b false (refCC M) (refCC M)
  have eT : ∀ T : List Bool, (stripThetaC M T)ᴴ = listPlaceInsC M (strType q T) * refBlockL M T := fun T => by
    rw [stripThetaC, conjTranspose_mul, conjTranspose_conjTranspose, refBlockL_herm]
  have rX : R₁ * (listPlaceInsC M (strType q T₁) * refBlockL M T₁) = listPlaceInsC M (strType q T₁) * refBlockL M T₁ := by
    rw [hR₁, returning_oneC, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceInsC M (strType q T₁))ᴴ,
      listPlaceInsC_iso, Matrix.one_mul, refBlockL_idem]
  have e2 : stripThetaC M T₂ * (((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap) * R₁) * (stripThetaC M T₁)ᴴ =
      cap * refBlockL M T₁ := by
    rw [eT]
    simp only [Matrix.mul_assoc]
    rw [rX, ← Matrix.mul_assoc ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ cap), kron_one_listPlaceInsC]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (listPlaceInsC M (strType q T₂))ᴴ, listPlaceInsC_iso, Matrix.one_mul, ← Matrix.mul_assoc,
      hB, Matrix.mul_assoc, refBlockL_idem]
  rw [e2] at hs
  -- dropping the block on the right
  have o₁ := stripPassC_onRange M hfinC T₁
  have o₂ := stripPassC_onRange M hfinC T₂
  change stripPassC M T₂ * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ cap) =
    (cap ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * stripPassC M T₁
  calc stripPassC M T₂ * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ cap)
      = stripPassC M T₂ * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ refBlockL M T₂) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ cap) := by rw [passOnRange_mul_range o₂]
    _ = stripPassC M T₂ * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (cap * refBlockL M T₁)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB]
    _ = ((cap * refBlockL M T₁) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * stripPassC M T₁ := hs
    _ = (cap ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * stripPassC M T₁ := by
        rw [← Matrix.mul_one (1 : Matrix pair.leftSupport pair.leftSupport ℂ), Matrix.mul_kronecker_mul, Matrix.mul_one,
          Matrix.mul_assoc, passOnRange_range_mul o₁]

end Cols

end Corner

end SymPlGH.Paper.Section15Steps
