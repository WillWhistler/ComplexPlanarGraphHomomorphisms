module

public import SymPlGH.Paper.Section15StepsStringPassages
public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightCorner

/-!
# Section 15.11, Lemma 15.39 (7h): the strings of the other side carried by the edge

The fine classes of columns pass the strings of the mirror legs `V_(R,-1)`, `V_(R,1)`; the edge identifies those
legs with `V` and `Vᵛ`, `U = q^(-1/2) H` on `V_(R,-1)` and its entrywise conjugate `Ū` on `V_(R,1)`, and carries
the seeds of the mirror construction to the seeds `w̃`, `w̃̄` up to nonzero scalars (Lemma 15.39, the paragraph on
the fine classes of columns).

* `carryPass`: a passage carried along a map `F`, `(F ⊗ 1) c (1 ⊗ F^*)`; `PassageOnRange.carry`,
  `Transparent.carry`: an isometry carries a passage on the range of `Q` to one on the range of `F Q F^*`, and a
  transparent vector `v` to `F v`;
* `mirrorLeg`, `mirrorStr`: the mirror legs and the passage of the coarse label wires through a string of them;
* `edgeU`, `edgeLeg`, `edgeStr`: the edge on a leg and on a string, natural for the codes (`edgeStr_hom`) and
  unitary (`edgeStr_unitary`);
* `returning_edge`: the edge carries the string returning to a place to the string returning to that place;
* `mirrorLegSeed`, `edge_mirrorLegSeed`: the seed `Ū'_m f_L` of the mirror leg is carried to a nonzero multiple of
  `w̃`; `mirrorStrSeed`, `edgeStr_seed`: likewise on every string;
* `columnPass_of_mirror`: a passage on the range of the mirror string returning to a place with the transparent
  mirror seed is carried to a passage on the range of `T^c` with the transparent seed `w̃_T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Carry

variable {X X' D : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype D] [DecidableEq D]

/-- **A passage carried along a map** `F : X → X'`: `(F ⊗ 1) c (1 ⊗ F^*)`. -/
def carryPass (F : Matrix X' X ℂ) (c : Matrix (X × D) (D × X) ℂ) : Matrix (X' × D) (D × X') ℂ :=
  (F ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ)

theorem passageBlock_carryPass (F : Matrix X' X ℂ) (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (carryPass F c) a b = F * passageBlock c a b * Fᴴ := by
  ext t t'
  simp only [carryPass, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  simp

/-- **An isometry carries a passage on the range of `Q`** to a passage on the range of `F Q F^*`. -/
theorem PassageOnRange.carry {F : Matrix X' X ℂ} (hF : Fᴴ * F = 1) {Q : Matrix X X ℂ}
    {c : Matrix (X × D) (D × X) ℂ} (h : PassageOnRange Q c) : PassageOnRange (F * Q * Fᴴ) (carryPass F c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hFF : (Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (F ⊗ₖ (1 : Matrix D D ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hF, Matrix.one_mul, Matrix.one_kronecker_one]
  have hFF' : ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ F) = 1 := by
    rw [← mul_kronecker_mul, hF, Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨?_, ?_, fun a b => ⟨?_, ?_⟩, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · calc (carryPass F c)ᴴ * carryPass F c
        = ((1 : Matrix D D ℂ) ⊗ₖ F) * cᴴ * ((Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (F ⊗ₖ (1 : Matrix D D ℂ))) * c *
            ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) := by
          simp only [carryPass, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((1 : Matrix D D ℂ) ⊗ₖ F) * (cᴴ * c) * ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) := by
          rw [hFF, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  · calc carryPass F c * (carryPass F c)ᴴ
        = (F ⊗ₖ (1 : Matrix D D ℂ)) * c * (((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ F)) * cᴴ *
            (Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) := by
          simp only [carryPass, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (F ⊗ₖ (1 : Matrix D D ℂ)) * (c * cᴴ) * (Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) := by
          rw [hFF', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  · rw [passageBlock_carryPass]
    calc F * passageBlock c a b * Fᴴ * (F * Q * Fᴴ) = F * (passageBlock c a b * (Fᴴ * F) * Q) * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF, Matrix.mul_one, (h3 a b).1]
  · rw [passageBlock_carryPass]
    calc F * Q * Fᴴ * (F * passageBlock c a b * Fᴴ) = F * (Q * (Fᴴ * F) * passageBlock c a b) * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF, Matrix.mul_one, (h3 a b).2]
  · simp only [passageBlock_carryPass]
    calc F * passageBlock c a x * Fᴴ * (F * passageBlock c b x * Fᴴ) =
        F * (passageBlock c a x * (Fᴴ * F) * passageBlock c b x) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hF, Matrix.mul_one, h4 x a b]
          split_ifs <;> simp
  · simp only [passageBlock_carryPass]
    rw [← h5 a, Matrix.mul_sum, Matrix.sum_mul]
  · simp only [passageBlock_carryPass]
    rw [← h6 x, Matrix.mul_sum, Matrix.sum_mul]

/-- **An isometry carries a transparent vector** `v` to the transparent vector `F v` of the carried passage. -/
theorem Transparent.carry {F : Matrix X' X ℂ} (hF : Fᴴ * F = 1) {c : Matrix (X × D) (D × X) ℂ} {v : X → ℂ}
    (h : Transparent c v) : Transparent (carryPass F c) (F *ᵥ v) := by
  intro a b
  rw [passageBlock_carryPass, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hF, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, h a b]
  split_ifs <;> simp

/-- A multiple of a transparent vector is transparent. -/
theorem Transparent.smul {c : Matrix (X × D) (D × X) ℂ} {v : X → ℂ} (h : Transparent c v) (s : ℂ) :
    Transparent c (s • v) := by
  intro a b
  rw [Matrix.mulVec_smul, h a b]
  split_ifs <;> simp

/-- A vector with a nonzero transparent multiple is transparent. -/
theorem Transparent.of_smul {c : Matrix (X × D) (D × X) ℂ} {v : X → ℂ} {s : ℂ} (hs : s ≠ 0)
    (h : Transparent c (s • v)) : Transparent c v := by
  have e := h.smul s⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at e

theorem mulVec_map_star {Y Z : Type} [Fintype Z] (A : Matrix Y Z ℂ) (v : Z → ℂ) :
    A.map star *ᵥ star v = star (A *ᵥ v) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul']

/-- **The conjugate of a transparent vector is transparent for the conjugate passage.** -/
theorem Transparent.map_star {c : Matrix (X × D) (D × X) ℂ} {v : X → ℂ} (h : Transparent c v) :
    Transparent (c.map star) (star v) := by
  intro a b
  have e : passageBlock (c.map star) a b = (passageBlock c a b).map star := rfl
  rw [e, mulVec_map_star, h a b]
  split_ifs <;> simp

/-- The Kronecker product acts on a product vector factor by factor. -/
theorem kronecker_mulVec_prod {Y Y' Z Z' : Type} [Fintype Z] [Fintype Z'] (A : Matrix Y Z ℂ)
    (B : Matrix Y' Z' ℂ) (f : Z → ℂ) (g : Z' → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : Z × Z' => f p.1 * g p.2) = fun y => (A *ᵥ f) y.1 * (B *ᵥ g) y.2 := by
  funext ⟨y, y'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Carry

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-! ### The mirror legs and the edge -/

/-- **The mirror leg**: `V_(R,-1)` for the letter `true`, `V_(R,1)` for `false`. -/
def mirrorLeg (b : Bool) : (OF).Carrier (Fin q) := Bool.rec M.Rv M.R1 b

/-- **The passage of the coarse label wires through a string of mirror legs**, letter by letter. -/
def mirrorStr : (T : List Bool) → (OF).Carrier (strType q T)
  | [] => CodeFamily.Carrier.unitC _
  | b :: T => (mirrorLeg M b).tensor (mirrorStr T)

/-- **The edge** `U = q^(-1/2) H` from `V_(R,-1)` to `V`. -/
abbrev edgeU (D : FramedProductData P R₀) : Matrix (Fin q) (Fin q) ℂ :=
  hadamardClassScale (Fin q) • core D.presentation

/-- **The edge on a letter**: `U` on `V`, its entrywise conjugate `Ū` on `Vᵛ`. -/
def edgeLeg (D : FramedProductData P R₀) (b : Bool) : Matrix (Fin q) (Fin q) ℂ :=
  Bool.rec ((edgeU D).map star) (edgeU D) b

/-- **The edge on a string**: the ordered Kronecker product of the edges of its letters. -/
def edgeStr (D : FramedProductData P R₀) : (T : List Bool) → Matrix (strType q T) (strType q T) ℂ
  | [] => 1
  | b :: T => edgeLeg D b ⊗ₖ edgeStr D T

theorem edgeStr_cons (b : Bool) (T : List Bool) : edgeStr (q := q) D (b :: T) = edgeLeg D b ⊗ₖ edgeStr D T := rfl

include M in
/-- **The edge is natural on each letter.** -/
theorem edgeLeg_hom (b : Bool) :
    Carrier.Hom (mirrorLeg M b) ((shoreKindCharts M).legCarrier b) (edgeLeg D b) := by
  cases b
  · change Carrier.Hom M.Rv M.Lv ((hadamardClassScale (Fin q) • core D.presentation).map star)
    rw [smul_map_star]
    exact M.srcRv_hom.smul _
  · exact M.srcR1_hom.smul _

include M in
/-- **The edge on a letter is unitary.** -/
theorem edgeLeg_unitary (b : Bool) : (edgeLeg D b)ᴴ * edgeLeg D b = 1 ∧ edgeLeg D b * (edgeLeg D b)ᴴ = 1 := by
  cases b
  · change ((edgeU D).map star)ᴴ * (edgeU D).map star = 1 ∧ (edgeU D).map star * ((edgeU D).map star)ᴴ = 1
    refine ⟨conjMap_isometry _ M.srcScale_iso, ?_⟩
    have e := congrArg (Matrix.map · star) M.srcScale_coiso
    simp only [starMap_mul, starMap_conjTranspose] at e
    rw [e]
    ext i j
    simp [Matrix.one_apply, apply_ite (star : ℂ → ℂ)]
  · exact ⟨M.srcScale_iso, M.srcScale_coiso⟩

include M in
/-- **The edge on a string is natural** from the mirror string to the string of legs. -/
theorem edgeStr_hom : ∀ T : List Bool,
    Carrier.Hom (mirrorStr M T) ((shoreKindCharts M).strCarrier T) (edgeStr D T)
  | [] => Carrier.Hom.id _
  | b :: T => (edgeLeg_hom M b).kron (edgeStr_hom T)

include M in
/-- **The edge on a string is unitary.** -/
theorem edgeStr_unitary : ∀ T : List Bool,
    (edgeStr D T)ᴴ * edgeStr (q := q) D T = 1 ∧ edgeStr D T * (edgeStr (q := q) D T)ᴴ = 1
  | [] => ⟨by simp [edgeStr], by simp [edgeStr]⟩
  | b :: T => by
      obtain ⟨i1, c1⟩ := edgeLeg_unitary M b
      obtain ⟨i2, c2⟩ := edgeStr_unitary T
      change (edgeLeg D b ⊗ₖ edgeStr D T)ᴴ * (edgeLeg D b ⊗ₖ edgeStr D T) = 1 ∧
        (edgeLeg D b ⊗ₖ edgeStr D T) * (edgeLeg D b ⊗ₖ edgeStr D T)ᴴ = 1
      rw [ conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, i1, i2, c1, c2]
      exact ⟨Matrix.one_kronecker_one, Matrix.one_kronecker_one⟩

/-- **The edge with lists adjoined**, `1 ⊗ F_T` on `𝒩 ⊗ T`. -/
abbrev edgeList {N : ℕ} (sort : Fin N → Bool) (T : List Bool) :
    Matrix ((OF).Tup sort × strType q T) ((OF).Tup sort × strType q T) ℂ :=
  (1 : Matrix ((OF).Tup sort) ((OF).Tup sort) ℂ) ⊗ₖ edgeStr D T

include M in
theorem edgeList_unitary {N : ℕ} (sort : Fin N → Bool) (T : List Bool) :
    (edgeList M sort T)ᴴ * edgeList M sort T = 1 ∧ edgeList M sort T * (edgeList M sort T)ᴴ = 1 := by
  obtain ⟨i, c⟩ := edgeStr_unitary M (D := D) T
  simp only [edgeList, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, i, c,
    Matrix.one_kronecker_one, and_self]

include M in
/-- **The edge carries the mirror string returning to a place to the string `T^c` returning to it.** -/
theorem returning_edge {N : ℕ} (sort : Fin N → Bool) (pc : (OF).Tup sort → ℂ) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T =
      edgeList M sort T * returnProj (OF) sort (mirrorStr M T) pc * (edgeList M sort T)ᴴ := by
  rw [returning, returnProj_hom sort (mirrorStr M T) ((shoreKindCharts M).strCarrier T) (edgeStr D T)
    (edgeStr_hom M T) (edgeStr_unitary M T).2 pc]
  simp only [edgeList, conjTranspose_kronecker, conjTranspose_one]

/-! ### The seeds -/

/-- **The seed of the mirror leg**: `Ū'_m f_L`, the conjugate masked source of the left chart on the left field
read on its reference class. -/
def mirrorLegSeed : Fin q → ℂ := charts.left.maskedSource.map star *ᵥ M.fieldRefL

/-- **The seed on every letter of a mirror string**: the seed of the mirror leg on `V_(R,-1)`, its conjugate on
`V_(R,1)`. -/
def mirrorStrSeed : (T : List Bool) → strType q T → ℂ
  | [] => fun _ => 1
  | b :: T => fun y => (if b then mirrorLegSeed M y.1 else star (mirrorLegSeed M y.1)) * mirrorStrSeed T y.2

/-- **The edge carries the seed of the mirror leg to a nonzero multiple of the seed `w̃` of the leg** (the mirror
seed `wR` is `ā` times it, `U wR = w`, and `w = b U_m f̄`). -/
theorem edge_mirrorLegSeed : ∃ s : ℂ, s ≠ 0 ∧ edgeU D *ᵥ mirrorLegSeed M = s • legSeed M := by
  have := M.nonemptyT
  obtain ⟨a, ha⟩ := M.seedT_masked
  obtain ⟨b, hb⟩ := M.seed_masked
  have hwR : (fun x => M.wR x ()) = star a • mirrorLegSeed M := by
    rw [← M.seedT_map_star, ha]
    funext x
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Matrix.mul_apply, star_sum,
      Matrix.of_apply, star_star, Pi.smul_apply, mirrorLegSeed, Matrix.mulVec, dotProduct]
  have hw : (fun x => M.w x ()) = b • legSeed M := by
    funext x
    have e := congrFun (congrFun hb x) ()
    rw [e]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, legSeed,
      cornerSeed, Matrix.mulVec, dotProduct, Pi.star_apply]
  have hU : edgeU D *ᵥ (fun x => M.wR x ()) = fun x => M.w x () := by
    funext x
    have e := congrFun (congrFun M.core_mul_wR x) ()
    rw [← e]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h0 : M.wR = 0 := by
      ext x u
      have e := congrFun (congrFun ha x) u
      simp only [OddSupportPair.ShoreMatrices.seedT, Matrix.map_apply, zero_smul, Matrix.zero_apply] at e
      simpa using e
    have hn := M.wR_norm
    rw [h0] at hn
    simp at hn
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hn := M.w_norm
    rw [hb, zero_smul] at hn
    simp at hn
  refine ⟨(star a)⁻¹ * b, mul_ne_zero (inv_ne_zero (star_ne_zero.mpr ha0)) hb0, ?_⟩
  rw [hwR, Matrix.mulVec_smul, hw] at hU
  rw [mul_smul, ← hU, smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr ha0), one_smul]

/-- **The edge carries the seed of a mirror letter to a nonzero multiple of the seed of the letter.** -/
theorem edgeLeg_seed (b : Bool) : ∃ s : ℂ, s ≠ 0 ∧
    edgeLeg D b *ᵥ (fun y => if b then mirrorLegSeed M y else star (mirrorLegSeed M y)) =
      s • fun y => if b then legSeed M y else star (legSeed M y) := by
  obtain ⟨s, hs, e⟩ := edge_mirrorLegSeed M
  cases b
  · refine ⟨star s, star_ne_zero.mpr hs, ?_⟩
    change (edgeU D).map star *ᵥ star (mirrorLegSeed M) = star s • star (legSeed M)
    rw [mulVec_map_star, e, star_smul]
  · refine ⟨s, hs, ?_⟩
    change edgeU D *ᵥ mirrorLegSeed M = s • legSeed M
    exact e

/-- **The edge carries the seed of a mirror string to a nonzero multiple of the seed of the string.** -/
theorem edgeStr_seed : ∀ T : List Bool, ∃ s : ℂ, s ≠ 0 ∧ edgeStr D T *ᵥ mirrorStrSeed M T = s • strSeed M T
  | [] => ⟨1, one_ne_zero, by
      funext u
      simp [edgeStr, mirrorStrSeed, strSeed]⟩
  | b :: T => by
      obtain ⟨s, hs, e⟩ := edgeLeg_seed M (D := D) b
      obtain ⟨t, ht, e'⟩ := edgeStr_seed T
      refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
      have key := kronecker_mulVec_prod (edgeLeg D b) (edgeStr D T)
        (fun y => if b then mirrorLegSeed M y else star (mirrorLegSeed M y)) (mirrorStrSeed M T)
      rw [e, e'] at key
      refine key.trans ?_
      funext y
      change _ = (s * t) * ((if b then legSeed M y.1 else star (legSeed M y.1)) * strSeed M T y.2)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- **The mirror seed at a place**: `p_c` tensored with the seed of the mirror string. -/
def mirrorSeedAt {N : ℕ} (sort : Fin N → Bool) (pc : (OF).Tup sort → ℂ) (T : List Bool) :
    (OF).Tup sort × strType q T → ℂ :=
  fun z => pc z.1 * mirrorStrSeed M T z.2

include M in
/-- **The edge carries the mirror seed at a place to a nonzero multiple of the seed `w̃_T` there.** -/
theorem edgeList_seed {N : ℕ} (sort : Fin N → Bool) (pc : (OF).Tup sort → ℂ) (T : List Bool) :
    ∃ s : ℂ, s ≠ 0 ∧ edgeList M sort T *ᵥ mirrorSeedAt M sort pc T = s • stringSeedAt M sort pc T := by
  obtain ⟨s, hs, e⟩ := edgeStr_seed M (D := D) T
  refine ⟨s, hs, ?_⟩
  have hm : mirrorSeedAt M sort pc T = fun z => pc z.1 * mirrorStrSeed M T z.2 := rfl
  rw [hm, edgeList, kronecker_mulVec_prod, Matrix.one_mulVec, e]
  funext z
  simp only [stringSeedAt, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Passages carried by the edge -/

include M in
/-- **A passage through the mirror string returning to a place, carried by the edge** (Lemma 15.39, the fine classes
of columns): a passage `c` on the range of the mirror string returning to `p_c`, with the transparent mirror seed in
that range and not zero, is carried by `1 ⊗ F_T` to a passage on the range of `T^c`, for which the seed `w̃_T`
lies in `T^c`, is not zero and is transparent. -/
theorem columnPass_of_mirror {N : ℕ} (sort : Fin N → Bool) (pc : (OF).Tup sort → ℂ) (T : List Bool)
    {Dc : Type} [Fintype Dc] [DecidableEq Dc]
    {c : Matrix (((OF).Tup sort × strType q T) × Dc) (Dc × ((OF).Tup sort × strType q T)) ℂ}
    (hc : PassageOnRange (returnProj (OF) sort (mirrorStr M T) pc) c)
    (hmem : returnProj (OF) sort (mirrorStr M T) pc *ᵥ mirrorSeedAt M sort pc T = mirrorSeedAt M sort pc T)
    (hne : mirrorSeedAt M sort pc T ≠ 0) (ht : Transparent c (mirrorSeedAt M sort pc T)) :
    PassageOnRange (returning (shoreKindCharts M) sort pc T) (carryPass (edgeList M sort T) c) ∧
      returning (shoreKindCharts M) sort pc T *ᵥ stringSeedAt M sort pc T = stringSeedAt M sort pc T ∧
      stringSeedAt M sort pc T ≠ 0 ∧
      Transparent (carryPass (edgeList M sort T) c) (stringSeedAt M sort pc T) := by
  obtain ⟨hi, hco⟩ := edgeList_unitary M sort T
  obtain ⟨s, hs, e⟩ := edgeList_seed M sort pc T
  have hR := returning_edge M sort pc T
  refine ⟨hR ▸ hc.carry hi, ?_, ?_, ?_⟩
  · have h : returning (shoreKindCharts M) sort pc T *ᵥ (s • stringSeedAt M sort pc T) =
        s • stringSeedAt M sort pc T := by
      rw [← e, hR, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hmem]
    rw [Matrix.mulVec_smul] at h
    exact smul_right_injective _ hs h
  · intro h0
    apply hne
    have h1 : edgeList M sort T *ᵥ mirrorSeedAt M sort pc T = 0 := by rw [e, h0, smul_zero]
    have h2 := congrArg ((edgeList M sort T)ᴴ *ᵥ ·) h1
    simpa only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_zero] using h2
  · exact Transparent.of_smul hs (e ▸ ht.carry hi)

end Corner

end SymPlGH.Paper.Section15Steps
