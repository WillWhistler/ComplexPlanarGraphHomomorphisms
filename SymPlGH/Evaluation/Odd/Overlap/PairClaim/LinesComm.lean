module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordTrace
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.SlotSplit
public import SymPlGH.Evaluation.Odd.Matching.GradedPlacements
public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Rules

/-!
# The commuting coefficients of an actual projection on a site and a word

Lemma 15.21 (with two copies of `Y`, `E_12:= E ⊗
I_Y` and `E_13:= (I ⊗ c)(E ⊗ I)(I ⊗ c)` are actual projections fixing `x_0 ⊗ y_0 ⊗ y_0`, so
they commute, actual projections fixing a common nonzero vector being commuting; the same argument with two copies of
`X` gives the same on `Y`; `G:= Tr_Y(E_1 E_2)` is actual and positive).

For an actual projection `E` on the word `t :: w` (coordinates `X × Y`, `X` the matrix units of the
site `t`, `Y` those of `w`) fixing `x₀ ⊗ y₀` with `x₀` even:

* (R2) holds on complex readings (`cactual_commute`); every entry of an actual endomorphism connects
  coordinates of one parity (`cactual_entry_even`);
* `E` on the last two legs of `t t w` and on the first and last (placed by the graded exchange of the
  sites) are actual projections fixing `x₀ ⊗ x₀ ⊗ y₀`, so they commute: the `Y`-coefficients of `E`
  between coordinates of different parities vanish and the others commute; `E` on the last two legs
  of `w t w` and on the first two (through the move of `t`, `plC`) commute likewise, so the
  `X`-coefficients commute (`actual_coefficients`);
* the partial trace over `w` of the product of the two placements on `t t w` is actual and positive,
  and it is the matching Gram of `E`, which is therefore a multiple of a projection (`actual_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Matching (legA legB swapX vec3 legC legD moveYX)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  (C : ActualCollection L S conj)

/-- **(Lemma 15.21) on complex readings.** -/
theorem cactual_commute {X : List (Fin S.types)} {P Q : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ}
    (hP : P ∈ CActual C X X) (hQ : Q ∈ CActual C X X) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hPh : Pᴴ = P) (hQh : Qᴴ = Q) {v : WordSiteIdx S X → ℂ} (hv : v ≠ 0) (hPv : P *ᵥ v = v)
    (hQv : Q *ᵥ v = v) : P * Q = Q * P := by
  have hE : P * Q * P ∈ CActual C X X := CActual.mul_mem C (CActual.mul_mem C hP hQ) hP
  have hEv : (P * Q * P) *ᵥ v = v := by
    rw [← mulVec_mulVec, hPv, ← mulVec_mulVec, hQv, hPv]
  have hpos : (P * Q * P).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (Q * P)
    rwa [conjTranspose_mul, hPh, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ,
      ← Matrix.mul_assoc] at h
  obtain ⟨c, R, -, hRR, -, hEq⟩ := CActual.r1 C hE hpos
  have hEE : (P * Q * P) * (P * Q * P) = P * Q * P := by
    have hRv : (c : ℂ) • (R *ᵥ v) = v := by
      have h := hEv
      rw [hEq, smul_mulVec] at h
      exact h
    have hc : (c : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hRv; exact hv hRv.symm
    have hR2 : R *ᵥ v = R *ᵥ (R *ᵥ v) := by rw [mulVec_mulVec, hRR]
    have hc1 : (c : ℂ) = 1 := by
      have e1 : (c : ℂ) • (R *ᵥ v) = (c : ℂ) • (R *ᵥ ((c : ℂ) • (R *ᵥ v))) := by
        conv_rhs => rw [hRv]
      rw [mulVec_smul, smul_smul, ← hR2] at e1
      have hRne : R *ᵥ v ≠ 0 := fun h0 => hv (by
        have h := hRv
        rw [h0, smul_zero] at h
        exact h.symm)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hRne
      have := congrFun e1 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h2 : (c : ℂ) * 1 = c * c := by
        apply mul_right_cancel₀ hi; rw [mul_one, this]
      exact (mul_left_cancel₀ hc h2).symm
    rw [hEq, hc1, one_smul, hRR]
  exact commute_of_compress_idem hPP hQQ hPh hQh hEE

/-- Every entry of an actual tensor connects coordinates of one parity. -/
theorem cactual_entry_even {X : List (Fin S.types)} {f : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ}
    (hf : f ∈ CActual C X X) {y x : WordSiteIdx S X} (h : f y x ≠ 0) : wordParity S y = wordParity S x := by
  have e := congrFun (congrFun (CActual.even C hf) y) x
  simp only [parityOp, mul_diagonal, diagonal_mul] at e
  have hs : sgn ℂ (wordParity S x) = sgn ℂ (wordParity S y) := mul_left_cancel₀ h (by rw [e, mul_comm])
  by_contra hne
  have key : ∀ a b : ZMod 2, a ≠ b → sgn ℂ a ≠ sgn ℂ b := by
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    intro a b hab
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
    · exact absurd rfl hab
    · simp only [sgn, h10, ↓reduceIte]; norm_num
    · simp only [sgn, h10, ↓reduceIte]; norm_num
    · exact absurd rfl hab
  exact key _ _ (Ne.symm hne) hs

variable {t : Fin S.types} {w : List (Fin S.types)}

/-- The identity on one letter tensored with `E` is the first leg placement of `E`. -/
theorem kron_one_eq_legA (E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ) :
    (siteKron (1 : SiteMatrix ℂ S [t] [t]) E : SiteMatrix ℂ S ([t] ++ (t :: w)) ([t] ++ (t :: w))) =
      legA (X := SiteIdx S t) (Y := WordSiteIdx S w) E := by
  ext ⟨a1, a2, ya⟩ ⟨c1, c2, yc⟩
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, legA, Matrix.of_apply, Matrix.one_apply]
  change (if ((a1, ()) : WordSiteIdx S [t]) = (c1, ()) then (1 : ℂ) else 0) * E (a2, ya) (c2, yc) = _
  by_cases h : a1 = c1
  · subst h; simp
  · have : ¬ ((a1, ()) : WordSiteIdx S [t]) = (c1, ()) := fun e => h (congrArg Prod.fst e)
    simp [h, this]

/-- The site swap tensored with the identity is the graded swap of the two `X` factors. -/
theorem kronSwap_eq_swapX :
    (siteKron (siteSwap t t : SiteMatrix ℂ S [t, t] [t, t]) (1 : SiteMatrix ℂ S w w) :
      SiteMatrix ℂ S ([t, t] ++ w) ([t, t] ++ w)) =
      swapX (X := SiteIdx S t) (Y := WordSiteIdx S w) (siteParity S) := by
  rw [Moves.siteKron_swap_one]
  ext ⟨a1, a2, ya⟩ ⟨c1, c2, yc⟩
  simp only [Moves.signedPerm, swapX, Matrix.of_apply]
  rfl

/-- The first placement of an actual projection is actual. -/
theorem legA_mem {E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ}
    (hE : E ∈ CActual C (t :: w) (t :: w)) :
    legA (X := SiteIdx S t) (Y := WordSiteIdx S w) E ∈ CActual C (t :: t :: w) (t :: t :: w) := by
  have h := CActual.kron_mem C (CActual.one_mem C [t]) hE
  rw [kron_one_eq_legA] at h
  exact h

/-- The graded swap of the two `X` factors is an actual map. -/
theorem swapX_mem : swapX (X := SiteIdx S t) (Y := WordSiteIdx S w) (siteParity S) ∈
    CActual C (t :: t :: w) (t :: t :: w) := by
  have h := CActual.kron_mem C (CActual.siteSwap_mem C t t) (CActual.one_mem C w)
  rw [kronSwap_eq_swapX] at h
  exact h

/-- The graded second placement of an actual projection is actual. -/
theorem legB_mem {E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ}
    (hE : E ∈ CActual C (t :: w) (t :: w)) :
    legB (X := SiteIdx S t) (Y := WordSiteIdx S w) (siteParity S) E ∈ CActual C (t :: t :: w) (t :: t :: w) := by
  rw [Matching.legB_eq_conj]
  exact CActual.mul_mem C (CActual.mul_mem C (swapX_mem C) (legA_mem C hE))
    (CActual.adj_mem C (swapX_mem C))

/-! ### Two copies of the word -/

/-- The complex move of the site `t` to the front of `w t w`. -/
def moveC (t : Fin S.types) (w : List (Fin S.types)) : SiteMatrix ℂ S (w ++ t :: w) (t :: (w ++ w)) :=
  Moves.moveLeft (𝕜 := ℂ) w t w

/-- Moving a letter past `w` is an actual map. -/
theorem moveC_mem (t : Fin S.types) (w : List (Fin S.types)) : moveC t w ∈ CActual C (w ++ t :: w) (t :: (w ++ w)) := by
  have h := CActual.of_actual C (ActualCollection.moveLeft_mem C w t w)
  convert h using 1
  ext y x
  simp only [moveC, Moves.moveLeft, Moves.signedPerm, cread, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact (cread_sgn _).symm
  · simp

/-- The splitting of the coordinates of `w t w`. -/
def splitYXY (t : Fin S.types) (w : List (Fin S.types)) :
    WordSiteIdx S (w ++ t :: w) ≃ WordSiteIdx S w × (SiteIdx S t × WordSiteIdx S w) :=
  siteAppendEquiv S w (t :: w)

/-- `E` on the last two legs of `w t w`. -/
def plD (E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ) :
    Matrix (WordSiteIdx S (w ++ t :: w)) (WordSiteIdx S (w ++ t :: w)) ℂ :=
  siteKron (1 : SiteMatrix ℂ S w w) E

/-- `E` on the first two legs of `w t w`, through the move of `t`. -/
def plC (E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ) :
    Matrix (WordSiteIdx S (w ++ t :: w)) (WordSiteIdx S (w ++ t :: w)) ℂ :=
  mulW (B := WordSiteIdx S (t :: (w ++ w)))
    (mulW (B := WordSiteIdx S (t :: (w ++ w))) (moveC t w)ᴴ
      (siteKron E (1 : SiteMatrix ℂ S w w) : Matrix (WordSiteIdx S (t :: (w ++ w))) (WordSiteIdx S (t :: (w ++ w))) ℂ))
    (moveC t w)

/-- The fourth placement of `E` is its fourth graded leg placement. -/
theorem plD_eq (E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ) :
    plD E = (legD (X := SiteIdx S t) (Y := WordSiteIdx S w) E).submatrix (splitYXY t w) (splitYXY t w) := by
  ext a c
  simp only [plD, siteKron, submatrix_apply, kroneckerMap_apply, legD, Matrix.of_apply, splitYXY, Matrix.one_apply]
  split_ifs <;> simp

/-- Entry formula for conjugating `K` by a signed permutation. -/
theorem signedPerm_conj_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (sg : α → ℂ) (K : Matrix β β ℂ) (a c : α) :
    ((Moves.signedPerm f sg)ᴴ * K * Moves.signedPerm f sg) a c = star (sg a) * K (f a) (f c) * sg c := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (f c)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (f a)]
    · simp [Moves.signedPerm, conjTranspose_apply]
    · intro b _ hb
      simp [Moves.signedPerm, conjTranspose_apply, hb]
    · simp
  · intro d _ hd
    simp [Moves.signedPerm, hd]
  · simp

/-- The third placement of `E` is its third graded leg placement. -/
theorem plC_eq (E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ) :
    plC E = (legC (X := SiteIdx S t) (Y := WordSiteIdx S w) (siteParity S) (wordParity S) E).submatrix
      (splitYXY t w) (splitYXY t w) := by
  have hk : ∀ (x : SiteIdx S t) (z : WordSiteIdx S (w ++ w)), siteAppendEquiv S (t :: w) w (x, z) =
      ((x, (siteAppendEquiv S w w z).1), (siteAppendEquiv S w w z).2) := fun x z => rfl
  ext a c
  simp only [plC, mulW, moveC, Moves.moveLeft]
  rw [signedPerm_conj_apply]
  simp only [Moves.moveIdx_eq, Moves.moveExp_eq, submatrix_apply, legC, Matrix.of_apply, splitYXY,
    siteKron, kroneckerMap_apply, Matrix.one_apply, sgn_eq_super, Algebra.Super.star_sgn]
  simp only [hk, Equiv.apply_symm_apply]
  split_ifs <;> ring

/-- The triple product of nonzero vectors is nonzero. -/
theorem vec3_ne_zero {A B D : Type} {u : A → ℂ} {v : B → ℂ} {z : D → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hz : z ≠ 0) : vec3 u v z ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
  obtain ⟨d, hd⟩ := Function.ne_iff.1 hz
  intro h
  have := congrFun h (a, b, d)
  simp only [vec3, Pi.zero_apply] at this ha hb hd
  exact mul_ne_zero ha (mul_ne_zero hb hd) this

/-- Reindexing along a bijection is injective on matrices. -/
theorem submatrix_inj {α β : Type} (e : α ≃ β) {A B : Matrix β β ℂ}
    (h : A.submatrix e e = B.submatrix e e) : A = B := by
  ext i j
  have := congrFun (congrFun h (e.symm i)) (e.symm j)
  simpa using this

/-- **The coefficients of an actual projection on `t :: w`** (Lemma 15.21, via (R2)): no
`Y`-coefficient connects coordinates of different parities, and the `Y`- and the `X`-coefficients
commute. -/
theorem actual_coefficients {E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ}
    (hE : E ∈ CActual C (t :: w) (t :: w)) (idem : E * E = E) (herm : Eᴴ = E)
    {x0 : SiteIdx S t → ℂ} {y0 : WordSiteIdx S w → ℂ} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (hpx : ∀ x, x0 x ≠ 0 → siteParity S x = 0)
    (fix : E *ᵥ (fun b : SiteIdx S t × WordSiteIdx S w => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2) :
    (∀ (x x' : SiteIdx S t) (y y' : WordSiteIdx S w), siteParity S x ≠ siteParity S x' →
      E (x, y) (x', y') = 0) ∧
    (∀ x1 x1' x2 x2' : SiteIdx S t,
      Matching.yCoefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E x1 x1' *
          Matching.yCoefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E x2 x2' =
        Matching.yCoefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E x2 x2' *
          Matching.yCoefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E x1 x1') ∧
    (∀ y1 y1' y2 y2' : WordSiteIdx S w,
      Matching.coefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E y1 y1' *
          Matching.coefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E y2 y2' =
        Matching.coefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E y2 y2' *
          Matching.coefficient (X := SiteIdx S t) (Y := WordSiteIdx S w) E y1 y1') := by
  -- two copies of the site
  have commAB : legA (X := SiteIdx S t) (Y := WordSiteIdx S w) E * legB (siteParity S) E =
      legB (siteParity S) E * legA E :=
    cactual_commute (X := t :: t :: w) C (legA_mem C hE) (legB_mem C hE) (Matching.legA_idem idem)
      (Matching.legB_idem _ idem) (Matching.legA_herm herm) (Matching.legB_herm _ herm)
      (vec3_ne_zero hx0 hx0 hy0) (Matching.legA_fix fix) (Matching.legB_fix _ hpx fix)
  have hpar := fun x x' y y' h => Matching.entry_zero_of_parity (siteParity S) herm commAB (x := x) (x' := x') h y y'
  refine ⟨hpar, Matching.yCoefficient_commute (siteParity S) herm commAB, ?_⟩
  -- two copies of the word
  have heven : ∀ (x : SiteIdx S t) (y : WordSiteIdx S w) (x' : SiteIdx S t) (y' : WordSiteIdx S w),
      E (x, y) (x', y') ≠ 0 → siteParity S x + wordParity S y = siteParity S x' + wordParity S y' :=
    fun x y x' y' h => cactual_entry_even C hE h
  have hDmem : plD E ∈ CActual C (w ++ t :: w) (w ++ t :: w) :=
    CActual.kron_mem C (CActual.one_mem C w) hE
  have hCmem : plC E ∈ CActual C (w ++ t :: w) (w ++ t :: w) :=
    CActual.mul_mem C (CActual.mul_mem C (CActual.adj_mem C (moveC_mem C t w))
      (CActual.kron_mem C hE (CActual.one_mem C w))) (moveC_mem C t w)
  have hv : (vec3 y0 x0 y0 ∘ splitYXY t w) ≠ 0 := by
    intro h; apply vec3_ne_zero hy0 hx0 hy0
    funext b; have := congrFun h ((splitYXY t w).symm b); simpa using this
  have commCD : plC E * plD E = plD E * plC E :=
    cactual_commute (X := w ++ t :: w) C hCmem hDmem
      (by rw [plC_eq, submatrix_mul_equiv, Matching.legC_idem _ _ idem])
      (by rw [plD_eq, submatrix_mul_equiv, Matching.legD_idem idem])
      (by rw [plC_eq, conjTranspose_submatrix, Matching.legC_herm _ _ herm])
      (by rw [plD_eq, conjTranspose_submatrix, Matching.legD_herm herm]) hv
      (by rw [plC_eq, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id, Matching.legC_fix _ _ hpx fix])
      (by rw [plD_eq, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id, Matching.legD_fix fix])
  rw [plC_eq, plD_eq, submatrix_mul_equiv, submatrix_mul_equiv] at commCD
  exact Matching.coefficient_commute (siteParity S) (wordParity S) hpar heven (submatrix_inj (splitYXY t w) commCD)

/-! ### The matching Gram -/

/-- The embedding of the coordinates of `X` at a coordinate `y` of `w`. -/
def embedRow (X w : List (Fin S.types)) (y : WordSiteIdx S w) :
    Matrix (WordSiteIdx S (X ++ w)) (WordSiteIdx S (X ++ [])) ℂ :=
  Matrix.of fun m x => if m = (siteAppendEquiv S X w).symm ((siteAppendEquiv S X [] x).1, y) then 1 else 0

/-- The partial trace over `w` is the sum over the indices of `w`. -/
theorem ptraceW_eq_sum (X w : List (Fin S.types)) (O : Matrix (WordSiteIdx S (X ++ w)) (WordSiteIdx S (X ++ w)) ℂ) :
    ptraceW (L := L) X w O = ∑ y, (embedRow X w y)ᴴ * O * embedRow X w y := by
  classical
  ext x x'
  rw [ptraceW_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ((siteAppendEquiv S X w).symm ((siteAppendEquiv S X [] x').1, y))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ((siteAppendEquiv S X w).symm ((siteAppendEquiv S X [] x).1, y))]
    · simp [embedRow, conjTranspose_apply]
    · intro b _ hb; simp [embedRow, conjTranspose_apply, hb]
    · simp
  · intro b _ hb; simp [embedRow, hb]
  · simp

/-- The partial trace over a word of a positive semidefinite matrix is positive semidefinite. -/
theorem ptraceW_posSemidef (X w : List (Fin S.types))
    {O : Matrix (WordSiteIdx S (X ++ w)) (WordSiteIdx S (X ++ w)) ℂ} (hO : O.PosSemidef) :
    (ptraceW (L := L) X w O).PosSemidef := by
  rw [ptraceW_eq_sum]
  exact posSemidef_sum _ fun y _ => hO.conjTranspose_mul_mul_same _

/-- The matching Gram as a matrix of the word `[t, t]`. -/
def pairIdx (t : Fin S.types) : SiteIdx S t × SiteIdx S t ≃ WordSiteIdx S ([t, t] ++ []) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _).symm

/-- **The matching Gram of an actual projection is a multiple of a projection** (Lemmas 13.1 and 15.21). -/
theorem actual_gram {E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ}
    (hE : E ∈ CActual C (t :: w) (t :: w)) (idem : E * E = E) (herm : Eᴴ = E)
    (hpar : ∀ (x x' : SiteIdx S t) (y y' : WordSiteIdx S w), siteParity S x ≠ siteParity S x' →
      E (x, y) (x', y') = 0)
    (commAB : legA (X := SiteIdx S t) (Y := WordSiteIdx S w) E * legB (siteParity S) E =
      legB (siteParity S) E * legA E) :
    ∃ c : ℂ, Matching.matchingGram (X := SiteIdx S t) (Y := WordSiteIdx S w) E *
        Matching.matchingGram (X := SiteIdx S t) (Y := WordSiteIdx S w) E =
      c • Matching.matchingGram (X := SiteIdx S t) (Y := WordSiteIdx S w) E := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (WordSiteIdx S ([t, t] ++ w)) (WordSiteIdx S ([t, t] ++ w)) ℂ,
      P = legB (X := SiteIdx S t) (Y := WordSiteIdx S w) (siteParity S) E * legA E := ⟨_, rfl⟩
  have hPmem : P ∈ CActual C ([t, t] ++ w) ([t, t] ++ w) := by
    rw [hP]; exact CActual.mul_mem C (legB_mem C hE) (legA_mem C hE)
  have hPh : Pᴴ = P := by
    rw [hP, conjTranspose_mul, Matching.legA_herm herm, Matching.legB_herm _ herm, commAB]
  have hPP : P * P = P := by
    rw [hP]
    rw [show legB (siteParity S) E * legA E * (legB (siteParity S) E * legA E) =
        legB (siteParity S) E * (legA E * legB (siteParity S) E) * legA E by simp only [Matrix.mul_assoc],
      commAB, show legB (siteParity S) E * (legB (siteParity S) E * legA E) * legA E =
        (legB (siteParity S) E * legB (siteParity S) E) * (legA E * legA E) by simp only [Matrix.mul_assoc],
      Matching.legB_idem _ idem, Matching.legA_idem idem]
  have hPpsd : P.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self P
    rwa [hPh, hPP] at h
  obtain ⟨c, R, -, hRR, -, hG⟩ := CActual.r1 C (ptraceW_mem C [t, t] w hPmem) (ptraceW_posSemidef [t, t] w hPpsd)
  have hGG : ptraceW (L := L) [t, t] w P * ptraceW (L := L) [t, t] w P =
      (c : ℂ) • ptraceW (L := L) [t, t] w P := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, hRR, smul_smul]
  have hmG : Matching.matchingGram (X := SiteIdx S t) (Y := WordSiteIdx S w) E =
      (ptraceW (L := L) [t, t] w P).submatrix (pairIdx t) (pairIdx t) := by
    ext ⟨x1, x2⟩ ⟨x1', x2'⟩
    simp only [submatrix_apply]
    rw [ptraceW_apply, ← Matching.ptrace_legB_legA (siteParity S) hpar, hP]
    rfl
  refine ⟨c, ?_⟩
  rw [hmG, submatrix_mul_equiv, hGG]
  ext a b
  simp

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
