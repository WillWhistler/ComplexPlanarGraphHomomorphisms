module

public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Evaluation.Odd.Record.OpenEndAt
public import SymPlGH.Evaluation.Odd.Overlap.Programs.SiteKronLaws
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.RouteCompose

/-!
# The product of the neutral algebra of a word at a member

Lemma 15.24 (the product of neutral algebras by their supplied crossings in a fixed order convention; on a
neutral list `C_I = D_I H_I D_I` with the full restricted tracial metric; neutral left multiplication by a tensor
moves the unconsumed factors past the intervening letters by the symmetry and multiplies at the designated positions;
the unit used in the recursion); Lemma 15.17.

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.actual_eq_zero_of_dead_head`, `PhaseComp.wordMul_eq_zero_of_not_live`: an actual map into a word whose
  first piece is not read at the member vanishes (the member cuts the projection of that piece to zero), so the
  product of the neutral algebra of a word with a piece not read at the member is zero.
* `VerificationData.mulVal_assoc`, `VerificationData.mulVal_append`: the coordinates of the word product of matrix
  units are associative, and on a concatenation they are the coordinates on the two parts with the Koszul sign of the
  crossing; `VerificationData.wordMulMat_assoc` is the associativity of the word product site matrix.
* `VerificationData.leftMulMat`, `VerificationData.leftMulMat_conjTranspose`: left multiplication in site coordinates,
  and left multiplication by the adjoint is its adjoint (the site coordinates are orthonormal up to signs: the full
  restricted tracial metric); `VerificationData.rightMulMat_apply`, `VerificationData.siteUnit_eq_opCoordsOf`.
* `PhaseComp.NMor.wordMul_assoc`: **the product of the neutral algebra of a word is associative** as an actual map
  (Lemma 15.24: the product of `H_U` is composition), by `ω` on words of read pieces.
* `PhaseComp.NMor.moveBlock`, `PhaseComp.NMor.ω_moveBlock`: the block `W` carried right past the word `U` by the
  letter carried left, which reads as the graded block swap; `PhaseComp.NMor.wordMul_unit_left`,
  `PhaseComp.NMor.wordMul_unit_right`: the unit laws of a letter algebra (Lemma 15.24, the unit used in the recursion).
* `PhaseComp.lmul`, `PhaseComp.lmul_assoc`, `PhaseComp.lmul_ocomp`, `PhaseComp.sMul_assoc`: **left multiplication by an
  element of a word** on maps into its neutral word, associative for right-linear elements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators Kronecker

/-! ## The coordinates of the word product -/

namespace VerificationData

variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2}

/-- **The parity of a product of matrix units**: on a nonzero coordinate of the word product of `x` and `y` at `z`,
the parity of `z` is the parity of `x` plus the parity of `y`. -/
theorem wordParity_of_mulVal_ne_zero : ∀ (U : List (Fin np)) (z x y : WordSiteIdx (pieceSites spin parity) U),
    mulVal (𝕜 := ℂ) U z x y ≠ 0 → Overlap.wordParity (pieceSites spin parity) z =
      Overlap.wordParity (pieceSites spin parity) x + Overlap.wordParity (pieceSites spin parity) y
  | [], _, _, _, _ => by simp [Overlap.wordParity]
  | a :: U, ⟨z₁, zr⟩, ⟨x₁, xr⟩, ⟨y₁, yr⟩, h => by
    simp only [mulVal] at h
    have h₁ : x₁.2 = y₁.1 ∧ z₁ = (x₁.1, y₁.2) := by
      by_contra hc
      rw [ite_eq_right hc, zero_mul] at h
      exact h rfl
    have hr : mulVal (𝕜 := ℂ) U zr xr yr ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    have ih := wordParity_of_mulVal_ne_zero U zr xr yr hr
    simp only [Overlap.wordParity, ih, h₁.2, siteParity]
    rw [h₁.1]
    simp only [pieceSites]
    generalize parity a x₁.1.val = p₁
    generalize parity a y₁.1.val = p₂
    generalize parity a y₁.2.val = p₃
    generalize Overlap.wordParity (pieceSites spin parity) xr = p₄
    generalize Overlap.wordParity (pieceSites spin parity) yr = p₅
    revert p₁ p₂ p₃ p₄ p₅; decide

/-- On a nonzero coordinate of the product, the Koszul sign against the product is the sign against the two factors. -/
theorem sgn_mul_mulVal (U : List (Fin np)) (e : ZMod 2) (u x y : WordSiteIdx (pieceSites spin parity) U) :
    sgn ℂ (e * Overlap.wordParity (pieceSites spin parity) u) * mulVal U u x y =
      sgn ℂ (e * (Overlap.wordParity (pieceSites spin parity) x + Overlap.wordParity (pieceSites spin parity) y)) *
        mulVal U u x y := by
  by_cases h : mulVal (𝕜 := ℂ) U u x y = 0
  · rw [h, mul_zero, mul_zero]
  · rw [wordParity_of_mulVal_ne_zero U u x y h]

/-- **The word product of matrix units is associative**: `∑_u m(z; x, u) m(u; y, v) = ∑_u m(z; u, v) m(u; x, y)`,
with the Koszul signs (the sign exponent is bilinear in the parities). -/
theorem mulVal_assoc : ∀ (U : List (Fin np)) (z x y v : WordSiteIdx (pieceSites spin parity) U),
    ∑ u, mulVal (𝕜 := ℂ) U z x u * mulVal U u y v = ∑ u, mulVal U z u v * mulVal U u x y
  | [], z, x, y, v => by simp [mulVal]
  | a :: U, ⟨z₁, zr⟩, ⟨x₁, xr⟩, ⟨y₁, yr⟩, ⟨v₁, vr⟩ => by
    have ih := mulVal_assoc U zr xr yr vr
    have hL : ∑ u : WordSiteIdx (pieceSites spin parity) (a :: U),
        mulVal (a :: U) (z₁, zr) (x₁, xr) u * mulVal (a :: U) u (y₁, yr) (v₁, vr) =
        (if x₁.2 = y₁.1 ∧ z₁ = (x₁.1, v₁.2) ∧ y₁.2 = v₁.1 then
          sgn ℂ (siteParity (pieceSites spin parity) ((y₁.1, v₁.2) : SiteIdx (pieceSites spin parity) a) *
            Overlap.wordParity (pieceSites spin parity) xr) *
            sgn ℂ (siteParity (pieceSites spin parity) v₁ * Overlap.wordParity (pieceSites spin parity) yr) else 0) *
          ∑ u, mulVal U zr xr u * mulVal U u yr vr := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ((y₁.1, v₁.2) : SiteIdx (pieceSites spin parity) a)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ur _ => ?_
        simp only [mulVal]
        by_cases hc : x₁.2 = y₁.1 ∧ z₁ = (x₁.1, v₁.2) ∧ y₁.2 = v₁.1
        · obtain ⟨h1, h2, h3⟩ := hc
          simp only [h1, h2, h3, and_self, ite_true]
          ring
        · rw [ite_eq_right hc, zero_mul]
          by_cases h1 : x₁.2 = y₁.1 ∧ z₁ = (x₁.1, v₁.2)
          · have h3 : ¬ y₁.2 = v₁.1 := fun h3 => hc ⟨h1.1, h1.2, h3⟩
            simp only [and_true]
            rw [ite_eq_right h3, zero_mul, mul_zero]
          · rw [ite_eq_right h1, zero_mul, zero_mul]
      · intro u₁ _ hu
        refine Finset.sum_eq_zero fun ur _ => ?_
        simp only [mulVal]
        have h' : ¬ (y₁.2 = v₁.1 ∧ u₁ = (y₁.1, v₁.2)) := fun h => hu h.2
        rw [ite_eq_right h', zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ u : WordSiteIdx (pieceSites spin parity) (a :: U),
        mulVal (a :: U) (z₁, zr) u (v₁, vr) * mulVal (a :: U) u (x₁, xr) (y₁, yr) =
        (if x₁.2 = y₁.1 ∧ z₁ = (x₁.1, v₁.2) ∧ y₁.2 = v₁.1 then
          sgn ℂ (siteParity (pieceSites spin parity) v₁ *
            (Overlap.wordParity (pieceSites spin parity) xr + Overlap.wordParity (pieceSites spin parity) yr)) *
            sgn ℂ (siteParity (pieceSites spin parity) y₁ * Overlap.wordParity (pieceSites spin parity) xr) else 0) *
          ∑ u, mulVal U zr u vr * mulVal U u xr yr := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ((x₁.1, y₁.2) : SiteIdx (pieceSites spin parity) a)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ur _ => ?_
        simp only [mulVal]
        by_cases hc : x₁.2 = y₁.1 ∧ z₁ = (x₁.1, v₁.2) ∧ y₁.2 = v₁.1
        · obtain ⟨h1, h2, h3⟩ := hc
          simp only [h1, h2, h3, and_self, ite_true]
          have := sgn_mul_mulVal U (siteParity (pieceSites spin parity) v₁) ur xr yr
          calc sgn ℂ (siteParity (pieceSites spin parity) v₁ * Overlap.wordParity (pieceSites spin parity) ur) *
                mulVal U zr ur vr *
                (sgn ℂ (siteParity (pieceSites spin parity) y₁ * Overlap.wordParity (pieceSites spin parity) xr) *
                  mulVal U ur xr yr)
              = (sgn ℂ (siteParity (pieceSites spin parity) v₁ * Overlap.wordParity (pieceSites spin parity) ur) *
                  mulVal U ur xr yr) * (mulVal U zr ur vr *
                    sgn ℂ (siteParity (pieceSites spin parity) y₁ * Overlap.wordParity (pieceSites spin parity) xr)) :=
                by ring
            _ = _ := by rw [this]; ring
        · rw [ite_eq_right hc, zero_mul]
          by_cases h1 : y₁.2 = v₁.1 ∧ z₁ = (x₁.1, v₁.2)
          · have h3 : ¬ x₁.2 = y₁.1 := fun h3 => hc ⟨h3, h1.2, h1.1⟩
            simp only [and_true]
            rw [ite_eq_right h3, zero_mul, mul_zero]
          · have h1' : ¬ (((x₁.1, y₁.2) : SiteIdx (pieceSites spin parity) a).2 = v₁.1 ∧
                z₁ = (((x₁.1, y₁.2) : SiteIdx (pieceSites spin parity) a).1, v₁.2)) := fun h => h1 ⟨h.1, h.2⟩
            rw [ite_eq_right h1', zero_mul, zero_mul]
      · intro u₁ _ hu
        refine Finset.sum_eq_zero fun ur _ => ?_
        simp only [mulVal]
        have h' : ¬ (x₁.2 = y₁.1 ∧ u₁ = (x₁.1, y₁.2)) := fun h => hu h.2
        rw [ite_eq_right h', zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, ih]
    clear hL hR ih
    congr 1
    by_cases hc : x₁.2 = y₁.1 ∧ z₁ = (x₁.1, v₁.2) ∧ y₁.2 = v₁.1
    · obtain ⟨h1, h2, h3⟩ := hc
      simp only [h1, h2, h3, and_self, ite_true]
      rw [← sgn_add, ← sgn_add]
      congr 1
      simp only [siteParity, pieceSites]
      rw [h3]
      generalize parity a y₁.1.val = p₁
      generalize parity a v₁.1.val = p₂
      generalize parity a v₁.2.val = p₃
      generalize Overlap.wordParity (pieceSites spin parity) xr = q₁
      generalize Overlap.wordParity (pieceSites spin parity) yr = q₂
      revert p₁ p₂ p₃ q₁ q₂
      decide
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- **The word product of a concatenation**: the coordinates of the product on `P ++ Q` are those on `P` and on `Q`,
with the Koszul sign of the `Q` part of the first factor crossing the `P` part of the second. -/
theorem mulVal_append : ∀ (P Q : List (Fin np)) (z x y : WordSiteIdx (pieceSites spin parity) (P ++ Q)),
    mulVal (P ++ Q) z x y =
      mulVal P (Overlap.siteAppendEquiv (pieceSites spin parity) P Q z).1
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q x).1
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q y).1 *
        mulVal Q (Overlap.siteAppendEquiv (pieceSites spin parity) P Q z).2
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q x).2
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q y).2 *
        sgn ℂ (Overlap.wordParity (pieceSites spin parity) (Overlap.siteAppendEquiv (pieceSites spin parity) P Q x).2 *
          Overlap.wordParity (pieceSites spin parity) (Overlap.siteAppendEquiv (pieceSites spin parity) P Q y).1)
  | [], Q, z, x, y => by
    simp [mulVal, Overlap.siteAppendEquiv, Overlap.wordParity, sgn]
  | a :: P, Q, ⟨z₁, zr⟩, ⟨x₁, xr⟩, ⟨y₁, yr⟩ => by
    have ih := mulVal_append P Q zr xr yr
    have hx := SymPlGH.Evaluation.Odd.Record.wordParity_append (S := pieceSites spin parity) P Q xr
    change (if x₁.2 = y₁.1 ∧ z₁ = (x₁.1, y₁.2) then
        sgn ℂ (siteParity (pieceSites spin parity) y₁ * Overlap.wordParity (pieceSites spin parity) xr) else 0) *
        mulVal (P ++ Q) zr xr yr =
      ((if x₁.2 = y₁.1 ∧ z₁ = (x₁.1, y₁.2) then
        sgn ℂ (siteParity (pieceSites spin parity) y₁ *
          Overlap.wordParity (pieceSites spin parity) (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).1)
        else 0) * mulVal P (Overlap.siteAppendEquiv (pieceSites spin parity) P Q zr).1
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).1
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q yr).1) *
        mulVal Q (Overlap.siteAppendEquiv (pieceSites spin parity) P Q zr).2
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).2
          (Overlap.siteAppendEquiv (pieceSites spin parity) P Q yr).2 *
        sgn ℂ (Overlap.wordParity (pieceSites spin parity) (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).2 *
          (siteParity (pieceSites spin parity) y₁ +
            Overlap.wordParity (pieceSites spin parity) (Overlap.siteAppendEquiv (pieceSites spin parity) P Q yr).1))
    rw [ih, hx]
    split_ifs with hc
    · have e : ∀ (p q r s : ZMod 2), sgn ℂ (p * (q + r)) * sgn ℂ (r * s) =
          sgn ℂ (p * q) * sgn ℂ (r * (p + s)) := by
        intro p q r s
        rw [← sgn_add, ← sgn_add]
        congr 1
        ring
      rw [← mul_assoc, ← mul_assoc]
      calc _ = sgn ℂ (siteParity (pieceSites spin parity) y₁ *
                (Overlap.wordParity (pieceSites spin parity)
                    (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).1 +
                  Overlap.wordParity (pieceSites spin parity)
                    (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).2)) *
              sgn ℂ (Overlap.wordParity (pieceSites spin parity)
                  (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).2 *
                Overlap.wordParity (pieceSites spin parity)
                  (Overlap.siteAppendEquiv (pieceSites spin parity) P Q yr).1) *
              (mulVal P (Overlap.siteAppendEquiv (pieceSites spin parity) P Q zr).1
                (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).1
                (Overlap.siteAppendEquiv (pieceSites spin parity) P Q yr).1 *
              mulVal Q (Overlap.siteAppendEquiv (pieceSites spin parity) P Q zr).2
                (Overlap.siteAppendEquiv (pieceSites spin parity) P Q xr).2
                (Overlap.siteAppendEquiv (pieceSites spin parity) P Q yr).2) := by ring
        _ = _ := by rw [e]; ring
    · simp

/-- **The word product site matrix is associative**, along the reassociation of the coordinates of `U U U`. -/
theorem wordMulMat_assoc (U : List (Fin np)) :
    (wordMulMat U : SiteMatrix ℂ (pieceSites spin parity) (U ++ U) U) *
        siteKron (1 : SiteMatrix ℂ (pieceSites spin parity) U U) (wordMulMat U) =
      ((wordMulMat U : SiteMatrix ℂ (pieceSites spin parity) (U ++ U) U) *
        siteKron (wordMulMat U) (1 : SiteMatrix ℂ (pieceSites spin parity) U U)).submatrix id
          (Overlap.KronLaws.reassoc (S := pieceSites spin parity) U U U) := by
  ext z w
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, siteKron, Matrix.kroneckerMap_apply, wordMulMat,
    Matrix.of_apply, Overlap.KronLaws.reassoc, Equiv.apply_symm_apply]
  rw [← (Overlap.siteAppendEquiv (pieceSites spin parity) U U).symm.sum_comp,
    ← (Overlap.siteAppendEquiv (pieceSites spin parity) U U).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
  exact mulVal_assoc U _ _ _ _

/-- The coordinate vector of a site coordinate `x` of a word. -/
def siteUnitVec (U : List (Fin np)) (x : WordSiteIdx (pieceSites spin parity) U) :
    SiteMatrix ℂ (pieceSites spin parity) [] U :=
  Matrix.of fun y _ => if y = x then 1 else 0

/-- **Left multiplication in site coordinates**: the word product site matrix with the left factor `X` (the fibre image
of `m (x ⊗ 1)` for a state `x` read as `X`). -/
def leftMulMat (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    SiteMatrix ℂ (pieceSites spin parity) U U :=
  Matrix.of fun y (x : WordSiteIdx (pieceSites spin parity) U) =>
    ((wordMulMat U : SiteMatrix ℂ (pieceSites spin parity) (U ++ U) U) *
      siteKron (opCoordsOf parity U X) (1 : SiteMatrix ℂ (pieceSites spin parity) U U)) y x

/-- **The entries of left multiplication in site coordinates**: the column at `x` is the coordinate vector of `X E_x`,
`E_x` the operator of the coordinate vector of `x`. -/
theorem leftMulMat_apply (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ)
    (y x : WordSiteIdx (pieceSites spin parity) U) :
    leftMulMat U X y x = opCoordsOf parity U (X * opOf U (siteUnitVec U x)) y () := by
  rw [← opCoordsOf_mul, opCoordsOf_opOf]
  simp only [leftMulMat, Matrix.of_apply, Matrix.mul_apply, siteKron, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2

/-- The operator of a coordinate vector: the signed matrix unit at its row and column tuples. -/
theorem opOf_siteUnitVec (U : List (Fin np)) (x : WordSiteIdx (pieceSites spin parity) U)
    (s s' : WordIdx spin U) :
    opOf U (siteUnitVec U x) s s' =
      if s = spinorDensity.rowOf x ∧ s' = spinorDensity.colOf x then sgn ℂ (spinorDensity.signExp x) else 0 := by
  unfold opOf siteUnitVec
  simp only [Matrix.of_apply]
  by_cases h : s = spinorDensity.rowOf x ∧ s' = spinorDensity.colOf x
  · obtain ⟨rfl, rfl⟩ := h
    rw [siteIdx_rowOf_colOf]
    simp
  · have hne : siteIdx (parity := parity) s s' ≠ x := by
      intro he
      apply h
      rw [← he, rowOf_siteIdx, colOf_siteIdx]
      exact ⟨rfl, rfl⟩
    simp [hne, h]

/-- **Left multiplication by the adjoint is the adjoint of left multiplication** in site coordinates (the full
restricted tracial metric of Lemma 15.24: the site coordinates are orthonormal up to signs). -/
theorem leftMulMat_conjTranspose (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    leftMulMat (parity := parity) U Xᴴ = (leftMulMat (parity := parity) U X)ᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply, leftMulMat_apply, leftMulMat_apply]
  unfold opCoordsOf
  simp only [Matrix.of_apply, Matrix.mul_apply, opOf_siteUnitVec, Matrix.conjTranspose_apply, mul_ite, mul_zero]
  by_cases hc : spinorDensity.colOf y = spinorDensity.colOf x
  · simp only [hc, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul', star_sgn]
    ring
  · have hc' : ¬ spinorDensity.colOf x = spinorDensity.colOf y := fun h => hc h.symm
    simp [hc, hc']

/-- **Right multiplication in site coordinates**: the word product site matrix with the right factor `Z` sends the
coordinate `(x, ())` to the coordinate vector of `E_x Z`. -/
theorem rightMulMat_apply (U : List (Fin np)) (Z : Matrix (WordIdx spin U) (WordIdx spin U) ℂ)
    (y x : WordSiteIdx (pieceSites spin parity) U) :
    ((wordMulMat U : SiteMatrix ℂ (pieceSites spin parity) (U ++ U) U) *
        siteKron (1 : SiteMatrix ℂ (pieceSites spin parity) U U) (opCoordsOf parity U Z))
        y ((Overlap.siteAppendEquiv (pieceSites spin parity) U []).symm (x, ())) =
      opCoordsOf parity U (opOf U (siteUnitVec U x) * Z) y () := by
  rw [← opCoordsOf_mul, opCoordsOf_opOf]
  simp only [Matrix.mul_apply, siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2

/-- The unit of a site is the coordinate vector of the identity. -/
theorem siteUnit_eq_opCoordsOf (a : Fin np) :
    (Overlap.siteUnit (S := pieceSites spin parity) a : SiteMatrix ℂ (pieceSites spin parity) [] [a]) =
      opCoordsOf parity [a] 1 := by
  ext y u
  obtain ⟨y₁, ⟨⟩⟩ := y
  simp only [Overlap.siteUnit, opCoordsOf, Matrix.of_apply, spinorDensity.signExp, spinorDensity.rowOf,
    spinorDensity.colOf, Overlap.wordParity, mul_zero, add_zero, Matrix.one_apply, Prod.mk.injEq, and_true]
  simp [sgn]

end VerificationData

/-! ## Site coordinates along equalities of words -/

section Casts

variable {S : Overlap.SiteAlphabet}

/-- Casting a site index of `t :: X` along `X = Y` keeps the head and casts the tail. -/
theorem cast_site_cons (t : Fin S.types) {X Y : List (Fin S.types)} (e : X = Y)
    (h : WordSiteIdx S (t :: X) = WordSiteIdx S (t :: Y)) (u : WordSiteIdx S (t :: X)) :
    cast h u = (u.1, cast (congrArg (WordSiteIdx S) e) u.2) := by
  subst e
  rfl

/-- Casting a split site index of `X ++ Y` along `Y = Y'` casts the second part. -/
theorem cast_site_append_right {X Y Y' : List (Fin S.types)} (e : Y = Y')
    (h : WordSiteIdx S (X ++ Y) = WordSiteIdx S (X ++ Y')) (x : WordSiteIdx S X) (y : WordSiteIdx S Y) :
    cast h ((Overlap.siteAppendEquiv S X Y).symm (x, y)) =
      (Overlap.siteAppendEquiv S X Y').symm (x, cast (congrArg (WordSiteIdx S) e) y) := by
  subst e
  rfl

/-- The reassociation of site coordinates is the cast along `List.append_assoc`. -/
theorem cast_site_assoc (X Y Z : List (Fin S.types))
    (h : WordSiteIdx S (X ++ (Y ++ Z)) = WordSiteIdx S ((X ++ Y) ++ Z))
    (x : WordSiteIdx S X) (y : WordSiteIdx S Y) (z : WordSiteIdx S Z) :
    cast h ((Overlap.siteAppendEquiv S X (Y ++ Z)).symm (x, (Overlap.siteAppendEquiv S Y Z).symm (y, z))) =
      (Overlap.siteAppendEquiv S (X ++ Y) Z).symm ((Overlap.siteAppendEquiv S X Y).symm (x, y), z) := by
  have e := Overlap.KronLaws.reassoc_eq_cast X Y Z
    ((Overlap.siteAppendEquiv S X (Y ++ Z)).symm (x, (Overlap.siteAppendEquiv S Y Z).symm (y, z)))
  have e' : cast h ((Overlap.siteAppendEquiv S X (Y ++ Z)).symm (x, (Overlap.siteAppendEquiv S Y Z).symm (y, z))) =
      cast (congrArg (WordSiteIdx S) (List.append_assoc X Y Z).symm)
        ((Overlap.siteAppendEquiv S X (Y ++ Z)).symm (x, (Overlap.siteAppendEquiv S Y Z).symm (y, z))) := rfl
  rw [e', ← e]
  simp [Overlap.KronLaws.reassoc]

/-- The reassociation of site coordinates the other way. -/
theorem cast_site_assoc_symm (X Y Z : List (Fin S.types))
    (h : WordSiteIdx S ((X ++ Y) ++ Z) = WordSiteIdx S (X ++ (Y ++ Z)))
    (x : WordSiteIdx S X) (y : WordSiteIdx S Y) (z : WordSiteIdx S Z) :
    cast h ((Overlap.siteAppendEquiv S (X ++ Y) Z).symm ((Overlap.siteAppendEquiv S X Y).symm (x, y), z)) =
      (Overlap.siteAppendEquiv S X (Y ++ Z)).symm (x, (Overlap.siteAppendEquiv S Y Z).symm (y, z)) := by
  rw [← cast_site_assoc X Y Z h.symm x y z, cast_cast, cast_eq]

/-- The empty word on the right of site coordinates. -/
theorem cast_site_append_nil : ∀ (W : List (Fin S.types)) (h : WordSiteIdx S (W ++ []) = WordSiteIdx S W)
    (w : WordSiteIdx S W), cast h ((Overlap.siteAppendEquiv S W []).symm (w, ())) = w
  | [], _, _ => rfl
  | t :: W, h, ⟨w₁, w'⟩ => by
    rw [VerificationData.siteAppendEquiv_symm_cons, cast_site_cons t (List.append_nil W) h]
    simp only [cast_site_append_nil W _ w']

/-- Casting a site index of `W` to `W ++ []` pairs it with the unique index of the empty word. -/
theorem cast_site_append_nil_symm (W : List (Fin S.types)) (h : WordSiteIdx S W = WordSiteIdx S (W ++ []))
    (w : WordSiteIdx S W) : cast h w = (Overlap.siteAppendEquiv S W []).symm (w, ()) := by
  have e := cast_site_append_nil W h.symm w
  calc cast h w = cast h (cast h.symm ((Overlap.siteAppendEquiv S W []).symm (w, ()))) := by rw [e]
    _ = _ := by rw [cast_cast, cast_eq]

end Casts

/-! ## Words with a piece not read at the member -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **An actual map into a word whose first piece is not read at the member vanishes**: the member cuts the projection
of that piece to zero, and the actual maps are cut by the member and compressed by the projections. -/
theorem actual_eq_zero_of_dead_head (hA : A.Laws) {X W : List (Fin V.pieces)} {a : Fin V.pieces}
    (f : R.OMap (A.nw X) (A.nw (a :: W))) (hf : f ∈ C.actual X (a :: W)) (ha : ¬ C.Live a) : f = 0 := by
  have h1 : ocut R C.comp (A.projWord (a :: W)) = 0 := by
    have e := hA.projWord_append [a] W
    rw [show A.projWord (a :: W) = A.projWord ([a] ++ W) from rfl, e, ocut_ocast,
      ← otensor_ocut_left laws C.comp_central, C.dead_zero a ha, otensor_zero_left, ocast_zero]
  calc f = ocut R C.comp f := (C.actual_cut _ _ f hf).symm
    _ = ocut R C.comp (ocomp laws (A.projWord (a :: W)) (ocomp laws f (A.projWord X))) := by
        rw [C.actual_proj _ _ f hf]
    _ = ocomp laws (ocut R C.comp (A.projWord (a :: W))) (ocomp laws f (A.projWord X)) := ocut_ocomp laws _ _ _
    _ = 0 := by rw [h1, PhaseWire.ocomp_zero_left']

/-- **The product of the neutral algebra of a word with a piece not read at the member is zero.** -/
theorem wordMul_eq_zero_of_not_live (hA : A.Laws) :
    ∀ U : List (Fin V.pieces), ¬ C.LiveWord U → (NMor.wordMul C U).1 = 0
  | [], h => absurd C.liveWord_nil h
  | a :: U, h => by
    by_cases ha : C.Live a
    · have hU : ¬ C.LiveWord U := fun hU => h ((C.liveWord_cons_iff a U).2 ⟨ha, hU⟩)
      have ih := wordMul_eq_zero_of_not_live hA U hU
      show ocomp laws ((NMor.mul C a).tensor (NMor.wordMul C U)).1
        ((NMor.id C [a]).tensor (NMor.moveLeft C a U U)).1 = 0
      have h0 : ((NMor.mul C a).tensor (NMor.wordMul C U)).1 = 0 := by
        show ocast R _ _ (otensor laws (NMor.mul C a).1 (NMor.wordMul C U).1) = 0
        have hz : otensor laws (NMor.mul C a).1 (NMor.wordMul C U).1 = 0 := by
          rw [ih]
          have := otensor_smul_right (laws := laws) (0 : L.K) (NMor.mul C a).1 (0 : R.OMap (A.nw (U ++ U)) (A.nw U))
          simpa using this
        rw [hz, ocast_zero]
      rw [h0, PhaseWire.ocomp_zero_left']
    · exact actual_eq_zero_of_dead_head hA _ (NMor.wordMul C (a :: U)).2 ha

/-! ## Associativity of the product of the neutral algebra -/

/-- The fibre reading of a map whose source word is rewritten along an equality of words. -/
theorem NMor.ω_castSrc {W W' X : List (Fin V.pieces)} (h : W = W') (f : C.NMor W' X) :
    (NMor.castSrc C h f).ω =
      f.ω.submatrix _root_.id (cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) h)) := by
  subst h
  rfl

/-- The map whose source word is rewritten has the rewritten value. -/
theorem NMor.heq_castSrc {W W' X : List (Fin V.pieces)} (h : W = W') (f : C.NMor W' X) :
    HEq (NMor.castSrc C h f).1 f.1 := by
  subst h
  rfl

/-- **The product of the neutral algebra of a word is associative** (Lemma 15.24: the product of `H_U` is
composition): `m (1 ⊗ m) = m (m ⊗ 1)` along the reassociation of `U U U`, by `ω` on a word of read pieces; on a word
with a piece not read at the member both sides vanish. -/
theorem NMor.wordMul_assoc (hA : A.Laws) (U : List (Fin V.pieces)) :
    (NMor.wordMul C U).comp ((NMor.id C U).tensor (NMor.wordMul C U)) =
      NMor.castSrc C (List.append_assoc U U U).symm
        ((NMor.wordMul C U).comp ((NMor.wordMul C U).tensor (NMor.id C U))) := by
  by_cases hU : C.LiveWord U
  · refine NMor.ω_injective ?_
    rw [NMor.ω_castSrc, NMor.ω_comp, NMor.ω_comp, NMor.ω_tensor, NMor.ω_tensor, NMor.ω_id U hU,
      NMor.ω_wordMul_eq U hU, VerificationData.wordMulMat_assoc U]
    ext z w
    simp only [Matrix.submatrix_apply, _root_.id]
    rw [Overlap.KronLaws.reassoc_eq_cast]
  · have h0 := wordMul_eq_zero_of_not_live (C := C) hA U hU
    apply Subtype.ext
    have e1 : ((NMor.wordMul C U).comp ((NMor.id C U).tensor (NMor.wordMul C U))).1 = 0 := by
      show ocomp laws (NMor.wordMul C U).1 _ = 0
      rw [h0, PhaseWire.ocomp_zero_left']
    have e2 : ((NMor.wordMul C U).comp ((NMor.wordMul C U).tensor (NMor.id C U))).1 = 0 := by
      show ocomp laws (NMor.wordMul C U).1 _ = 0
      rw [h0, PhaseWire.ocomp_zero_left']
    have key : ∀ {W W' : List (Fin V.pieces)} (h : W = W') (f : C.NMor W' U), f.1 = 0 →
        (NMor.castSrc C h f).1 = 0 := by
      intro W W' h f hf
      subst h
      exact hf
    rw [e1, key _ _ e2]

/-! ## The block carried past a word, the units, and the product of a concatenation -/

variable (C) in
/-- **The block `W` carried right past the word `U`** at the member (`U` carried left past `W` letter by letter by the
letter carried left): `W U → U W`. -/
def NMor.moveBlock (W : List (Fin V.pieces)) : ∀ U : List (Fin V.pieces), C.NMor (W ++ U) (U ++ W)
  | [] => NMor.castSrc C (List.append_nil W) (NMor.id C W)
  | a :: U => ((NMor.id C [a]).tensor (NMor.moveBlock W U)).comp (NMor.moveLeft C a W U)

/-- **The block carried past a word in the fibre is the graded block swap**: on words of read pieces it sends the
coordinate `(w, u)` to `(u, w)` with the sign `(-1)^{|w| |u|}`. -/
theorem NMor.ω_moveBlock (W : List (Fin V.pieces)) (hW : C.LiveWord W) :
    ∀ (U : List (Fin V.pieces)), C.LiveWord U →
      ∀ (w : WordSiteIdx (pieceSites V.spin V.parity) W) (u : WordSiteIdx (pieceSites V.spin V.parity) U)
        (y : WordSiteIdx (pieceSites V.spin V.parity) (U ++ W)),
        (NMor.moveBlock C W U).ω y ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w, u)) =
          if y = (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (u, w) then
            sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w *
              Overlap.wordParity (pieceSites V.spin V.parity) u)
          else 0
  | [], _, w, u, y => by
    cases u
    rw [NMor.moveBlock, NMor.ω_castSrc, NMor.ω_id W hW]
    simp only [Matrix.submatrix_apply, _root_.id, Matrix.one_apply]
    rw [cast_site_append_nil]
    simp only [Overlap.wordParity, mul_zero]
    simp only [sgn, ite_true]
    rfl
  | a :: U, hU, w, ⟨u₁, u'⟩, y => by
    have ha : C.Live a := ((C.liveWord_cons_iff a U).1 hU).1
    have hU' : C.LiveWord U := ((C.liveWord_cons_iff a U).1 hU).2
    obtain ⟨hm₁, hm₂⟩ := VerificationData.moveIdx_append a W U w u₁ u'
    have e1 : (NMor.moveBlock C W (a :: U)).ω y
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W (a :: U)).symm (w, (u₁, u'))) =
        ∑ m : WordSiteIdx (pieceSites V.spin V.parity) (a :: (W ++ U)),
          ((NMor.id C [a]).tensor (NMor.moveBlock C W U)).ω y m *
            (NMor.moveLeft C a W U).ω m
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W (a :: U)).symm (w, (u₁, u'))) := by
      rw [NMor.moveBlock, NMor.ω_comp, Matrix.mul_apply]
      rfl
    rw [e1, Finset.sum_eq_single (VerificationData.moveIdx a W U
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W (a :: U)).symm (w, (u₁, u'))))]
    · rw [NMor.ω_moveLeft a ha W U hW hU', ite_eq_left rfl, hm₁, hm₂, NMor.ω_tensor]
      obtain ⟨y₁, y'⟩ := y
      rw [VerificationData.siteKron_cons_apply, NMor.ω_id [a] (liveWord_single ha),
        NMor.ω_moveBlock W hW U hU' w u' y', VerificationData.siteAppendEquiv_symm_cons]
      simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
      by_cases h₁ : y₁ = u₁
      · by_cases h₂ : y' = (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (u', w)
        · simp only [h₁, h₂, ite_true, one_mul, Overlap.wordParity]
          rw [← sgn_add]
          congr 1
          ring
        · simp [h₂]
      · simp [h₁]
    · intro m _ hm
      rw [NMor.ω_moveLeft a ha W U hW hU', ite_eq_right hm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **The unit laws of a letter algebra** (Lemma 15.24, the unit used in the recursion): `m (u ⊗ 1) = 1`. -/
theorem NMor.wordMul_unit_left (hA : A.Laws) (b : Fin V.pieces) :
    (NMor.wordMul C [b]).comp ((NMor.unit C b).tensor (NMor.id C [b])) = NMor.id C [b] := by
  by_cases hb : C.Live b
  · refine NMor.ω_injective ?_
    rw [NMor.ω_comp, NMor.ω_tensor, NMor.ω_unit b hb, NMor.ω_id [b] (liveWord_single hb),
      NMor.ω_wordMul_eq [b] (liveWord_single hb), VerificationData.siteUnit_eq_opCoordsOf]
    ext y x
    have h := VerificationData.leftMulMat_apply (parity := V.parity) [b] 1 y x
    simp only [VerificationData.leftMulMat, Matrix.of_apply, Matrix.one_mul, opCoordsOf_opOf] at h
    rw [h]
    simp [VerificationData.siteUnitVec, Matrix.one_apply]
  · apply Subtype.ext
    have h0 : (NMor.id C [b]).1 = 0 := actual_eq_zero_of_dead_head hA _ (NMor.id C [b]).2 hb
    have hu : (NMor.unit C b).1 = 0 := actual_eq_zero_of_dead_head hA _ (NMor.unit C b).2 hb
    show ocomp laws (NMor.wordMul C [b]).1 (ocast R _ _ (otensor laws (NMor.unit C b).1 (NMor.id C [b]).1)) = _
    rw [hu, otensor_zero_left, ocast_zero, ocomp_zero_right, h0]

/-- **The unit laws of a letter algebra** (Lemma 15.24, the unit used in the recursion): `m (1 ⊗ u) = 1`. -/
theorem NMor.wordMul_unit_right (hA : A.Laws) (b : Fin V.pieces) :
    (NMor.wordMul C [b]).comp ((NMor.id C [b]).tensor (NMor.unit C b)) = NMor.id C [b] := by
  by_cases hb : C.Live b
  · refine NMor.ω_injective ?_
    rw [NMor.ω_comp, NMor.ω_tensor, NMor.ω_unit b hb, NMor.ω_id [b] (liveWord_single hb),
      NMor.ω_wordMul_eq [b] (liveWord_single hb), VerificationData.siteUnit_eq_opCoordsOf]
    ext y x
    have h := VerificationData.rightMulMat_apply (parity := V.parity) [b] 1 y x
    simp only [Matrix.mul_one, opCoordsOf_opOf] at h
    exact h.trans (by simp [VerificationData.siteUnitVec, Matrix.one_apply])
  · apply Subtype.ext
    have h0 : (NMor.id C [b]).1 = 0 := actual_eq_zero_of_dead_head hA _ (NMor.id C [b]).2 hb
    show ocomp laws (NMor.wordMul C [b]).1 (ocast R _ _ (otensor laws (NMor.id C [b]).1 (NMor.unit C b).1)) = _
    rw [h0, otensor_zero_left, ocast_zero, ocomp_zero_right]

/-! ## Associativity of the product of the elements of a word -/

/-- **The identity of a word fixes the actual maps into it.** -/
theorem id_ocomp_actual (hA : A.Laws) {X U : List (Fin V.pieces)} {f : R.OMap (A.nw X) (A.nw U)}
    (hf : f ∈ C.actual X U) : ocomp laws (NMor.id C U).1 f = f := by
  show ocomp laws (ocut R C.comp (A.projWord U)) f = f
  rw [← ocut_ocomp, (PhaseWire.projWord_comp_actual hA hf).1, C.actual_cut _ _ f hf]

/-- **The identity of a word fixes the open-end elements cut by the member.** -/
theorem id_ocomp_of_cut {U : List (Fin V.pieces)} {x : A.St U} (hx : A.IsOE U x) (hxc : ocut R C.comp x = x) :
    ocomp laws (NMor.id C U).1 x = x := by
  show ocomp laws (ocut R C.comp (A.projWord U)) x = x
  rw [← ocut_ocomp, hx.2.2, hxc]

/-- **The identity of a word fixes a product at the member.** -/
theorem id_ocomp_sMul (hA : A.Laws) (U : List (Fin V.pieces)) (x y : A.St U) :
    ocomp laws (NMor.id C U).1 (C.sMul U x y) = C.sMul U x y := by
  rw [sMul, ocomp_assoc, id_ocomp_actual hA (NMor.wordMul C U).2]

variable (C) in
/-- **Left multiplication by an element of a word** at the member, on maps into its neutral word: `w ↦ m (x ⊗ w)`
(Lemma 15.24, neutral left multiplication; Lemma 15.24, the compressed neutral objects `C_I`). -/
def lmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U)) :
    R.OMap B (A.nw U) :=
  ocomp laws (NMor.wordMul C U).1 (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append U U).symm (otensor laws x w))

/-- The product of two elements is left multiplication on the second. -/
theorem sMul_eq_lmul (U : List (Fin V.pieces)) (x y : A.St U) : C.sMul U x y = lmul C U x y := rfl

/-- **The identity of a word fixes a left multiplication.** -/
theorem id_ocomp_lmul (hA : A.Laws) (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U)
    (w : R.OMap B (A.nw U)) : ocomp laws (NMor.id C U).1 (lmul C U x w) = lmul C U x w := by
  rw [lmul, ocomp_assoc, id_ocomp_actual hA (NMor.wordMul C U).2]

/-- **A left multiplication is cut by the member.** -/
theorem ocut_lmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U)) :
    ocut R C.comp (lmul C U x w) = lmul C U x w := by
  rw [lmul, ocut_ocomp, C.actual_cut _ _ _ (NMor.wordMul C U).2]

/-- A left multiplication is left-linear. -/
theorem leftLinear_lmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U)) :
    R.LeftLinear (lmul C U x w) :=
  R.leftLinear_compNode laws (C.actual_bimodule _ (NMor.wordMul C U).2).1 _

/-- A left multiplication of right-linear maps is right-linear. -/
theorem olin_lmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} {x : A.St U} {w : R.OMap B (A.nw U)}
    (hx : R.OLin laws x) (hw : R.OLin laws w) : R.OLin laws (lmul C U x w) :=
  olin_ocomp (C.actual_bimodule _ (NMor.wordMul C U).2).2.2 (olin_ocast _ _ (olin_otensor hx hw))

/-- **A left multiplication along a rewriting of the source word.** -/
theorem lmul_ocast (U : List (Fin V.pieces)) {B B' : List (Fin R.letters)} (h : B = B') (x : A.St U)
    (w : R.OMap B (A.nw U)) : lmul C U x (ocast R h rfl w) = ocast R h rfl (lmul C U x w) := by
  subst h
  rfl

/-- **Left multiplication commutes with composition on the right**, for a factor `w` commuting with the left
multiplications of `R` and a left-linear `g`: `m (x ⊗ w) ∘ g = m (x ⊗ (w ∘ g))`. -/
theorem lmul_ocomp (U : List (Fin V.pieces)) {B B' : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U))
    (g : R.OMap B' B) (hw : R.LeftComm laws w) (hg : R.LeftLinear g) :
    ocomp laws (lmul C U x w) g = lmul C U x (ocomp laws w g) := by
  rw [lmul, lmul, ← ocomp_assoc]
  congr 1
  have e1 : otensor laws x (ocomp laws w g) =
      ocomp laws (otensor laws x w) (otensor laws (oid laws (A.nw [])) g) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) hw, ocomp_oid_right]
  rw [e1]
  apply eq_of_heq
  have e0 : A.nw [] ++ B = B := by rw [A.nw_nil]; rfl
  have e0' : A.nw [] ++ B' = B' := by rw [A.nw_nil]; rfl
  have h1 : HEq (otensor laws (oid laws (A.nw [])) g) (otensor laws (oid laws ([] : List (Fin R.letters))) g) :=
    heq_otensor A.nw_nil A.nw_nil rfl rfl (heq_oid A.nw_nil) HEq.rfl
  have hf : HEq g (otensor laws (oid laws (A.nw [])) g) := (h1.trans (heq_of_eq (oid_nil_otensor laws g hg))).symm
  exact (heq_ocomp e0'.symm e0.symm (A.nw_append U U) (heq_ocast _ _ _) hf).trans (heq_ocast _ _ _).symm

/-- **Left multiplication is associative** (Section 15): for right-linear `x`, `y` with `x` fixed by the identity
of the word, and `w` fixed by the identity, `(x y) w = x (y w)`. -/
theorem lmul_assoc (hA : A.Laws) (U : List (Fin V.pieces)) {B : List (Fin R.letters)} {x y : A.St U}
    (w : R.OMap B (A.nw U)) (hx : R.OLin laws x) (hy : R.OLin laws y) (hxi : ocomp laws (NMor.id C U).1 x = x)
    (hwi : ocomp laws (NMor.id C U).1 w = w) :
    lmul C U (C.sMul U x y) w = lmul C U x (lmul C U y w) := by
  have hm := C.actual_bimodule _ (NMor.wordMul C U).2
  have hi := C.actual_bimodule _ (NMor.id C U).2
  have hxy : R.OLin laws (A.sTen x y) := olin_ocast _ _ (olin_otensor hx hy)
  have eB : A.nw [] ++ B = B := by rw [A.nw_nil]; rfl
  have hL : lmul C U (C.sMul U x y) w = ocomp laws
      ((NMor.wordMul C U).comp ((NMor.wordMul C U).tensor (NMor.id C U))).1
      (ocast R eB (A.nw_append (U ++ U) U).symm (otensor laws (A.sTen x y) w)) := by
    show ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws (ocomp laws (NMor.wordMul C U).1
      (A.sTen x y)) w)) = ocomp laws (ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws
        (NMor.wordMul C U).1 (NMor.id C U).1))) _
    conv_lhs => rw [← hwi, ← otensor_ocomp laws _ _ _ _ hxy hi.2.1]
    rw [ocast_ocomp laws _ (A.nw_append (U ++ U) U).symm, ocomp_assoc]
  have hR : lmul C U x (lmul C U y w) = ocomp laws
      ((NMor.wordMul C U).comp ((NMor.id C U).tensor (NMor.wordMul C U))).1
      (ocast R eB (A.nw_append U (U ++ U)).symm (otensor laws x
        (ocast R eB (A.nw_append U U).symm (otensor laws y w)))) := by
    show ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws x (ocomp laws (NMor.wordMul C U).1
      (ocast R _ _ (otensor laws y w))))) = ocomp laws (ocomp laws (NMor.wordMul C U).1 (ocast R _ _
        (otensor laws (NMor.id C U).1 (NMor.wordMul C U).1))) _
    conv_lhs => rw [← hxi, ← otensor_ocomp laws _ _ _ _ hx hm.2.1]
    rw [ocast_ocomp laws _ (A.nw_append U (U ++ U)).symm, ocomp_assoc]
  rw [hL, hR, NMor.wordMul_assoc hA U]
  apply eq_of_heq
  have e0 : A.nw [] = A.nw [] ++ A.nw [] := by rw [A.nw_nil]; rfl
  refine heq_ocomp rfl (congrArg A.nw (List.append_assoc U U U)) rfl (NMor.heq_castSrc _ _).symm ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  refine (heq_otensor e0 (A.nw_append U U) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
  refine (heq_otensor_assoc x y w).trans ?_
  exact heq_otensor rfl rfl eB (A.nw_append U U).symm HEq.rfl (heq_ocast _ _ _).symm

/-- **The product of the elements of a word at the member is associative** (Section 15). -/
theorem sMul_assoc (hA : A.Laws) (U : List (Fin V.pieces)) {x y z : A.St U} (hx : R.OLin laws x)
    (hy : R.OLin laws y) (hxi : ocomp laws (NMor.id C U).1 x = x) (hzi : ocomp laws (NMor.id C U).1 z = z) :
    C.sMul U (C.sMul U x y) z = C.sMul U x (C.sMul U y z) :=
  lmul_assoc hA U z hx hy hxi hzi

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
