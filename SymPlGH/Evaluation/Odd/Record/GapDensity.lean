module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTensor
public import SymPlGH.Evaluation.Odd.Record.InsertSpinor

/-!
# The density of a spinor put in the gap of another

Theorem 15.20 (an operator `1_(T_1) ⊗ J ⊗ 1_(T_2)` acts on the factors of an interval; the density of a tree state is
the product of the block densities, ordered by the super flip).

The spinor `ξ` put in the gap of `φ` (`gapSpinor`) is, at `(s_l, s_m, s_r)`, `(-1)^{|s_m| |s_r|} φ(s_l, s_r) ξ(s_m)`
(`gapSpinor_apply`). Its graded density at the coordinate `(y_l, y_m, y_r)` is the product of the density of `ξ`
at `y_m` and that of `φ` at `(y_l, y_r)` when the density of `ξ` is even (`spinorDensity_gapSpinor`): the Koszul
exponent of the concatenation (`signExp_append`) differs from the two exponents by `|s'_l| |y_m| + |s'_m| |y_r|`,
the first term vanishing on the even support of `ξ` and the second being the sign of the super flip at the row
and the column.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx siteAppendEquiv wordParity sgn)

namespace VerificationData
open VerShared (idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The spin parity of a spinor index is its index parity. -/
theorem spinParity_eq_idxParity : ∀ {U : List (Fin V.pieces)} (s : WordIdx V.spin U),
    Spinor.Homogeneous.spinParity V.parity s = idxParity s
  | [], _ => rfl
  | _ :: _, s => by
    simp only [Spinor.Homogeneous.spinParity, idxParity, spinParity_eq_idxParity s.2]

/-- **The spinor put in a gap, in closed form**: at `(s_l, s_m, s_r)` it is `(-1)^{|s_m| |s_r|} φ(s_l, s_r) ξ(s_m)`. -/
theorem gapSpinor_apply (Ur Um : List (Fin V.pieces)) :
    ∀ (Ul : List (Fin V.pieces)) (φ : Spinor V.spin (Ul ++ Ur)) (ξ : Spinor V.spin Um)
      (sl : WordIdx V.spin Ul) (sm : WordIdx V.spin Um) (sr : WordIdx V.spin Ur),
      gapSpinor V.parity Ul Ur Um φ ξ
          ((appendEquiv V.spin (Ul ++ Um) Ur).symm ((appendEquiv V.spin Ul Um).symm (sl, sm), sr)) =
        sgn ℂ (idxParity sm * idxParity sr) * (φ ((appendEquiv V.spin Ul Ur).symm (sl, sr)) * ξ sm)
  | [], φ, ξ, sl, sm, sr => by
    simp only [gapSpinor, spinParity_eq_idxParity]
    erw [Equiv.apply_symm_apply]
    rfl
  | a :: Ul, φ, ξ, sl, sm, sr => by
    have ih := gapSpinor_apply Ur Um Ul (fun t => φ (sl.1, t)) ξ sl.2 sm sr
    exact ih

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The parity of a joined index is the sum of the parities. -/
theorem idxParity_append : ∀ (U₁ U₂ : List (Fin V.pieces)) (s₁ : WordIdx V.spin U₁) (s₂ : WordIdx V.spin U₂),
    idxParity ((appendEquiv V.spin U₁ U₂).symm (s₁, s₂)) = idxParity s₁ + idxParity s₂
  | [], _, _, _ => by simp [idxParity]; rfl
  | a :: U₁, U₂, s₁, s₂ => by
    have ih := idxParity_append U₁ U₂ s₁.2 s₂
    change V.parity a s₁.1.val + idxParity ((appendEquiv V.spin U₁ U₂).symm (s₁.2, s₂)) = _
    rw [ih]
    simp only [idxParity]
    ring

end VerShared

namespace VerificationData
open VerShared (colOf_append idxParity idxParity_append opCoords rowOf_append signExp_append wordParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The sign `sgn a` is real. -/
theorem star_sgn_c (a : ZMod 2) : star (sgn ℂ a) = sgn ℂ a := by
  unfold sgn; split_ifs <;> simp

/-- If `s1 + s2 + s3 = s4 + s5` whenever `C * D ≠ 0`, then `sgn s1 * (sgn s2 * (A * C) * (sgn s3 *
    (B * D))) = sgn s4 * (C * D) * (sgn s5 * (A * B))`. -/
theorem sgn_product_eq (s1 s2 s3 s4 s5 : ZMod 2) (A B C D : ℂ) (h : C * D ≠ 0 → s1 + s2 + s3 = s4 + s5) :
    sgn ℂ s1 * (sgn ℂ s2 * (A * C) * (sgn ℂ s3 * (B * D))) = sgn ℂ s4 * (C * D) * (sgn ℂ s5 * (A * B)) := by
  by_cases h0 : C * D = 0
  · have e1 : sgn ℂ s1 * (sgn ℂ s2 * (A * C) * (sgn ℂ s3 * (B * D))) =
        sgn ℂ s1 * sgn ℂ s2 * sgn ℂ s3 * (A * B) * (C * D) := by ring
    have e2 : sgn ℂ s4 * (C * D) * (sgn ℂ s5 * (A * B)) = sgn ℂ s4 * sgn ℂ s5 * (A * B) * (C * D) := by ring
    rw [e1, e2, h0, mul_zero, mul_zero]
  · have e1 : sgn ℂ s1 * (sgn ℂ s2 * (A * C) * (sgn ℂ s3 * (B * D))) =
        sgn ℂ (s1 + s2 + s3) * ((A * B) * (C * D)) := by rw [sgnC_add, sgnC_add]; ring
    have e2 : sgn ℂ s4 * (C * D) * (sgn ℂ s5 * (A * B)) = sgn ℂ (s4 + s5) * ((A * B) * (C * D)) := by
      rw [sgnC_add]; ring
    rw [e1, e2, h h0]

/-- The entries of the density of a spinor: the sign of the site index times the product of the entries of the spinor.
-/
theorem spinorDensity_apply' (U : List (Fin V.pieces)) (ψ : Spinor V.spin U) (y : WordSiteIdx S U)
    (u : WordSiteIdx S []) :
    spinorDensity (parity := V.parity) U ψ y u =
      sgn ℂ (spinorDensity.signExp (spin := V.spin) (parity := V.parity) y) *
        (ψ (spinorDensity.rowOf y) * star (ψ (spinorDensity.colOf y))) := by
  rw [show spinorDensity (parity := V.parity) U ψ = opCoords U (Matrix.vecMulVec ψ (star ψ)) from
    spinorDensity_eq_opCoordsOf U ψ]
  simp [opCoords, Matrix.vecMulVec_apply]

/-- **The density of a spinor put in a gap** (Section 15): for an even density of `ξ`, the density of the spinor
`ξ` put in the gap of `φ`, with the Koszul sign of carrying `ξ` past the sites after the gap, is at every coordinate
`(y_l, y_m, y_r)` the product of the density of `ξ` at `y_m` and that of `φ` at `(y_l, y_r)`. -/
theorem spinorDensity_gapSpinor (Wl Wr Um : List (Fin V.pieces)) (φ : Spinor V.spin (Wl ++ Wr))
    (ξ : Spinor V.spin Um)
    (hev : ∀ ym : WordSiteIdx S Um, ∀ u, spinorDensity (parity := V.parity) Um ξ ym u ≠ 0 → wordParity S ym = 0)
    (yl : WordSiteIdx S Wl) (ym : WordSiteIdx S Um) (yr : WordSiteIdx S Wr) (u : WordSiteIdx S []) :
    spinorDensity (parity := V.parity) (Wl ++ Um ++ Wr) (gapSpinor V.parity Wl Wr Um φ ξ)
        ((siteAppendEquiv S (Wl ++ Um) Wr).symm ((siteAppendEquiv S Wl Um).symm (yl, ym), yr)) u =
      spinorDensity (parity := V.parity) Um ξ ym u *
        spinorDensity (parity := V.parity) (Wl ++ Wr) φ ((siteAppendEquiv S Wl Wr).symm (yl, yr)) u := by
  have hevm := hev ym u
  rw [spinorDensity_apply', spinorDensity_apply', spinorDensity_apply'] at *
  rw [rowOf_append, colOf_append, rowOf_append, colOf_append, rowOf_append, colOf_append, signExp_append,
    signExp_append, signExp_append, colOf_append, gapSpinor_apply, gapSpinor_apply, idxParity_append]
  simp only [star_mul', star_sgn_c]
  refine sgn_product_eq _ _ _ _ _ _ _ _ _ fun hne => ?_
  have hsg : sgn ℂ (spinorDensity.signExp (spin := V.spin) (parity := V.parity) ym) ≠ 0 := by
    unfold sgn; split_ifs <;> norm_num
  have hwm := hevm (mul_ne_zero hsg hne)
  rw [wordParity_eq_idxParity] at hwm
  rw [wordParity_eq_idxParity, wordParity_eq_idxParity, hwm]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (idxParity (spinorDensity.rowOf yr)) * hwm +
    idxParity (spinorDensity.colOf ym) * idxParity (spinorDensity.colOf yr) * h2

/-- **An operator put in the gap of another** on the graded tensor product: at `((s_l, s_m, s_r), (t_l, t_m, t_r))` it
is `(-1)^{|s_m||s_r| + |t_m||t_r|} X((s_l, s_r), (t_l, t_r)) Y(s_m, t_m)`. -/
def gapOp (Wl Wr Um : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin (Wl ++ Wr)) (WordIdx V.spin (Wl ++ Wr)) ℂ)
    (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ) :
    Matrix (WordIdx V.spin (Wl ++ Um ++ Wr)) (WordIdx V.spin (Wl ++ Um ++ Wr)) ℂ :=
  fun s t =>
    sgn ℂ (idxParity ((appendEquiv V.spin Wl Um) (appendEquiv V.spin (Wl ++ Um) Wr s).1).2 *
          idxParity (appendEquiv V.spin (Wl ++ Um) Wr s).2 +
        idxParity ((appendEquiv V.spin Wl Um) (appendEquiv V.spin (Wl ++ Um) Wr t).1).2 *
          idxParity (appendEquiv V.spin (Wl ++ Um) Wr t).2) *
      (X ((appendEquiv V.spin Wl Wr).symm (((appendEquiv V.spin Wl Um) (appendEquiv V.spin (Wl ++ Um) Wr s).1).1,
          (appendEquiv V.spin (Wl ++ Um) Wr s).2))
        ((appendEquiv V.spin Wl Wr).symm (((appendEquiv V.spin Wl Um) (appendEquiv V.spin (Wl ++ Um) Wr t).1).1,
          (appendEquiv V.spin (Wl ++ Um) Wr t).2)) *
      Y ((appendEquiv V.spin Wl Um) (appendEquiv V.spin (Wl ++ Um) Wr s).1).2
        ((appendEquiv V.spin Wl Um) (appendEquiv V.spin (Wl ++ Um) Wr t).1).2)

/-- The entries of the gap operator: the entries of `X` at the outer parts with a sign, times the entries of `Y` at
the middle. -/
theorem gapOp_apply (Wl Wr Um : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Wl ++ Wr)) (WordIdx V.spin (Wl ++ Wr)) ℂ)
    (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ) (sl tl : WordIdx V.spin Wl) (sm tm : WordIdx V.spin Um)
    (sr tr : WordIdx V.spin Wr) :
    gapOp Wl Wr Um X Y ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (sl, sm), sr))
        ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (tl, tm), tr)) =
      sgn ℂ (idxParity sm * idxParity sr + idxParity tm * idxParity tr) *
        (X ((appendEquiv V.spin Wl Wr).symm (sl, sr)) ((appendEquiv V.spin Wl Wr).symm (tl, tr)) * Y sm tm) := by
  simp only [gapOp, Equiv.apply_symm_apply]

/-- If `s1 + s2 = s3 + s4` whenever `C ≠ 0`, then `sgn s1 * (sgn s2 * (A * C)) = sgn s3 * C * (sgn
    s4 * A)`. -/
theorem sgn_product_eq' (s1 s2 s3 s4 : ZMod 2) (A C : ℂ) (h : C ≠ 0 → s1 + s2 = s3 + s4) :
    sgn ℂ s1 * (sgn ℂ s2 * (A * C)) = sgn ℂ s3 * C * (sgn ℂ s4 * A) := by
  by_cases h0 : C = 0
  · rw [h0]; ring
  · have e1 : sgn ℂ s1 * (sgn ℂ s2 * (A * C)) = sgn ℂ (s1 + s2) * (A * C) := by rw [sgnC_add]; ring
    have e2 : sgn ℂ s3 * C * (sgn ℂ s4 * A) = sgn ℂ (s3 + s4) * (A * C) := by rw [sgnC_add]; ring
    rw [e1, e2, h h0]

/-- **The coordinates of an operator put in the gap** (Section 15): for an even `Y`, the coordinate of
`gapOp X Y` at `(y_l, y_m, y_r)` is the coordinate of `Y` at `y_m` times that of `X` at `(y_l, y_r)`. -/
theorem opCoords_gapOp (Wl Wr Um : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Wl ++ Wr)) (WordIdx V.spin (Wl ++ Wr)) ℂ)
    (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ) (hY : ∀ r c, Y r c ≠ 0 → idxParity r = idxParity c)
    (yl : WordSiteIdx S Wl) (ym : WordSiteIdx S Um) (yr : WordSiteIdx S Wr) (u : WordSiteIdx S []) :
    opCoords (Wl ++ Um ++ Wr) (gapOp Wl Wr Um X Y)
        ((siteAppendEquiv S (Wl ++ Um) Wr).symm ((siteAppendEquiv S Wl Um).symm (yl, ym), yr)) u =
      opCoords Um Y ym u * opCoords (Wl ++ Wr) X ((siteAppendEquiv S Wl Wr).symm (yl, yr)) u := by
  simp only [opCoords, Matrix.of_apply]
  rw [rowOf_append, colOf_append, rowOf_append, colOf_append, rowOf_append, colOf_append, signExp_append,
    signExp_append, signExp_append, colOf_append, gapOp_apply, idxParity_append]
  refine sgn_product_eq' _ _ _ _ _ _ fun hne => ?_
  have hrc := hY _ _ hne
  rw [wordParity_eq_idxParity, wordParity_eq_idxParity, hrc]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (idxParity (spinorDensity.colOf ym) * idxParity (spinorDensity.rowOf yr) +
    idxParity (spinorDensity.colOf yl) * idxParity (spinorDensity.colOf ym) +
    idxParity (spinorDensity.colOf ym) * idxParity (spinorDensity.colOf yr)) * h2

/-- The gap operator of two rank-one projections is the rank-one projection of the gap spinor. -/
theorem gapOp_vecMulVec (Wl Wr Um : List (Fin V.pieces)) (φ : Spinor V.spin (Wl ++ Wr)) (ξ : Spinor V.spin Um) :
    gapOp Wl Wr Um (Matrix.vecMulVec φ (star φ)) (Matrix.vecMulVec ξ (star ξ)) =
      Matrix.vecMulVec (gapSpinor V.parity Wl Wr Um φ ξ) (star (gapSpinor V.parity Wl Wr Um φ ξ)) := by
  ext s t
  obtain ⟨⟨slm, sr⟩, rfl⟩ := (appendEquiv V.spin (Wl ++ Um) Wr).symm.surjective s
  obtain ⟨⟨sl, sm⟩, rfl⟩ := (appendEquiv V.spin Wl Um).symm.surjective slm
  obtain ⟨⟨tlm, tr⟩, rfl⟩ := (appendEquiv V.spin (Wl ++ Um) Wr).symm.surjective t
  obtain ⟨⟨tl, tm⟩, rfl⟩ := (appendEquiv V.spin Wl Um).symm.surjective tlm
  rw [gapOp_apply]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, gapSpinor_apply, star_mul', star_sgn_c, sgnC_add]
  ring

/-- The operator `1 ⊗ Y ⊗ 1` on `S_{Wl} ⊗ S_{Um} ⊗ S_{Wr}`, the plain tensor product. -/
def midOp (Wl Wr Um : List (Fin V.pieces)) (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ) :
    Matrix (WordIdx V.spin (Wl ++ Um ++ Wr)) (WordIdx V.spin (Wl ++ Um ++ Wr)) ℂ :=
  (Matrix.kroneckerMap (· * ·)
    ((Matrix.kroneckerMap (· * ·) (1 : Matrix (WordIdx V.spin Wl) (WordIdx V.spin Wl) ℂ) Y).submatrix
      (appendEquiv V.spin Wl Um) (appendEquiv V.spin Wl Um))
    (1 : Matrix (WordIdx V.spin Wr) (WordIdx V.spin Wr) ℂ)).submatrix
      (appendEquiv V.spin (Wl ++ Um) Wr) (appendEquiv V.spin (Wl ++ Um) Wr)

/-- **The unit put in the gap, then an even operator in the gap, is the operator put in the gap.** -/
theorem gapOp_one_mul_midOp (Wl Wr Um : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Wl ++ Wr)) (WordIdx V.spin (Wl ++ Wr)) ℂ)
    (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ) (hY : ∀ r c, Y r c ≠ 0 → idxParity r = idxParity c) :
    gapOp Wl Wr Um X 1 * midOp Wl Wr Um Y = gapOp Wl Wr Um X Y := by
  ext s u
  obtain ⟨⟨slm, sr⟩, rfl⟩ := (appendEquiv V.spin (Wl ++ Um) Wr).symm.surjective s
  obtain ⟨⟨sl, sm⟩, rfl⟩ := (appendEquiv V.spin Wl Um).symm.surjective slm
  obtain ⟨⟨ulm, ur⟩, rfl⟩ := (appendEquiv V.spin (Wl ++ Um) Wr).symm.surjective u
  obtain ⟨⟨ul, um⟩, rfl⟩ := (appendEquiv V.spin Wl Um).symm.surjective ulm
  rw [Matrix.mul_apply, ← (appendEquiv V.spin (Wl ++ Um) Wr).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← (appendEquiv V.spin Wl Um).symm.sum_comp (fun tlm => ∑ y : WordIdx V.spin Wr, _),
    Fintype.sum_prod_type]
  simp only [midOp, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    gapOp_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single ul (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single sm (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, one_mul]
  by_cases h0 : Y sm um = 0
  · rw [h0]; ring
  · rw [hY sm um h0]; ring

end VerificationData

end SymPlGH.Evaluation.Odd.Record
