module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteTurn
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ProjectionBasis
public import SymPlGH.Evaluation.Odd.Matching.UnitalProjection

/-!
# The range of an actual unital projection is a graded unital `*`-subalgebra (Lemma 15.21)

Lemma 15.21: if `P` is an actual orthogonal projection on `X` with
`P η = η`, then `U:= P X` is a unital `*`-subalgebra; Theorem 15.22.

For an actual orthogonal projection `Q` of the site word `[t]` fixing the unit, the three instances
of Lemma 13.1 in the proof of Lemma 15.21 are Lemma 13.1 on complex readings (`CActual.r1`) applied to the actual
frame operators `m (Q ⊗ 1) m^*`, `m (1 ⊗ Q) m^*` and `T = m (Q ⊗ Qbar) m^*` (`Qbar = turnOp Q`, actual
by `turnOp_mem`). With an orthonormal basis `b_i` of the range (`exists_projection_basis`), these are
the hypotheses `leftR1`, `rightR1`, `gramR1` of `Matching.unital_subalgebra`:

* `ptraceL Q = ∑ B_i B_i^*`, `ptraceR Q = ∑ B_i^* B_i` (`B_i` the matrices of the `b_i`);
* `T = ∑_{ij} |B_i B_j^*⟩⟨B_i B_j^*|` (`frame2_rankOne`), so `gramOp a = n⁻¹ T` for `a_i = B_i / √n`.

The range is graded because `Q` is even (`CActual.even`). The result is `rangeSub`, a graded unital
`*`-subalgebra with carrier the range of `actOn Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-! ## Rank-one tensors -/

section RankOne

variable {X Y : List (Fin S.types)}

/-- The rank-one operator `|z⟩⟨z|` of a vector of a word. -/
def rankOne (z : SiteMatrix ℂ S [] X) : SiteMatrix ℂ S X X := mulW (B := WordSiteIdx S []) z zᴴ

/-- The site Kronecker product of rank-one maps is a rank-one map. -/
theorem siteKron_rankOne (x : SiteMatrix ℂ S [] X) (y : SiteMatrix ℂ S [] Y) :
    siteKron (rankOne x) (rankOne y) = rankOne (siteKron x y) := by
  unfold rankOne
  rw [← siteKron_mul, siteKron_conjTranspose]

/-- The site Kronecker product distributes over sums in the first factor. -/
theorem siteKron_sum_left {ι : Type} (s : Finset ι) {X' Y' : List (Fin S.types)}
    (f : ι → SiteMatrix ℂ S X Y) (g : SiteMatrix ℂ S X' Y') :
    siteKron (∑ i ∈ s, f i) g = ∑ i ∈ s, siteKron (f i) g := by
  ext y x
  simp [siteKron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The site Kronecker product distributes over sums in the second factor. -/
theorem siteKron_sum_right {ι : Type} (s : Finset ι) {X' Y' : List (Fin S.types)}
    (f : SiteMatrix ℂ S X Y) (g : ι → SiteMatrix ℂ S X' Y') :
    siteKron f (∑ i ∈ s, g i) = ∑ i ∈ s, siteKron f (g i) := by
  ext y x
  simp [siteKron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Conjugating the rank-one operator of `z` by `M` gives the rank-one operator of `M z`. -/
theorem conj_rankOne (M : SiteMatrix ℂ S X Y) (z : SiteMatrix ℂ S [] X) :
    mulW (B := WordSiteIdx S X) (mulW (B := WordSiteIdx S X) M (rankOne z)) Mᴴ =
      rankOne (mulW (B := WordSiteIdx S X) M z) := by
  unfold rankOne mulW
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- `m (∑ |x_i⟩⟨x_i| ⊗ ∑ |y_j⟩⟨y_j|) m^* = ∑ |x_i y_j⟩⟨x_i y_j|`. -/
theorem frame2_rankOne {t : Fin S.types} {k l : ℕ} (x : Fin k → SiteMatrix ℂ S [] [t])
    (y : Fin l → SiteMatrix ℂ S [] [t]) :
    frame2 (∑ i, rankOne (x i)) (∑ j, rankOne (y j)) =
      ∑ i, ∑ j, rankOne (siteProd (x i) (y j)) := by
  unfold frame2
  have hk : ∀ i, siteKron (rankOne (x i)) (∑ j, rankOne (y j)) =
      ∑ j, rankOne (siteKron (x i) (y j)) := fun i => by
    rw [siteKron_sum_right]
    exact Finset.sum_congr rfl fun j _ => siteKron_rankOne _ _
  rw [siteKron_sum_left, Finset.sum_congr rfl fun i _ => hk i]
  unfold mulW
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := conj_rankOne (siteMul (𝕜 := ℂ) t : SiteMatrix ℂ S [t, t] [t]) (siteKron (x i) (y j))
  unfold mulW at this
  exact this

/-- The action of a sum of rank-one operators on the site algebra. -/
theorem actOn_sum_rankOne {t : Fin S.types} {ι : Type} [Fintype ι] (z : ι → SiteMatrix ℂ S [] [t])
    (m : SiteMat S t) :
    actOn (∑ i, rankOne (z i)) m = ∑ i, trace ((toEnd (z i))ᴴ * m) • toEnd (z i) := by
  ext a c
  simp only [actOn, rankOne, mulW, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, toEnd, Matrix.of_apply, trace, Matrix.diag, conjTranspose_apply,
    Finset.sum_mul, Fintype.sum_unique]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_word1, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

end RankOne

/-! ## The frame instances of Lemma 13.1 -/

/-- Lemma 13.1 for an actual positive frame operator acting by a left (or right) multiplication `M`:
`M` is a multiple of an idempotent. -/
theorem r1_of_mult {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {F : SiteMatrix ℂ S [t] [t]} (hF : F ∈ CActual C [t] [t]) (psd : F.PosSemidef)
    (M : SiteMat S t)
    (act : (∀ m, actOn F m = M * m) ∨ ∀ m, actOn F m = m * M) :
    ∃ (c : ℂ) (p : SiteMat S t), p * p = p ∧ M = c • p := by
  obtain ⟨δ, p, -, idem, -, eq⟩ := CActual.r1 C hF psd
  have hM : actOn F 1 = M := by rcases act with h | h <;> simp [h]
  have hMM : M * M = (δ : ℂ) • M := by
    have e1 : actOn F M = M * M := by rcases act with h | h <;> simp [h]
    rw [← e1, ← hM, ← actOn_mul, eq, Matrix.smul_mul, Matrix.mul_smul, idem, smul_smul,
      actOn_smul_left, actOn_smul_left, smul_smul]
  by_cases h0 : (δ : ℂ) = 0
  · refine ⟨0, 0, by simp, ?_⟩
    rw [← hM, eq, h0, zero_smul, zero_smul]
    ext a b; simp [actOn]
  · refine ⟨δ, (δ : ℂ)⁻¹ • M, ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
      congr 1; field_simp
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- `m (P ⊗ P') m^*` is positive for orthogonal projections `P`, `P'`. -/
theorem frame2_posSemidef {t : Fin S.types} {P P' : SiteMatrix ℂ S [t] [t]} (hP : P * P = P)
    (hPh : Pᴴ = P) (hP' : P' * P' = P') (hP'h : P'ᴴ = P') : (frame2 P P').PosSemidef := by
  have hK : siteKron P P' = mulW (B := WordSiteIdx S [t, t]) (siteKron P P') (siteKron P P')ᴴ := by
    rw [siteKron_conjTranspose, hPh, hP'h, siteKron_mul]
    unfold mulW; rw [hP, hP']
  have : frame2 P P' = mulW (B := WordSiteIdx S [t, t])
      (mulW (B := WordSiteIdx S [t, t]) (siteMul (𝕜 := ℂ) t) (siteKron P P'))
      (mulW (B := WordSiteIdx S [t, t]) (siteMul (𝕜 := ℂ) t) (siteKron P P'))ᴴ := by
    unfold frame2
    conv_lhs => rw [hK]
    unfold mulW
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [this]
  exact posSemidef_self_mul_conjTranspose _

/-- The left frame of `P` is the two-sided frame of `P` and the identity. -/
theorem leftFrame_eq {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : leftFrame P = frame2 P 1 := rfl

/-- The right frame of a one-site operator `P` is the two-sided frame of `1` and `P`. -/
theorem rightFrame_eq {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : rightFrame P = frame2 1 P := rfl

/-! ## Lemma 15.21 -/

/-- The matrix of a vector of the site word. -/
def matOf {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) : SiteMat S t :=
  Matrix.of fun a c => v ((a, c), ())

/-- The column vector of a vector of the site word. -/
def colOf {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) : SiteMatrix ℂ S [] [t] :=
  Matrix.of fun y _ => v y

/-- The operator of the column of `v` is the matrix of `v`. -/
theorem toEnd_colOf {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) : toEnd (colOf v) = matOf v := rfl

/-- The rank-one map of the column of `v` is `v v*`. -/
theorem rankOne_colOf {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) :
    rankOne (colOf v) = vecMulVec v (star v) := by
  ext y x
  simp [rankOne, colOf, mulW, Matrix.mul_apply, vecMulVec_apply]

/-- The trace pairing of matrices of vectors is the inner product. -/
theorem trace_matOf {t : Fin S.types} (v w : WordSiteIdx S [t] → ℂ) :
    trace ((matOf v)ᴴ * matOf w) = star v ⬝ᵥ w := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, matOf, Matrix.of_apply,
    dotProduct, Pi.star_apply]
  rw [sum_word1, Fintype.sum_prod_type, Finset.sum_comm]

/-- The site algebra is spanned by the action of `Q` exactly on the matrices of the range. -/
theorem actOn_eq_matOf {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (m : SiteMat S t) :
    actOn Q m = matOf (Q *ᵥ fun y => m y.1.1 y.1.2) := by
  ext a c
  simp [actOn, matOf, Matrix.mulVec, dotProduct]

/-- The grading of the site acts on the site algebra by conjugation with the grading operator. -/
theorem actOn_parityOp {t : Fin S.types} (m : SiteMat S t) :
    actOn (parityOp (𝕜 := ℂ) [t]) m =
      Algebra.Super.gradingOp (sitePar S t) * m * Algebra.Super.gradingOp (sitePar S t) := by
  rw [actOn_eq_matOf]
  ext a c
  simp only [matOf, Matrix.of_apply, parityOp, Matrix.mulVec_diagonal, Algebra.Super.gradingOp,
    Matrix.mul_diagonal, Matrix.diagonal_mul, wordParity, siteParity, add_zero, sitePar]
  unfold sgn Algebra.Super.sgn
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two (S.parity t a.val) with h | h <;>
  rcases two (S.parity t c.val) with h' | h' <;>
  simp [h, h', show (1 + 1 : ZMod 2) = 0 from by decide]

/-- **(Lemma 15.21) for an actual projection of the site.** The range of an actual orthogonal
projection of the site word fixing the unit is closed under products and adjoints. -/
theorem unital_range {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t]) (idem : Q * Q = Q)
    (herm : Qᴴ = Q) (one : actOn Q 1 = 1) :
    (∀ x ∈ LinearMap.range (actLin Q), ∀ y ∈ LinearMap.range (actLin Q),
        x * y ∈ LinearMap.range (actLin Q)) ∧
      ∀ x ∈ LinearMap.range (actLin Q), xᴴ ∈ LinearMap.range (actLin Q) := by
  classical
  rcases Nat.eq_zero_or_pos (S.spin t) with hn | hn
  · have sub : Subsingleton (SiteMat S t) := by
      constructor; intro x y; ext a; exact absurd a.2 (by omega)
    refine ⟨fun x hx y _ => by rwa [Subsingleton.elim (x * y) x], fun x hx => by
      rwa [Subsingleton.elim xᴴ x]⟩
  have : Nonempty (Fin (S.spin t)) := ⟨⟨0, hn⟩⟩
  have hQne : Q ≠ 0 := by
    intro h
    have : actOn Q 1 = 0 := by rw [h]; ext a b; simp [actOn]
    rw [one] at this
    exact one_ne_zero this
  obtain ⟨k, b, orth, span, -, hsum⟩ :=
    exists_projection_basis idem herm (CActual.algebraic_of_idem C hQ idem hQne)
  set n : ℂ := (S.spin t : ℂ) with hn_def
  have hn0 : n ≠ 0 := by rw [hn_def]; exact_mod_cast hn.ne'
  set s : ℂ := ((Real.sqrt (S.spin t) : ℝ) : ℂ) with hs_def
  have hss : s * s = n := by
    rw [hs_def, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp [hn_def]
  have hs0 : s ≠ 0 := fun h => hn0 (by rw [← hss, h, zero_mul])
  have hsstar : star s = s := by rw [hs_def]; exact Complex.conj_ofReal _
  set B : Fin k → SiteMat S t := fun i => matOf (b i) with hB
  set a : Fin k → SiteMat S t := fun i => s⁻¹ • B i with ha
  have hQsum : Q = ∑ i, rankOne (colOf (b i)) := by
    rw [hsum]; simp only [rankOne_colOf]
  -- the range is the span of the `a i`
  have Qb : ∀ i, Q *ᵥ b i = b i := by
    intro i
    rw [hsum, Matrix.sum_mulVec]
    simp only [vecMulVec_mulVec, orth]
    simp [Finset.sum_ite_eq']
  have range_eq : LinearMap.range (actLin Q) = Matching.unitSpan a := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      change actOn Q m ∈ _
      rw [hQsum, actOn_sum_rankOne]
      refine Submodule.sum_mem _ fun i _ => ?_
      have : toEnd (colOf (b i)) = s • a i := by
        rw [ha]; simp only [smul_smul, mul_inv_cancel₀ hs0, one_smul]; rfl
      rw [this, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Matching.unitSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨s⁻¹ • B i, ?_⟩
      change actOn Q (s⁻¹ • B i) = s⁻¹ • B i
      rw [actOn_smul, actOn_eq_matOf]
      congr 1
      rw [hB]
      change matOf (Q *ᵥ b i) = matOf (b i)
      rw [Qb]
  have ortho : ∀ i j, Matching.hs (a i) (a j) = if i = j then 1 else 0 := by
    intro i j
    rw [Matching.hs_apply, ha]
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [hB]
    simp only [trace_matOf, orth, Fintype.card_fin]
    rw [star_inv₀, hsstar]
    split_ifs
    · rw [← hn_def]; field_simp; rw [sq, hss]
    · simp
  have one_mem : (1 : SiteMat S t) ∈ Matching.unitSpan a := by
    rw [← range_eq, ← one]; exact ⟨1, rfl⟩
  -- the frame operators
  have ptL : ptraceL Q = ∑ i, B i * (B i)ᴴ := by
    rw [hsum]; ext p q
    simp [ptraceL, hB, matOf, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]
    exact Finset.sum_comm
  have ptR : ptraceR Q = ∑ i, (B i)ᴴ * B i := by
    rw [hsum]; ext p q
    simp [ptraceR, hB, matOf, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, mul_comm]
    exact Finset.sum_comm
  have frameL : ∑ i, a i * (a i)ᴴ = n⁻¹ • ptraceL Q := by
    rw [ptL, ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀, hsstar,
      ← mul_inv, hss]
  have frameR : ∑ i, (a i)ᴴ * a i = n⁻¹ • ptraceR Q := by
    rw [ptR, ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀, hsstar,
      mul_comm, ← mul_inv, hss]
  have one_proj : (1 : SiteMatrix ℂ S [t] [t]) * 1 = 1 ∧ (1 : SiteMatrix ℂ S [t] [t])ᴴ = 1 :=
    ⟨Matrix.one_mul 1, conjTranspose_one⟩
  have leftR1 : ∃ (c : ℂ) (p : SiteMat S t), p * p = p ∧ ∑ i, a i * (a i)ᴴ = c • p := by
    obtain ⟨c, p, hp, hM⟩ := r1_of_mult C (leftFrame_mem C hQ)
      (by rw [leftFrame_eq]; exact frame2_posSemidef idem herm one_proj.1 one_proj.2) (ptraceL Q)
      (Or.inl fun m => actOn_leftFrame Q m)
    exact ⟨n⁻¹ * c, p, hp, by rw [frameL, hM, smul_smul]⟩
  have rightR1 : ∃ (c : ℂ) (p : SiteMat S t), p * p = p ∧ ∑ i, (a i)ᴴ * a i = c • p := by
    obtain ⟨c, p, hp, hM⟩ := r1_of_mult C (rightFrame_mem C hQ)
      (by rw [rightFrame_eq]; exact frame2_posSemidef one_proj.1 one_proj.2 idem herm) (ptraceR Q)
      (Or.inr fun m => actOn_rightFrame Q m)
    exact ⟨n⁻¹ * c, p, hp, by rw [frameR, hM, smul_smul]⟩
  -- the Gram operator
  set bb : Fin k → WordSiteIdx S [t] → ℂ := fun j y => star (b j ((y.1.2, y.1.1), ())) with hbb
  have turnQ : turnOp Q = ∑ j, rankOne (colOf (bb j)) := by
    rw [hsum]; ext y x
    simp [turnOp, rankOne, colOf, mulW, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, hbb,
      mul_comm]
  have matbb : ∀ j, matOf (bb j) = (B j)ᴴ := by
    intro j; ext p q; simp [matOf, hbb, hB]
  set T := frame2 Q (turnOp Q) with hT
  have hTsum : T = ∑ i, ∑ j, rankOne (siteProd (colOf (b i)) (colOf (bb j))) := by
    rw [hT, turnQ]
    conv_lhs => rw [hQsum]
    exact frame2_rankOne _ _
  have gram_eq : ∀ m, Matching.gramOp a m = n⁻¹ • actOn T m := by
    intro m
    rw [Matching.gramOp_apply, hTsum]
    have e : (∑ i, ∑ j, rankOne (siteProd (colOf (b i)) (colOf (bb j)))) =
        ∑ ij : Fin k × Fin k, rankOne (siteProd (colOf (b ij.1)) (colOf (bb ij.2))) := by
      rw [Fintype.sum_prod_type]
    rw [e, actOn_sum_rankOne, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hX : a i * (a j)ᴴ = n⁻¹ • (B i * (B j)ᴴ) := by
      rw [ha]
      simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀, hsstar]
      rw [← mul_inv, hss]
    have hZ : toEnd (siteProd (colOf (b i)) (colOf (bb j))) = B i * (B j)ᴴ := by
      rw [toEnd_siteProd, toEnd_colOf, toEnd_colOf, matbb]
    have hnstar : star n⁻¹ = n⁻¹ := by rw [hn_def]; simp
    rw [hX, hZ, Matching.hs_apply, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_smul,
      smul_smul, hnstar, smul_eq_mul, Fintype.card_fin, ← hn_def]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    field_simp
  have gramR1 : ∃ (c : ℂ) (Qe : Module.End ℂ (SiteMat S t)), IsIdempotentElem Qe ∧
      Matching.gramOp a = c • Qe := by
    have hTmem : T ∈ CActual C [t] [t] := frame2_mem C hQ (turnOp_mem C hQ)
    have hTpsd : T.PosSemidef :=
      frame2_posSemidef idem herm (turnOp_idem idem) (turnOp_herm herm)
    obtain ⟨δ, p, -, hp, -, hTp⟩ := CActual.r1 C hTmem hTpsd
    refine ⟨n⁻¹ * δ, actLin p, ?_, ?_⟩
    · change actLin p * actLin p = actLin p
      ext1 m
      change actOn p (actOn p m) = actOn p m
      rw [← actOn_mul, hp]
    · ext1 m
      rw [gram_eq, hTp, actOn_smul_left, smul_smul]
      rfl
  have res := Matching.unital_subalgebra a ortho one_mem leftR1 rightR1 gramR1
  rw [range_eq]
  exact ⟨res.2.2, res.2.1⟩

/-- The range of an even projection of the site word is closed under the grading. -/
theorem range_graded {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t]) {x : SiteMat S t}
    (hx : x ∈ LinearMap.range (actLin Q)) :
    Algebra.Super.gradingOp (sitePar S t) * x * Algebra.Super.gradingOp (sitePar S t) ∈
      LinearMap.range (actLin Q) := by
  obtain ⟨m, rfl⟩ := hx
  refine ⟨actOn (parityOp (𝕜 := ℂ) [t]) m, ?_⟩
  change actOn Q (actOn (parityOp (𝕜 := ℂ) [t]) m) = _
  rw [← actOn_mul, CActual.even C hQ, actOn_mul, actOn_parityOp]
  rfl

/-- **The graded unital `*`-subalgebra of an actual projection fixing the unit** (Lemma 15.21 and
Theorem 15.22): the range of `actOn Q`. -/
def rangeSub {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t]) (idem : Q * Q = Q)
    (herm : Qᴴ = Q) (one : actOn Q 1 = 1) : Algebra.Super.GradedStarSub (sitePar S t) where
  carrier := (LinearMap.range (actLin Q)).toSubalgebra ⟨1, one⟩
    (fun x y hx hy => (unital_range C hQ idem herm one).1 x hx y hy)
  star_mem x hx := (unital_range C hQ idem herm one).2 x hx
  graded_mem _ hx := range_graded C hQ hx

end Structure

end SymPlGH.Evaluation.Odd.Overlap
