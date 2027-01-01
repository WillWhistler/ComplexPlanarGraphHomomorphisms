module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionBundle
public import SymPlGH.Paper.Section15AdjoinedPresentScaledBank
public import SymPlGH.Paper.Section15BundlesPlacement
public import SymPlGH.Paper.Section15BundlesPaidCharts
public import SymPlGH.Paper.Section15ShorePaletteFrame
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Paper.Section15NumberingRealisable
public import SymPlGH.Paper.Section15StepsNumberingsRulesAbstract

/-!
# Lemma 15.72(iii): the projection `E''` at the joint family of the bundles is realisable

* `bank_change`: a member stays a member at other charts with the same sandwich;
* `bundleEmb_scaled_mem`: the normalized realisation of a bundle, times the real scale of its product, is a member
  from the doubled chart of its code to the ambient chart of its string (the gadget of the product).

Paper: Lemma 15.72(iii) (realisable central projections lie in `𝒞`); Lemmas 15.17, 15.67.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Fine Word SymPlGH.Evaluation.Odd.Opened
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Change

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {a b : ℕ} {I J I' J' : Type} [Fintype I]
  [Fintype J] [Fintype I'] [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
  {p' : Fin b → R.PortCurrent}

/-- **A member stays a member at other charts with the same sandwich.** -/
theorem bank_change {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {A' : Matrix (Fin a → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b → Fin l ⊕ Fin r) J' ℂ} {X : Matrix J I ℂ}
    {X' : Matrix J' I' ℂ} (h : X ∈ R.currentCodeMapBank u v p p' A B) (e : B' * X' * A'ᴴ = B * X * Aᴴ) :
    X' ∈ R.currentCodeMapBank u v p p' A' B' := by
  obtain ⟨G, g, live, hG⟩ := h
  exact ⟨G, g, live, by rw [hG, e]⟩

/-- An isometry for one decidable equality is an isometry for any. -/
theorem iso_inst {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix Y X ℂ) {d₁ d₂ : DecidableEq X}
    (h : @Eq (Matrix X X ℂ) (Aᴴ * A) (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one X ℂ d₁ _ _)))) :
    @Eq (Matrix X X ℂ) (Aᴴ * A) (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one X ℂ d₂ _ _))) := by
  rwa [Subsingleton.elim d₂ d₁]

end Change

/-! ### Linear properties of a commutant, from its idempotents -/

section Spectral

open Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrix_aeval_diagonal (d : n → ℂ) (p : ℂ[X]) :
    aeval (diagonal d) p = diagonal (fun i => p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, diagonal_add]; simp
  | monomial k a =>
    rw [aeval_monomial, Matrix.algebraMap_eq_diagonal, diagonal_pow, diagonal_mul_diagonal]
    congr 1
    ext i
    simp [eval_monomial]

theorem commute_aeval_of_commute {A s : Matrix n n ℂ} (h : Commute A s) (p : ℂ[X]) : Commute (aeval A p) s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial k a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a s).mul_left (h.pow_left k)

/-- **A self-adjoint matrix is a combination of idempotents that commute with everything it commutes with**: its
spectral idempotents, polynomials in it. -/
theorem hermitian_idem_decomp (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ S : Finset ℂ, ∃ E : ℂ → Matrix n n ℂ, A = ∑ μ ∈ S, μ • E μ ∧
      ∀ μ, E μ * E μ = E μ ∧ ∀ s, Commute A s → Commute (E μ) s := by
  classical
  set d : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues with hd
  set S : Finset ℂ := Finset.univ.image d with hS
  let p : ℂ → ℂ[X] := fun μ => C (∏ ν ∈ S.erase μ, (μ - ν))⁻¹ * ∏ ν ∈ S.erase μ, (X - C ν)
  have hev : ∀ μ i, (p μ).eval (d i) = if d i = μ then 1 else 0 := by
    intro μ i
    simp only [p, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    by_cases h : d i = μ
    · rw [ite_eq_left h, h]
      refine inv_mul_cancel₀ ?_
      rw [Finset.prod_ne_zero_iff]
      intro ν hν
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm
    · rw [ite_eq_right h]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := d i)
        (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩) (sub_self _))
  let U := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hA.eigenvectorUnitary)
  have hdiag : U A = diagonal d := hA.conjStarAlgAut_star_eigenvectorUnitary
  have hU : ∀ q : ℂ[X], U (aeval A q) = diagonal (fun i => q.eval (d i)) := by
    intro q
    rw [← aeval_algHom_apply, hdiag, matrix_aeval_diagonal]
  refine ⟨S, fun μ => aeval A (p μ), ?_, fun μ => ⟨?_, fun s hs => commute_aeval_of_commute hs _⟩⟩
  · refine U.injective (?_ : U A = U (∑ μ ∈ S, μ • aeval A (p μ)))
    rw [map_sum, hdiag]
    simp only [map_smul, hU, hev]
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp [diagonal_apply_eq, hS]
    · simp [diagonal_apply_ne _ hij]
  · refine U.injective (?_ : U (aeval A (p μ) * aeval A (p μ)) = U (aeval A (p μ)))
    rw [map_mul, hU, diagonal_mul_diagonal]
    congr 1
    ext i
    rw [hev]
    split_ifs <;> simp

/-- **A property closed under linear combinations that holds for the idempotents of a commutant holds for every
element `F` of it with `Fᴴ` in it**: `F` is a combination of two self-adjoint elements of the commutant, and each of
them a combination of its spectral idempotents, which lie in the commutant. -/
theorem of_idem_commutant {𝒮 : Set (Matrix n n ℂ)} (Φ : Matrix n n ℂ → Prop) (h0 : Φ 0)
    (hadd : ∀ a b, Φ a → Φ b → Φ (a + b)) (hsmul : ∀ (c : ℂ) a, Φ a → Φ (c • a))
    (hid : ∀ G, G * G = G → (∀ s ∈ 𝒮, Commute s G) → Φ G) {F : Matrix n n ℂ} (hF : ∀ s ∈ 𝒮, Commute s F)
    (hF' : ∀ s ∈ 𝒮, Commute s Fᴴ) : Φ F := by
  have herm : ∀ A : Matrix n n ℂ, A.IsHermitian → (∀ s ∈ 𝒮, Commute s A) → Φ A := by
    intro A hA hAc
    obtain ⟨S, E, hsum, hE⟩ := hermitian_idem_decomp A hA
    rw [hsum]
    refine Finset.sum_induction _ Φ hadd h0 fun μ _ => hsmul μ _ (hid _ (hE μ).1 fun s hs => ?_)
    exact ((hE μ).2 s (hAc s hs).symm).symm
  set A : Matrix n n ℂ := (1 / 2 : ℂ) • (F + Fᴴ) with hAdef
  set B : Matrix n n ℂ := (-(Complex.I / 2)) • (F - Fᴴ) with hBdef
  have hFAB : F = A + Complex.I • B := by
    rw [hAdef, hBdef, smul_smul]
    have : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      field_simp
      rw [Complex.I_sq]
      ring
    rw [this, ← smul_add]
    rw [show F + Fᴴ + (F - Fᴴ) = (2 : ℂ) • F by rw [two_smul]; abel, smul_smul]
    norm_num
  have hA : A.IsHermitian := by
    rw [hAdef, IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  have hB : B.IsHermitian := by
    rw [hBdef, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [show (Fᴴ - F) = (-1 : ℂ) • (F - Fᴴ) by rw [neg_one_smul, neg_sub], smul_smul]
    congr 1
    simp
    ring
  have hAc : ∀ s ∈ 𝒮, Commute s A := fun s hs => ((hF s hs).add_right (hF' s hs)).smul_right _
  have hBc : ∀ s ∈ 𝒮, Commute s B := fun s hs => ((hF s hs).sub_right (hF' s hs)).smul_right _
  rw [hFAB]
  exact hadd _ _ (herm A hA hAc) (hsmul _ _ (herm B hB hBc))

end Spectral

/-! ### The lift of a map of the full lists that commutes with the two actions -/

section PresentList

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The lift `i F iᴴ` of a map of the full lists of the frame word** to the adjoined frame beside the cell word. -/
def presentLift (Fm : Matrix C.frameCode.H C.frameCode.H ℂ) :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw))
      (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  presentFrame F G M C O Pcar emb lw eI * Fm * (presentFrame F G M C O Pcar emb lw eI)ᴴ

/-- The extension `ι L ιᴴ` lifts to `J L Jᴴ`. -/
theorem presentLift_ext (Lz : Matrix (Fin k') (Fin k') ℂ) :
    presentLift F G M C O Pcar emb lw eI (R''.ι * Lz * R''.ιᴴ) = presentProj F G M C O Pcar emb lw eI R'' Lz := by
  unfold presentLift presentProj presentJ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- The identity of the frame word in the code diagrams, on the coordinates of the frame code. -/
abbrev frameWordId : Matrix C.frameCode.H C.frameCode.H ℂ := (F.toFrob.sum G M).wordProj C.frameWord

/-- **The lift is multiplicative up to the identity of the frame word**: `(i A iᴴ)(i B iᴴ) = i (A W B) iᴴ`, `W = iᴴ i`. -/
theorem presentLift_mul (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (A B : Matrix C.frameCode.H C.frameCode.H ℂ) :
    presentLift F G M C O Pcar emb lw eI A * presentLift F G M C O Pcar emb lw eI B =
      presentLift F G M C O Pcar emb lw eI (A * frameWordId F G M C * B) := by
  unfold presentLift
  have h : (presentFrame F G M C O Pcar emb lw eI)ᴴ * presentFrame F G M C O Pcar emb lw eI = frameWordId F G M C :=
    adjoinedPresent_iso F G M C O Pcar emb lw eI hemb
  calc presentFrame F G M C O Pcar emb lw eI * A * (presentFrame F G M C O Pcar emb lw eI)ᴴ *
        (presentFrame F G M C O Pcar emb lw eI * B * (presentFrame F G M C O Pcar emb lw eI)ᴴ)
      = presentFrame F G M C O Pcar emb lw eI * A *
          ((presentFrame F G M C O Pcar emb lw eI)ᴴ * presentFrame F G M C O Pcar emb lw eI) * B *
          (presentFrame F G M C O Pcar emb lw eI)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

/-- The regular projection absorbs the identity of the frame word: `p W = p = W p`. -/
theorem regProj_wordProj :
    R''.ι * R''.ιᴴ * frameWordId F G M C = R''.ι * R''.ιᴴ ∧ frameWordId F G M C * (R''.ι * R''.ιᴴ) = R''.ι * R''.ιᴴ := by
  have hW : frameWordId F G M C * R''.ι = R''.ι := wordProj_mul_Jw F G M C R''
  have hWh : (frameWordId F G M C)ᴴ = frameWordId F G M C := (F.toFrob.sum G M).wordProj_conjTranspose C.frameWord
  refine ⟨?_, by rw [← Matrix.mul_assoc, hW]⟩
  have h2 : R''.ιᴴ * frameWordId F G M C = R''.ιᴴ := by
    have := congrArg Matrix.conjTranspose hW
    rwa [conjTranspose_mul, hWh] at this
  rw [Matrix.mul_assoc, h2]

/-- The lift beside a wire is the lift of the presentation beside it. -/
theorem adjoinedLift_kron_one {Y : Type} [Fintype Y] [DecidableEq Y] (Fm : Matrix C.frameCode.H C.frameCode.H ℂ) :
    adjoinedLift F G M C O Pcar emb lw eI (Fm ⊗ₖ (1 : Matrix Y Y ℂ)) =
      presentLift F G M C O Pcar emb lw eI Fm ⊗ₖ (1 : Matrix Y Y ℂ) := by
  unfold adjoinedLift presentLift
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one]

theorem adjoinedLift_zero {Y : Type} [Fintype Y] [DecidableEq Y] :
    adjoinedLift F G M C O Pcar emb lw eI (0 : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) = 0 := by
  unfold adjoinedLift
  rw [Matrix.mul_zero, Matrix.zero_mul]

theorem adjoinedLift_add {Y : Type} [Fintype Y] [DecidableEq Y] (a b : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :
    adjoinedLift F G M C O Pcar emb lw eI (a + b) =
      adjoinedLift F G M C O Pcar emb lw eI a + adjoinedLift F G M C O Pcar emb lw eI b := by
  unfold adjoinedLift
  rw [Matrix.mul_add, Matrix.add_mul]

theorem adjoinedLift_smul {Y : Type} [Fintype Y] [DecidableEq Y] (c : ℂ)
    (a : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :
    adjoinedLift F G M C O Pcar emb lw eI (c • a) = c • adjoinedLift F G M C O Pcar emb lw eI a := by
  unfold adjoinedLift
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The passage of the regular frame through the unit carrier, beside the unit. -/
abbrev unitFramePass : Matrix (Unit × C.frameCode.H) (C.frameCode.H × Unit) ℂ :=
  C.framePass (FrobCodeFamily.Carrier.unitC (F.toFrob.sum G M))

/-- **The operators that a full-power representative commutes with**: the left multiplications of the full product
beside the unit, the right multiplications through the unit carrier, and the regular projection beside the unit. -/
def frameActsSet : Set (Matrix (C.frameCode.H × Unit) (C.frameCode.H × Unit) ℂ) :=
  {s | (∃ x, s = leftMulM C.fullMul x ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∨
    (∃ y, s = (unitFramePass F G M C)ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ rightMulM C.fullMul y) * unitFramePass F G M C) ∨
    s = (R''.ι * R''.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)}

/-- **A map of the full lists commutes with the two actions of the full product** (Lemma 13.28): with the left
multiplications, with the right multiplications through the unit carrier, and with the regular projection. -/
def FrameActsCommute (Fm : Matrix C.frameCode.H C.frameCode.H ℂ) : Prop :=
  (∀ x, leftMulM C.fullMul x * Fm = Fm * leftMulM C.fullMul x) ∧
    (∀ y, (unitFramePass F G M C)ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ rightMulM C.fullMul y) * unitFramePass F G M C *
        (Fm ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (Fm ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        ((unitFramePass F G M C)ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ rightMulM C.fullMul y) * unitFramePass F G M C)) ∧
    Fm * (R''.ι * R''.ιᴴ) = R''.ι * R''.ιᴴ * Fm

/-- A map commuting with the two actions, beside the unit, commutes with every operator of `frameActsSet`. -/
theorem frameActsCommute_set {Fm : Matrix C.frameCode.H C.frameCode.H ℂ} (h : FrameActsCommute F G M C R'' Fm) :
    ∀ s ∈ frameActsSet F G M C R'', Commute s (Fm ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  obtain ⟨hl, hr, hp⟩ := h
  rintro s (⟨x, rfl⟩ | ⟨y, rfl⟩ | rfl)
  · show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hl]
  · exact hr y
  · show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hp]

/-- **An idempotent commuting with `frameActsSet` is a full-power representative** of its restriction. -/
theorem fullPowerRep_of_frameActs {Gm : Matrix (C.frameCode.H × Unit) (C.frameCode.H × Unit) ℂ} (hG : Gm * Gm = Gm)
    (hc : ∀ s ∈ frameActsSet F G M C R'', Commute s Gm) :
    Record.FullPowerRep C.fullMul (unitFramePass F G M C) R''.ι
      ((R''.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Gm * (R''.ι ⊗ₖ (1 : Matrix Unit Unit ℂ))) Gm :=
  ⟨hG, fun x => hc _ (Or.inl ⟨x, rfl⟩), fun y => hc _ (Or.inr (Or.inl ⟨y, rfl⟩)), hc _ (Or.inr (Or.inr rfl)), rfl⟩

/-- **`i F iᴴ` commutes with every left multiplication of the adjoined frame beside the cell word**, for a map `F` of
the full lists such that `F` and `Fᴴ` commute with the two actions of the full product, when the relative units relate
the pairs at every new code (the realisable maps of `𝒩` need not be idempotents: Lemma 13.28). -/
theorem presentLift_comm_leftMulM (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {Fm : Matrix C.frameCode.H C.frameCode.H ℂ}
    (hF : FrameActsCommute F G M C R'' Fm) (hF' : FrameActsCommute F G M C R'' Fmᴴ)
    (hRL : RelLeftOn F G emb lw eI rel fun _ => True) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentLift F G M C O Pcar emb lw eI Fm =
      presentLift F G M C O Pcar emb lw eI Fm *
        (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  set X := (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (adjoinedTailConst F O (Nat.add_zero _).symm v) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Unit Unit ℂ) with hX
  have key : X * adjoinedLift F G M C O Pcar emb lw eI (Fm ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      adjoinedLift F G M C O Pcar emb lw eI (Fm ⊗ₖ (1 : Matrix Unit Unit ℂ)) * X := by
    refine of_idem_commutant (𝒮 := frameActsSet F G M C R'')
      (fun Gm => X * adjoinedLift F G M C O Pcar emb lw eI Gm = adjoinedLift F G M C O Pcar emb lw eI Gm * X)
      ?_ ?_ ?_ ?_ (frameActsCommute_set F G M C R'' hF) ?_
    · simp only [adjoinedLift_zero, Matrix.mul_zero, Matrix.zero_mul]
    · intro a b ha hb
      simp only [adjoinedLift_add, Matrix.mul_add, Matrix.add_mul, ha, hb]
    · intro c a ha
      simp only [adjoinedLift_smul, Matrix.mul_smul, Matrix.smul_mul, ha]
    · intro Gm hG hc
      exact adjoinedLift_comm_adjoinedTailConst F G M C O Pcar emb lw eI rel R'' hemb
        (fullPowerRep_of_frameActs F G M C R'' hG hc) hRL hRC hRM (Nat.add_zero _).symm (fun _ _ => trivial) v
    · rw [conjTranspose_kronecker, conjTranspose_one]
      exact frameActsCommute_set F G M C R'' hF'
  rw [adjoinedLift_kron_one, hX, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul] at key
  exact kron_unit_cancel key

/-- **`i F iᴴ` commutes with every right action of the adjoined frame through the cell word**, for a map `F` of the full
lists such that `F` and `Fᴴ` commute with the two actions of the full product, when the relative units relate the pairs
at every new code from the right. -/
theorem presentLift_comm_rightThrough (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {Fm : Matrix C.frameCode.H C.frameCode.H ℂ}
    (hF : FrameActsCommute F G M C R'' Fm) (hF' : FrameActsCommute F G M C R'' Fmᴴ)
    (hm : RelMixOpened F G M Pcar emb lw eI)
    (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel fun _ => True)
    (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    (presentLift F G M C O Pcar emb lw eI Fm ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * rightThrough F G M C O Pcar lw (.empty : Word L) y =
      rightThrough F G M C O Pcar lw (.empty : Word L) y *
        (presentLift F G M C O Pcar emb lw eI Fm ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  set X := rightThrough F G M C O Pcar lw (.empty : Word L) (adjoinedTailConst F O (Nat.add_zero _).symm v) with hX
  have key : (adjoinedLift F G M C O Pcar emb lw eI (Fm ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ))).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * X =
      X * (adjoinedLift F G M C O Pcar emb lw eI (Fm ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ))).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    refine of_idem_commutant (n := C.frameCode.H × Fine.wordTy Yl (.empty : Word L)) (𝒮 := frameActsSet F G M C R'')
      (fun Gm : Matrix (C.frameCode.H × Fine.wordTy Yl (.empty : Word L)) (C.frameCode.H × Fine.wordTy Yl (.empty : Word L)) ℂ =>
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm * X =
        X * (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)
      ?_ ?_ ?_ ?_ (frameActsCommute_set F G M C R'' hF) ?_
    · simp only [adjoinedLift_zero, submatrix_zero, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul]
    · intro a b ha hb
      simp only [adjoinedLift_add, submatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, ha, hb]
    · intro c a ha
      simp only [adjoinedLift_smul, submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ha]
    · intro Gm hG hc
      exact adjoinedLift_comm_rightThrough_bundle F G M C O Pcar lw (.empty : Word L) emb eI Gm rel hemb hm hPR
        (R'' := R'') (fullPowerRep_of_frameActs F G M C R'' hG hc)
        (relPassYOld_unitC F G M Pcar) (relPassY_unitC F G M Pcar rel) (Nat.add_zero _).symm (fun _ _ => trivial)
        (CodeFamily.Carrier.unitC F) (pairsZeroEquiv F) (unitC_pass_pairs_zero F) v
    · rw [conjTranspose_kronecker, conjTranspose_one]
      exact frameActsCommute_set F G M C R'' hF'
  rwa [adjoinedLift_kron_one] at key

end PresentList

/-! ### The lifts of the maps of the full lists at the joint family of the bundles -/

section ListBundles

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

variable {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

/-- **The lift `F'' = i F iᴴ` of a map of the full lists of the family**, read on the string of legs of the adjoined
frame. -/
def adjoinedListMap (Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) :
    Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ :=
  (presentLift (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
      (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
      (bundleCellEquiv M xfer roots conj keep positive d W) Fm).submatrix
    ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)
    ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)

/-- **The regular projection `P'' = i p iᴴ` of the adjoined frame**, `p = ι ιᴴ` the regular projection of the frame
word. -/
abbrev adjoinedRegProj :
    Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ :=
  adjoinedListMap M xfer roots conj keep positive d lxfer W O (R.ι * R.ιᴴ)

/-- `E'' = J L_z Jᴴ` is the lift of the extension `ι L_z ιᴴ`. -/
theorem adjoinedProj_eq_listMap (z : Fin k → ℂ) :
    adjoinedProj M xfer roots conj keep positive d lxfer W R O z =
      adjoinedListMap M xfer roots conj keep positive d lxfer W O (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ) := by
  rw [adjoinedProj_eq, adjoinedListMap, presentLift_ext]

/-- The lift is multiplicative up to the identity of the frame word. -/
theorem adjoinedListMap_mul (A B : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) :
    adjoinedListMap M xfer roots conj keep positive d lxfer W O A *
        adjoinedListMap M xfer roots conj keep positive d lxfer W O B =
      adjoinedListMap M xfer roots conj keep positive d lxfer W O
        (A * frameWordId (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs * B) := by
  unfold adjoinedListMap
  rw [submatrix_mul_equiv, presentLift_mul _ _ _ _ _ _ _ _ _ (bundleEmb_iso M xfer roots conj keep positive d lxfer W)]

/-- **A restriction lifts to a restriction** (Lemma 13.28): for `F` commuting with `p` and `p F = ι A ιᴴ`,
the lift `F''` commutes with `P''` and `P'' F''` is the lift of `ι A ιᴴ`. -/
theorem adjoinedListMap_restrict {Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hFP : Fm * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * Fm) (hPF : R.ι * R.ιᴴ * Fm = R.ι * A * R.ιᴴ) :
    adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm * adjoinedRegProj M xfer roots conj keep positive d lxfer W R O =
        adjoinedRegProj M xfer roots conj keep positive d lxfer W R O * adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm ∧
      adjoinedRegProj M xfer roots conj keep positive d lxfer W R O * adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm =
        adjoinedListMap M xfer roots conj keep positive d lxfer W O (R.ι * A * R.ιᴴ) := by
  obtain ⟨h1, h2⟩ := regProj_wordProj (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R
  have e1 : adjoinedRegProj M xfer roots conj keep positive d lxfer W R O * adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm =
      adjoinedListMap M xfer roots conj keep positive d lxfer W O (R.ι * R.ιᴴ * Fm) := by
    rw [adjoinedRegProj, adjoinedListMap_mul, h1]
  refine ⟨?_, by rw [e1, hPF]⟩
  rw [e1, adjoinedListMap_mul, Matrix.mul_assoc Fm, h2, hFP]

/-- **A map of the full lists commuting with the two actions beside the unit**, read from a full-power
representative. -/
theorem frameActsCommute_of_rep {Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ} {J : Matrix (Fin k × Unit) (Fin k × Unit) ℂ}
    (hG : Record.FullPowerRep Cs.fullMul (unitFramePass (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs)
      R.ι J (Fm ⊗ₖ (1 : Matrix Unit Unit ℂ))) :
    FrameActsCommute (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R Fm := by
  refine ⟨fun x => ?_, hG.right, ?_⟩
  · have h := hG.left x
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul] at h
    exact kron_unit_cancel h
  · have h := hG.proj
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul] at h
    exact (kron_unit_cancel h).symm

/-- **The regular projection of the frame word commutes with the two actions.** -/
theorem frameActsCommute_regProj :
    FrameActsCommute (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R (R.ι * R.ιᴴ) := by
  have h := fullPowerRep_range Cs.fullMul R.ι R.iso R.fullMul_mul_one_kronecker_range R.fullMul_mul_range_kronecker_one
  rw [← framePass_unitC_eq (C := Cs)] at h
  exact frameActsCommute_of_rep M xfer roots conj keep positive d lxfer W R h

/-- **`F''` commutes with the two actions of the list algebra of the adjoined frame**, for a map `F` of the full lists
such that `F` and `Fᴴ` commute with the two actions of the full product, when the relative units `rel` relate the pairs
of the bundles from the left and from the right (Lemma 13.28: the realisable maps are not idempotents). -/
theorem adjoinedListMap_actsCommute {Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ}
    (hF : FrameActsCommute (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R Fm)
    (hF' : FrameActsCommute (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R Fmᴴ)
    (rel : ∀ t, Matrix ((bundleFamily lxfer W).code t).H ((shoreFamily M).X false × (shoreFamily M).X true) ℂ)
    (hRL : RelLeftOn (shoreFamily M) (bundleFamily lxfer W) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel fun _ => True)
    (hRC : RelCross (shoreFamily M) (bundleFamily lxfer W) (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel)
    (hRM : RelMix (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) rel)
    (hm : RelMixOpened (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W))
    (hPR : PairRightCarriedOn (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellEquiv M xfer roots conj keep positive d W) rel fun _ => True) :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm) := by
  intro η
  constructor
  · have hP := presentLift_comm_leftMulM (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel R
      (bundleEmb_iso M xfer roots conj keep positive d lxfer W) hF hF' hRL hRC hRM η
    have hL : adjLeft (shoreFamily M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) η =
        (leftMulM ((shoreFamily M).frameMul (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)) η ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W)))
            (Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W))) ℂ)).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)
          ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) := by
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [adjoinedListMap, hL, submatrix_mul_equiv, submatrix_mul_equiv, hP]
  · have hR := presentLift_comm_rightThrough (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel R
      (bundleEmb_iso M xfer roots conj keep positive d lxfer W) hF hF' hm hPR η
    have hA : adjRight (shoreFamily M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ((shoreKindCharts M).strCarrier (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) η =
        (rightThrough (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W) (.empty : Word Bool) η).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs))
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
      rw [adjRight_eq_conj, framePassage_adjoinedLegs, passage_conj_reindex]
      rfl
    have hE : adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm =
        ((presentLift (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) Fm ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool))
            (Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs))
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
      rw [adjoinedListMap]
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply, adjoinedLegsUnitEquiv]
    rw [hA, hE, submatrix_mul_equiv, submatrix_mul_equiv, hR]

/-- **`F''` commutes with the two actions at the joint family of the bundles**, the pairs of the bundles being related
by the units of the bundles. -/
theorem adjoinedListMap_actsCommute_bundle {Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ}
    (hF : FrameActsCommute (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R Fm)
    (hF' : FrameActsCommute (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs R Fmᴴ) :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (adjoinedListMap M xfer roots conj keep positive d lxfer W O Fm) :=
  adjoinedListMap_actsCommute M xfer roots conj keep positive d lxfer W R O hF hF'
    (bundleRel M xfer roots conj keep positive d lxfer W)
    (bundleRel_relLeftOn M xfer roots conj keep positive d lxfer W _)
    (bundleRel_relCross M xfer roots conj keep positive d lxfer W)
    (bundleRel_relMix M xfer roots conj keep positive d lxfer W)
    (bundleRel_relMixOpened M xfer roots conj keep positive d lxfer W)
    (bundleRel_pairRightCarriedOn M xfer roots conj keep positive d lxfer W Cs O _)

/-- **`P''` commutes with the two actions of the list algebra of the adjoined frame.** -/
theorem adjoinedRegProj_actsCommute :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (adjoinedRegProj M xfer roots conj keep positive d lxfer W R O) := by
  have h := frameActsCommute_regProj M xfer roots conj keep positive d lxfer W R
  have hh : (R.ι * R.ιᴴ)ᴴ = R.ι * R.ιᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact adjoinedListMap_actsCommute_bundle M xfer roots conj keep positive d lxfer W R O h (by rw [hh]; exact h)

end ListBundles


section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

open scoped Notation.Lp

/-- **The normalized realisation of a bundle, times the real scale of its product, is a member** from the doubled
chart `(A ⊗ A) m^*` of its code to the ambient chart `C` of its string, `A = C R`: the sandwich
`C (b R) ((A ⊗ A) m^*)^* = A (b m) (A ⊗ A)^*` is that of the product (§15, Lemma 15.67). -/
theorem bundleEmb_scaled_mem (C' : FramedCyclicPresentation D period) (t : PartCIndex) :
    (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C' conj keep t •
        bundleEmb M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) t ∈
      (Lp).currentCodeMapBank
        (shores ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).amb t))
        (shores (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word)))
        (currents ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).amb t))
        (currents (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word)))
        ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).ambChart t *
          (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).emb t)
        (bundleAmbChart M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word)) := by
  have h := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_mem C' conj keep t
  rw [← shores_tensor, ← currents_tensor] at h
  refine bank_change h ?_
  have hA : (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).A t =
      bundleAmbChart M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word) *
        bundleEmb M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) t := rfl
  unfold FrobNewCodes.PaidCodes.ambChart FrobNewCodes.PaidCodes.emb
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hA]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

variable {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} (R : Cs.FrameResolution k)
  (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1000000 in
/-- **The lift `F'' = i F iᴴ` of a realisable map of the full lists is realisable at the adjoined host** (§15, Lemma
15.17; Lemma 13.28: the lists are built realisably and restricted once), given the opened charts of the new
codes and the outer codes on the shore frame: a nonzero multiple of `F''` is realisable on the strings of wires with
the lists of the adjoined frame. -/
theorem adjoinedListMap_realisable_of
    (hNew : ∀ t, SymPlGH.OrderedCoordinateMatrix.ofEquiv ((bundleCellEquiv M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t) ∈ (Lp).currentCodeMapBank
      (shores (bundleAmb M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word)))
      (shores (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false) ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true)) ((shorePaletteFrameData M xfer roots conj keep positive).palWord ((bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t))))
      (currents (bundleAmb M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word)))
      (currents (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false) ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true)) ((shorePaletteFrameData M xfer roots conj keep positive).palWord ((bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t))))
      (bundleAmbChart M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word))
      (orderedProductChart (orderedProductChart ((shorePaletteFrameData M xfer roots conj keep positive).codeChart false) ((shorePaletteFrameData M xfer roots conj keep positive).codeChart true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWordChart ((bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t))))
    (hOld : ∀ s : Bool, (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).amb (Sum.inl s)))
      (shores ((shorePaletteFrameData M xfer roots conj keep positive).codeWord s)) (currents (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).amb (Sum.inl s))) (currents ((shorePaletteFrameData M xfer roots conj keep positive).codeWord s))
      (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).codeChart (Sum.inl s)) ((shorePaletteFrameData M xfer roots conj keep positive).codeChart s))
    {Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ}
    (hFr : FullListRealisable ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep) Cs.frameWord Fm) :
    ∃ c : ℂ, c ≠ 0 ∧ (shoreKindCharts M).Realisable (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs)
      (c • adjoinedListMap M xfer roots conj keep positive d lxfer Wc O Fm) := by
  have adj : (Lp).AdjointClosed := fun h => local_adjoint C conj keep h
  have ew : CodeRanges.EmptyWire D period := local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep
  have hP := shorePaletteFrameData_slotPasses M xfer roots conj keep positive
  -- the new codes, opened, regrouped: a member up to the product of the scales of their products
  have hL := ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).listEmb_bank_scaled (bundleEmb M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc))
    (amb := fun t => bundleAmb M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word))
    (ambChart := fun t => bundleAmbChart M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word))
    (fun t => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep t) ew
    (fun t => bundleEmb_scaled_mem M xfer roots conj keep positive d lxfer hpc hper C t)
    (FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)) (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs)
  have hR := regroupMat_bank_of (shorePaletteFrameData M xfer roots conj keep positive) (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) (bundleCellEquiv M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc))
    (fun t => bundleAmbChart_iso M _) adj hP hNew (FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)) (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs)
  have hiso := regroupAmbChart_iso (amb := fun t => bundleAmb M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word))
    (I := fun t => (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc) t))
    (ambChart := fun t => bundleAmbChart M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word)) (fun t => bundleAmbChart_iso M _)
    (FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)) (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs)
  have hN := (Lp).currentCodeMapBank_series (by convert hiso <;> first | rfl | (apply Subsingleton.elim)) hL hR
  rw [Matrix.mul_smul] at hN
  -- the presentation, a member up to that scale
  have hI := ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).adjoinedPresent_bank_scaled (shorePaletteFrameData M xfer roots conj keep positive) (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) Cs O adj ew
    ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full xfer roots C conj keep) hP
    hOld (bundleEmb M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)) (bundleCellEquiv M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) _ hN
  -- the sandwich of the realisable map of the full lists between the presentation and its adjoint
  obtain ⟨c, hc, hX⟩ := hFr
  have h1 := (Lp).currentCodeMapBank_series (iso_inst _ (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).wordChart_iso Cs.frameWord)) (adj hI) hX
  have h2 := (Lp).currentCodeMapBank_series (iso_inst _ (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).wordChart_iso Cs.frameWord)) h1 hI
  set b := ((FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs).map fun t => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep t).prod with hbdef
  have hb : b ≠ 0 := by
    rw [hbdef]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, not_exists, not_and]
      exact fun t _ ht => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep t ht)
  have e : (b • presentFrame (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc)) *
      ((c • Fm) *
        (b • presentFrame (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc))ᴴ) =
      (b * c * star b) • presentLift (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc) Fm := by
    unfold presentLift
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  have hs : b * c * star b ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) (star_ne_zero.mpr hb)
  have h2' : (b * c * star b) • presentLift (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc) Fm ∈
      (shorePaletteFrameData M xfer roots conj keep positive).bank
        (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs (bundleCellWord M xfer roots conj keep positive d Wc)) (newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs (bundleCellWord M xfer roots conj keep positive d Wc)) := by
    rw [← e]; exact h2
  refine ⟨b * c * star b, hs, ?_⟩
  -- read on the string of legs
  refine shorePaletteFrameData_mem_realisable M xfer roots conj keep positive _ _ _ ?_
  unfold adjoinedListMap
  convert h2' using 1
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp

/-- **The restriction `E'' = P'' F''` at the adjoined host** (Lemma 15.72(iii), the realisable central projections;
Lemma 13.28): for a realisable map `F` of the full lists that commutes with `p = ι ιᴴ` and with the two actions
of the full product, with `p F = ι L_z ιᴴ`, its lift `F'' = i F iᴴ` is realisable up to a nonzero scale, commutes with
the two actions of the list algebra of the adjoined frame and with `P'' = i p iᴴ`, and `P'' F'' = E'' = J L_z Jᴴ`. -/
theorem adjoinedProj_listRealisable_of
    (hNew : ∀ t, SymPlGH.OrderedCoordinateMatrix.ofEquiv ((bundleCellEquiv M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t) ∈ (Lp).currentCodeMapBank
      (shores (bundleAmb M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word)))
      (shores (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false) ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true)) ((shorePaletteFrameData M xfer roots conj keep positive).palWord ((bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t))))
      (currents (bundleAmb M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word)))
      (currents (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false) ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true)) ((shorePaletteFrameData M xfer roots conj keep positive).palWord ((bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t))))
      (bundleAmbChart M (wordLen ((partCFamily M xfer roots conj keep positive d hpc) t).B.X.word))
      (orderedProductChart (orderedProductChart ((shorePaletteFrameData M xfer roots conj keep positive).codeChart false) ((shorePaletteFrameData M xfer roots conj keep positive).codeChart true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWordChart ((bundleCellWord M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc)) t))))
    (hOld : ∀ s : Bool, (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).amb (Sum.inl s)))
      (shores ((shorePaletteFrameData M xfer roots conj keep positive).codeWord s)) (currents (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).amb (Sum.inl s))) (currents ((shorePaletteFrameData M xfer roots conj keep positive).codeWord s))
      (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).codeChart (Sum.inl s)) ((shorePaletteFrameData M xfer roots conj keep positive).codeChart s))
    {z : Fin k → ℂ} {Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ}
    (hFP : Fm * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * Fm) (hPF : R.ι * R.ιᴴ * Fm = R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ)
    (hFr : FullListRealisable ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep) Cs.frameWord Fm)
    (hl : ∀ x, leftMulM Cs.fullMul x * Fm = Fm * leftMulM Cs.fullMul x)
    (hr : ∀ y, rightMulM Cs.fullMul y * Fm = Fm * rightMulM Cs.fullMul y) :
    ∃ F'' : Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs)) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (shoreKindCharts M).Realisable (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (c • F'')) ∧
      ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) F'' ∧
      F'' * adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O = adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O * F'' ∧
      adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O * F'' = adjoinedProj M xfer roots conj keep positive d lxfer Wc R O z := by
  have hcomm : ∀ {Fm' : Matrix Cs.frameCode.H Cs.frameCode.H ℂ}, Fm' * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * Fm' →
      (∀ x, leftMulM Cs.fullMul x * Fm' = Fm' * leftMulM Cs.fullMul x) →
      (∀ y, rightMulM Cs.fullMul y * Fm' = Fm' * rightMulM Cs.fullMul y) →
      FrameActsCommute (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R Fm' :=
    fun hP hl' hr' => ⟨hl', (rightMulM_comm_iff_unitC Cs).1 hr', hP⟩
  have hP' : Fmᴴ * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * Fmᴴ := by
    have h := congrArg Matrix.conjTranspose hFP
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] at h
    simpa only [Matrix.mul_assoc] using h.symm
  obtain ⟨hres1, hres2⟩ := adjoinedListMap_restrict M xfer roots conj keep positive d lxfer Wc R O hFP hPF
  refine ⟨adjoinedListMap M xfer roots conj keep positive d lxfer Wc O Fm,
    adjoinedListMap_realisable_of M xfer roots conj keep positive d lxfer hpc hper O hNew hOld hFr,
    adjoinedListMap_actsCommute_bundle M xfer roots conj keep positive d lxfer Wc R O (hcomm hFP hl hr)
      (hcomm hP' (leftMulM_comm_conjTranspose Cs hl) (rightMulM_comm_conjTranspose Cs hr)), hres1, ?_⟩
  rw [hres2, adjoinedProj_eq_listMap]

/-- **The restriction `E'' = P'' F''` at the adjoined host, for a realisable map of `𝒩`** (Lemma 15.72(iii), the
realisable central projections; Lemma 13.28): for `z` with `L_z` realisable as a map of `𝒩`, the projection
`E'' = J L_z Jᴴ` of the adjoined frame is `P'' F''` for a map `F''` that is realisable up to a nonzero scale on the
strings of wires with the lists of the adjoined frame, commutes with their two actions and with `P''`. -/
theorem adjoinedProj_realisable {z : Fin k → ℂ}
    (hz : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z)) :
    ∃ F'' : Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs)) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (shoreKindCharts M).Realisable (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (c • F'')) ∧
      ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) F'' ∧
      F'' * adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O = adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O * F'' ∧
      adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O * F'' = adjoinedProj M xfer roots conj keep positive d lxfer Wc R O z := by
  obtain ⟨Fm, hFP, hPF, hFr, hl, hr⟩ := hz
  exact adjoinedProj_listRealisable_of M xfer roots conj keep positive d lxfer hpc hper R O
    (shorePalette_hNew M xfer roots conj keep positive d Wc)
    (shorePalette_hOld M xfer roots conj keep positive d hpc lxfer hper) hFP hPF hFr hl hr

/-- **The restriction `E'' = P'' F''` at the sort in the form `k + 1 + 2`.** -/
theorem adjoinedProjK_realisable {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1)
    {z : Fin k → ℂ}
    (hz : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z)) :
    ∃ F'' : Matrix ((shoreFamily M).Tup (adjoinedSortK M xfer roots conj keep positive d lxfer Wc O h) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs))
      ((shoreFamily M).Tup (adjoinedSortK M xfer roots conj keep positive d lxfer Wc O h) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs)) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (shoreKindCharts M).Realisable (adjoinedSortK M xfer roots conj keep positive d lxfer Wc O h)
        (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (c • F'')) ∧
      ActsCommute M (adjoinedSortK M xfer roots conj keep positive d lxfer Wc O h)
        (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) F'' ∧
      F'' * matCast _ _ (adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O) =
        matCast _ _ (adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O) * F'' ∧
      matCast _ _ (adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O) * F'' =
        adjoinedProjK M xfer roots conj keep positive d lxfer Wc R O h z := by
  obtain ⟨F'', ⟨c, hc, hreal⟩, hact, h1, h2⟩ := adjoinedProj_realisable M xfer roots conj keep positive d lxfer hpc hper R O hz
  have hsm : ∀ {N N' : ℕ} (e : N = N') (s : Fin N → Bool) {Y Y' : Type}
      (E : Matrix ((shoreFamily M).Tup s × Y') ((shoreFamily M).Tup s × Y) ℂ), matCast e s (c • E) = c • matCast e s E := by
    intro N N' e s Y Y' E
    subst e
    rfl
  refine ⟨matCast _ _ F'', ⟨c, hc, ?_⟩, actsCommute_matCast M _ _ _ hact, ?_, ?_⟩
  · rw [← hsm]
    exact realisable_matCast M _ _ _ hreal
  · rw [matCast_mul, matCast_mul, h1]
  · rw [matCast_mul, h2]
    rfl

/-- **The passages at the old places, summed, commute with `E''`** (Lemma 15.72(iii), the realisable central projections;
Lemma 15.67, the projection rule with the larger numbering, restricted to the numberings as in Lemma 15.60): for an
idempotent `z` with `L_z` realisable as a map of `𝒩`, `E'' = P'' F''` is the restriction of the realisable lift `F''`
by `P''`, whose padding commutes with the passages of the objects at the places. -/
theorem adjoinedProj_oldPlaceThetaPass_natural
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) {z : Fin k → ℂ}
    (hz : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z))
    (hzz : regAlgProd (frobRegAlg R) z z = z)
    (hQp : PlacePassesCommute M xfer roots conj keep positive d B
      (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedRegProj M xfer roots conj keep positive d lxfer Wc R O)) :
    (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
        oldPlaceThetaPass M xfer roots conj keep positive d lxfer Wc B O l r) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ adjoinedProj M xfer roots conj keep positive d lxfer Wc R O z) =
      (adjoinedProj M xfer roots conj keep positive d lxfer Wc R O z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer Wc B O l r) := by
  obtain ⟨F'', ⟨c, hc, hFr⟩, hFc, hFQ, hQF⟩ := adjoinedProj_realisable M xfer roots conj keep positive d lxfer hpc hper R O hz
  exact oldPlaceThetaPass_sum_natural_restricted (k := k) M xfer roots conj keep positive d B lxfer Wc O h _
    (adjoinedRegProj_actsCommute M xfer roots conj keep positive d lxfer Wc R O) hQp _ F'' c hc hFr hFc hFQ hQF
    (adjoinedProj_idem M xfer roots conj keep positive d lxfer Wc R O hzz)

end Bundles

end SymPlGH.Paper.Section15Steps
