module

public import SymPlGH.Paper.Section14StepsPiecesDisplacement

/-!
# Numbered parts of a wire decomposed by basis projections and a matched passage (Lemma 14.32, the
ranges of the squares)

Let a carrier `Y` of a family have an orthonormal basis `e_J` indexed by the labels of the wire `L_s`,
let the decomposition of `Y` by `L_s` be by the projections `θ_J` onto the `e_J`, and let the passage
`τ` of `L_s` through `Y` be matched: `τ_{JJ} e_J = e_J` ((14.taumatched)). Then:

* `matched_block`: `e_J^* τ_{Ja} = [a = J] e_J^*`;
* `fromRight_matched`: `ϑ = ϑ' ∘ τ` for `ϑ'(χ ⊗ e_J) = θ_J χ` ((14.fromright) for this wire);
* `passes_of_fromRight`: `ϑ'` commutes with the passages of `L_s`, because `ϑ` does and `τ` satisfies the
  half-braid with the crossing of `L_s`;
* `matched_numberedParts`: Lemma 14.32 for such a wire: with a numbering adjoined, the numbered parts are
  an orthogonal resolution, one for each number, each single, and each matches the simple summands of
  `N` on its left bijectively with those on its right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPiecesSquares

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburn
open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsPiecesDisplacement
open scoped Matrix Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {s : σ} {n : ℕ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage is natural for the passages of `L_s`** (the half-braid of the carrier, in blocks):
`τ ∘ (∑_h c_{hb} ⊗ τ_{ah}) = (∑_h τ_{hb} ⊗ c_{ah}) ∘ τ`. -/
theorem pass_natural (P : F.Carrier Y) (a b : F.X s) :
    P.pass s * passageBlock (successiveCarrierPassage (F.cross s s) (P.pass s)) a b =
      passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b * P.pass s := by
  have br := P.braid s s
  ext ⟨y, x⟩ ⟨x', y'⟩
  have e := congrFun (congrFun (br b a x' x) y) y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, passageBlock, smul_eq_mul,
    Fintype.sum_prod_type] at e
  rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply, passageBlock,
    Finset.mul_sum, Finset.sum_mul]
  have L : ∀ (f : F.X s → Y → F.X s → ℂ) (g : F.X s → F.X s → ℂ),
      (∑ x1, ∑ y1, ∑ x3, f x1 y1 x3 * g x1 x3) = ∑ x1, ∑ x3, g x1 x3 * ∑ y1, f x1 y1 x3 := by
    intro f g
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y1 _ => by ring
  have R : ∀ (f : F.X s → F.X s → Y → ℂ),
      (∑ x1, ∑ x2, ∑ x3, f x1 x2 x3) = ∑ x3, ∑ x2, ∑ x1, f x1 x2 x3 := by
    intro f
    rw [Finset.sum_comm]
    rw [show (∑ y, ∑ x, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z from
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    exact Finset.sum_comm
  calc _ = ∑ x1, ∑ x3, F.cross s s (x1, x3) (b, x') *
        ∑ y1, P.pass s (y, x) (x1, y1) * P.pass s (y1, a) (x3, y') := by
          rw [← L]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := e.symm
    _ = _ := by
          simp only [Finset.mul_sum]
          rw [R]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- **`ϑ'` commutes with the passages of `L_s`**: if `ϑ = ϑ' ∘ τ` and `ϑ` commutes with the passages,
so does `ϑ' = ϑ ∘ τ⁻¹`, because `τ` satisfies the half-braid with the crossing of `L_s`. -/
theorem passes_of_fromRight (P : F.Carrier Y) (D : Decomposition F s P) (θ' : Matrix Y (Y × F.X s) ℂ)
    (hθ : D.θ = θ' * P.pass s) (a b : F.X s) :
    passageBlock (P.pass s) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b := by
  have u := P.unitary s
  set p := P.pass s
  set Sc := passageBlock (successiveCarrierPassage (F.cross s s) p) a b
  set Sp := passageBlock (successiveCarrierPassage p (F.cross s s)) a b
  have hθ' : θ' = D.θ * pᴴ := by rw [hθ, Matrix.mul_assoc, u.2, Matrix.mul_one]
  have nat : Sc * pᴴ = pᴴ * Sp := by
    have h := pass_natural P a b
    calc Sc * pᴴ = pᴴ * (p * Sc) * pᴴ := by rw [← Matrix.mul_assoc, u.1, Matrix.one_mul]
      _ = pᴴ * (Sp * p) * pᴴ := by rw [h]
      _ = pᴴ * Sp := by rw [Matrix.mul_assoc, Matrix.mul_assoc, u.2, Matrix.mul_one]
  have hp : passageBlock p a b * D.θ = D.θ * Sc := D.passes a b
  rw [hθ', ← Matrix.mul_assoc, hp, Matrix.mul_assoc, nat, ← Matrix.mul_assoc]

/-- The projection onto the basis vectors `e_y` with `p y`. -/
def diagProj (p : Y → Prop) [DecidablePred p] : Matrix Y Y ℂ :=
  Matrix.of fun y y' => if y = y' ∧ p y' then 1 else 0

theorem diagProj_herm (p : Y → Prop) [DecidablePred p] : (diagProj p).IsHermitian := by
  ext y y'
  simp only [diagProj, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y = y'
  · subst h; split_ifs <;> simp
  · rw [if_neg (fun e => h e.1.symm), if_neg (fun e => h e.1)]; simp

theorem diagProj_idem (p : Y → Prop) [DecidablePred p] : diagProj p * diagProj p = diagProj p := by
  ext y y'
  simp only [diagProj, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single y']
  · by_cases h : y = y'
    · subst h; split_ifs <;> simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

theorem diagProj_rank (p : Y → Prop) [DecidablePred p] (hp : ∀ y y', p y → p y' → y = y') :
    (diagProj p).rank ≤ 1 := by
  have e : diagProj p = Matrix.diagonal fun y => if p y then 1 else 0 := by
    ext y y'
    by_cases h : y = y'
    · subst h; simp [diagProj, Matrix.diagonal]
    · simp [diagProj, Matrix.diagonal, h]
  rw [e, Matrix.rank_diagonal, Fintype.card_le_one_iff]
  rintro ⟨y, hy⟩ ⟨y', hy'⟩
  have a : p y := by by_contra h; simp [h] at hy
  have b : p y' := by by_contra h; simp [h] at hy'
  exact Subtype.ext (hp y y' a b)

/-- The map `ϑ' : Y ⊗ L_s → Y`, `χ ⊗ e_J ↦ θ_J χ`. -/
def thetaMatched (e : F.X s ≃ Y) : Matrix Y (Y × F.X s) ℂ :=
  Matrix.of fun y q => if y = q.1 ∧ q.1 = e q.2 then 1 else 0

theorem thetaMatched_Q (e : F.X s ≃ Y) (a : F.X s) :
    (Matrix.of fun y y' => thetaMatched e y (y', a)) = diagProj (fun y => y = e a) := by
  ext y y'; simp [thetaMatched, diagProj]

theorem thetaMatched_sum (e : F.X s ≃ Y) :
    ∑ a, (Matrix.of fun y y' => thetaMatched e y (y', a)) = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.of_apply, thetaMatched, Matrix.one_apply]
  by_cases h : y = y'
  · subst h
    simp only [true_and, ite_true]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp
    · intro a _ ha
      rw [if_neg]
      intro h'; exact ha (by rw [h', Equiv.symm_apply_apply])
    · simp
  · simp [h]

/-- **A matched passage** ((14.taumatched) in the entries): if the block `τ_{JJ}` of the passage has
`e_J^* τ_{JJ} e_J = 1`, then the row `e_J` of `τ_{Ja}` is `[a = J] e_J^*`. -/
theorem matched_block (P : F.Carrier Y) (e : F.X s ≃ Y)
    (matched : ∀ J, passageBlock (P.pass s) J J (e J) (e J) = 1) (J a : F.X s) (z : Y) :
    passageBlock (P.pass s) J a (e J) z = if a = J ∧ z = e J then 1 else 0 := by
  have magic := P.magic s
  have herm : ∀ (a : F.X s) (z : Y),
      passageBlock (P.pass s) J a z (e J) = star (passageBlock (P.pass s) J a (e J) z) := by
    intro a z
    have := congrFun (congrFun (magic.hermitian J a) z) (e J)
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hB : ∀ z, passageBlock (P.pass s) J J (e J) z = if z = e J then 1 else 0 := by
    have idem := congrFun (congrFun (magic.rowProduct J J J) (e J)) (e J)
    rw [if_pos rfl, Matrix.mul_apply] at idem
    have idem' : ∑ z, passageBlock (P.pass s) J J (e J) z * star (passageBlock (P.pass s) J J (e J) z) =
        passageBlock (P.pass s) J J (e J) (e J) := by
      rw [← idem]; exact Finset.sum_congr rfl fun z _ => by rw [herm J z]
    have hn : ((∑ z, Complex.normSq (passageBlock (P.pass s) J J (e J) z) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← matched J, ← idem']
      exact Finset.sum_congr rfl fun z _ => (Complex.mul_conj _).symm
    have hr : ∑ z, Complex.normSq (passageBlock (P.pass s) J J (e J) z) = 1 := by exact_mod_cast hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e J))] at hr
    have h1 : Complex.normSq (passageBlock (P.pass s) J J (e J) (e J)) = 1 := by
      rw [matched J]; simp
    rw [h1, add_eq_left] at hr
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Complex.normSq_nonneg _)).1 hr
    intro z
    by_cases hz : z = e J
    · subst hz; rw [if_pos rfl]; exact matched J
    · rw [if_neg hz]
      exact Complex.normSq_eq_zero.1 (h0 z (Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩))
  by_cases ha : a = J
  · subst ha
    simp only [true_and]
    exact hB z
  · rw [if_neg (fun h => ha h.1)]
    have col : ∀ w, passageBlock (P.pass s) J J w (e J) = if w = e J then 1 else 0 := by
      intro w
      rw [herm J w, hB w]
      split_ifs <;> simp
    have prod := congrFun (congrFun (magic.rowProduct J a J) z) (e J)
    rw [if_neg ha, Matrix.mul_apply, Finset.sum_eq_single (e J)] at prod
    · rw [col (e J), if_pos rfl, mul_one] at prod
      rw [← star_star (passageBlock (P.pass s) J a (e J) z), ← herm a z]
      change star (passageBlock (P.pass s) J a z (e J)) = 0
      rw [show passageBlock (P.pass s) J a z (e J) = 0 from prod]
      simp
    · intro w _ hw; rw [col w, if_neg hw, mul_zero]
    · simp

/-- **(14.fromright) for a wire with a matched passage**: `ϑ = ϑ' ∘ τ`, where `ϑ(e_a ⊗ χ) = θ_a χ` is the
decomposition by the basis projections and `ϑ'(χ ⊗ e_J) = θ_J χ`. -/
theorem fromRight_matched (P : F.Carrier Y) (e : F.X s ≃ Y)
    (matched : ∀ J, passageBlock (P.pass s) J J (e J) (e J) = 1) (θ : Matrix Y (F.X s × Y) ℂ)
    (hθ : ∀ a, (Matrix.of fun y y' => θ y (a, y')) = diagProj (fun y => y = e a)) :
    θ = thetaMatched e * P.pass s := by
  ext y ⟨a, y''⟩
  have h := congrFun (congrFun (hθ a) y) y''
  simp only [Matrix.of_apply, diagProj] at h
  rw [h, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single (e.symm y)]
    · simp only [thetaMatched, Matrix.of_apply, Equiv.apply_symm_apply, and_self, ite_true, one_mul]
      have m := matched_block P e matched (e.symm y) a y''
      simp only [passageBlock, Equiv.apply_symm_apply] at m
      rw [m]
      by_cases h1 : y = y''
      · subst h1
        by_cases h2 : y = e a
        · subst h2; simp
        · rw [if_neg (fun h => h2 h.2), if_neg]
          intro h; apply h2; rw [h.1]; simp
      · rw [if_neg (fun h => h1 h.1), if_neg]
        intro h; exact h1 h.2.symm
    · intro J _ hJ
      simp only [thetaMatched, Matrix.of_apply, true_and]
      rw [if_neg, zero_mul]
      intro h; exact hJ (by rw [h, Equiv.symm_apply_apply])
    · simp
  · intro y1 _ hy
    refine Finset.sum_eq_zero fun J _ => ?_
    simp only [thetaMatched, Matrix.of_apply]
    rw [if_neg (fun h => hy h.1.symm), zero_mul]
  · simp

/-- **Lemma 14.32 for a wire decomposed by basis projections with a matched passage** (the ranges of
the squares): let a carrier `Y` have the basis `e_J` indexed by the labels of `L_s`, the decomposition
`D` of `Y` by `L_s` be by the projections `θ_J` onto the `e_J`, and the passage `τ` of `L_s` through `Y`
be matched, `e_J^* τ_{JJ} e_J = 1`. With a numbering adjoined, `N ⊗ Y` is the orthogonal sum of the
numbered parts `Θ_i`, one for each number; each is single; and each matches the simple summands of `N`
on its left bijectively with those on its right. -/
theorem matched_numberedParts (full : Fintype.card (F.X s) = n + 2) (W : Wedderburn (codeAlg F s n))
    (P : F.Carrier Y) (e : F.X s ≃ Y) (matched : ∀ J, passageBlock (P.pass s) J J (e J) (e J) = 1)
    (D : Decomposition F s P) (hD : ∀ a, D.Q F s a = diagProj (fun y => y = e a)) :
    ((∀ i, CommutesBoth F s n (P.pass s) (P.pass s) (Theta F s n D i)) ∧
      (∀ i, (Theta F s n D i)ᴴ = Theta F s n D i) ∧
      (∀ i j, Theta F s n D i * Theta F s n D j = if i = j then Theta F s n D i else 0) ∧
      ∑ i, Theta F s n D i = F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ i, IsSingle (codeAlg F s n) W (numPass F s n (P.pass s))
      (LinearMap.range (Theta F s n D i).mulVecLin)) ∧
    ∀ i, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult (codeAlg F s n) W (numPass F s n (P.pass s))
        (LinearMap.range (Theta F s n D i).mulVecLin) b c = if c = lam b then 1 else 0 := by
  have hθ := fromRight_matched P e matched D.θ hD
  have carried := (criterion F s n full P D (thetaMatched e) (passes_of_fromRight P D _ hθ)
    (fun a => by rw [thetaMatched_Q]; exact diagProj_herm _)
    (fun a => by rw [thetaMatched_Q]; exact diagProj_idem _) (thetaMatched_sum e) hθ).1
  refine code_numberedParts_matching full W P D (fun a => ?_) _ carried (fun a => ?_)
    (Fintype.card_congr e.symm)
  · rw [hD]; exact diagProj_rank _ fun y y' h h' => h.trans h'.symm
  · rw [thetaMatched_Q]; exact diagProj_rank _ fun y y' h h' => h.trans h'.symm

end SymPlGH.Paper.StepsPiecesSquares
