module

public import SymPlGH.Paper.Section14StepsNumberedPieces
public import SymPlGH.Paper.Section14StepsDecompositions
public import SymPlGH.Paper.Section13StepsWedderburn

/-!
# Numbered parts of a displacement wire (Lemma 14.32 for displacement wires)

For one label wire `L_s` of a family, with its algebra of numberings `N` (`codeAlg`) and the simple
summands of `N` given by matrix units:

* `code_numberedParts_matching`: a decomposition of a carrier `Y` by `L_s` with projections of rank
  at most one, carried by projections of rank at most one, with `dim Y = dim L_s`: the numbered parts
  are an orthogonal resolution of `N ⊗ Y`, one for each number, each single, and each matches the
  simple summands of `N` on its left bijectively with those on its right;
* `displacement_numberedParts`: Lemma 14.32 for a displacement wire `𝕄 = W 𝒜_s`, decomposed by the
  multiplication from the left (ranges `ℂ W E_{π⁻¹(g)}`) and carried by the multiplication from the
  right (ranges `ℂ W E_g`, (14.seenright)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPiecesDisplacement

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburn
open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumberedPieces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Code

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {s : σ} {n : ℕ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The right action of the algebra of numberings of `L_s` on `N ⊗ Y` is `Π^* (1 ⊗ rm) Π`. -/
theorem code_ract_eq_rho (P : F.Carrier Y) (w : (Fin (n + 2) → F.X s) → ℂ) :
    (codeAlg F s n).ract (numPass F s n (P.pass s)) w =
      rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w :=
  (StepsNumbers.conj_rightMul F s n P w).symm

/-- **Lemma 14.32 for one label wire**, in its algebra of numberings `N` with the simple summands
given by matrix units `W`: a decomposition `D` of a carrier `Y` by `L_s` with projections of rank at
most one, carried by projections `Q'_a` of rank at most one, with `dim Y = dim L_s`. With a numbering
adjoined, `N ⊗ Y` is the orthogonal sum of the numbered parts `Θ_i`, one for each number; each is
single; and each matches the simple summands of `N` on its left bijectively with those on its
right. -/
theorem code_numberedParts_matching (full : Fintype.card (F.X s) = n + 2)
    (W : Wedderburn (codeAlg F s n)) (P : F.Carrier Y) (D : Decomposition F s P)
    (rank : ∀ a, (D.Q F s a).rank ≤ 1) (Q' : F.X s → Matrix Y Y ℂ) (carried : IsCarried F s n P D Q')
    (rank' : ∀ a, (Q' a).rank ≤ 1) (hcard : Fintype.card Y = Fintype.card (F.X s)) :
    ((∀ i, CommutesBoth F s n (P.pass s) (P.pass s) (Theta F s n D i)) ∧
      (∀ i, (Theta F s n D i)ᴴ = Theta F s n D i) ∧
      (∀ i j, Theta F s n D i * Theta F s n D j = if i = j then Theta F s n D i else 0) ∧
      ∑ i, Theta F s n D i = F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ i, IsSingle (codeAlg F s n) W (numPass F s n (P.pass s))
      (LinearMap.range (Theta F s n D i).mulVecLin)) ∧
    ∀ i, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult (codeAlg F s n) W (numPass F s n (P.pass s))
        (LinearMap.range (Theta F s n D i).mulVecLin) b c = if c = lam b then 1 else 0 := by
  have parts := theta_numberedParts F s n full P D
  have iso : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) =
      (codeAlg F s n).O ⊗ₖ (1 : Matrix Y Y ℂ) := (AdjoiningNumbering.numbering_passage F s n P).2.1
  have coiso : numPass F s n (P.pass s) * (numPass F s n (P.pass s))ᴴ =
      (1 : Matrix Y Y ℂ) ⊗ₖ (codeAlg F s n).O := (AdjoiningNumbering.numbering_passage F s n P).2.2.1
  have hρ : ∀ w, (codeAlg F s n).InNum w →
      (codeAlg F s n).ract (numPass F s n (P.pass s)) w =
        rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w := fun w _ => code_ract_eq_rho P w
  have hcomm : ∀ i, (codeAlg F s n).Commutes (numPass F s n (P.pass s)) (numPass F s n (P.pass s))
      (Theta F s n D i) := fun i => parts.1 i
  have Θidem : ∀ i, Theta F s n D i * Theta F s n D i = Theta F s n D i := fun i => by
    rw [parts.2.2.1 i i, if_pos rfl]
  have single : ∀ i, IsSingle (codeAlg F s n) W (numPass F s n (P.pass s))
      (LinearMap.range (Theta F s n D i).mulVecLin) := by
    intro i
    obtain ⟨h', hh', hs', right⟩ := carried.2.2 i
    refine single_of_forms W iso coiso hρ (hcomm i) (Θidem i)
      (fun a k => F.slotImage s n i a k ()) (D.Q F s) (fun a => slotImage_inN F s n i a)
      (fun a => ?_) ?_ (fun a => D.idem a) rank rfl h' Q' (fun a => (hh' a).1)
      (fun a => (hh' a).2) hs' (fun a => (carried.1 a).2) rank' right
    · funext t
      have e := NumberedWires.slotImage_slot_product F s n a a i t
      simp only [ite_true] at e
      simpa only [NumAlg.mul, codeAlg] using e
    · funext k
      have e := congrFun (congrFun (F.sum_slotImage s n i) k) ()
      simp only [Matrix.sum_apply] at e
      simpa only [Finset.sum_apply, CodeFamily.regularUnit, codeAlg] using e
  refine ⟨parts, single, fun i => ?_⟩
  exact matching_of_single W iso coiso hρ (Theta F s n D) hcomm Θidem parts.2.2.2 single
    (by rw [hcard, Fintype.card_fin, full]) i

end Code

section Displacement

open SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDecompositions SymPlGH.Paper.StepsFromRight

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {s : σ} {ℓ : F.X s ≃ Fin r}
  [Nonempty ι] {n : ℕ}

/-- A diagonal `0`/`1` matrix with at most one `1` has rank at most one. -/
theorem diag_rank_le_one (p : Fin r → Prop) [DecidablePred p] (hp : ∀ y y', p y → p y' → y = y') :
    (Matrix.of fun y y' : Fin r => if y = y' ∧ p y' then (1 : ℂ) else 0).rank ≤ 1 := by
  have e : (Matrix.of fun y y' : Fin r => if y = y' ∧ p y' then (1 : ℂ) else 0) =
      Matrix.diagonal fun y => if p y then 1 else 0 := by
    ext y y'
    by_cases h : y = y'
    · subst h; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h]
  rw [e, Matrix.rank_diagonal, Fintype.card_le_one_iff]
  rintro ⟨y, hy⟩ ⟨y', hy'⟩
  have a : p y := by by_contra h; simp [h] at hy
  have b : p y' := by by_contra h; simp [h] at hy'
  exact Subtype.ext (hp y y' a b)

/-- **Lemma 14.32 (numbered parts) for a displacement wire.** Let `𝕄 = W 𝒜_s` be a displacement wire
of the side `s`, the label wire `𝒜_s` the code `s` of a family with `n + 2` labels and `𝕄` a carrier
whose passage is that of `𝒜_s`, and let the simple summands of the algebra of numberings `N` be given
by matrix units `Wd`. The decomposition of `𝕄` is the multiplication from the left by the `E_g`. With
a numbering adjoined, `N ⊗ 𝕄` is the orthogonal sum of the numbered parts, one for each number; each
is single; and each matches the simple summands of `N` on its left bijectively with those on its
right. -/
theorem displacement_numberedParts (full : Fintype.card (F.X s) = n + 2) {M : DisplacementWire A}
    {P : F.Carrier (Fin r)} (hM : IsSidePassage A F s ℓ (passM M) (P.pass s))
    (hA : IsSidePassage A F s ℓ (sidePassA A F s ℓ) (F.cross s s)) (Wd : Wedderburn (codeAlg F s n)) :
    let D := leftDecomposition hM hA
    ((∀ i, CommutesBoth F s n (P.pass s) (P.pass s) (Theta F s n D i)) ∧
      (∀ i, (Theta F s n D i)ᴴ = Theta F s n D i) ∧
      (∀ i j, Theta F s n D i * Theta F s n D j = if i = j then Theta F s n D i else 0) ∧
      ∑ i, Theta F s n D i = F.regularProjection s n ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
    (∀ i, IsSingle (codeAlg F s n) Wd (numPass F s n (P.pass s))
      (LinearMap.range (Theta F s n D i).mulVecLin)) ∧
    ∀ i, ∃ lam : Wd.B ≃ Wd.B, (∀ b, Wd.size (lam b) = Wd.size b) ∧
      ∀ b c, pairMult (codeAlg F s n) Wd (numPass F s n (P.pass s))
        (LinearMap.range (Theta F s n D i).mulVecLin) b c = if c = lam b then 1 else 0 := by
  intro D
  have carried := (criterion F s n full P D (rightMat F s ℓ) (right_passes hM hA) rightMat_herm
    rightMat_idem rightMat_sum (left_eq_right_mul hM)).1
  refine code_numberedParts_matching full Wd P D (fun a => ?_) _ carried (fun a => ?_)
    (Fintype.card_congr ℓ.symm)
  · have e : D.Q F s a = Matrix.of fun y y' : Fin r => if y = y' ∧ ℓ a = M.π y' then (1 : ℂ) else 0 := by
      ext y y'; simp [D, leftDecomposition, Decomposition.Q, leftMat]
    rw [e]
    exact diag_rank_le_one _ fun y y' h h' => M.π.injective (h.symm.trans h')
  · have e : (Matrix.of fun y y' => rightMat F s ℓ y (y', a)) =
        Matrix.of fun y y' : Fin r => if y = y' ∧ y' = ℓ a then (1 : ℂ) else 0 := by
      ext y y'; simp [rightMat]
    rw [e]
    exact diag_rank_le_one _ fun y y' h h' => h.trans h'.symm

end Displacement

end SymPlGH.Paper.StepsPiecesDisplacement
