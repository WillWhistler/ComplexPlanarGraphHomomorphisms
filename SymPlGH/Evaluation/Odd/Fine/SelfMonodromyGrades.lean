module

public import SymPlGH.Evaluation.Odd.Fine.FineCutCrossings
public import SymPlGH.Evaluation.Odd.Fine.FineReaderCovariance
public import SymPlGH.Evaluation.Odd.Fine.CutGradePassing

@[expose] public section

attribute [local simp] Function.swap

/-!
# The monodromy of a fine self-passage keeps the grades (Lemmas 15.16 and 15.17)

Lemma 15.16 (the monodromy `R R` has its coefficients in `K ⊗ K`, and the opened readers are
covariant at the same position under `F(R)`), Lemma 15.17 (the grade projections are kept by the crossings).

At the regular range, with `J` the multiplication map of two openings of a strand, `E` the exchange of the
strand past itself and `Θ` the opened reader at a slot, the covariance of the reader
(`exch_jt_reader`) reads `J (1 ⊗ Θ) = Ξ J` with `Ξ = (1 ⊗ E)ᴴ (Θ ⊗ 1) (1 ⊗ E)`. The monodromy
`M = E E = Σ c(a, b) P_a ⊗ P_b` has its coefficients in the code, so it commutes with the reader on the
first factor, `Θ ⊗ 1`, and hence with its conjugate `Ξ`. Compressed to the component and read through the
tensor comparison:

* `OpenedCarrierData.tensorIso_conj_whiskerLeft`: an endomorphism `π` of the second opening and an
  endomorphism `g` of the opened tensor carrier with matrix `1 ⊗ F` commute through the comparison when
  `J (1 ⊗ Θ) = Ξ J` and `1 ⊗ F` commutes with `Ξ`;
* `FineCodeData.tensorOpened_exch_self_endo`: **the opened readers of a fine strand in the passed slot
  commute with the opened monodromy** `F(R) F(R)`;
* `FineCodeData.fineCutCrossings_monodromyGraded`: the crossings of the fine cut have graded monodromy, so
  `FineCodeData.fineCutCrossings_hostCable3_passing`: **the passage of a pair through a host letter keeps
  the grade of its first letter** at the fine cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Record.Direct SymPlGH.Evaluation.Symmetric
open scoped Kronecker

section Matrices

variable {G Z N : Type} [Fintype G] [DecidableEq G] [Fintype Z] [DecidableEq Z] [Fintype N] [DecidableEq N]

/-- An exchange `E` with `Eᴴ E = 1` carrying `Θ₂` after `J` to `Θ₁` gives `J Θ₂ = (1 ⊗ Eᴴ) Θ₁ (1 ⊗ E) J`. -/
theorem conj_of_exch_mul (J : Matrix (G × Z) N ℂ) (Θ₂ : Matrix N N ℂ) (Θ₁ : Matrix (G × Z) (G × Z) ℂ)
    (E : Matrix Z Z ℂ) (iso : Eᴴ * E = 1)
    (hE : ((1 : Matrix G G ℂ) ⊗ₖ E) * J * Θ₂ = Θ₁ * (((1 : Matrix G G ℂ) ⊗ₖ E) * J)) :
    J * Θ₂ = ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * Θ₁ * ((1 : Matrix G G ℂ) ⊗ₖ E) * J := by
  have u : ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * ((1 : Matrix G G ℂ) ⊗ₖ E) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  calc J * Θ₂ = ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * ((1 : Matrix G G ℂ) ⊗ₖ E) * J * Θ₂ := by
        rw [u, Matrix.one_mul]
    _ = ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * (((1 : Matrix G G ℂ) ⊗ₖ E) * J * Θ₂) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hE]; simp only [Matrix.mul_assoc]

/-- **The square of a unitary commutes with the conjugate of what it commutes with**:
`(1 ⊗ E E)` commutes with `(1 ⊗ Eᴴ) Θ (1 ⊗ E)` when it commutes with `Θ`. -/
theorem kron_sq_comm_conj (E : Matrix Z Z ℂ) (Θ : Matrix (G × Z) (G × Z) ℂ) (iso : Eᴴ * E = 1)
    (coiso : E * Eᴴ = 1)
    (hC : Θ * ((1 : Matrix G G ℂ) ⊗ₖ (E * E)) = ((1 : Matrix G G ℂ) ⊗ₖ (E * E)) * Θ) :
    ((1 : Matrix G G ℂ) ⊗ₖ (E * E)) * (((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * Θ * ((1 : Matrix G G ℂ) ⊗ₖ E)) =
      (((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * Θ * ((1 : Matrix G G ℂ) ⊗ₖ E)) * ((1 : Matrix G G ℂ) ⊗ₖ (E * E)) := by
  have sq : (1 : Matrix G G ℂ) ⊗ₖ (E * E) = ((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ E) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h₁ : ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * ((1 : Matrix G G ℂ) ⊗ₖ E) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have h₂ : ((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, coiso, Matrix.one_kronecker_one]
  rw [sq] at hC ⊢
  calc ((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ E) *
        (((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * Θ * ((1 : Matrix G G ℂ) ⊗ₖ E))
      = ((1 : Matrix G G ℂ) ⊗ₖ E) * (((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ)) * Θ *
          ((1 : Matrix G G ℂ) ⊗ₖ E) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix G G ℂ) ⊗ₖ E) * Θ * ((1 : Matrix G G ℂ) ⊗ₖ E) := by rw [h₂, Matrix.mul_one]
    _ = ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) * ((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ E) * Θ *
          ((1 : Matrix G G ℂ) ⊗ₖ E) := by rw [h₁, Matrix.one_mul]
    _ = ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) *
          (((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ E) * Θ) * ((1 : Matrix G G ℂ) ⊗ₖ E) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix G G ℂ) ⊗ₖ Eᴴ) *
          (Θ * (((1 : Matrix G G ℂ) ⊗ₖ E) * ((1 : Matrix G G ℂ) ⊗ₖ E))) * ((1 : Matrix G G ℂ) ⊗ₖ E) := by
        rw [← hC]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The reader of an action on the first factor commutes with a map of the two strands commuting with
the reader projections tensored with the identity.** -/
theorem firstTensor_actionReader_comm {X Y W : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype W]
    [DecidableEq W] (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ)
    (M : Matrix (Y × W) (Y × W) ℂ)
    (hM : ∀ x, (ρ x ⊗ₖ (1 : Matrix W W ℂ)) * M = M * (ρ x ⊗ₖ (1 : Matrix W W ℂ))) :
    firstTensor (actionReader m h ρ) (1 : Matrix W W ℂ) * ((1 : Matrix G G ℂ) ⊗ₖ M) =
      ((1 : Matrix G G ℂ) ⊗ₖ M) * firstTensor (actionReader m h ρ) (1 : Matrix W W ℂ) := by
  unfold actionReader
  rw [firstTensor_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [firstTensor_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hM x]

end Matrices

section Compressed

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- The compression `(Vᴴ ⊗ 1) Ξ (V ⊗ 1)` of an endomorphism of the regular range of two strands. -/
abbrev hatOn (Ξ : Matrix (X × (D₁.Y × D₂.Y)) (X × (D₁.Y × D₂.Y)) ℂ) :
    Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × (D₁.Y × D₂.Y)) ℂ :=
  (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * Ξ * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))

/-- The compression `hatOn` on the coordinates of the opened tensor carrier. -/
abbrev hatOnB (c₃ hc passMul pass) (Ξ : Matrix (X × (D₁.Y × D₂.Y)) (X × (D₁.Y × D₂.Y)) ℂ) :
    Matrix (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι ℂ :=
  hatOn D₁ D₂ Ξ

/-- **The comparison carries an endomorphism of the second factor to the compression of its transport**:
if `J (1 ⊗ Θ) = Ξ J` then `g (1 ⊗ Θ̂) = Ξ̂ g` for the compressed multiplication map `g`. -/
theorem tensorMap_second_hat (Θ : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * Θ)
    (Ξ : Matrix (X × (D₁.Y × D₂.Y)) (X × (D₁.Y × D₂.Y)) ℂ)
    (hJ : jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ) = Ξ * jMat D₁ D₂) :
    tensorMap D₁ D₂ * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂.Wᴴ * Θ * D₂.W)) =
      hatOn D₁ D₂ Ξ * tensorMap D₁ D₂ := by
  have e : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have k := kronW_second D₁ D₂ Θ hΘ
  unfold tensorMap hatOn
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂.Wᴴ * Θ * D₂.W))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          (jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ)) * (D₁.W ⊗ₖ D₂.W) := by
        rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), k]
        simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * Ξ *
          (((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) := by
        rw [hJ, jMat_W]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← e]; simp only [Matrix.mul_assoc]

/-- **An endomorphism of the second opening commutes through the comparison with an endomorphism of the
opened tensor carrier** (Lemma 15.16): if `J (1 ⊗ Θ) = Ξ J`, `π` is the compression of `Θ` and
`g` has the matrix `1 ⊗ F` with `1 ⊗ F` commuting with `Ξ`, then
`(F(Z) ◁ π) Φ g Φ⁻¹ = Φ g Φ⁻¹ (F(Z) ◁ π)`. -/
theorem tensorIso_conj_whiskerLeft (c₃ hc passMul pass) (π : D₂.letter ⟶ D₂.letter)
    (g : (tensor D₁ D₂ c₃ hc passMul pass).letter ⟶ (tensor D₁ D₂ c₃ hc passMul pass).letter)
    (Θ : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * Θ)
    (Ξ : Matrix (X × (D₁.Y × D₂.Y)) (X × (D₁.Y × D₂.Y)) ℂ)
    (hJ : jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ) = Ξ * jMat D₁ D₂)
    (F : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)
    (hF : ((1 : Matrix X X ℂ) ⊗ₖ F) * Ξ = Ξ * ((1 : Matrix X X ℂ) ⊗ₖ F))
    (hπ : BimCat.mat π = D₂.Wᴴ * Θ * D₂.W)
    (hg : BimCat.mat g = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ F) :
    (D₁.letter ◁ π) ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ g ≫
        (tensorIso D₁ D₂ c₃ hc passMul pass).inv =
      (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ g ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫
        (D₁.letter ◁ π) := by
  have hb1 : tensorMapB D₁ D₂ c₃ hc passMul pass *
      ((BimCat.bc D₁.letter D₂.letter).E * (BimCat.bc D₁.letter D₂.letter).Eᴴ) =
      tensorMapB D₁ D₂ c₃ hc passMul pass := by
    rw [(BimCat.bc D₁.letter D₂.letter).range]
    exact (D₁.letter.bim).mul_balancing_of_balanced D₂.letter.bim
      (cornerRefFrobenius hV).toSeparability _ (tensorMap_hbal D₁ D₂ c₃ hc passMul pass)
  have hk : tensorMapB D₁ D₂ c₃ hc passMul pass *
      ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ BimCat.mat π) =
      hatOnB D₁ D₂ c₃ hc passMul pass Ξ * tensorMapB D₁ D₂ c₃ hc passMul pass := by
    rw [hπ]
    exact tensorMap_second_hat D₁ D₂ Θ hΘ Ξ hJ
  have hR₀ : tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E *
      ((BimCat.bc D₁.letter D₂.letter).Eᴴ *
        ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ BimCat.mat π) * (BimCat.bc D₁.letter D₂.letter).E) =
      hatOnB D₁ D₂ c₃ hc passMul pass Ξ *
        (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E) := by
    calc _ = tensorMapB D₁ D₂ c₃ hc passMul pass *
          ((BimCat.bc D₁.letter D₂.letter).E * (BimCat.bc D₁.letter D₂.letter).Eᴴ) *
          ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ BimCat.mat π) *
          (BimCat.bc D₁.letter D₂.letter).E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb1, hk, Matrix.mul_assoc]
  have hR : BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom * BimCat.mat (D₁.letter ◁ π) =
      hatOnB D₁ D₂ c₃ hc passMul pass Ξ * BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom :=
    hR₀
  have hgH₀ : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ F) * hatOn D₁ D₂ Ξ =
      hatOn D₁ D₂ Ξ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ F) := by
    have c1 : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ F) * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
        (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ F) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have c2 : ((1 : Matrix X X ℂ) ⊗ₖ F) * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
        (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ F) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    unfold hatOn
    calc ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ F) * ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * Ξ *
          (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)))
        = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ F) * Ξ) *
            (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c1]; simp only [Matrix.mul_assoc]
      _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * Ξ *
            (((1 : Matrix X X ℂ) ⊗ₖ F) * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))) := by
          rw [hF]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [c2]; simp only [Matrix.mul_assoc]
  have hgH : BimCat.mat g * hatOnB D₁ D₂ c₃ hc passMul pass Ξ =
      hatOnB D₁ D₂ c₃ hc passMul pass Ξ * BimCat.mat g := by
    rw [hg]
    exact hgH₀
  have e₁ := congrArg BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom_inv_id
  have e₂ := congrArg BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).inv_hom_id
  rw [BimCat.mat_comp, BimCat.mat_id] at e₁ e₂
  set Q := BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).inv
  set P := BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom
  set H := hatOnB D₁ D₂ c₃ hc passMul pass Ξ
  have hQ : BimCat.mat (D₁.letter ◁ π) * Q = Q * H := by
    calc BimCat.mat (D₁.letter ◁ π) * Q = Q * P * BimCat.mat (D₁.letter ◁ π) * Q := by
          rw [e₁, Matrix.one_mul]
      _ = Q * (P * BimCat.mat (D₁.letter ◁ π)) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * H * (P * Q) := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = Q * H := by rw [e₂, Matrix.mul_one]
  apply BimCat.mat_injective
  simp only [BimCat.mat_comp]
  calc _ = Q * (BimCat.mat g * (P * BimCat.mat (D₁.letter ◁ π))) := by
        simp only [Matrix.mul_assoc]; try rfl
    _ = Q * (BimCat.mat g * H) * P := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = Q * H * (BimCat.mat g * P) := by rw [hgH]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hQ]; simp only [Matrix.mul_assoc]; try rfl

end OpenedCarrierData

end Compressed

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

attribute [local instance] StrandComponent.positionGroup

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The monodromy of a fine self-passage commutes with the atoms of its code on the first strand**
(Lemma 15.16: its coefficients lie in the code). -/
theorem exch_self_reader_comm (i : Bool) (x : Fin (d.D i).blockCount) :
    ((d.D i).codeAtom x ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) *
        (d.exch i i * d.exch i i) =
      d.exch i i * d.exch i i *
        ((d.D i).codeAtom x ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) := by
  obtain ⟨c, hc⟩ := d.exch_self_atomExpansion i
  rw [hc, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (d.D i).codeAtom_mul, (d.D i).codeAtom_mul]
  by_cases h : x = a
  · subst h
    rfl
  · simp only [h, Ne.symm h, ite_false]

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **An opened reader of a fine strand in the passed slot commutes with the opened monodromy**
(Lemma 15.16): for `π` the compression of the opened reader `Θ_a`,
`(F(D) ◁ π) F(R) F(R) = F(R) F(R) (F(D) ◁ π)`. -/
theorem tensorOpened_exch_self_endo
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)) (i : Bool)
    (a : Fin (d.codeFamily.slotCount sort i))
    (π : FO R hV hp (d.strandCarrier i) (pass i) ⟶ FO R hV hp (d.strandCarrier i) (pass i))
    (hπ : BimCat.mat π =
      (d.strandData R hV hp pass i).Wᴴ * (show Matrix (Fin k × (d.strandData R hV hp pass i).Y)
        (Fin k × (d.strandData R hV hp pass i).Y) ℂ from d.openedReader R i a) * (d.strandData R hV hp pass i).W) :
    (FO R hV hp (d.strandCarrier i) (pass i) ◁ π) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) =
      tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) ≫
        (FO R hV hp (d.strandCarrier i) (pass i) ◁ π) := by
  have hE := exch_jt_reader (refRegAlgebra R.specialDaggerFrobenius) (refRegAlgebra_assoc _)
    (d.strandData R hV hp pass i).recPass
    (inverse_productLaw _ _ _ (d.strandData R hV hp pass i).cu (d.strandData R hV hp pass i).cu'
      (d.strandData R hV hp pass i).passMul)
    ((d.codeFamily.slotPointed R full d.root i).γ a) ((d.strandCarrier i).unitary i).2
    (slotPointed_passes R full d.root (d.strandCarrier i) i a) ((d.strandCarrier i).magic i)
    (d.exch i i) (d.strandReader i).proj (d.exch_readerBlocks i i)
  have hJ := conj_of_exch_mul _ _ _ (d.exch i i) (d.F.exchange i i).iso hE
  have hC := firstTensor_actionReader_comm (refRegAlgebra R.specialDaggerFrobenius).mul
    (fun x t => (d.codeFamily.slotPointed R full d.root i).γ a t x) (d.strandReader i).proj
    (d.exch i i * d.exch i i) (fun x => d.exch_self_reader_comm i x)
  have hF := kron_sq_comm_conj (d.exch i i) _ (d.F.exchange i i).iso (d.F.exchange i i).coiso hC
  have key := OpenedCarrierData.tensorIso_conj_whiskerLeft (d.strandData R hV hp pass i)
    (d.strandData R hV hp pass i) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
    (d.pass_strands R hV hp pass i i) π
    (carrierHom R hV hp ((d.exch_hom i i).comp (d.exch_hom i i)) (d.pass_strands R hV hp pass i i)
      (d.pass_strands R hV hp pass i i))
    (d.openedReader R i a) ((d.openedReader_commutes R hV hp pass i a).left _ hp) _ hJ _ hF hπ
    (mat_carrierHom R hV hp _ _ _)
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id_assoc, carrierHom_comp_assoc]
  exact key

/-- **The opened readers of a fine strand commute with the monodromy of its self-passage, in the passed
slot** (Lemma 15.16). -/
theorem fine_monodromy_proj
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)) (p : Bool)
    (a : Fin (d.codeFamily.slotCount sort p)) :
    (letterObj (openedLetters (d.strandLetters R hV hp pass)) p ◁ d.fineProj R hV hp pass p a) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) =
      (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) ≫
        (d.fineDetector R hV hp pass p).pass (letterObj (openedLetters (d.strandLetters R hV hp pass)) p) ≫
        (letterObj (openedLetters (d.strandLetters R hV hp pass)) p ◁ d.fineProj R hV hp pass p a) := by
  have hπ := (bflat_letter_endo (d.codeProj R hV hp pass p a)).symm.trans
    (OpenedLetterData.bflat_compressEnd (Dl := d.codeLetters R hV hp pass) (a := .inl p)
      ⟨(d.openedReader_commutes R hV hp pass p a).left, (d.openedReader_commutes R hV hp pass p a).right⟩)
  exact d.tensorOpened_exch_self_endo R hV hp pass full p a (d.codeProj R hV hp pass p a) hπ

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- **The crossings of the fine cut have graded monodromy** (Lemma 15.16): the monodromy of each
self-passage commutes with the grades in the passed slot. -/
theorem fineCutCrossings_monodromyGraded :
    (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).MonodromyGraded := by
  intro p a
  cases p
  · exact d.fine_monodromy_proj R hV hp pass full false a
  · exact d.fine_monodromy_proj R hV hp pass full true a

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
