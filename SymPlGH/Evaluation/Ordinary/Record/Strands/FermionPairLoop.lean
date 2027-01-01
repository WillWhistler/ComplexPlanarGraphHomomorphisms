module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairCode
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopBar
public import SymPlGH.Evaluation.Ordinary.FermionPairCup

/-!
# Readings and the loop average on the fibre over the pairs

See Lemmas 17.27 and 17.16.

The joined opened points of a code word on the fibre over the pairs are, at the exponent `false`, those of the regular
fibre at the first label of the pair, and vanish at the exponent `true` (`pair_pt_w`); so the reading of a map into the
unit at a pair is its reading on the regular fibre at the first label of the pair (`pair_rval`). The weight of an inner
pair in the loop average is the sum of the weights of its two labels at the first label of the outer pair
(`pair_loop_weight`), so a loop average on the regular fibre through the pairs is a loop average on the fibre over the
pairs with the same weight (`pairLoop_hwt`), and readings depending on a label through its pair depend on the pair
(`pairLoop_hdep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (P₀ : PlainPalette R.pairFibre line neutral evenSort reader)
  (Pr : PlainPalette R.toRegularFibre line neutral evenSort reader) {D : ℕ} (Cr : CodeFibre Pr.fibre D)

/-- **The joined opened points on the fibre over the pairs**: at the exponent `false` those of the regular fibre at
the first label of the pair, at the exponent `true` zero. -/
theorem pair_pt_w : ∀ (W : Word (Option ι)) (x : J₀) (w : PIdx D W),
    (fun o => ptW (pairCodeFibre R P₀ Pr Cr) W x w ⟨false, o⟩) = ptW Cr W (x, false) w ∧
      (fun o => ptW (pairCodeFibre R P₀ Pr Cr) W x w ⟨true, o⟩) = 0
  | .empty, x, _ => by
    refine ⟨?_, ?_⟩
    · funext o
      show (Pi.single (⟨false, R.unitPt (x, false)⟩ : R.fermionIdx .empty x x) (1 : ℂ) :
        R.fermionIdx .empty x x → ℂ) ⟨false, o⟩ =
          (Pi.single (R.unitPt (x, false)) (1 : ℂ) : R.Idx .empty (x, false) (x, false) → ℂ) o
      simp only [Pi.single_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and]
    · have : IsEmpty (R.Idx .empty (x, false) (x, true)) := by
        rw [← Fintype.card_eq_zero_iff, R.unit_dim]
        simp
      funext o
      exact isEmptyElim o
  | .letter none, x, i => ⟨rfl, pairCode_pv_true_eq R P₀ Pr Cr x i⟩
  | .letter (some _), _, _ => ⟨rfl, rfl⟩
  | .tensor X Y, x, w => by
    obtain ⟨hX0, hX1⟩ := pair_pt_w X x w.1
    obtain ⟨hY0, hY1⟩ := pair_pt_w Y x w.2
    have key : ∀ u, (fun o => ptW (pairCodeFibre R P₀ Pr Cr) (.tensor X Y) x w ⟨u, o⟩) =
        R.J X Y (x, false) (x, u) *ᵥ relTensorVec (I₁ := fun bs => R.Idx X (x, false) bs)
          (I₂ := fun bs => R.Idx Y bs (x, u)) (x, false) (ptW Cr X (x, false) w.1)
            (fun o => ptW (pairCodeFibre R P₀ Pr Cr) Y x w.2 ⟨u, o⟩) := by
      intro u
      show (fun o => (R.fermionJ X Y x x *ᵥ relTensorVec x (ptW (pairCodeFibre R P₀ Pr Cr) X x w.1)
        (ptW (pairCodeFibre R P₀ Pr Cr) Y x w.2)) ⟨u, o⟩) = _
      rw [R.fermionJ_mulVec', Fintype.sum_bool]
      erw [hX1, RegularFermionFibre.relTensorVec_zero_left, mulVec_zero, zero_add, hX0]
      simp only [RegularFermionFibre.moveBy]
      erw [one_mulVec]
    refine ⟨?_, ?_⟩
    · rw [key, hY0]
      rfl
    · rw [key, hY1, RegularFermionFibre.relTensorVec_zero_right, mulVec_zero]

/-- **The reading of a map into the unit at a pair is its reading at the first label of the pair.** -/
theorem pair_rval {X : Word (Option ι)} (x : J₀) (M : Mat F.dim X .empty) (hM : M ∈ F.homSpan X .empty)
    (w : PIdx D X) : rval (pairCodeFibre R P₀ Pr Cr) x M hM w = rval Cr (x, false) M hM w := by
  simp only [rval]
  congr 1
  show (R.fermionMap ⟨M, hM⟩ x x *ᵥ ptW (pairCodeFibre R P₀ Pr Cr) X x w) ⟨false, R.unitPt (x, false)⟩ = _
  rw [congrFun (R.fermionMap_mulVec ⟨M, hM⟩ x x _ false) (R.unitPt (x, false)), (pair_pt_w R P₀ Pr Cr X x w).1]

/-- The squared norm of a matrix is kept by a unitary on the right. -/
theorem sum_norm_mul_unitary {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (C : Matrix α β ℂ) (M : Matrix β γ ℂ) (hM : M * Mᴴ = 1) :
    ∑ i, ∑ j, star ((C * M) i j) * (C * M) i j = ∑ i, ∑ j, star (C i j) * C i j := by
  have h : ∀ A : Matrix α γ ℂ, ∑ i, ∑ j, star (A i j) * A i j = (A * Aᴴ).trace := by
    intro A
    simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h' : ∀ A : Matrix α β ℂ, ∑ i, ∑ j, star (A i j) * A i j = (A * Aᴴ).trace := by
    intro A
    simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h, h', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, hM, Matrix.one_mul]

/-- **The weight of an inner pair in the loop average** is the sum of the weights of its two labels at the first
label of the outer pair. -/
theorem pair_loop_weight {A Ab : Word (Option ι)} (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (x b : J₀) :
    loopWeight P₀.fibre ω hω x b = ∑ s, loopWeight Pr.fibre ω hω (x, false) (b, s) := by
  have hc : ∀ p : P₀.fibre.Idx Ab x b × P₀.fibre.Idx A b x,
      cupVecL P₀.fibre ω hω x ⟨b, p⟩ = cupComp R.pairFibre ⟨ω, hω⟩ x b p.1 p.2 := fun _ => rfl
  have hc' : ∀ (s : Bool) (p : Pr.fibre.Idx Ab (x, false) (b, s) × Pr.fibre.Idx A (b, s) (x, false)),
      cupVecL Pr.fibre ω hω (x, false) ⟨(b, s), p⟩ =
        cupComp R.toRegularFibre ⟨ω, hω⟩ (x, false) (b, s) p.1 p.2 := fun _ _ => rfl
  simp only [loopWeight, hc, hc', R.pairCupComp_eq]
  have hsplit : ∀ (s : Bool), ∑ p : Pr.fibre.Idx Ab (x, false) (b, s) × Pr.fibre.Idx A (b, s) (x, false),
      star (cupComp R.toRegularFibre ⟨ω, hω⟩ (x, false) (b, s) p.1 p.2) *
        cupComp R.toRegularFibre ⟨ω, hω⟩ (x, false) (b, s) p.1 p.2 =
      ∑ i, ∑ j, star ((cupComp R.toRegularFibre ⟨ω, hω⟩ (x, false) (b, s) * R.pairCupMove A b x s) i j) *
        (cupComp R.toRegularFibre ⟨ω, hω⟩ (x, false) (b, s) * R.pairCupMove A b x s) i j := by
    intro s
    rw [sum_norm_mul_unitary _ _ (R.pairCupMove_unitary A b x s).1, Fintype.sum_prod_type]
  simp only [hsplit, Fintype.sum_prod_type]
  erw [Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Fintype.sum_sigma, Fintype.sum_bool, blockDiagonal'_apply_eq,
    blockDiagonal'_apply_ne _ _ _ (by decide : true ≠ false),
    blockDiagonal'_apply_ne _ _ _ (by decide : false ≠ true),
    star_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- **A loop average on the regular fibre through the pairs is a loop average on the fibre over the pairs** with the
same weight (Lemma 17.27, the root matrix with factor `1/|J₀|`): at the first label of the outer pair, for readings
depending on a label through its pair. -/
theorem pairLoop_hwt {A Ab : Word (Option ι)} (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (x₀ : J₀) {Y : Type} (y : J₀ → Y) (qw : ℂ)
    (h : ∀ f : Y → ℂ, ∑ b : J₀ × Bool, loopWeight Pr.fibre ω hω (x₀, false) b * f (y b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, f (y x.1))) (f : Y → ℂ) :
    ∑ b, loopWeight P₀.fibre ω hω x₀ b * f (y b) = qw * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x)) := by
  have hl : ∑ b, loopWeight P₀.fibre ω hω x₀ b * f (y b) =
      ∑ b : J₀ × Bool, loopWeight Pr.fibre ω hω (x₀, false) b * f (y b.1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pair_loop_weight R P₀ Pr, Finset.sum_mul]
  rw [hl, h f, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_congr rfl (fun x _ => (two_mul (f (y x))).symm), ← Finset.mul_sum, Nat.cast_mul, mul_inv]
  push_cast
  rw [mul_assoc ((Fintype.card J₀ : ℂ)⁻¹), ← mul_assoc ((2 : ℂ)⁻¹), inv_mul_cancel₀ two_ne_zero, one_mul]

/-- **Readings depending on a label through its pair depend on the pair** on the fibre over the pairs. -/
theorem pairLoop_hdep {X : Word (Option ι)} (M : Mat F.dim X .empty) (hM : M ∈ F.homSpan X .empty) (w : PIdx D X)
    {Y : Type} (y : J₀ → Y) (h : ∃ f : Y → ℂ, ∀ b : J₀ × Bool, rval Cr b M hM w = f (y b.1)) :
    ∃ f : Y → ℂ, ∀ b, rval (pairCodeFibre R P₀ Pr Cr) b M hM w = f (y b) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun b => (pair_rval R P₀ Pr Cr b M hM w).trans (hf (b, false))⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
