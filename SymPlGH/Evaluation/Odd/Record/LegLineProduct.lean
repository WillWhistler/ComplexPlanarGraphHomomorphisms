module

public import SymPlGH.Even.Record.ResolvedRight
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction

/-!
# The images of a tuple of legs pass the reference through the product of the lines of the legs (Lemma 13.19)

Lemma 13.19 (the images of the points pass the reference through the line of the code; crossings extend to words by
cabling), Lemma 15.17 (a piece is read on a tuple of slots).

The images `h_x` of the points of a code pass the reference through the line `c` of the code (`ImagesPass`) exactly
when `L(h_x) = ∑_(x') R(h_(x')) C_(x' x)` with the blocks `C_(x' x)` of `cᴴ` (`imagesPass_iff_blocks`). For an
associative product this form is kept by products: if `h` passes with blocks `C⁰` and `g` with blocks `Cᴿ`, the images
`g_r h_x` pass with the blocks `Cᴿ_(r' r) C⁰_(x' x)` (`ImagesPassBlocks.mul`), since `L(g h) = L(g) L(h)` and left and
right multiplications commute. So the images of the tuples of coordinates of a reader system (`finProdImg`) pass the
reference through the line of the products of the blocks of the lines of the legs (`imagesPass_finProdImg`,
`finProdLine`). Pins carried by the lines of the legs are carried by the product line, with the composed coefficients
(`finProdLine_carries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record (ImagesPass)
open scoped Kronecker

section Blocks

variable {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ)

/-- **The blocks of the adjoint of a line**: `C_(x' x) u w = cᴴ((u, x'), (x, w))`. -/
def lineBlocks {X : Type} (line : Matrix (X × G) (G × X) ℂ) (x' x : X) : Matrix G G ℂ :=
  Matrix.of fun u w => lineᴴ (u, x') (x, w)

/-- **Images passing the reference by blocks**: `L(h_x) = ∑_(x') R(h_(x')) C_(x' x)`. -/
def ImagesPassBlocks {X : Type} [Fintype X] (h : X → G → ℂ) (C : X → X → Matrix G G ℂ) : Prop :=
  ∀ x, leftMulM m (h x) = ∑ x', rightMulM m (h x') * C x' x

/-- **The images pass the reference through a line exactly when they pass by the blocks of its adjoint.** -/
theorem imagesPass_iff_blocks {X : Type} [Fintype X] [DecidableEq X] (h : X → G → ℂ)
    (line : Matrix (X × G) (G × X) ℂ) : ImagesPass m h line ↔ ImagesPassBlocks m h (lineBlocks line) := by
  have eL : ∀ t x w, (m * (Matrix.of (fun t x => h x t) ⊗ₖ (1 : Matrix G G ℂ))) t (x, w) =
      leftMulM m (h x) t w := by
    intro t x w
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, leftMulM]
  have eR : ∀ t x w, (m * ((1 : Matrix G G ℂ) ⊗ₖ (Matrix.of (fun t x => h x t) : Matrix G X ℂ)) * lineᴴ) t (x, w) =
      (∑ x', rightMulM m (h x') * lineBlocks line x' x : Matrix G G ℂ) t w := by
    intro t x w
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, rightMulM, lineBlocks, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· * _) ?_
    rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp only [hb, ite_false, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h)]
    exact Finset.sum_congr rfl fun _ _ => by simp only [ite_true]
  constructor
  · intro hp x
    ext t w
    rw [← eL, ← eR, hp]
  · intro hb
    ext t ⟨x, w⟩
    rw [eL, eR, hb x]

/-- **Pins carried by blocks**: `C_(x z) b_t = ∑_(t') d(t, z, x, t') b_(t')`. -/
def BlocksCarry {X T : Type} [Fintype T] (C : X → X → Matrix G G ℂ) (b : T → G → ℂ) (d : T → X → X → T → ℂ) :
    Prop :=
  ∀ t z x, C x z *ᵥ b t = ∑ t', d t z x t' • b t'

variable {m}

/-- `L(b a) = L(b) L(a)` for an associative product. -/
theorem leftMulM_mulB (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (b a : G → ℂ) : leftMulM m (mulB m b a) = leftMulM m b * leftMulM m a := by
  ext k' k
  simp only [leftMulM, mulB, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ p, ∑ u, ∑ s, m k' (p, k) * (m p (u, s) * b u * a s)
      = ∑ u, ∑ s, (∑ p, m k' (p, k) * m p (u, s)) * (b u * a s) := by
        simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun q : G × G × G => (q.2.1, q.2.2, q.1), fun q => (q.2.2, q.1, q.2.1), fun _ => rfl,
          fun _ => rfl⟩ _ _ fun _ => ?_
        dsimp only [Equiv.coe_fn_mk]
        ring1
    _ = ∑ u, ∑ s, (∑ p, m k' (u, p) * m p (s, k)) * (b u * a s) := by simp only [hm]
    _ = _ := by
        simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun q : G × G × G => (q.2.2, q.2.1, q.1), fun q => (q.2.2, q.2.1, q.1), fun _ => rfl,
          fun _ => rfl⟩ _ _ fun _ => ?_
        dsimp only [Equiv.coe_fn_mk]
        ring1

/-- Left and right multiplications commute for an associative product. -/
theorem leftMulM_mul_rightMulM_comm (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (a b : G → ℂ) : leftMulM m a * rightMulM m b = rightMulM m b * leftMulM m a := by
  ext k' k
  simp only [leftMulM, rightMulM, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ p, ∑ s, (∑ j, m k' (p, j) * m j (k, s)) * (a p * b s) := by
        simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun q : G × G × G => (q.2.2, q.2.1, q.1), fun q => (q.2.2, q.2.1, q.1), fun _ => rfl,
          fun _ => rfl⟩ _ _ fun _ => ?_
        dsimp only [Equiv.coe_fn_mk]
        ring1
    _ = ∑ p, ∑ s, (∑ j, m k' (j, s) * m j (p, k)) * (a p * b s) := by simp only [hm]
    _ = _ := by
        simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun q : G × G × G => (q.2.2, q.1, q.2.1), fun q => (q.2.1, q.2.2, q.1), fun _ => rfl,
          fun _ => rfl⟩ _ _ fun _ => ?_
        dsimp only [Equiv.coe_fn_mk]
        ring1

/-- **The images of products pass by the products of the blocks** (Lemma 13.19): if `h` passes with blocks `C⁰` and `g`
with blocks `Cᴿ`, the images `g_r h_x` pass with the blocks `Cᴿ_(r' r) C⁰_(x' x)`. -/
theorem ImagesPassBlocks.mul (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    {X₀ Xr : Type} [Fintype X₀] [Fintype Xr] {h₀ : X₀ → G → ℂ} {g : Xr → G → ℂ} {C₀ : X₀ → X₀ → Matrix G G ℂ}
    {Cr : Xr → Xr → Matrix G G ℂ} (h₀p : ImagesPassBlocks m h₀ C₀) (gp : ImagesPassBlocks m g Cr) :
    ImagesPassBlocks m (fun x : X₀ × Xr => mulB m (g x.2) (h₀ x.1)) (fun x' x => Cr x'.2 x.2 * C₀ x'.1 x.1) := by
  intro x
  have key : ∀ x₀', leftMulM m (g x.2) * (rightMulM m (h₀ x₀') * C₀ x₀' x.1) =
      ∑ r', rightMulM m (mulB m (g r') (h₀ x₀')) * (Cr r' x.2 * C₀ x₀' x.1) := by
    intro x₀'
    rw [← Matrix.mul_assoc, leftMulM_mul_rightMulM_comm hm, Matrix.mul_assoc, gp x.2, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← rightMulM_mul_rightMulM m hm]
    simp only [Matrix.mul_assoc]
  calc leftMulM m (mulB m (g x.2) (h₀ x.1)) = leftMulM m (g x.2) * leftMulM m (h₀ x.1) := leftMulM_mulB hm _ _
    _ = ∑ x₀', ∑ r', rightMulM m (mulB m (g r') (h₀ x₀')) * (Cr r' x.2 * C₀ x₀' x.1) := by
        rw [h₀p x.1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x₀' _ => key x₀'
    _ = _ := (Fintype.sum_prod_type (fun x' : X₀ × Xr =>
          rightMulM m (mulB m (g x'.2) (h₀ x'.1)) * (Cr x'.2 x.2 * C₀ x'.1 x.1))).symm

/-- **Pins carried by two lines are carried by the product of their blocks**, with the composed coefficients
`∑_(t₁) d⁰(t, z₀, x₀, t₁) dᴿ(t₁, z_r, x_r, t')`. -/
theorem BlocksCarry.mul {X₀ Xr T : Type} [Fintype T] {C₀ : X₀ → X₀ → Matrix G G ℂ} {Cr : Xr → Xr → Matrix G G ℂ}
    {b : T → G → ℂ} {d₀ : T → X₀ → X₀ → T → ℂ} {dr : T → Xr → Xr → T → ℂ} (h₀ : BlocksCarry C₀ b d₀)
    (hr : BlocksCarry Cr b dr) :
    BlocksCarry (fun x' x : X₀ × Xr => Cr x'.2 x.2 * C₀ x'.1 x.1) b
      (fun t z x t' => ∑ t₁, d₀ t z.1 x.1 t₁ * dr t₁ z.2 x.2 t') := by
  intro t z x
  rw [← Matrix.mulVec_mulVec, h₀ t z.1 x.1, Matrix.mulVec_sum]
  calc ∑ t₁, Cr x.2 z.2 *ᵥ (d₀ t z.1 x.1 t₁ • b t₁) = ∑ t₁, d₀ t z.1 x.1 t₁ • ∑ t', dr t₁ z.2 x.2 t' • b t' :=
        Finset.sum_congr rfl fun t₁ _ => by rw [Matrix.mulVec_smul, hr]
    _ = _ := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm

/-- **The line of images reindexed along an equivalence of the coordinates.** -/
abbrev lineReindex {X X' : Type} (e : X' ≃ X) (line : Matrix (X × G) (G × X) ℂ) : Matrix (X' × G) (G × X') ℂ :=
  line.submatrix (fun p => (e p.1, p.2)) (fun p => (p.1, e p.2))

/-- **Images reindexed along an equivalence pass the reference through the reindexed line.** -/
theorem ImagesPass.reindex {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (e : X' ≃ X)
    {h : X → G → ℂ} {line : Matrix (X × G) (G × X) ℂ} (hp : ImagesPass m h line) :
    ImagesPass m (fun x => h (e x)) (lineReindex e line) := by
  rw [imagesPass_iff_blocks] at hp ⊢
  intro x
  rw [hp (e x), ← Equiv.sum_comp e]
  rfl

end Blocks

end SymPlGH.Evaluation.Odd.Record
