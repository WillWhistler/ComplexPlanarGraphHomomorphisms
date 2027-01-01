module

public import SymPlGH.Evaluation.Odd.Structure.MatrixLetter
public import SymPlGH.Evaluation.Odd.Structure.OpenedRanks

/-!
# The static atlas (Lemma 15.16)

See Lemma 15.16.

`E_s = F(End(V_s))` is the opened algebra of the letter `End(V)` (`matrixLetterMul`). Block-free forms:

* (a) `staticAtlas_leftAction_K`: a central element `f` of `K` acts on `E_s` as `L_K(f) ⊗ I`, so
  `Tr_{E_s}(L f) = q² Tr_K(L f)`: on the unit of a block `M_d` of `K` this is `(q d)²`, the block
  `M_(q d)` over `M_d`. The special dagger Frobenius structure and the standard form are
  `opened_specialDaggerFrobenius`, `opened_unitValue_eq_leftTrace` at the letter `End(V)`.
* (b) `chartΦ_isometry`, `chartΦ_coisometry`: for a unitary `U` with flat entries `|U_ij|² = 1/q`,
  the chart `e_i ⊗ e_j ↦ E_ii U E_jj U^*` is `q^{-1/2}` times a unitary.
* (d) `staticAtlas_rankFraction`: if the right action of `z_c` on the opening is
  `∑_x R_K(w_x) ⊗ R_{P_x}` with projections `P_x` of trace `q / h` (`h = h_L h_R`), then
  `h · Tr(L_f L_{z_c}) = Tr(L_f)` for every central `f` of `E_s`: rank `q d / h = m d` in every block
  `M_(q d)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The chart `Φ_s`** (Lemma 15.16): `e_i ⊗ e_j ↦ E_ii U E_jj U^*`, in the matrix coordinates of
`End(V)`. -/
def chartΦ (U : Matrix V V ℂ) : Matrix (V × V) (V × V) ℂ :=
  Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * U q.1 q.2 * star (U p.2 q.2)

/-- **Lemma 15.16: `q^{1/2} Φ_s` is an isometry**, for a unitary `U` with flat entries. -/
theorem chartΦ_isometry (U : Matrix V V ℂ) (unitary : Uᴴ * U = 1)
    (flat : ∀ i j, star (U i j) * U i j = (Fintype.card V : ℂ)⁻¹) :
    (chartΦ U)ᴴ * chartΦ U = (Fintype.card V : ℂ)⁻¹ • 1 := by
  have un : ∀ l j, ∑ b, star (U b l) * U b j = if l = j then 1 else 0 := by
    intro l j
    have h := congrFun (congrFun unitary l) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [chartΦ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun b _ => by simp [hx]) (by simp)]
  by_cases hik : i = k
  · subst hik
    have e : ∑ b, star ((if i = i then (1 : ℂ) else 0) * U i j * star (U b j)) *
        ((if i = i then (1 : ℂ) else 0) * U i l * star (U b l)) =
        star (U i j) * U i l * star (∑ b, star (U b j) * U b l) := by
      simp only [ite_true, one_mul, star_mul', star_star, star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, un]
    by_cases hjl : j = l
    · subst hjl; simpa using flat i j
    · simp [hjl]
  · simp [hik]

/-- **Lemma 15.16: `q^{1/2} Φ_s` is onto**, so a unitary. -/
theorem chartΦ_coisometry [Nonempty V] (U : Matrix V V ℂ) (unitary : Uᴴ * U = 1)
    (flat : ∀ i j, star (U i j) * U i j = (Fintype.card V : ℂ)⁻¹) :
    chartΦ U * (chartΦ U)ᴴ = (Fintype.card V : ℂ)⁻¹ • 1 := by
  have hq : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have left : ((Fintype.card V : ℂ) • (chartΦ U)ᴴ) * chartΦ U = 1 := by
    rw [Matrix.smul_mul, chartΦ_isometry U unitary flat, smul_smul, mul_inv_cancel₀ hq, one_smul]
  have right := mul_eq_one_comm.mp left
  rw [Matrix.mul_smul] at right
  rw [← right, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- The right unit law of a special dagger Frobenius algebra in coordinates. -/
private theorem rightUnit_entry {X : Type} [Fintype X] [DecidableEq X] {μ : Matrix X (X × X) ℂ}
    {v : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix μ v 1) (i a : X) :
    ∑ k, μ i (a, k) * v k () = if i = a then 1 else 0 := by
  have h := congrFun (congrFun laws.rightUnit i) a
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at h
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)] at h
  simpa using h

/-- **Rank fractions of the point projections in `E_s`** (Lemma 15.16). If the right action of `z_c`
on the opening of `End(V)` is `∑_x R_K(w_x) ⊗ R_{P_x}` with `Tr P_x = q / h`, then for every central
`f` of `E_s`, `h · Tr(L_f L_{z_c}) = Tr(L_f)`. -/
theorem staticAtlas_rankFraction [Nonempty V] {G : Type} [Fintype G] [DecidableEq G]
    (m : Matrix G (G × G) ℂ) (e : Matrix G Unit ℂ) (c : Matrix ((V × V) × G) (G × (V × V)) ℂ)
    (lK : SpecialDaggerFrobeniusMatrix m e 1)
    (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
    (natK : MatrixPassNatural c (successiveCablePassage c c) mᴴ)
    (natA : MatrixPassNatural cᴴ (successiveCablePassage cᴴ cᴴ) (matrixLetterMul V)ᴴ)
    (unitK : MatrixPassNatural unitCarrierPassage c e)
    (unitA : MatrixPassNatural unitCarrierPassage cᴴ (matrixLetterUnit V))
    (normK : (eᴴ * e) () () = Fintype.card G)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s () = if i = a then 1 else 0)
    (hcm : ∀ t y₅ y b s₄, ∑ u, cᴴ (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * cᴴ (s, y') (y, b) * cᴴ (s₂, y₅) (y', s₄))
    (z : G → ℂ) (central : ∀ i b, ∑ a, m i (a, b) * z a = ∑ a, m i (b, a) * z a)
    {ι : Type} [Fintype ι] (w : ι → G → ℂ) (P : ι → Matrix V V ℂ)
    (decomp : rightActM m cᴴ z = ∑ x, rightMulM m (w x) ⊗ₖ matrixRightMul (P x))
    (sumW : ∑ x, w x = fun k => e k ())
    (h : ℂ) (hh : h ≠ 0) (traceP : ∀ x, (P x).trace * (Fintype.card V : ℂ)⁻¹ = h⁻¹)
    (f : Matrix (G × (V × V)) Unit ℂ)
    (fCentral : frobeniusLeftAction (openedMul m cᴴ (matrixLetterMul V)) f =
      frobeniusRightAction (openedMul m cᴴ (matrixLetterMul V)) f) :
    h * (frobeniusLeftAction (openedMul m cᴴ (matrixLetterMul V)) f *
        frobeniusLeftAction (openedMul m cᴴ (matrixLetterMul V))
          (openedPoint z (fun y => matrixLetterUnit V y ()))).trace =
      (frobeniusLeftAction (openedMul m cᴴ (matrixLetterMul V)) f).trace :=
  opened_rankFraction m e c (matrixLetterMul V) (matrixLetterUnit V) lK matrixLetter_specialDaggerFrobenius
    iso coiso natK natA unitK unitA normK matrixLetter_unitNormSq hm mulUnit hcm
    (rightUnit_entry matrixLetter_specialDaggerFrobenius) z central w (fun x => matrixRightMul (P x))
    decomp sumW h hh (fun x => by rw [matrixLetter_oneLeg, traceP]) f fCentral

/-- **Left multiplication by `z ⊗ ε` in the opened algebra is `L_K(z) ⊗ I`.** -/
theorem frobeniusLeftAction_openedPoint {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y]
    [DecidableEq Y] (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (ε : Y → ℂ) (z : G → ℂ)
    (hε : ∀ s y' b, ∑ y, ε y * c' (s, y') (y, b) = if s = b then ε y' else 0)
    (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0) :
    frobeniusLeftAction (openedMul m c' μ) (openedPoint z ε) = leftMulM m z ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext p q
  have h := congrFun (openedProd_unitElem_left m c' μ ε z hε hεμ (Pi.single q 1)) p
  simp only [openedProd, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [frobeniusLeftAction_apply, ← h]
  rfl

/-- **The block `M_(q d)` of `E_s` over the block `M_d` of `K`** (Lemma 15.16), block-free: a central
element of `K` acts on the opening of `End(V)` with trace `q²` times its trace on `K`. -/
theorem staticAtlas_trace_K {G : Type} [Fintype G] [DecidableEq G]
    (m : Matrix G (G × G) ℂ) (c' : Matrix (G × (V × V)) ((V × V) × G) ℂ) (z : G → ℂ)
    (hε : ∀ s y' b, ∑ y, matrixLetterUnit V y () * c' (s, y') (y, b) =
      if s = b then matrixLetterUnit V y' () else 0) [Nonempty V] :
    (frobeniusLeftAction (openedMul m c' (matrixLetterMul V))
        (openedPoint z (fun y => matrixLetterUnit V y ()))).trace =
      (Fintype.card V : ℂ) ^ 2 * (leftMulM m z).trace := by
  have hεμ : ∀ y'' y₁, ∑ y', matrixLetterUnit V y' () * matrixLetterMul V y'' (y', y₁) =
      if y'' = y₁ then 1 else 0 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩
    simp only [matrixLetterUnit, matrixLetterMul, Matrix.of_apply, Fintype.sum_prod_type, ite_and,
      Prod.mk.injEq, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
    rw [mul_comm, matrixLetterScale_mul_sqrt]
    split_ifs <;> simp_all
  rw [frobeniusLeftAction_openedPoint m c' (matrixLetterMul V) _ z hε hεμ, Matrix.trace_kronecker,
    Matrix.trace_one, Fintype.card_prod]
  push_cast
  ring

end SymPlGH.Evaluation.Odd.Structure
