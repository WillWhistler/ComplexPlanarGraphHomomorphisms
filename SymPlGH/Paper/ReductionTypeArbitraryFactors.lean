module

public import SymPlGH.Paper.ReductionTypeOnlyIfPrinted
public import SymPlGH.Paper.EvenWeightsFinite

/-!
# Theorem 11.1(b) for arbitrary factors of the moments

The standing hypothesis of Section 11 writes every moment in the product form
`μ_d = c_d g_d f_d` of Theorem 10.1, which at a degree whose moment vanishes on a side
takes `c_d = g_d = 1` and `f_d = 0` on that side. Given any factors `c_d, g_d, f_d`
with `g_d` of the form (Q) and `f_d` with the values `0` and `2^t`th roots of unity,
replacing them on the vanishing slices by `1, 1, 0` gives factors of that form
(`zeroedField`, `zeroedScale`, `zeroedOdd`), and Theorem 11.1(b) holds for the two-power
part `𝒲` built from the functions `f_d` so normalised.

* `TwinnedHadamardBlock.finiteTypeBlock_iff_twoPart_zeroed`: Theorem 11.1(b).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}

/-- The two-power factors `f_d` of the moments, set to zero at a degree whose moment
vanishes on the side. -/
def zeroedField (T : TwinnedHadamardBlock Ψ) {n : ℕ} (f : Fin 2 → ℕ → Fin n → Qbar) :
    Fin 2 → ℕ → Fin n → Qbar :=
  fun s d x => if ∀ i, T.sideMoment s i d = 0 then 0 else f s d x

/-- The numbers `c_d` of the moments on the side `s`, set to one at a degree whose
moment vanishes on the side. -/
def zeroedScale (T : TwinnedHadamardBlock Ψ) (s : Fin 2) (c : ℕ → Qbar) : ℕ → Qbar :=
  fun d => if ∀ i, T.sideMoment s i d = 0 then 1 else c d

/-- The odd factors `g_d` of the moments on the side `s`, set to one at a degree whose
moment vanishes on the side. -/
def zeroedOdd (T : TwinnedHadamardBlock Ψ) (s : Fin 2) {m : ℕ} (g : ℕ → Fin m → Qbar) :
    ℕ → Fin m → Qbar :=
  fun d a => if ∀ i, T.sideMoment s i d = 0 then 1 else g d a

theorem zeroedField_root (T : TwinnedHadamardBlock Ψ) {n : ℕ} {f : Fin 2 → ℕ → Fin n → Qbar}
    {P : ℕ} (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ P = 1) (s : Fin 2) (d : ℕ) (x : Fin n) :
    T.zeroedField f s d x = 0 ∨ T.zeroedField f s d x ^ P = 1 := by
  unfold zeroedField
  split_ifs
  · exact .inl rfl
  · exact froot s d x

/-- The normalised factors still give the moments. -/
theorem sideMoment_zeroed (T : TwinnedHadamardBlock Ψ) {m n : ℕ} (e : Fin T.order ≃ Fin m × Fin n)
    (s : Fin 2) (c : ℕ → Qbar) (g : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (prod : ∀ d a b, T.sideMoment s (e.symm (a, b)) d = c d * g d a * f s d b) (d : ℕ)
    (a : Fin m) (b : Fin n) :
    T.sideMoment s (e.symm (a, b)) d =
      T.zeroedScale s c d * T.zeroedOdd s g d a * T.zeroedField f s d b := by
  unfold zeroedScale zeroedOdd zeroedField
  split_ifs with h
  · rw [h, mul_zero]
  · exact prod d a b

/-- The normalised odd factors are of the form (Q). -/
theorem zeroedOdd_quadratic (T : TwinnedHadamardBlock Ψ) (s : Fin 2) {m : ℕ} {A : Type}
    [AddCommGroup A] (g : ℕ → Fin m → Qbar) (read : A → Fin m)
    (gq : ∀ d, IsQuadraticMark (fun a : A => SymPlGH.Bridge.qbarComplexEmbedding (g d (read a))))
    (d : ℕ) :
    IsQuadraticMark (fun a : A => SymPlGH.Bridge.qbarComplexEmbedding (T.zeroedOdd s g d (read a))) := by
  unfold zeroedOdd
  by_cases h : ∀ i, T.sideMoment s i d = 0
  · simp only [h, implies_true, ite_true, map_one]
    exact SymPlGH.Paper.EvenWeights.isQuadraticMark_one
  · simp only [h, ite_false]
    exact gq d

variable (T : TwinnedHadamardBlock Ψ) in
/-- **Theorem 11.1(b).** In the standing hypothesis of Section 11 (the split
`K = χ ⊗ C` with `χ` the character table of an abelian group of odd order, the moments
in product form `μ_d = c_d g_d f_d`, `μ'_d = c'_d g'_d f'_d` with `g_d, g'_d` of the form
(Q) and `f_d, f'_d` with the values `0` and `2^t`th roots of unity, for arbitrary such
factors), `Ψ` has finite type if and only if its two-power part `𝒲` has finite type,
where `𝒲` is built from the functions `f_d, f'_d` taken to be zero at a degree whose
moment vanishes on the side, as in the product form of Theorem 10.1. -/
theorem finiteTypeBlock_iff_twoPart_zeroed {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t) (ht : 0 < t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1) :
    FiniteTypeBlock (Matrix.of Ψ) ↔
      (twoPart Cm ht hadC innerRoots (T.zeroedField f) (T.zeroedField_root froot)).FiniteType :=
  T.finiteTypeBlock_iff_twoPart hN oddPeriodOdd period ht χ Cm row column oddRows oddColumns oddG
    read outerRoots hadC innerRoots tensor (T.zeroedScale 0 c) (T.zeroedScale 1 c')
    (T.zeroedOdd 0 g) (T.zeroedOdd 1 g') (T.zeroedField f)
    (T.sideMoment_zeroed row 0 c g f left) (T.sideMoment_zeroed column 1 c' g' f right)
    (T.zeroedOdd_quadratic 0 g (fun a : Additive G => oddRows.symm a.toMul) gq)
    (T.zeroedOdd_quadratic 1 g' (fun b : Additive (G →* ℂˣ) => oddColumns.symm b.toMul) gq')
    (T.zeroedField_root froot)
    (fun d h x => by simp only [zeroedField, h, implies_true, ite_true])
    (fun d h x => by simp only [zeroedField, h, implies_true, ite_true])

end TwinnedHadamardBlock

end SymPlGH.Paper
