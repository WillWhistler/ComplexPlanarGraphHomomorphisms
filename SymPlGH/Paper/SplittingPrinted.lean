module

public import SymPlGH.Paper.JoinPrimesPrinted

/-!
# The splitting `H = χ_Ξ ⊗ C` (Theorem 9.2), with Condition F as printed

* `isHadamard_of_isButsonHadamard`, `isButsonHadamard_of_isHadamard`: a matrix over
  an exact field whose image in the algebraic numbers is a Hadamard matrix with
  root-of-unity entries is complex Hadamard in `ℂ`, and conversely.
* `splitting_of_conditionF`: Theorem 9.2.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical Matrix

/-- A matrix over an exact field whose image in the algebraic numbers is a
Hadamard matrix with `h`th roots of unity as entries is complex Hadamard. -/
theorem isHadamard_of_isButsonHadamard {F : ExactFieldPresentation} {q h : ℕ} (hPos : 0 < h)
    (qPos : 0 < q) (B : Fin q → Fin q → F.K) {H : Matrix (Fin q) (Fin q) Qbar}
    (read : ∀ i j, F.intoQbar (B i j) = H i j) (had : IsButsonHadamard H)
    (root : ∀ i j, H i j ^ h = 1) :
    (Matrix.of fun i j => F.complexEmbedding (B i j)).IsHadamard := by
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  have Ltors (a b : Fin q) : (H.map φ) a b ^ h = 1 := by
    rw [Matrix.map_apply, ← map_pow, root a b, map_one]
  exact SymPlGH.Structure.Primary.hadamard_of_gauge hPos qPos B (H.map φ)
    (IsButsonHadamard.map φ had) Ltors (fun _ => 1) (fun _ => 1)
    (fun _ => one_pow _) (fun _ => one_pow _)
    (fun a b => by
      show φ (F.intoQbar (B a b)) = _
      rw [read]; simp)

/-- A matrix over the algebraic numbers with `h`th roots of unity as entries whose
complex image is complex Hadamard is a Hadamard matrix. -/
theorem isButsonHadamard_of_isHadamard {q h : ℕ} (hPos : 0 < h) {H : Matrix (Fin q) (Fin q) Qbar}
    (root : ∀ i j, H i j ^ h = 1)
    (had : (H.map SymPlGH.Bridge.qbarComplexEmbedding).IsHadamard) : IsButsonHadamard H := by
  refine isButsonHadamard_of_map SymPlGH.Bridge.qbarComplexEmbedding
    (fun a b => ⟨h, hPos, root a b⟩) ?_
  have := had.mul_conjTranspose
  rwa [Fintype.card_fin] at this

/-- **Theorem 9.2, the splitting `H = χ_Ξ ⊗ C`.** Let `H` be a dephased Hadamard
matrix over the algebraic numbers (row `i₀` and column `j₀` of ones) whose entries
are `N`th roots of unity, `N = m 2^a` with `m` odd and `a ≥ 1`, and let Condition F
hold on both sides. Then there are an abelian group `Ξ` of odd order, an integer
`n ≥ 1`, a bijection of the rows of `H` with `Ξ × [n]` and one of its columns with
`Ξ^ × [n]` (read through `Fin t ≃ Ξ` and `Fin t ≃ Ξ^`) such that
`H((α,x),(β,y)) = χ(α,β) C(x,y)`, where `χ(α,β) = β(α)` is the character table of
`Ξ`, with `m`th roots of unity as entries, and `C` is a Hadamard matrix of order
`n` whose entries are `2^a`th roots of unity. The order of `H` is `|Ξ| n`. -/
theorem splitting_of_conditionF {q : ℕ} (H : Fin q → Fin q → Qbar) (qPos : 0 < q)
    (had : IsButsonHadamard (Matrix.of H))
    (m a : ℕ) (mOdd : Odd m) (aPos : 0 < a) (root : ∀ i j, H i j ^ (m * 2 ^ a) = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (hF : ConditionF (Matrix.of H) (m * 2 ^ a)) :
    ∃ (t n : ℕ) (χ : Matrix (Fin t) (Fin t) Qbar) (C : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin q ≃ Fin t × Fin n) (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (oddRows : Fin t ≃ G) (oddColumns : Fin t ≃ (G →* ℂˣ)),
      Odd (Nat.card G) ∧ 0 < n ∧ q = Nat.card G * n ∧
      (∀ i j, H i j = χ (row i).1 (column j).1 * C (row i).2 (column j).2) ∧
      (∀ α β, SymPlGH.Bridge.qbarComplexEmbedding (χ α β) = (oddColumns β (oddRows α) : ℂ)) ∧
      (∀ α β, χ α β ^ m = 1) ∧
      IsButsonHadamard C ∧ (∀ x y, C x y ^ (2 ^ a : ℕ) = 1) := by
  obtain ⟨F, B, read⟩ := exists_exactField H
  have NPos : 0 < m * 2 ^ a := Nat.mul_pos mOdd.pos (by positivity)
  let P := noFieldsPresentation F B
  let R := periodPalette F B NPos
  have inj := F.intoQbar.injective
  have rootF (i j : Fin q) : P.block i j ^ (m * 2 ^ a) = 1 :=
    inj (by rw [map_pow, map_one]; exact (read i j).symm ▸ root i j)
  have rowF (j : Fin q) : P.block i₀ j = 1 :=
    inj (by rw [map_one]; exact (read i₀ j).symm ▸ firstRow j)
  have colF (i : Fin q) : P.block i j₀ = 1 :=
    inj (by rw [map_one]; exact (read i j₀).symm ▸ firstColumn i)
  have eqH : (Matrix.of fun x y => F.intoQbar (B x y)) = Matrix.of H := by
    ext x y; exact read x y
  have finite (side : Bool) :
      (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite :=
    finite_rays_of_conditionFAt F B NPos side (by rw [eqH]; exact hF _)
  have hadF := isHadamard_of_isButsonHadamard NPos qPos B read had root
  obtain ⟨t, n, A, C, row, column, G, _, _, oddRows, oddColumns, tensor, outer, inner, hadC,
      oddG, readA⟩ :=
    SymPlGH.Structure.Primary.exists_primarySplit_of_finiteRays R qPos m a mOdd aPos rootF dvd_rfl
      dvd_rfl hadF i₀ j₀ rowF colF finite
  let ι := F.intoQbar
  have nPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, qPos⟩).2.elim0
    · exact h
  refine ⟨t, n, A.map ι, C.map ι, row, column, G, inferInstance, inferInstance, oddRows,
    oddColumns, oddG, nPos, ?_, fun i j => ?_, fun α β => readA α β, fun α β => ?_, ?_,
    fun x y => ?_⟩
  · have := Fintype.card_congr row
    simp only [Fintype.card_fin, Fintype.card_prod] at this
    rw [this, Nat.card_eq_fintype_card, ← Fintype.card_congr oddRows, Fintype.card_fin]
  · rw [← read, show B i j = P.block i j from rfl, tensor, map_mul]
    rfl
  · rw [Matrix.map_apply, ← map_pow, outer, map_one]
  · refine isButsonHadamard_of_isHadamard (Nat.pos_of_ne_zero (by positivity)) (h := 2 ^ a)
      (fun x y => by rw [Matrix.map_apply, ← map_pow, inner, map_one]) ?_
    convert hadC using 1
    ext x y
    rfl
  · rw [Matrix.map_apply, ← map_pow, inner, map_one]

end SymPlGH.Paper
