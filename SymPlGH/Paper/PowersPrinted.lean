module

public import SymPlGH.Paper.SplittingPrinted
public import SymPlGH.Paper.PoweredClasses
public import SymPlGH.Problem.Native.NativeOddPrimePowerCharacterTable

/-!
# Entrywise powers of `H` (Lemma 9.3) and the group condition at an odd prime
(Lemma 9.4), with Condition F as printed

* `poweredClasses_of_conditionF`: Lemma 9.3, at every integer exponent.
* `oddPrimeCharacterTable_of_conditionF`: Lemma 9.4, with Condition F at the
  side of the rows and the period `p^e`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical Matrix

private theorem star_qbar_root {z : Qbar} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) :
    star (SymPlGH.Bridge.qbarComplexEmbedding z) = SymPlGH.Bridge.qbarComplexEmbedding z⁻¹ := by
  rw [map_inv₀]
  exact star_eq_inv_of_pow_eq_one hN (by rw [← map_pow, hz, map_one])

/-- **Lemma 9.3, entrywise powers of `H`.** Let `H` be a dephased matrix over the
algebraic numbers whose entries are `N`th roots of unity (`N ≥ 2`), satisfying
Condition F on both sides, and let `e` be an integer. Then any two rows of
`H^{∘ e}` are equal or orthogonal, and so are any two columns; the classes of
equal rows all have one size `r`, and the classes of equal columns have the same
size; and the matrix that `H^{∘ e}` induces on the classes of rows and of
columns is a Hadamard matrix. -/
theorem poweredClasses_of_conditionF {q : ℕ} (H : Fin q → Fin q → Qbar) (qPos : 0 < q)
    (N : ℕ) (wide : 2 ≤ N) (root : ∀ i j, H i j ^ N = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (hF : ConditionF (Matrix.of H) N) (e : ℤ) :
    (∀ i i', (fun k => H i k ^ e) = (fun k => H i' k ^ e) ∨
      ∑ k, H i k ^ e * (H i' k ^ e)⁻¹ = 0) ∧
    (∀ j j', (fun k => H k j ^ e) = (fun k => H k j' ^ e) ∨
      ∑ k, H k j ^ e * (H k j' ^ e)⁻¹ = 0) ∧
    ∃ r : ℕ, (∀ i, (Finset.univ.filter fun i' => (fun k => H i' k ^ e) = fun k => H i k ^ e).card = r) ∧
      (∀ j, (Finset.univ.filter fun j' => (fun k => H k j' ^ e) = fun k => H k j ^ e).card = r) ∧
      ∃ (s : ℕ) (C : Matrix (Fin s) (Fin s) Qbar) (rowClass colClass : Fin q → Fin s),
        IsButsonHadamard C ∧ Function.Surjective rowClass ∧ Function.Surjective colClass ∧
        (∀ i i', rowClass i = rowClass i' ↔ (fun k => H i k ^ e) = fun k => H i' k ^ e) ∧
        (∀ j j', colClass j = colClass j' ↔ (fun k => H k j ^ e) = fun k => H k j' ^ e) ∧
        ∀ i j, H i j ^ e = C (rowClass i) (colClass j) := by
  obtain ⟨F, B, read⟩ := exists_exactField H
  have NPos : 0 < N := by omega
  let P := noFieldsPresentation F B
  let R := periodPalette F B NPos
  have inj := F.intoQbar.injective
  have rootF (i j : Fin q) : P.block i j ^ N = 1 :=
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
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  let He : Fin q → Fin q → Qbar := fun i k => H i k ^ e
  have Hne (i k : Fin q) : H i k ≠ 0 := fun h => by
    have := root i k; rw [h, zero_pow (by omega)] at this; exact zero_ne_one this
  have Heroot (i k : Fin q) : He i k ^ N = 1 := by
    simp only [He]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, root, one_zpow]
  let Nc : Matrix (Fin q) (Fin q) ℂ := fun i k => φ (He i k)
  have hNc (i k : Fin q) : Nc i k = F.complexEmbedding (P.block i k) ^ e := by
    simp only [Nc, He, map_zpow₀]
    show φ (H i k) ^ e = φ (F.intoQbar (B i k)) ^ e
    rw [read]
  obtain ⟨rowsOrth, colsOrth, r, rowCard, colCard, s, C, rowClass, colClass, hadC, rowOnto, colOnto,
      rowIff, colIff, tableC⟩ :=
    SymPlGH.TwoSorted.poweredClasses_of_finiteRawType_zpow R F.complexEmbedding qPos N e wide dvd_rfl dvd_rfl
      rootF finite i₀ j₀ rowF colF Nc hNc
  have rowEq (i i' : Fin q) : Nc i = Nc i' ↔ He i = He i' :=
    ⟨fun h => funext fun k => φ.injective (congrFun h k), fun h => funext fun k => by
      simp only [Nc]; rw [show He i k = He i' k from congrFun h k]⟩
  have colEq (j j' : Fin q) : (fun k => Nc k j) = (fun k => Nc k j') ↔
      (fun k => He k j) = (fun k => He k j') :=
    ⟨fun h => funext fun k => φ.injective (congrFun h k), fun h => funext fun k => by
      simp only [Nc]; rw [show He k j = He k j' from congrFun h k]⟩
  have orth (u v : Fin q → Qbar) (hv : ∀ k, v k ^ N = 1)
      (h : ∑ k, φ (u k) * star (φ (v k)) = 0) : ∑ k, u k * (v k)⁻¹ = 0 := by
    apply φ.injective
    rw [map_sum, map_zero, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, star_qbar_root NPos (hv k)]
  choose rep hrep using rowOnto
  choose rep' hrep' using colOnto
  let C' : Matrix (Fin s) (Fin s) Qbar := fun α β => He (rep α) (rep' β)
  have tableC' (i j : Fin q) : He i j = C' (rowClass i) (colClass j) := by
    apply φ.injective
    show Nc i j = Nc (rep (rowClass i)) (rep' (colClass j))
    rw [tableC, tableC, hrep, hrep']
  have mapC : C'.map φ = C := by
    ext α β
    show Nc (rep α) (rep' β) = C α β
    rw [tableC, hrep, hrep']
  refine ⟨fun i i' => ?_, fun j j' => ?_, r, fun i => ?_, fun j => ?_, s, C', rowClass, colClass,
    isButsonHadamard_of_isHadamard NPos (fun α β => Heroot _ _) (mapC ▸ hadC),
    fun α => ⟨rep α, hrep α⟩, fun β => ⟨rep' β, hrep' β⟩,
    fun i i' => (rowIff i i').trans (rowEq i i'), fun j j' => (colIff j j').trans (colEq j j'),
    tableC'⟩
  · rcases rowsOrth i i' with h | h
    · exact .inl ((rowEq i i').1 h)
    · exact .inr (orth (He i) (He i') (Heroot i') h)
  · rcases colsOrth j j' with h | h
    · exact .inl ((colEq j j').1 h)
    · exact .inr (orth (fun k => He k j) (fun k => He k j') (fun k => Heroot k j') h)
  · rw [← rowCard i]
    congr 1
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (rowEq i' i).symm
  · rw [← colCard j]
    congr 1
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (colEq j' j).symm

/-- **Lemma 9.4, the group condition at an odd prime.** Let `p` be an odd prime,
`e ≥ 1`, and let `H` be a dephased Hadamard matrix over the algebraic numbers
whose entries are `p^e`th roots of unity, such that Condition F holds at two row
terminals with the period `p^e`: the values of the gadgets of `H` with two row
terminals, whose inner vertices have degrees divisible by `p^e`, lie on finitely
many lines. Then the rows of `H` form a group under the entrywise product, read
as a subgroup `A` of the maps from the columns to `ℂˣ` with the bijection `row`,
and its characters are the columns of `H` (the bijection `column`):
`H(i,j) = (column j) (row i)`. The order of `H` is odd. -/
theorem oddPrimeCharacterTable_of_conditionF {q p k : ℕ} [Fact p.Prime] (oddPrime : Odd p)
    (H : Fin q → Fin q → Qbar) (had : IsButsonHadamard (Matrix.of H))
    (root : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (hF : ConditionFAt (Matrix.of H) (p ^ (k + 1)) 0) :
    ∃ (A : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ A) (column : Fin q ≃ (A →* ℂˣ)),
      Odd q ∧ ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (H i j) = (column j (row i) : ℂ) := by
  obtain ⟨F, B, read⟩ := exists_exactField H
  have NPos : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos _
  let R := periodPalette F B NPos
  have eqH : (Matrix.of fun x y => F.intoQbar (B x y)) = Matrix.of H := by
    ext x y; exact read x y
  have finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite :=
    finite_rays_of_conditionFAt F B NPos false (by rw [eqH]; exact hF)
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  have qPos : 0 < q := i₀.pos
  have hadC := isHadamard_of_isButsonHadamard NPos qPos B read had root
  have hadC' : (Matrix.of fun i j => φ (H i j)).IsHadamard := by
    convert hadC using 2
    ext i j
    show φ (H i j) = φ (F.intoQbar (B i j))
    rw [read]
  exact exists_oddPrimePowerCharacterTable_of_native_finite_rays R oddPrime dvd_rfl dvd_rfl
    F.complexEmbedding _ hadC' (fun i j => by
      show φ (F.intoQbar (B i j)) = φ (H i j); rw [read])
    (fun i j => by show φ (H i j) ^ _ = 1; rw [← map_pow, root, map_one]) i₀ j₀
    (fun j => by show φ (H i₀ j) = 1; rw [firstRow, map_one])
    (fun i => by show φ (H i j₀) = 1; rw [firstColumn, map_one]) finite

end SymPlGH.Paper
