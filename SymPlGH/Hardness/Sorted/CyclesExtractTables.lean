module

public import SymPlGH.Hardness.Sorted.CyclesExtractCSP
public import SymPlGH.Hardness.Sorted.CyclesExtractSource
public import SymPlGH.Hardness.Sorted.CyclesExtractBool

/-!
# The tables of the extraction language read on the cube

See Lemma 27.12. The gate of the extraction language is the
inverse Walsh transform of a one-bit signature; read on lists of points of
the one-bit cube it is the Boolean tensor `invWalsh1` of the image of that
signature (`listTable_gate`). The scaled Ising binary of scale `(1+ρ)/4` and
ratio `(1-ρ)/(1+ρ)` is the gate table of the signature with values
`1, 0, 0, ρ` (`extractionGateTable_ising`). So both constraints of the
Boolean network carry tensors with the prescribed Walsh transforms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge SymPlGH.Core
open SymPlGH.SheetSelector SymPlGH.IsingProbes
open scoped BigOperators Classical

/-- The bit of the one-bit cube. -/
def bitEq1 : Fin 2 ≃ Cube 1 := finTwoEquiv.trans (Equiv.funUnique (Fin 1) Bool).symm

/-- The inverse of the one-bit identification reads the single bit. -/
theorem bitEq1_symm_apply (c : Cube 1) : bitEq1.symm c = finTwoEquiv.symm (c 0) := rfl

/-- Ring homomorphisms to `ℂ` fix Boolean character values. -/
theorem map_booleanCharacter {K : Type} [Field K] (f : K →+* ℂ) {n : ℕ} (s y : Cube n) :
    f (booleanCharacter s y) = booleanCharacter s y := by
  simp only [booleanCharacter, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **The gate read on the cube** is the Boolean tensor with Walsh transform
the image of its signature. -/
theorem listTable_gate {K : Type} [Field K] [CharZero K] (f : K →+* ℂ) {n : ℕ}
    (φ' : Finset (Fin n) → K) (φ : Finset (Fin n) → ℂ) (hφ : ∀ S, f (φ' S) = φ S)
    (x : Fin n → Cube 1) :
    listTable f bitEq1 (extractionGateTable φ') (List.ofFn x) = invWalsh1 n φ (List.ofFn x) := by
  rw [invWalsh1_ofFn]
  simp only [listTable, List.length_ofFn, ↓reduceDIte, List.get_ofFn, extractionGateTable,
    inverseWalshTable, map_mul, map_inv₀, map_pow, map_ofNat, map_sum, map_booleanCharacter, hφ]
  congr 1
  let eq : (Fin n → Cube 1) ≃ Cube n := Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.funUnique (Fin 1) Bool)
  rw [← eq.symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsupp : bitSupport (eq.symm s) = cubeSupport s := by
    ext i
    simp [cubeSupport, bitSupport, eq]
  have hchr : ∏ k, chr (eq.symm s k) (x k) =
      booleanCharacter s (finTwoEquiv ∘ fun p => bitEq1.symm (x p)) := by
    simp only [booleanCharacter, chr, Fin.prod_univ_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [eq, bitEq1_symm_apply]
  rw [hsupp, hchr]
  rfl

/-- **The scaled Ising binary as a gate table.** -/
theorem extractionGateTable_ising (P : Presentation 2) (φ' : Finset (Fin 2) → P.K) (ρ : P.K)
    (hρ : 1 + ρ ≠ 0) (h0 : φ' ∅ = 1) (h1 : φ' {0} = 0) (h2 : φ' {1} = 0)
    (h3 : φ' Finset.univ = ρ) (x : Fin 2 → Fin 2) :
    extractionGateTable φ' x = scaledIsingBinaryTable P ((1 + ρ) / 4) ((1 - ρ) / (1 + ρ)) (x 0) (x 1) := by
  have : CharZero P.K := algebraRat.charZero P.K
  unfold extractionGateTable inverseWalshTable scaledIsingBinaryTable
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  have hs00 : cubeSupport ((piFinTwoEquiv fun _ => Bool).symm (false, false)) = ∅ := by decide
  have hs10 : cubeSupport ((piFinTwoEquiv fun _ => Bool).symm (true, false)) = {0} := by decide
  have hs01 : cubeSupport ((piFinTwoEquiv fun _ => Bool).symm (false, true)) = {1} := by decide
  have hs11 : cubeSupport ((piFinTwoEquiv fun _ => Bool).symm (true, true)) = Finset.univ := by decide
  simp only [Fintype.sum_bool, hs00, hs10, hs01, hs11, h0, h1, h2, h3, zero_mul, add_zero, zero_add,
    booleanCharacter, Fin.prod_univ_two, Function.comp_apply]
  have hx : ∀ i, x i = 0 ∨ x i = 1 := fun i => by fin_cases i <;> omega
  rcases hx 0 with ha | ha <;> rcases hx 1 with hb | hb <;>
    simp [ha, hb, piFinTwoEquiv, finTwoEquiv] <;> field_simp <;> ring

end SymPlGH.Hardness.Sorted.Cycles.Extract
