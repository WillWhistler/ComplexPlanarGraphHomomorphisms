module

public import SymPlGH.Paper.Section14SmallestGadgetAlgebra

/-!
# The two labels of a side of the smallest instance and its parts

For the smallest instance of Section 14 (the paragraph "The algebras of the sides"): the algebra of
either side being `span{I, X²}` (`smallest_sideAlgebra_eq`), its atoms, the labels, are the two
projections `E₀ = (I + X²)/2` and `E₁ = (I - X²)/2`; the vacuum atom is `E₀`
(`smallest_labels`). The projection `E₀` averages over the two parts `{0, 2}` and `{1, 3}` of the
colours: its entry is `1/2` when the two colours have the same parity and `0` otherwise
(`atomE_zero_apply_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted SymPlGH.Paper.EvenWeights SymPlGH.Paper.OrderEight SymPlGH
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ Fin 4 ⊕ Fin 4} {side : Bool}

local notation "wc" => wireCoord colour

theorem eVal_zero_parts : ∀ a c : ZMod 4, eVal 0 a c = if a.val % 2 = c.val % 2 then 1 else 0 := by
  decide

theorem eVal_rowSum : ∀ (g : Fin 2) (a : ZMod 4), ∑ c : ZMod 4, eVal g a c = if g = 0 then 2 else 0 := by
  decide

theorem eVal_diag : ∀ (g : Fin 2) (a : ZMod 4), eVal g a a = 1 := by decide

/-- **The parts of the side**: `E₀` is the averaging projection on the parts `{0, 2}` and `{1, 3}`. -/
theorem atomE_zero_apply_parts (i j : I) :
    atomE colour 0 i j = if (wc i).val % 2 = (wc j).val % 2 then 1 / 2 else 0 := by
  simp only [atomE, Matrix.of_apply, eVal_zero_parts]
  split_ifs <;> norm_num

/-- `E₀ = (I + X²)/2`. -/
theorem atomE_zero_eq (W : ShoreWire colour side) :
    atomE colour 0 = (1 / 2 : ℂ) • (1 + wireTranslationTwo colour) := by
  ext i j
  simp only [atomE, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, one_apply_wire W,
    wireTranslationTwo_apply W, eVal, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- `E₁ = (I - X²)/2`. -/
theorem atomE_one_eq (W : ShoreWire colour side) :
    atomE colour 1 = (1 / 2 : ℂ) • (1 - wireTranslationTwo colour) := by
  ext i j
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [atomE, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply_wire W,
    wireTranslationTwo_apply W, eVal, smul_eq_mul, h10, ite_false]
  split_ifs <;> push_cast <;> ring

theorem atomE_add (W : ShoreWire colour side) : atomE colour 0 + atomE colour 1 = 1 := by
  rw [atomE_zero_eq W, atomE_one_eq W, ← smul_add]
  rw [show (1 + wireTranslationTwo colour) + (1 - wireTranslationTwo colour) = (2 : ℂ) • (1 : Matrix I I ℂ) by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem atomE_ne_zero [Nonempty I] (g : Fin 2) : atomE colour g ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  have e := congrFun (congrFun h i) i
  simp only [atomE, Matrix.of_apply, eVal_diag, Matrix.zero_apply] at e
  norm_num at e

theorem atomE_mulVec_one (W : ShoreWire colour side) (g : Fin 2) :
    atomE colour g *ᵥ (fun _ => (1 : ℂ)) = fun _ => if g = 0 then 1 else 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, atomE, Matrix.of_apply, mul_one]
  rw [sum_wire W (fun c => (eVal g (wc i) c : ℂ) / 2), ← Finset.sum_div]
  have h : (∑ c : ZMod 4, (eVal g (wc i) c : ℂ)) = ((if g = 0 then 2 else 0 : ℤ) : ℂ) := by
    exact_mod_cast eVal_rowSum g (wc i)
  rw [h]
  split_ifs <;> norm_num

/-- A matrix of `span{E₀, E₁}` times `E₀`. -/
theorem pair_mul_atomE_zero (W : ShoreWire colour side) (u v : ℂ) :
    atomE colour 0 * (u • atomE colour 0 + v • atomE colour 1) = u • atomE colour 0 := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, atomE_mul W, atomE_mul W]
  simp

/-- A matrix of `span{E₀, E₁}` times `E₁`. -/
theorem pair_mul_atomE_one (W : ShoreWire colour side) (u v : ℂ) :
    atomE colour 1 * (u • atomE colour 0 + v • atomE colour 1) = v • atomE colour 1 := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, atomE_mul W, atomE_mul W]
  simp

theorem idempotent_coeff [Nonempty I] {u : ℂ} {E : Matrix I I ℂ} (hE : E ≠ 0)
    (h : u • (u • E) = u • E) : u = 0 ∨ u = 1 := by
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
  rcases h with h | h
  · have : u * (u - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact absurd h hE

/-- **The two labels of the side**: for the smallest instance, on either shore, every atom of the code
of a native uniform code model of a colour wire covering the shore is `E₀ = (I + X²)/2` or
`E₁ = (I - X²)/2`; the vacuum atom is `E₀`, and `E₁` is an atom. -/
theorem smallest_labels [Nonempty I]
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel evenWeightsPalette side colour evenWeightsEmbed) :
    (∀ a, C.codeAtoms.P a = atomE colour 0 ∨ C.codeAtoms.P a = atomE colour 1) ∧
      C.codeAtoms.P C.codeAtoms.vac = atomE colour 0 ∧ ∃ a, C.codeAtoms.P a = atomE colour 1 := by
  have W : ShoreWire colour side := ⟨onShore_of_model C, complete⟩
  have hcode := smallest_sideAlgebra_eq complete C
  have one_eq : (1 : Matrix I I ℂ) = atomE colour 0 + atomE colour 1 := (atomE_add W).symm
  have X_eq : wireTranslationTwo colour = atomE colour 0 - atomE colour 1 := (atomE_sub W).symm
  have live (a : C.codeAtoms.A) : C.codeAtoms.P a ≠ 0 := by
    intro z
    have t := C.codeAtoms.rank a
    rw [z, Matrix.trace_zero] at t
    exact (Nat.cast_ne_zero.mpr C.codeAtoms.d_pos.ne') t.symm
  -- every atom is `u atomE colour 0 + v atomE colour 1` with `u, v ∈ {0, 1}`
  have shape (a : C.codeAtoms.A) : ∃ u v : ℂ, (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) ∧ C.codeAtoms.P a = u • atomE colour 0 + v • atomE colour 1 := by
    have mem : C.codeAtoms.P a ∈ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} := hcode ▸ C.codeAtoms.atom_mem a
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp mem
    have read : C.codeAtoms.P a = (α + β) • atomE colour 0 + (α - β) • atomE colour 1 := by
      rw [← hαβ, one_eq, X_eq, smul_add, smul_sub, add_smul, sub_smul]; abel
    have idem : C.codeAtoms.P a * C.codeAtoms.P a = C.codeAtoms.P a := C.codeAtoms.idem a
    have h0 : (α + β) • ((α + β) • atomE colour 0) = (α + β) • atomE colour 0 := by
      calc (α + β) • ((α + β) • atomE colour 0) = (α + β) • (atomE colour 0 * C.codeAtoms.P a) := by rw [read, pair_mul_atomE_zero W]
        _ = (atomE colour 0 * C.codeAtoms.P a) * C.codeAtoms.P a := by rw [read, pair_mul_atomE_zero W, Matrix.smul_mul, pair_mul_atomE_zero W]
        _ = atomE colour 0 * C.codeAtoms.P a := by rw [Matrix.mul_assoc, idem]
        _ = (α + β) • atomE colour 0 := by rw [read, pair_mul_atomE_zero W]
    have h1 : (α - β) • ((α - β) • atomE colour 1) = (α - β) • atomE colour 1 := by
      calc (α - β) • ((α - β) • atomE colour 1) = (α - β) • (atomE colour 1 * C.codeAtoms.P a) := by rw [read, pair_mul_atomE_one W]
        _ = (atomE colour 1 * C.codeAtoms.P a) * C.codeAtoms.P a := by rw [read, pair_mul_atomE_one W, Matrix.smul_mul, pair_mul_atomE_one W]
        _ = atomE colour 1 * C.codeAtoms.P a := by rw [Matrix.mul_assoc, idem]
        _ = (α - β) • atomE colour 1 := by rw [read, pair_mul_atomE_one W]
    exact ⟨α + β, α - β, idempotent_coeff (atomE_ne_zero 0) h0, idempotent_coeff (atomE_ne_zero 1) h1, read⟩
  -- no atom is the identity
  have notOne (a : C.codeAtoms.A) : C.codeAtoms.P a ≠ 1 := by
    intro ha
    have only (b : C.codeAtoms.A) : b = a := by
      by_contra hb
      apply live b
      rw [← Matrix.mul_one (C.codeAtoms.P b), ← ha, C.codeAtoms.orth hb]
    have hX : wireTranslationTwo colour ∈ Submodule.span ℂ (Set.range C.codeAtoms.P) := (hcode ▸ Submodule.subset_span
      (Set.mem_insert_of_mem _ rfl) : wireTranslationTwo colour ∈ C.codeAtoms.code)
    have range : Set.range C.codeAtoms.P = {1} := by
      ext M
      constructor
      · rintro ⟨b, rfl⟩; rw [only b, ha]; rfl
      · rintro rfl; exact ⟨a, ha⟩
    rw [range] at hX
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hX
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j, hj⟩ := (wireCoord_bijective W).2 (wc i + 2)
    have hij : i ≠ j := by
      intro e
      subst e
      have : (2 : ZMod 4) = 0 := by linear_combination -hj
      exact absurd this (by decide)
    have e := congrFun (congrFun hc i) j
    rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, wireTranslationTwo_apply W] at e
    simp only [hj, ↓reduceIte] at e
    exact zero_ne_one e
  have each (a : C.codeAtoms.A) : C.codeAtoms.P a = atomE colour 0 ∨ C.codeAtoms.P a = atomE colour 1 := by
    obtain ⟨u, v, hu, hv, read⟩ := shape a
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd (by rw [read]; simp) (live a)
    · right; rw [read]; simp
    · left; rw [read]; simp
    · exact absurd (by rw [read, one_eq]; simp) (notOne a)
  refine ⟨each, ?_, ?_⟩
  · rcases each C.codeAtoms.vac with h | h
    · exact h
    · exfalso
      have u := C.codeAtoms.unit
      rw [h, atomE_mulVec_one W] at u
      obtain ⟨i⟩ := ‹Nonempty I›
      have := congrFun u i
      simp at this
  · by_contra none
    push Not at none
    have all (a : C.codeAtoms.A) : C.codeAtoms.P a = atomE colour 0 := (each a).resolve_right (none a)
    have total := C.codeAtoms.total
    simp only [all, Finset.sum_const, Finset.card_univ] at total
    have h := congrArg (atomE colour 1 * ·) total
    simp only [Matrix.mul_one, Matrix.mul_smul] at h
    rw [atomE_mul W] at h
    simp only [(by decide : ¬ ((1 : Fin 2) = 0)), ↓reduceIte, smul_zero] at h
    exact atomE_ne_zero 1 h.symm

end SymPlGH.Paper.Examples14
