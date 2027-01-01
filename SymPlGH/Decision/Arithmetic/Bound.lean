module

public import SymPlGH.Decision.Arithmetic.Relations
public import SymPlGH.Decision.Arithmetic.Degree

@[expose] public section

noncomputable section

/-!
# Integrality and house bounds from one polynomial

See Section 40. Let `F ⊆ ℂ`
be a number field and `f ∈ ℤ[X]` monic. If `z ∈ F` is a root of `f` and
every complex root of `f` has modulus at most `M`, then `z` is an algebraic
integer of house at most `M` (`small_of_root`): every embedding of `F` maps
`z` to a root of `f`.

Conversely such data exist for every finite list of nonzero algebraic
numbers (`exists_boundData`): scale by a common integer making all of them
and their inverses integral, take the product of the minimal polynomials and
bound its finitely many roots.
-/

namespace SymPlGH.Decision.Arithmetic

open Polynomial NumberField

/-- A root of a monic integer polynomial whose roots have modulus at most
`M` is small in every number field containing it. -/
theorem small_of_root (F : IntermediateField ℚ ℂ) [NumberField F] {f : ℤ[X]}
    (hf : f.Monic) {M : ℝ} (hM : 0 ≤ M) (hroots : ∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ M)
    (z : F) (hz : aeval (z : ℂ) f = 0) : Small M z := by
  have hzF : aeval z f = 0 := by
    apply Subtype.val_injective
    have h := aeval_algHom_apply (F.val.toRingHom.toIntAlgHom) z f
    rw [ZeroMemClass.coe_zero, ← show F.val.toRingHom.toIntAlgHom (aeval z f) =
      ((aeval z f : F) : ℂ) from rfl, ← h]
    exact hz
  refine ⟨⟨f, hf, by rwa [aeval_def] at hzF⟩, (house_le_iff hM).2 fun φ => hroots _ ?_⟩
  rw [show φ z = φ.toIntAlgHom z from rfl, aeval_algHom_apply, hzF, map_zero]

/-- A common integer scaling makes finitely many algebraic numbers integral. -/
theorem exists_common_scaling {k : ℕ} (b : Fin k → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) :
    ∃ D : ℕ, 0 < D ∧ ∀ j, IsIntegral ℤ ((D : ℂ) * b j) := by
  classical
  have hZ : ∀ j, IsAlgebraic ℤ (b j) := fun j =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (hb j)
  choose y hy0 hyi using fun j => (hZ j).exists_integral_multiple
  refine ⟨(∏ j, y j).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun j _ => hy0 j),
    fun j => ?_⟩
  have hsplit : ((∏ j, y j : ℤ) : ℂ) * b j =
      ((∏ i ∈ Finset.univ.erase j, y i : ℤ) : ℂ) * ((y j : ℂ) * b j) := by
    rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ j)]
    push_cast; ring
  have hint : IsIntegral ℤ (((∏ j, y j : ℤ) : ℂ) * b j) := by
    rw [hsplit]
    refine (isIntegral_algebraMap (R := ℤ) (x := ∏ i ∈ Finset.univ.erase j, y i)).mul ?_
    simpa [zsmul_eq_mul] using hyi j
  rcases Int.natAbs_eq (∏ j, y j) with h | h
  · rw [h] at hint; simpa using hint
  · rw [h] at hint
    have := hint.neg
    simpa using this

/-- **Bound data exist** for every finite list of algebraic numbers: a
scaling `D`, a monic integer polynomial vanishing at the scaled numbers and a
bound `M ≥ D` on the moduli of its roots. -/
theorem exists_boundData {k : ℕ} (b : Fin k → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) :
    ∃ D : ℕ, 0 < D ∧ ∃ f : ℤ[X], f.Monic ∧ (∀ j, aeval ((D : ℂ) * b j) f = 0) ∧
      ∃ M : ℕ, D ≤ M ∧ ∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ M := by
  classical
  obtain ⟨D, hD, hint⟩ := exists_common_scaling b hb
  let f : ℤ[X] := ∏ j, minpoly ℤ ((D : ℂ) * b j)
  have hmon : f.Monic := monic_prod_of_monic _ _ fun j _ => minpoly.monic (hint j)
  refine ⟨D, hD, f, hmon, fun j => ?_, ?_⟩
  · rw [show f = minpoly ℤ ((D : ℂ) * b j) * ∏ i ∈ Finset.univ.erase j,
        minpoly ℤ ((D : ℂ) * b i) from (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm,
      map_mul, minpoly.aeval, zero_mul]
  · have hf0 : f.map (Int.castRingHom ℂ) ≠ 0 := (hmon.map _).ne_zero
    let R := (f.map (Int.castRingHom ℂ)).roots.toFinset
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ w ∈ R, ‖w‖ ≤ B := by
      refine ⟨∑ w ∈ R, ⌈‖w‖⌉₊, fun w hw => ?_⟩
      calc ‖w‖ ≤ ⌈‖w‖⌉₊ := Nat.le_ceil _
        _ ≤ ((∑ w ∈ R, ⌈‖w‖⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Finset.single_le_sum (f := fun w => ⌈‖w‖⌉₊) (fun _ _ => Nat.zero_le _) hw
    refine ⟨max D B, le_max_left _ _, fun w hw => ?_⟩
    have hmem : w ∈ R := by
      rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def, eval_map]
      rwa [aeval_def] at hw
    exact (hB w hmem).trans (by exact_mod_cast le_max_right D B)

/-! ### Relations among described numbers -/

/-- An integer relation among complex numbers. -/
def IsRelC {n : ℕ} (z : Fin n → ℂ) (v : Fin n → ℤ) : Prop := ∏ i, z i ^ v i = 1

/-- The relations in the box `[-H, H]ⁿ`. -/
def boxRelsC {n : ℕ} (z : Fin n → ℂ) (H : ℕ) : Set (Fin n → ℤ) :=
  {v | (∀ i, |v i| ≤ H) ∧ IsRelC z v}

open SymPlGH.Decision.RealTest SymPlGH.Decision.Run in
/-- **The box relations generate every relation among nonzero described
numbers**, given bound data (for Theorem 40.1). -/
theorem mem_span_boxRelsC {ds : List Iso} {L : List ℝ} (hL : List.Forall₂ Describes ds L)
    {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ∈ genField L) (hne : ∀ i, z i ≠ 0)
    {D M : ℕ} (hD : 0 < D) (hDM : D ≤ M) {f : ℤ[X]} (hf : f.Monic)
    (hroot : ∀ i, aeval ((D : ℂ) * z i) f = 0 ∧ aeval ((D : ℂ) * (z i)⁻¹) f = 0)
    (hM : ∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ M) (v : Fin n → ℤ) (hv : IsRelC z v) :
    v ∈ Submodule.span ℤ (boxRelsC z ((2 * M ^ n + 1) ^ degBound ds)) := by
  obtain ⟨fin, deg⟩ := finrank_genField_le hL
  have : NumberField (genField L) := { to_finiteDimensional := fin }
  let x : Fin n → genField L := fun i => ⟨z i, hz i⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hne i (congrArg Subtype.val h)
  have relEq : ∀ w : Fin n → ℤ, IsRel x w ↔ IsRelC z w := by
    intro w
    unfold IsRel IsRelC
    rw [← Subtype.val_injective.eq_iff]
    have hz' : ∀ (y : genField L) (k : ℤ), ((y ^ k : genField L) : ℂ) = (y : ℂ) ^ k :=
      fun y k => map_zpow₀ (genField L).val y k
    simp [x, hz']
  have hset : boxRels x ((2 * M ^ n + 1) ^ degBound ds) =
      boxRelsC z ((2 * M ^ n + 1) ^ degBound ds) := by
    ext w; simp only [boxRels, boxRelsC, Set.mem_ofPred_eq, relEq]
  rw [← hset]
  refine mem_span_boxRels hx0 hD hDM deg (fun i => ⟨?_, ?_⟩) v ((relEq v).2 hv)
  · have h1 : sgn1 1 = 1 := rfl
    rw [h1, zpow_one]
    exact small_of_root (genField L) hf (by positivity) hM _ (by simpa [x] using (hroot i).1)
  · have h1 : sgn1 (-1) = -1 := rfl
    rw [h1, zpow_neg_one]
    exact small_of_root (genField L) hf (by positivity) hM _ (by simpa [x] using (hroot i).2)

open SymPlGH.Decision.RealTest in
/-- The numbers of the generated field are algebraic. -/
theorem isAlgebraic_of_mem_genField {ds : List Iso} {L : List ℝ}
    (hL : List.Forall₂ Describes ds L) {z : ℂ} (hz : z ∈ genField L) : IsAlgebraic ℚ z := by
  have := (finrank_genField_le hL).1
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : genField L)).algHom (genField L).val

end SymPlGH.Decision.Arithmetic
