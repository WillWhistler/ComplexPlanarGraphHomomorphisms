module

public import SymPlGH.Structure.Lift.ShoreProfile
public import SymPlGH.Structure.Lift.Copies

/-!
# Copies on one sorted shore

Lemma 20.5, last paragraph, on one shore: the table on copies with
the rows divided by their bases has one class size, root-of-unity twin
ratios and root-of-unity phases. The other shore is arbitrary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators Classical

namespace Shore

variable {l r : ℕ} (S : Shore l r) (k : ℕ)

/-- The copies of a shore. -/
abbrev Copies : Type := Σ i, MultiplicityFibre (Fibre := S.Fibre) (fun _ x => S.levIdx x.val) (S.νAt k) i

/-- The inverse base of a row. -/
def w (x : Fin l) : ℂ := ((S.base x : ℚ) : ℂ)⁻¹

/-- The shore copy weights are nonzero. -/
theorem w_ne_zero (x : Fin l) : S.w x ≠ 0 := inv_ne_zero (by exact_mod_cast (S.base_pos x).ne')

variable {m : ℕ} (copies : Fin m ≃ S.Copies k)

/-- The original row of a copy. -/
def E (j : Fin m) : Fin l := (copies j).2.1.val

/-- The shore copy map is surjective. -/
theorem E_surjective : Function.Surjective (S.E k copies) := by
  intro x
  refine ⟨copies.symm ⟨S.classIdx x, ⟨⟨x, rfl⟩, ⟨0, S.νAt_pos k (S.levIdx x)⟩⟩⟩, ?_⟩
  unfold E
  erw [Equiv.apply_symm_apply]

/-- The number of copies satisfying a predicate of their source row is the sum of the level
    multiplicities over the rows satisfying it. -/
theorem card_copies (Q : Fin l → Prop) :
    (Finset.univ.filter (fun j => Q (S.E k copies j))).card =
      ∑ x, if Q x then S.νAt k (S.levIdx x) else 0 := by
  rw [← Finset.card_map copies.toEmbedding]
  have hmap : (Finset.univ.filter (fun j => Q (S.E k copies j))).map copies.toEmbedding =
      Finset.univ.filter (fun z : S.Copies k => Q z.2.1.val) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, E]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hz
      exact ⟨copies.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by erw [Equiv.apply_symm_apply]; exact hz⟩, by simp⟩
  rw [hmap, Finset.card_filter, Fintype.sum_sigma]
  simp only [MultiplicityFibre, Fintype.sum_sigma]
  have inner : ∀ (i : Fin S.c) (x : S.Fibre i),
      (∑ _j : Fin (S.νAt k (S.levIdx x.val)), if Q x.val then 1 else 0) =
        if Q x.val then S.νAt k (S.levIdx x.val) else 0 := by
    intro i x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> simp
  simp only [inner]
  rw [← S.colours.symm.sum_comp]
  rw [Fintype.sum_sigma]
  rfl

variable {r' : ℕ} (E' : Fin r' → Fin r) (w' : Fin r → ℂ)

/-- The row class size of the copy table is the weighted level count. -/
theorem rowClassSize_copies (onto' : Function.Surjective E') (hw' : ∀ y, w' y ≠ 0) (j : Fin m) :
    rowClassSize (copyTable S.A (S.E k copies) E' S.w w') j =
      ∑ a, S.νAt k a * levelCount S.A (S.E k copies j) (S.value a : ℝ) := by
  rw [rowClassSize_copyTable S.A (S.E k copies) E' S.w w' onto' S.w_ne_zero hw',
    S.card_copies k copies (fun x => RowsProportional S.A x (S.E k copies j))]
  unfold levelCount
  simp only [Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : RowsProportional S.A x (S.E k copies j)
  · simp only [hx, ite_true, true_and]
    rw [Finset.sum_eq_single (S.levIdx x)]
    · rw [rowLevel_eq, ← S.value_levIdx x]
      simp
    · intro a _ ha
      have : rowLevel S.A x ≠ (S.value a : ℝ) := by
        rw [rowLevel_eq, ← S.value_levIdx x]
        exact fun h => ha (S.value_injective (by exact_mod_cast h)).symm
      simp [this]
    · simp
  · simp [hx]

/-- All rows of the shore copy table have the same row class size. -/
theorem rowUniform_copies (onto' : Function.Surjective E') (hw' : ∀ y, w' y ≠ 0) (j j' : Fin m) :
    rowClassSize (copyTable S.A (S.E k copies) E' S.w w') j =
      rowClassSize (copyTable S.A (S.E k copies) E' S.w w') j' := by
  rw [S.rowClassSize_copies k copies E' w' onto' hw', S.rowClassSize_copies k copies E' w' onto' hw']
  apply Finset.sum_congr rfl
  intro a _
  rw [S.levelCount_eq]

/-- The shore copy table has torsion twin ratios. -/
theorem twins_copies (onto' : Function.Surjective E') (hw' : ∀ y, w' y ≠ 0) :
    RowTwinRatiosTorsion (copyTable S.A (S.E k copies) E' S.w w') := by
  intro i i' c hrow
  have ratio := copyTable_ratio S.A (S.E k copies) E' S.w w' onto' S.w_ne_zero hw' i i' c hrow
  set x := S.E k copies i
  set x' := S.E k copies i'
  have prop : RowsProportional S.A x x' := by
    have ne : c * S.w x' / S.w x ≠ 0 := by
      intro h0
      have := ratio S.y0
      rw [h0, zero_mul] at this
      exact S.zeroFree _ _ this
    exact ⟨_, ne, ratio⟩
  have ho : S.o x = S.o x' := (S.o_eq_iff _ _).mpr prop
  have at0 := ratio S.y0
  rw [S.A_eq_lam x, S.A_eq_lam x', ho] at at0
  have Ane : S.A (S.o x') S.y0 ≠ 0 := S.zeroFree _ _
  have key : S.ι (S.lam x) = c * S.w x' / S.w x * S.ι (S.lam x') :=
    mul_right_cancel₀ Ane (by rw [at0]; ring)
  have hc : c = S.ι (S.ξ x) / S.ι (S.ξ x') := by
    have unit := S.unit_eq_of prop
    rw [S.lam_eq, S.lam_eq, map_mul, map_mul, ι_alg, ι_alg, S.β_split, S.β_split, unit] at key
    have bne : ∀ z, ((S.base z : ℚ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (S.base_pos z).ne'
    have une : ((S.unit x' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (S.unit_pos _).ne'
    simp only [w] at key
    push_cast at key
    have simpl : c * (((S.base x' : ℚ) : ℂ))⁻¹ / (((S.base x : ℚ) : ℂ))⁻¹ *
        (S.ι (S.ξ x') * (((S.base x' : ℚ) : ℂ) * ((S.unit x' : ℚ) : ℂ))) =
        c * S.ι (S.ξ x') * (((S.base x : ℚ) : ℂ) * ((S.unit x' : ℚ) : ℂ)) := by
      have hb := bne x
      have hb' := bne x'
      field_simp
    rw [simpl] at key
    rw [eq_div_iff (S.ι_ξ_ne _)]
    exact mul_right_cancel₀ (mul_ne_zero (bne x) une) key.symm
  rw [hc, div_eq_mul_inv]
  refine (S.ι_ξ_torsion _).mul ?_
  obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.ι_ξ_torsion x')
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [inv_pow, hp, inv_one]⟩

end Shore

end SymPlGH.Structure.SortedLift

end
