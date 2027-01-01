module

public import SymPlGH.Paper.Comparison.Counts

/-!
# The numbers of the exhaustive comparison, model by model

For each of the six models: the block maps have the prescribed fibres; the numbers of fibre
sizes (`1`, `7`, `35`, `35`, `1`, `1`), of which one has fibres of one size; and the numbers of
systems whose matrix has the entries and the diagonal entries of the matrix of order eight as
multisets: `264` on `ℤ/4`, `64` of them with fibres of two colours, and none on the other five
models. On the four models in which `2a = 0` for all `a` the diagonal exponents all have the
parity of the coset, so the diagonal of the matrix of order eight, with four entries `1` and four
entries `i`, does not occur.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

open SymPlGH.Paper.OrderEight

/-! ### Block maps and fibre sizes -/

theorem blockFibres_model₁ : BlockFibres model₁ := by unfold BlockFibres; decide +kernel
theorem blockFibres_model₂ : BlockFibres model₂ := by unfold BlockFibres; decide +kernel
theorem blockFibres_model₄ : BlockFibres model₄ := by unfold BlockFibres; decide +kernel
theorem blockFibres_model₂₂ : BlockFibres model₂₂ := by unfold BlockFibres; decide +kernel
theorem blockFibres_model₂₄ : BlockFibres model₂₄ := by unfold BlockFibres; decide +kernel
theorem blockFibres_model₂₂₂ : BlockFibres model₂₂₂ := by unfold BlockFibres; decide +kernel

theorem card_comp_model₁ : Fintype.card (Comp model₁) = 1 := by decide +kernel
theorem card_comp_model₂ : Fintype.card (Comp model₂) = 7 := by decide +kernel
theorem card_comp_model₄ : Fintype.card (Comp model₄) = 35 := by decide +kernel
theorem card_comp_model₂₂ : Fintype.card (Comp model₂₂) = 35 := by decide +kernel
theorem card_comp_model₂₄ : Fintype.card (Comp model₂₄) = 1 := by decide +kernel
theorem card_comp_model₂₂₂ : Fintype.card (Comp model₂₂₂) = 1 := by decide +kernel

/-- Fibres of one size. -/
def EqualFibres (X : Model) (s : Comp X) : Prop := ∀ j, s.1 j = 8 / X.N

instance (X : Model) (s : Comp X) : Decidable (EqualFibres X s) := by
  unfold EqualFibres; infer_instance

theorem card_equal_model₁ : (Finset.univ.filter (EqualFibres model₁)).card = 1 := by decide +kernel
theorem card_equal_model₂ : (Finset.univ.filter (EqualFibres model₂)).card = 1 := by decide +kernel
theorem card_equal_model₄ : (Finset.univ.filter (EqualFibres model₄)).card = 1 := by decide +kernel
theorem card_equal_model₂₂ : (Finset.univ.filter (EqualFibres model₂₂)).card = 1 := by
  decide +kernel
theorem card_equal_model₂₄ : (Finset.univ.filter (EqualFibres model₂₄)).card = 1 := by
  decide +kernel
theorem card_equal_model₂₂₂ : (Finset.univ.filter (EqualFibres model₂₂₂)).card = 1 := by
  decide +kernel

/-! ### Groups in which `2a = 0` -/

theorem val_two_mul_even (y : ZMod 4) : (2 * y).val % 2 = 0 := by revert y; decide

/-- If every generator has order two, the form of a good parameter takes even values. -/
theorem form_val_even {X : Model} (h2 : ∀ t, X.ord (X.pr t).1 = 2) {p : Fin X.P → ZMod 4}
    (hp : Good X p) (g h : X.G) : (form X p g h).val % 2 = 0 := by
  have hv : ∀ v : ZMod 4, ((2 : ℕ) : ZMod 4) * v = 0 → v = 2 * (if v = 2 then 1 else 0) := by
    decide
  have hp2 : ∀ t, p t = 2 * (if p t = 2 then 1 else 0) := fun t =>
    hv _ (by simpa [h2 t] using (hp.1 t).1)
  obtain ⟨q, hq⟩ : ∃ q : Fin X.P → ZMod 4, ∀ t, p t = 2 * q t := ⟨_, hp2⟩
  have hf : form X p g h = 2 * ∑ i, ∑ j, (X.coef g i : ZMod 4) * (X.coef h j : ZMod 4) *
      q (X.idx i j) := by
    unfold form
    simp only [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hf]
  exact val_two_mul_even _

/-- On a model in which every generator has order two, no system has the diagonal of the
matrix of order eight. -/
theorem sum_sliceCount_eq_zero {X : Model} (h2 : ∀ t, X.ord (X.pr t).1 = 2) (Q : Comp X → Prop)
    [DecidablePred Q] :
    (∑ p : {p // Good X p}, ∑ s : Comp X,
      if Q s then ∑ c : Bool, sliceCount (sysTable X p.1 s.1) (cosetExp c).val else 0) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [sliceCount_eq]
    have hpar : ∀ x, (c' : ℕ) → (c' + sysTable X p.1 s.1 x x) % 2 = c' % 2 := fun x c' => by
      have := form_val_even h2 p.2 (blockMap X s.1 x) (blockMap X s.1 x)
      unfold sysTable
      omega
    have hcard : (Finset.univ.filter fun x : Fin 8 =>
        ((cosetExp c).val + sysTable X p.1 s.1 x x) % 2 = 0).card ≠ 4 := by
      simp_rw [hpar]
      by_cases hc : (cosetExp c).val % 2 = 0 <;> simp [hc]
    exact ite_eq_right hcard
  · rfl

/-! ### The numbers of matching systems -/

theorem natCard_sameEntries_model₁ (Q : Comp model₁ → Prop) [DecidablePred Q] :
    Nat.card {σ : Sys model₁ // Q σ.2.1 ∧ SameEntries (sysMatrix model₁ σ) orderEightComplex} = 0 := by
  rw [natCard_sameEntries, sum_sliceCount_eq_zero (by decide)]

theorem natCard_sameEntries_model₂ (Q : Comp model₂ → Prop) [DecidablePred Q] :
    Nat.card {σ : Sys model₂ // Q σ.2.1 ∧ SameEntries (sysMatrix model₂ σ) orderEightComplex} = 0 := by
  rw [natCard_sameEntries, sum_sliceCount_eq_zero (by decide)]

theorem natCard_sameEntries_model₂₂ (Q : Comp model₂₂ → Prop) [DecidablePred Q] :
    Nat.card {σ : Sys model₂₂ // Q σ.2.1 ∧ SameEntries (sysMatrix model₂₂ σ) orderEightComplex} =
      0 := by
  rw [natCard_sameEntries, sum_sliceCount_eq_zero (by decide)]

theorem natCard_sameEntries_model₂₂₂ (Q : Comp model₂₂₂ → Prop) [DecidablePred Q] :
    Nat.card {σ : Sys model₂₂₂ // Q σ.2.1 ∧ SameEntries (sysMatrix model₂₂₂ σ) orderEightComplex} =
      0 := by
  rw [natCard_sameEntries, sum_sliceCount_eq_zero (by decide)]

theorem natCard_sameEntries_model₂₄ :
    Nat.card {σ : Sys model₂₄ // True ∧ SameEntries (sysMatrix model₂₄ σ) orderEightComplex} = 0 := by
  rw [natCard_sameEntries model₂₄ (fun _ => True)]
  simp only [ite_true, sliceCount_eq_upper _ (sysTable_symm model₂₄_valid _ _)]
  decide +kernel

theorem natCard_sameEntries_model₄ :
    Nat.card {σ : Sys model₄ // True ∧ SameEntries (sysMatrix model₄ σ) orderEightComplex} =
      264 := by
  rw [natCard_sameEntries model₄ (fun _ => True)]
  simp only [ite_true, sliceCount_eq_upper _ (sysTable_symm model₄_valid _ _)]
  decide +kernel

theorem natCard_sameEntries_equal_model₄ :
    Nat.card {σ : Sys model₄ //
      EqualFibres model₄ σ.2.1 ∧ SameEntries (sysMatrix model₄ σ) orderEightComplex} = 64 := by
  rw [natCard_sameEntries]
  simp only [sliceCount_eq_upper _ (sysTable_symm model₄_valid _ _)]
  decide +kernel

end SymPlGH.Paper.Comparison
