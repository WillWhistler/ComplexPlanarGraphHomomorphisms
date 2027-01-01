module

public import SymPlGH.Paper.Comparison.Coverage

/-!
# Section 50.6: the exhaustive comparison over all onto maps

The remark after Lemma 50.11 compares the matrix `C` of order eight with every matrix of the
bicharacter form onto a finite abelian group, for every onto map. The step *The entries* of the
lemma leaves the matrices whose entries are fourth roots of unity; each of them is, up to a
permutation of the colours, the matrix of a system (`exists_model_sys_of_form`): one of six
groups (`nonempty_addEquiv_model`), one of `40` nondegenerate symmetric bicharacters, one of
`250` pairs of a bicharacter and the sizes of the fibres of an onto map, and one of `2 · 4⁸`
systems of phases. Of the `250 · 2 · 4⁸ = 32 768 000` matrices so described, `5 242 880` have
fibres of one size; none agrees with `C` on the graphs of Lemma 50.11; and `264` of them, all on
the cyclic group of order four and `64` of them with fibres of two colours, have the entries
and the diagonal entries of `C` as multisets.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

open SymPlGH.Paper.OrderEight

/-- The nondegenerate symmetric bicharacters of a group. -/
abbrev Bichar (A : Type) [AddCommGroup A] : Type :=
  {b : A → A → ℂ // IsNondegenerateSymmetricBicharacter b}

theorem natCard_bichar_model₁ : Nat.card (Bichar model₁.G) = 1 := by
  rw [natCard_bicharacters model₁_valid, card_good_model₁]
theorem natCard_bichar_model₂ : Nat.card (Bichar model₂.G) = 1 := by
  rw [natCard_bicharacters model₂_valid, card_good_model₂]
theorem natCard_bichar_model₄ : Nat.card (Bichar model₄.G) = 2 := by
  rw [natCard_bicharacters model₄_valid, card_good_model₄]
theorem natCard_bichar_model₂₂ : Nat.card (Bichar model₂₂.G) = 4 := by
  rw [natCard_bicharacters model₂₂_valid, card_good_model₂₂]
theorem natCard_bichar_model₂₄ : Nat.card (Bichar model₂₄.G) = 4 := by
  rw [natCard_bicharacters model₂₄_valid, card_good_model₂₄]
theorem natCard_bichar_model₂₂₂ : Nat.card (Bichar model₂₂₂.G) = 28 := by
  rw [natCard_bicharacters model₂₂₂_valid, card_good_model₂₂₂]

/-- The systems whose fibre sizes have a property. -/
theorem card_sys_filter (X : Model) (Q : Comp X → Prop) [DecidablePred Q] :
    Fintype.card {σ : Sys X // Q σ.2.1} =
      (Finset.univ.filter (Good X)).card * (Finset.univ.filter Q).card * 2 * 4 ^ 8 := by
  let e : {σ : Sys X // Q σ.2.1} ≃ {p // Good X p} × {s // Q s} × Bool × (Fin 8 → ZMod 4) :=
    { toFun σ := (σ.1.1, ⟨σ.1.2.1, σ.2⟩, σ.1.2.2.1, σ.1.2.2.2)
      invFun τ := ⟨(τ.1, τ.2.1.1, τ.2.2.1, τ.2.2.2), τ.2.1.2⟩
      left_inv σ := rfl
      right_inv τ := rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  ring

theorem natCard_sameEntries_eq (X : Model) :
    Nat.card {σ : Sys X // SameEntries (sysMatrix X σ) orderEightComplex} =
      Nat.card {σ : Sys X // True ∧ SameEntries (sysMatrix X σ) orderEightComplex} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)

/-- **The remark after Lemma 50.11: the numbers of the comparison.**
* the six groups have `1 + 1 + 2 + 4 + 4 + 28 = 40` nondegenerate symmetric bicharacters;
* the pairs of a bicharacter and fibre sizes number `250`;
* the systems number `250 · 2 · 4⁸ = 32 768 000`, of which `5 242 880` have fibres of one size;
* `264` of them have the entries and the diagonal entries of the matrix of order eight as
  multisets, all on `ℤ/4`, and `64` of these have fibres of two colours. -/
theorem comparison_numbers :
    Nat.card (Bichar model₁.G) + Nat.card (Bichar model₂.G) + Nat.card (Bichar model₄.G) +
        Nat.card (Bichar model₂₂.G) + Nat.card (Bichar model₂₄.G) +
        Nat.card (Bichar model₂₂₂.G) = 40 ∧
      Nat.card (Bichar model₁.G) * Fintype.card (Comp model₁) +
          Nat.card (Bichar model₂.G) * Fintype.card (Comp model₂) +
          Nat.card (Bichar model₄.G) * Fintype.card (Comp model₄) +
          Nat.card (Bichar model₂₂.G) * Fintype.card (Comp model₂₂) +
          Nat.card (Bichar model₂₄.G) * Fintype.card (Comp model₂₄) +
          Nat.card (Bichar model₂₂₂.G) * Fintype.card (Comp model₂₂₂) = 250 ∧
      Fintype.card (Sys model₁) + Fintype.card (Sys model₂) + Fintype.card (Sys model₄) +
          Fintype.card (Sys model₂₂) + Fintype.card (Sys model₂₄) +
          Fintype.card (Sys model₂₂₂) = 32768000 ∧
      Fintype.card {σ : Sys model₁ // EqualFibres model₁ σ.2.1} +
          Fintype.card {σ : Sys model₂ // EqualFibres model₂ σ.2.1} +
          Fintype.card {σ : Sys model₄ // EqualFibres model₄ σ.2.1} +
          Fintype.card {σ : Sys model₂₂ // EqualFibres model₂₂ σ.2.1} +
          Fintype.card {σ : Sys model₂₄ // EqualFibres model₂₄ σ.2.1} +
          Fintype.card {σ : Sys model₂₂₂ // EqualFibres model₂₂₂ σ.2.1} = 5242880 ∧
      Nat.card {σ : Sys model₄ // SameEntries (sysMatrix model₄ σ) orderEightComplex} = 264 ∧
      Nat.card {σ : Sys model₁ // SameEntries (sysMatrix model₁ σ) orderEightComplex} = 0 ∧
      Nat.card {σ : Sys model₂ // SameEntries (sysMatrix model₂ σ) orderEightComplex} = 0 ∧
      Nat.card {σ : Sys model₂₂ // SameEntries (sysMatrix model₂₂ σ) orderEightComplex} = 0 ∧
      Nat.card {σ : Sys model₂₄ // SameEntries (sysMatrix model₂₄ σ) orderEightComplex} = 0 ∧
      Nat.card {σ : Sys model₂₂₂ // SameEntries (sysMatrix model₂₂₂ σ) orderEightComplex} = 0 ∧
      Nat.card {σ : Sys model₄ //
        EqualFibres model₄ σ.2.1 ∧ SameEntries (sysMatrix model₄ σ) orderEightComplex} = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, natCard_sameEntries_equal_model₄⟩
  · rw [natCard_bichar_model₁, natCard_bichar_model₂, natCard_bichar_model₄,
      natCard_bichar_model₂₂, natCard_bichar_model₂₄, natCard_bichar_model₂₂₂]
  · rw [natCard_bichar_model₁, natCard_bichar_model₂, natCard_bichar_model₄,
      natCard_bichar_model₂₂, natCard_bichar_model₂₄, natCard_bichar_model₂₂₂, card_comp_model₁,
      card_comp_model₂, card_comp_model₄, card_comp_model₂₂, card_comp_model₂₄,
      card_comp_model₂₂₂]
  · rw [card_sys, card_sys, card_sys, card_sys, card_sys, card_sys, card_good_model₁,
      card_good_model₂, card_good_model₄, card_good_model₂₂, card_good_model₂₄,
      card_good_model₂₂₂, card_comp_model₁, card_comp_model₂, card_comp_model₄, card_comp_model₂₂,
      card_comp_model₂₄, card_comp_model₂₂₂]
    norm_num
  · rw [card_sys_filter, card_sys_filter, card_sys_filter, card_sys_filter, card_sys_filter,
      card_sys_filter, card_good_model₁, card_good_model₂, card_good_model₄, card_good_model₂₂,
      card_good_model₂₄, card_good_model₂₂₂, card_equal_model₁, card_equal_model₂,
      card_equal_model₄, card_equal_model₂₂, card_equal_model₂₄, card_equal_model₂₂₂]
    norm_num
  · rw [natCard_sameEntries_eq, natCard_sameEntries_model₄]
  · rw [natCard_sameEntries_eq]; exact natCard_sameEntries_model₁ (fun _ => True)
  · rw [natCard_sameEntries_eq]; exact natCard_sameEntries_model₂ (fun _ => True)
  · rw [natCard_sameEntries_eq]; exact natCard_sameEntries_model₂₂ (fun _ => True)
  · rw [natCard_sameEntries_eq, natCard_sameEntries_model₂₄]
  · rw [natCard_sameEntries_eq]; exact natCard_sameEntries_model₂₂₂ (fun _ => True)

/-- **The remark after Lemma 50.11: none of the matrices so described agrees with the matrix
of order eight** on one vertex with `k ≤ 8` loops, on `k ≤ 64` parallel edges, and on two
parallel edges with a loop at the first vertex. -/
theorem comparison_none :
    (∀ σ : Sys model₁, ¬ AgreesOnComparisonGraphs (sysMatrix model₁ σ) orderEightComplex) ∧
      (∀ σ : Sys model₂, ¬ AgreesOnComparisonGraphs (sysMatrix model₂ σ) orderEightComplex) ∧
      (∀ σ : Sys model₄, ¬ AgreesOnComparisonGraphs (sysMatrix model₄ σ) orderEightComplex) ∧
      (∀ σ : Sys model₂₂, ¬ AgreesOnComparisonGraphs (sysMatrix model₂₂ σ) orderEightComplex) ∧
      (∀ σ : Sys model₂₄, ¬ AgreesOnComparisonGraphs (sysMatrix model₂₄ σ) orderEightComplex) ∧
      ∀ σ : Sys model₂₂₂, ¬ AgreesOnComparisonGraphs (sysMatrix model₂₂₂ σ) orderEightComplex :=
  ⟨not_agreesOnComparisonGraphs_sysMatrix model₁_valid blockFibres_model₁,
    not_agreesOnComparisonGraphs_sysMatrix model₂_valid blockFibres_model₂,
    not_agreesOnComparisonGraphs_sysMatrix model₄_valid blockFibres_model₄,
    not_agreesOnComparisonGraphs_sysMatrix model₂₂_valid blockFibres_model₂₂,
    not_agreesOnComparisonGraphs_sysMatrix model₂₄_valid blockFibres_model₂₄,
    not_agreesOnComparisonGraphs_sysMatrix model₂₂₂_valid blockFibres_model₂₂₂⟩

end SymPlGH.Paper.Comparison
