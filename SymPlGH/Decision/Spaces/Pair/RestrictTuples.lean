module

public import SymPlGH.Decision.Spaces.Pair.ColumnBound

/-!
# Line tuples from full keys

See Lemma 42.3 and Theorem 44.4. The count is taken on the full reference and keeps only the
restriction of each key: for each line, a support index and one full transport per detector determine the
restricted key of every nonzero expression (`lineTuples_of_fullKeys`; at passages through the words of the table,
`WordPassages.lineTuples_of_fullKeys`). Each line keeps a spare key for zero,
corresponding to the empty subset of the primitive projections (`liveSupport_card_lt`), so no lift of a
vanishing expression is required.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v w z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] {d : MonoidalDagger C}
  {Ξ : Type} (Xs : Ξ → DetectorPassage d) (T : LineData C)

namespace WordPassages

variable {T' : LineData C} {Xs : Ξ → WordPassages d T'}

/-- **A support index and one full transport per passage determine the restricted key**, at passages through the words
of the table; only the nonzero outputs need such a description, and the support bound is strict since the support
index excludes the empty subset. -/
theorem lineTuples_of_fullKeys [Fintype Ξ] [Fintype T'.Gl] {a k j B : ℕ}
    (ha : Fintype.card T'.Gl ≤ a) (hj : Fintype.card Ξ ≤ j) (hB : 1 ≤ B)
    (P : T'.Gl → Type w) [∀ g, Fintype (P g)]
    (U : ∀ g, P g → Ξ → Type z) [∀ g p x, Fintype (U g p x)]
    (supportBound : ∀ g, Fintype.card (P g) < 2 ^ k)
    (tupleBound : ∀ g p x, Fintype.card (U g p x) ≤ B)
    (support : ∀ g, P g → (T'.Lo g ⟶ T'.Lo g))
    (restrict : ∀ g p x, U g p x → ((Xs x).obj ⊗ T'.Lo g ⟶ T'.Lo g ⊗ (Xs x).obj))
    (lift : ∀ (g : T'.Gl) (e : LineExpr T' g), e.ev ≠ 0 →
      ∃ (p : P g) (b : ℂ), e.ev ≫ d.adjoint e.ev = b • support g p ∧ support g p ≫ e.ev = e.ev ∧
        ∀ x, ∃ u : U g p x, restrict g p x u = b⁻¹ • (Xs x).lineTuple e.ev) :
    LineTuples Xs (a * 2 ^ k * B ^ j) := by
  classical
  let Codes := Σ g : T'.Gl, Option (Σ p : P g, ∀ x, U g p x)
  let read : Codes → (Σ g : T'.Gl, (T'.Lo g ⟶ T'.Lo g) ×
      ∀ x, (Xs x).obj ⊗ T'.Lo g ⟶ T'.Lo g ⊗ (Xs x).obj)
    | ⟨g, none⟩ => ⟨g, 0, fun _ => 0⟩
    | ⟨g, some ⟨p, t⟩⟩ => ⟨g, support g p, fun x => restrict g p x (t x)⟩
  have card (g : T'.Gl) : Fintype.card (Option (Σ p : P g, ∀ x, U g p x)) ≤ 2 ^ k * B ^ j := by
    rw [Fintype.card_option, Fintype.card_sigma]
    have per (p : P g) : Fintype.card (∀ x, U g p x) ≤ B ^ j := by
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _x : Ξ, B := Finset.prod_le_prod fun x _ => tupleBound g p x
        _ = B ^ Fintype.card Ξ := by simp
        _ ≤ _ := Nat.pow_le_pow_right hB hj
    calc
      _ ≤ (∑ _p : P g, B ^ j) + B ^ j :=
        Nat.add_le_add (Finset.sum_le_sum fun p _ => per p) (Nat.one_le_pow _ _ hB)
      _ = (Fintype.card (P g) + 1) * B ^ j := by simp [add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (supportBound g)
  refine ⟨(Finset.univ : Finset Codes).toList.map read, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ]
    unfold Codes
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _g : T'.Gl, 2 ^ k * B ^ j := Finset.sum_le_sum fun g _ => card g
      _ = Fintype.card T'.Gl * (2 ^ k * B ^ j) := by simp
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ ha
  · intro g e c h hgram hfix _ hc
    apply List.mem_map.mpr
    by_cases he : e.ev = 0
    · have hz : h = 0 := by
        have heq : c • h = 0 := by rw [← hgram, he]; simp
        exact (smul_eq_zero.mp heq).resolve_left hc
      refine ⟨⟨g, none⟩, by simp, ?_⟩
      simp [read, lineKey, he, hz, WordPassages.lineTuple, passTuple]
    · obtain ⟨p, b, hb, hpfix, hu⟩ := lift g e he
      have hscale : c • h = b • support g p := hgram.symm.trans hb
      have hsc := congrArg (fun f => f ≫ e.ev) hscale
      simp only [Linear.smul_comp, hfix, hpfix] at hsc
      have hbc : b = c := (smul_left_injective ℂ he hsc).symm
      subst b
      have hp : support g p = h := smul_right_injective _ hc hscale.symm
      choose t ht using hu
      exact ⟨⟨g, some ⟨p, t⟩⟩, by simp, by simp only [read, lineKey, hp, ht]⟩

end WordPassages

/-- **A support index and one full transport per detector determine the restricted key**; only the nonzero outputs
need such a description, and the support bound is strict since the support index excludes the empty subset. -/
theorem lineTuples_of_fullKeys [Fintype Ξ] [Fintype T.Gl] {a k j B : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j) (hB : 1 ≤ B)
    (P : T.Gl → Type w) [∀ g, Fintype (P g)]
    (U : ∀ g, P g → Ξ → Type z) [∀ g p x, Fintype (U g p x)]
    (supportBound : ∀ g, Fintype.card (P g) < 2 ^ k)
    (tupleBound : ∀ g p x, Fintype.card (U g p x) ≤ B)
    (support : ∀ g, P g → (T.Lo g ⟶ T.Lo g))
    (restrict : ∀ g p x, U g p x → ((Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj))
    (lift : ∀ (g : T.Gl) (e : LineExpr T g), e.ev ≠ 0 →
      ∃ (p : P g) (b : ℂ), e.ev ≫ d.adjoint e.ev = b • support g p ∧ support g p ≫ e.ev = e.ev ∧
        ∀ x, ∃ u : U g p x, restrict g p x u = b⁻¹ • (Xs x).lineTuple e.ev) :
    LineTuples Xs T (a * 2 ^ k * B ^ j) :=
  WordPassages.lineTuples_of_fullKeys (Xs := fun x => (Xs x).atWords T) ha hj hB P U supportBound tupleBound support
    restrict lift

end SymPlGH.Decision.Spaces.Pair
