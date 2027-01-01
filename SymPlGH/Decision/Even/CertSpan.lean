module

public import SymPlGH.Decision.Even.CertCode
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spanning lists of spaces of boxed flat matrices

See Section 42. The flat matrices vanishing outside an `r × c` box form a space of
dimension `r c` (`boxSub`); every subspace of it is spanned by a list of `r c` of its elements
(`exists_spanning_list`). This is how the actual spans of the interval calculation of Section 42 supply the
lists of the augmented sentence in the converse direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile

/-- **The flat matrices boxed to `r × c`.** -/
def boxSub (r c : ℕ) : Submodule ℂ FM where
  carrier := {F | Boxed r c F}
  add_mem' := by
    intro F G hF hG i j hij
    simp [hF i j hij, hG i j hij]
  zero_mem' := by intro i j _; rfl
  smul_mem' := by
    intro a F hF i j hij
    simp [hF i j hij]

/-- The flat matrix unit at `(i, j)`. -/
def funit (i j : ℕ) : FM := fun a b => if a = i ∧ b = j then 1 else 0

/-- A boxed flat matrix is the combination of the unit matrices with its entries. -/
theorem boxed_eq_sum {r c : ℕ} {F : FM} (hF : Boxed r c F) :
    F = ∑ p : Fin r × Fin c, F p.1 p.2 • funit p.1 p.2 := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, funit, mul_ite, mul_one, mul_zero]
  by_cases h : a < r ∧ b < c
  · rw [Finset.sum_eq_single (⟨⟨a, h.1⟩, ⟨b, h.2⟩⟩ : Fin r × Fin c)]
    · simp
    · intro p _ hp
      have : ¬ (a = p.1 ∧ b = p.2) := by
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
      simp [this]
    · simp
  · rw [hF a b h]
    symm
    apply Finset.sum_eq_zero
    intro p _
    have : ¬ (a = p.1 ∧ b = p.2) := by
      rintro ⟨h1, h2⟩
      exact h ⟨h1 ▸ p.1.isLt, h2 ▸ p.2.isLt⟩
    simp [this]

/-- The boxed matrices of a size lie in the span of the unit matrices of that size. -/
theorem boxSub_le_span (r c : ℕ) :
    boxSub r c ≤ Submodule.span ℂ (Set.range fun p : Fin r × Fin c => funit p.1 p.2) := by
  intro F hF
  rw [boxed_eq_sum hF]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- **A space of boxed flat matrices is spanned by a list of `r c` of its elements.** -/
theorem exists_spanning_list {r c : ℕ} (W : Submodule ℂ FM) (hW : W ≤ boxSub r c) :
    ∃ v : Fin (r * c) → FM, (∀ i, v i ∈ W) ∧ ∀ F ∈ W, ∃ a : Fin (r * c) → ℂ, F = ∑ i, a i • v i := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p : Fin r × Fin c => funit p.1 p.2)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hle := hW.trans (boxSub_le_span r c)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hle
  have hrank : Module.finrank ℂ W ≤ r * c := by
    calc Module.finrank ℂ W ≤ Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun p : Fin r × Fin c => funit p.1 p.2)) :=
          Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin r × Fin c) := finrank_range_le_card _
      _ = r * c := by simp
  let b := Module.finBasis ℂ W
  refine ⟨fun i => if h : i.val < Module.finrank ℂ W then (b ⟨i.val, h⟩ : FM) else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact (b _).2
    · exact W.zero_mem
  · intro F hF
    refine ⟨fun i => if h : i.val < Module.finrank ℂ W then b.repr ⟨F, hF⟩ ⟨i.val, h⟩ else 0, ?_⟩
    have hs := b.sum_repr ⟨F, hF⟩
    have hs' : F = ∑ j, b.repr ⟨F, hF⟩ j • (b j : FM) := by
      have := congrArg Subtype.val hs
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    refine hs'.trans ?_
    let f : ℕ → FM := fun i => if h : i < (Module.finrank ℂ W) then b.repr ⟨F, hF⟩ ⟨i, h⟩ • (b ⟨i, h⟩ : FM) else 0
    have e1 : ∀ i : Fin (r * c), ((if h : i.val < (Module.finrank ℂ W) then b.repr ⟨F, hF⟩ ⟨i.val, h⟩ else 0) •
        (if h : i.val < (Module.finrank ℂ W) then (b ⟨i.val, h⟩ : FM) else 0)) = f i.val := by
      intro i
      simp only [f]
      split_ifs <;> simp
    have e2 : ∀ j : Fin (Module.finrank ℂ W), b.repr ⟨F, hF⟩ j • (b j : FM) = f j.val := by
      intro j
      simp only [f, j.isLt, dite_true]
    beta_reduce
    rw [Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_congr rfl (fun i _ => e1 i),
      Fin.sum_univ_eq_sum_range f (Module.finrank ℂ W), Fin.sum_univ_eq_sum_range f (r * c)]
    refine Finset.sum_subset (Finset.range_subset_range.2 hrank) ?_
    intro i _ hi
    have : ¬ i < (Module.finrank ℂ W) := fun h => hi (Finset.mem_range.2 h)
    simp [f, this]

end SymPlGH.Decision.Even.Cert
