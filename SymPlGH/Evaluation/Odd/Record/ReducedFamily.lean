module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Fin.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Reduced families of vectors

Theorem 13.30 (a normalised representative for each line), Lemma 12.7
(the representatives modulo the congruence `E`).

* `ReducedFamily`: **the members of a family span distinct lines**.
* `exists_reducedSubfamily`: **every finite family of nonzero vectors has a reduced sub-family with the same lines**,
  the least member of every line. The sub-family is the family composed with an index map, so the data indexed by the
  members (words, blocks, columns) restrict to it.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The members of a family span distinct lines.** -/
def ReducedFamily {n : ℕ} (rep : Fin n → V) : Prop :=
  ∀ r r' (μ : K), rep r = μ • rep r' → r = r'

/-- **Every finite family of nonzero vectors has a reduced sub-family with the same lines** (Theorem 13.30): the least
member of every line, every member being a nonzero multiple of a member of the sub-family. -/
theorem exists_reducedSubfamily {n : ℕ} (rep : Fin n → V) (hne : ∀ r, rep r ≠ 0) :
    ∃ (n' : ℕ) (ι : Fin n' → Fin n), ReducedFamily K (rep ∘ ι) ∧
      ∀ r, ∃ (r' : Fin n') (s : K), s ≠ 0 ∧ rep r = s • rep (ι r') := by
  classical
  let par : Fin n → Fin n → Prop := fun r r' => ∃ μ : K, μ ≠ 0 ∧ rep r = μ • rep r'
  have hsymm : ∀ r r', par r r' → par r' r := by
    rintro r r' ⟨μ, hμ, e⟩
    refine ⟨μ⁻¹, inv_ne_zero hμ, ?_⟩
    rw [e, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have htrans : ∀ r r' r'', par r r' → par r' r'' → par r r'' := by
    rintro r r' r'' ⟨μ, hμ, e⟩ ⟨ν, hν, e'⟩
    exact ⟨μ * ν, mul_ne_zero hμ hν, by rw [e, e', smul_smul]⟩
  let S : Finset (Fin n) := Finset.univ.filter fun r => ∀ r', r' < r → ¬ par r r'
  let eS := S.equivFin
  refine ⟨S.card, fun i => (eS.symm i).1, ?_, fun r => ?_⟩
  · intro i j μ e
    have e' : rep (eS.symm i).1 = μ • rep (eS.symm j).1 := e
    by_cases hμ : μ = 0
    · rw [hμ, zero_smul] at e'
      exact absurd e' (hne _)
    · have hp : par (eS.symm i).1 (eS.symm j).1 := ⟨μ, hμ, e'⟩
      have hi := (Finset.mem_filter.mp (eS.symm i).2).2
      have hj := (Finset.mem_filter.mp (eS.symm j).2).2
      have heq : (eS.symm i).1 = (eS.symm j).1 := by
        rcases lt_trichotomy (eS.symm i).1 (eS.symm j).1 with h | h | h
        · exact absurd (hsymm _ _ hp) (hj _ h)
        · exact h
        · exact absurd hp (hi _ h)
      exact eS.symm.injective (Subtype.ext heq)
  · -- the least member of the line of `r`
    let Sr : Finset (Fin n) := Finset.univ.filter fun m => par r m
    have hSr : Sr.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, one_ne_zero, (one_smul _ _).symm⟩⟩
    have hpm : par r (Sr.min' hSr) := (Finset.mem_filter.mp (Sr.min'_mem hSr)).2
    have hmS : Sr.min' hSr ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r' hr' hp => ?_⟩
      have hle := Sr.min'_le r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans _ _ _ hpm hp⟩)
      exact absurd hr' (not_lt.mpr hle)
    obtain ⟨μ, hμ, e⟩ := hpm
    refine ⟨eS ⟨Sr.min' hSr, hmS⟩, μ, hμ, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact e

end SymPlGH.Evaluation.Odd.Record
