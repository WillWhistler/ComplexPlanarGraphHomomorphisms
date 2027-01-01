module

public import SymPlGH.Paper.SplitCoordinates
public import SymPlGH.Hardness.Ordinary.Channel.FactorModel
public import SymPlGH.Hardness.Ordinary.Channel.TopLevel

/-!
# The two matrices of a split have entries that are roots of unity

In Section 33 of the paper a symmetric Hadamard matrix has entries that are
roots of unity. For the Hadamard factor this is part of the standing
hypotheses of Section 30.1: all entries of the factor are roots of unity of the
full period. In the library the factor is the core of an ordinary lift, whose
field `core_torsion` says the same.

* `SplitData.U_entries_rootOfUnity`, `SplitData.V_entries_rootOfUnity`: if every
  entry of the matrix of a level is a root of unity, so is every entry of the
  two matrices of a split. Their entries are entries of the matrix times signs.
* `topLevel_entries_rootOfUnity`: the matrix of the top level, the core of the
  ordinary lift, has entries that are roots of unity.
* `Factor.level_entries_rootOfUnity`: this passes to the level of every tensor
  factor of a level. The splits of the hardness proof are taken at exactly
  these levels: the levels of the factors of the top level.
* `exists_splitData_parts_rootOfUnity`: Lemma 33.6 with the step after it,
  with "symmetric Hadamard matrix" in the full sense of Section 33: entries
  roots of unity, unimodular, rows orthogonal, symmetric.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Paper.SplitParts

open Matrix SymPlGH.TwoSorted SymPlGH.Core SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix Classical

/-- Every entry of the matrix is a root of unity. -/
def EntriesRootOfUnity {κ : Type*} (M : Matrix κ κ ℂ) : Prop :=
  ∀ a b, ∃ n : ℕ, 0 < n ∧ M a b ^ n = 1

/-- If `h = a b u` with `a² = b² = 1` and `h` is a root of unity, so is `u`. -/
theorem rootOfUnity_of_eq_signs_mul {a b h u : ℂ} (ha : a * a = 1) (hb : b * b = 1)
    (hh : ∃ n : ℕ, 0 < n ∧ h ^ n = 1) (e : h = a * b * u) : ∃ n : ℕ, 0 < n ∧ u ^ n = 1 := by
  obtain ⟨n, hn, hpow⟩ := hh
  have hu2 : u ^ 2 = h ^ 2 := by
    rw [e]
    linear_combination (-(u ^ 2) * (b * b)) * ha - u ^ 2 * hb
  refine ⟨2 * n, by omega, ?_⟩
  rw [pow_mul, hu2, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Lv : ChannelLevel ι}

namespace SplitData

variable (S : SplitData Lv)

/-- **The entries of the first matrix of a split are roots of unity** when
those of the matrix of the level are. -/
theorem U_entries_rootOfUnity (hroot : EntriesRootOfUnity Lv.H) : EntriesRootOfUnity S.U := by
  intro p p'
  obtain ⟨x⟩ := nonempty_β S p
  have e := formula_symm S p p' x x
  rw [S.V_diag, mul_one] at e
  exact rootOfUnity_of_eq_signs_mul (S.g_sq _) (S.g_sq _) (hroot _ _) e

/-- **The entries of the second matrix of a split are roots of unity** when
those of the matrix of the level are. -/
theorem V_entries_rootOfUnity (hroot : EntriesRootOfUnity Lv.H) : EntriesRootOfUnity S.V :=
  U_entries_rootOfUnity (swap S) hroot

end SplitData

/-- **The coordinates and the two matrices**, in the full sense of Section 33
(Lemma 33.6 with the step after it): if moreover every entry of the matrix of
the level is a root of unity, the split of `exists_splitData_parts` has two
symmetric Hadamard matrices whose entries are roots of unity. -/
theorem exists_splitData_parts_rootOfUnity (Lv : ChannelLevel ι) (hroot : EntriesRootOfUnity Lv.H)
    {F : Setoid ι} {f e : ℕ}
    (wF : ClassAverageWidth F f) (wD : ClassAverageWidth (hadamardColumnDual Lv.H Lv.hadamard F) e)
    (avF : Lv.Av (indicator F)) (avD : Lv.Av (indicator (hadamardColumnDual Lv.H Lv.hadamard F)))
    (size : f * e = Fintype.card ι)
    (dd : hadamardColumnDual Lv.H Lv.hadamard (hadamardColumnDual Lv.H Lv.hadamard F) = F)
    (meet : F ⊓ hadamardColumnDual Lv.H Lv.hadamard F = ⊥) (two_f : 2 ≤ f) (two_e : 2 ≤ e)
    (base : ι) :
    ∃ S : SplitData Lv,
      (∀ y y', (S.φ y).1 = (S.φ y').1 ↔ F.r y y') ∧
      (∀ y y', (S.φ y).2 = (S.φ y').2 ↔ (hadamardColumnDual Lv.H Lv.hadamard F).r y y') ∧
      S.U.IsHadamard ∧ (∀ p p', S.U p p' = S.U p' p) ∧ EntriesRootOfUnity S.U ∧
      S.V.IsHadamard ∧ (∀ x x', S.V x x' = S.V x' x) ∧ EntriesRootOfUnity S.V ∧
      Fintype.card S.α = e ∧ Fintype.card S.β = f := by
  obtain ⟨S, h1, h2, hU, sU, hV, sV, cα, cβ⟩ :=
    exists_splitData_parts Lv wF wD avF avD size dd meet two_f two_e base
  exact ⟨S, h1, h2, hU, sU, SplitData.U_entries_rootOfUnity S hroot, hV, sV,
    SplitData.V_entries_rootOfUnity S hroot, cα, cβ⟩

/-- **The matrix of the top level** (the core of the ordinary lift) has entries
that are roots of unity: the standing hypothesis of Section 30.1. -/
theorem topLevel_entries_rootOfUnity {q : ℕ} {P : SymPlGH.GHStatement.Presentation q}
    (L : SymPlGH.Hardness.Ordinary.OrdLift P) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ SymPlGH.GHStatement.IsTuringHard P)
    (crossed : SymPlGH.Hardness.Ordinary.Chart.CrossedTestsStatement) :
    EntriesRootOfUnity (topLevel L hdiag nh crossed).H :=
  fun a b => L.core_torsion a b

/-- **The level of a tensor factor** inherits entries that are roots of unity
from the level it is a factor of. -/
theorem Factor.level_entries_rootOfUnity {Top : ChannelLevel ι} {α : Type} [Fintype α]
    [DecidableEq α] [Nonempty α] (F : Factor Top α) (hroot : EntriesRootOfUnity Top.H) :
    EntriesRootOfUnity F.level_core.H := by
  intro p p'
  obtain ⟨w⟩ := F.nW
  have e := F.form.formula (F.form.φ.symm (p, w)) (F.form.φ.symm (p', w))
  simp only [Equiv.apply_symm_apply, F.W_diag, mul_one] at e
  exact rootOfUnity_of_eq_signs_mul (F.form.g_sq _) (F.form.g_sq _) (hroot _ _) e

end SymPlGH.Paper.SplitParts
