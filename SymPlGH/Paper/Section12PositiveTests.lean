module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPreservation
public import SymPlGH.Core.MalTsevCompactness

/-!
# Positive tests: the relation of equal Gram matrices is preserved on pairs

Let `Inv` be a set of tuples preserved by the Mal'tsev operation `op` of a closed family, and let
`M z` (for `z ∈ Inv`) be positive semidefinite matrices of one size whose traces `tr (M z * M z')`
have one nonzero value. By the positive test, `tr (M z * M z') ≠ 0` exactly when `M z` and `M z'`
are nonzero and equal. If this trace vanishes exactly where `G (ρ z z')` does, for `G` zero or a
nonzero multiple of a member of the family and a map `ρ` on pairs that commutes with `op` place by
place, then

* the relation on pairs "`M z` and `M z'` are nonzero and equal" is preserved by `op` applied
  place by place to pairs (`positiveTest_pair_preserved`), and
* for every `z₀ ∈ Inv` with `M z₀ ≠ 0` the set `{z ∈ Inv : M z = M z₀}` is preserved
  (`positiveTest_class_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PositiveTests

open Matrix
open SymPlGH.Problem.CaiChen SymPlGH.Statement SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue positiveTest_iff)

variable {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P)
  {op : Fin d → Fin d → Fin d → Fin d} {n m : ℕ} {ι : Type} [Fintype ι]

/-- On a set of tuples with Gram matrices whose traces have one nonzero value, the trace of a
product is nonzero exactly when the two matrices are nonzero and equal. -/
theorem trace_ne_zero_iff_nonzero_eq (Inv : (Fin n → Fin d) → Prop)
    (M : (Fin n → Fin d) → Matrix ι ι ℂ) (pos : ∀ z, Inv z → IsGram (M z))
    (R1 : OneNonzeroValue fun (z w : {z // Inv z}) => (M z.1 * M w.1).trace)
    {z z' : Fin n → Fin d} (hz : Inv z) (hz' : Inv z') :
    (M z * M z').trace ≠ 0 ↔ M z ≠ 0 ∧ M z = M z' := by
  constructor
  · intro h
    have nz : M z ≠ 0 := fun e => h (by rw [e, Matrix.zero_mul, Matrix.trace_zero])
    have nz' : M z' ≠ 0 := fun e => h (by rw [e, Matrix.mul_zero, Matrix.trace_zero])
    exact ⟨nz, (positiveTest_iff (M := fun a : {z // Inv z} => M a.1) (fun a => pos a.1 a.2) R1
      (z := ⟨z, hz⟩) (w := ⟨z', hz'⟩) nz nz').mp h⟩
  · rintro ⟨nz, e⟩
    have nz' : M z' ≠ 0 := e ▸ nz
    exact (positiveTest_iff (M := fun a : {z // Inv z} => M a.1) (fun a => pos a.1 a.2) R1
      (z := ⟨z, hz⟩) (w := ⟨z', hz'⟩) nz nz').mpr e

/-- **Positive tests, the relation on pairs.** Under the hypotheses of the positive test with a
member `G` of the family (or zero) read through a map `ρ` on pairs of tuples that commutes with the
operation place by place, the relation "`M z` and `M z'` are nonzero and equal" on pairs of tuples
of the preserved set `Inv` is preserved by the operation applied place by place to pairs. -/
theorem positiveTest_pair_preserved
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m →
      PreservesRelation op (fun a => f a ≠ 0))
    (Inv : (Fin n → Fin d) → Prop) (hInv : PreservesRelation op Inv)
    (M : (Fin n → Fin d) → Matrix ι ι ℂ) (pos : ∀ z, Inv z → IsGram (M z))
    (R1 : OneNonzeroValue fun (z w : {z // Inv z}) => (M z.1 * M w.1).trace)
    {G : (Fin m → Fin d) → P.K} (hG : G = 0 ∨ G ∈ family.scaled.functions m)
    (ρ : (Fin n → Fin d) → (Fin n → Fin d) → Fin m → Fin d)
    (hρ : ∀ w₁ w₂ w₃ w₁' w₂' w₃', Inv w₁ → Inv w₂ → Inv w₃ → Inv w₁' → Inv w₂' → Inv w₃' →
      ρ (combineTuple op w₁ w₂ w₃) (combineTuple op w₁' w₂' w₃') =
        combineTuple op (ρ w₁ w₁') (ρ w₂ w₂') (ρ w₃ w₃'))
    (hkern : ∀ z z', Inv z → Inv z' → ((M z * M z').trace ≠ 0 ↔ G (ρ z z') ≠ 0))
    {z₁ z₂ z₃ z₁' z₂' z₃' : Fin n → Fin d}
    (h₁ : Inv z₁ ∧ Inv z₁' ∧ M z₁ ≠ 0 ∧ M z₁ = M z₁')
    (h₂ : Inv z₂ ∧ Inv z₂' ∧ M z₂ ≠ 0 ∧ M z₂ = M z₂')
    (h₃ : Inv z₃ ∧ Inv z₃' ∧ M z₃ ≠ 0 ∧ M z₃ = M z₃') :
    Inv (combineTuple op z₁ z₂ z₃) ∧ Inv (combineTuple op z₁' z₂' z₃') ∧
      M (combineTuple op z₁ z₂ z₃) ≠ 0 ∧
      M (combineTuple op z₁ z₂ z₃) = M (combineTuple op z₁' z₂' z₃') := by
  have support := preserves_support_of_member family hfam hG
  obtain ⟨a₁, a₁', r₁⟩ := h₁
  obtain ⟨a₂, a₂', r₂⟩ := h₂
  obtain ⟨a₃, a₃', r₃⟩ := h₃
  have g (z z' : Fin n → Fin d) (hz : Inv z) (hz' : Inv z') (r : M z ≠ 0 ∧ M z = M z') :
      G (ρ z z') ≠ 0 :=
    (hkern z z' hz hz').mp ((trace_ne_zero_iff_nonzero_eq Inv M pos R1 hz hz').mpr r)
  have c := hInv _ _ _ a₁ a₂ a₃
  have c' := hInv _ _ _ a₁' a₂' a₃'
  have hc : G (ρ (combineTuple op z₁ z₂ z₃) (combineTuple op z₁' z₂' z₃')) ≠ 0 := by
    rw [hρ _ _ _ _ _ _ a₁ a₂ a₃ a₁' a₂' a₃']
    exact support _ _ _ (g _ _ a₁ a₁' r₁) (g _ _ a₂ a₂' r₂) (g _ _ a₃ a₃' r₃)
  exact ⟨c, c', (trace_ne_zero_iff_nonzero_eq Inv M pos R1 c c').mp ((hkern _ _ c c').mpr hc)⟩

/-- **Positive tests, the class of a fixed tuple.** Under the same hypotheses, with a Mal'tsev
operation, for every `z₀ ∈ Inv` with `M z₀ ≠ 0` the set of the tuples `z ∈ Inv` with
`M z = M z₀` is preserved. -/
theorem positiveTest_class_preserved
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m →
      PreservesRelation op (fun a => f a ≠ 0))
    (malTsev : IsMalTsev op)
    (Inv : (Fin n → Fin d) → Prop) (hInv : PreservesRelation op Inv)
    (M : (Fin n → Fin d) → Matrix ι ι ℂ) (pos : ∀ z, Inv z → IsGram (M z))
    (R1 : OneNonzeroValue fun (z w : {z // Inv z}) => (M z.1 * M w.1).trace)
    {G : (Fin m → Fin d) → P.K} (hG : G = 0 ∨ G ∈ family.scaled.functions m)
    (ρ : (Fin n → Fin d) → (Fin n → Fin d) → Fin m → Fin d)
    (hρ : ∀ w₁ w₂ w₃ w₁' w₂' w₃', Inv w₁ → Inv w₂ → Inv w₃ → Inv w₁' → Inv w₂' → Inv w₃' →
      ρ (combineTuple op w₁ w₂ w₃) (combineTuple op w₁' w₂' w₃') =
        combineTuple op (ρ w₁ w₁') (ρ w₂ w₂') (ρ w₃ w₃'))
    (hkern : ∀ z z', Inv z → Inv z' → ((M z * M z').trace ≠ 0 ↔ G (ρ z z') ≠ 0))
    {z₀ : Fin n → Fin d} (h₀ : Inv z₀) (nz₀ : M z₀ ≠ 0) :
    PreservesRelation op (fun z => Inv z ∧ M z = M z₀) := by
  rintro z₁ z₂ z₃ ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ ⟨a₃, e₃⟩
  have fixed : combineTuple op z₀ z₀ z₀ = z₀ := by
    funext i
    exact malTsev.1 (z₀ i) (z₀ i)
  have pair := positiveTest_pair_preserved family hfam Inv hInv M pos R1 hG ρ hρ hkern
    (z₁' := z₀) (z₂' := z₀) (z₃' := z₀)
    ⟨a₁, h₀, e₁ ▸ nz₀, e₁⟩ ⟨a₂, h₀, e₂ ▸ nz₀, e₂⟩ ⟨a₃, h₀, e₃ ▸ nz₀, e₃⟩
  rw [fixed] at pair
  exact ⟨pair.1, pair.2.2.2⟩

end SymPlGH.Paper.PositiveTests
