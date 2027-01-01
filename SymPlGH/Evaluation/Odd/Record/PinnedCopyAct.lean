module

public import SymPlGH.Evaluation.Odd.Record.StateActPinned

/-!
# The action of a copy with pinned columns through a pinned map (Lemma 15.17)

Lemma 15.17 (the realization is pinned at the images of the old pins), Lemma 15.17 (the copy
`√d_B Σ (m^* η)(h, h') F(col h') ∘ r(γ(e_h))`).

* `RecordDatum.mul_stateExt_pinned`: for `U(G) = Σ_t F_t ⊗ P_t` and a column `C = Σ_t F_t ⊗ C_t` with orthogonal
  idempotent factors, `U(G) (C ⊗ 1) = Σ_t F_t ⊗ P_t (C_t ⊗ 1)`;
* `RecordDatum.unitValC_stateActO_pinnedCopy`: **for a state in copy form `U(c) = Σ_j C_j (B_j ⊗ 1)` with pinned
  columns `C_j = Σ_t F_t ⊗ C_(j t)`, `U(G ∘ (c ⊗ 1)) = Σ_(j, t) (F_t B_j) ⊗ P_t (C_(j t) ⊗ 1)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A pinned map after a pinned column beside the identity** is pinned with the product blocks. -/
theorem mul_stateExt_pinned {H x : List (Fin R.letters)} {T : Type} [Fintype T] [DecidableEq T]
    (F : T → Matrix R.Reg R.Reg ℂ) (horth : ∀ s t, F s * F t = if s = t then F s else 0)
    (P : T → Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim (H ++ x)) ℂ)
    (G : Matrix (R.Reg × WordIdx R.letterDim x) (R.Reg × WordIdx R.letterDim (H ++ x)) ℂ)
    (hGp : G = ∑ t, F t ⊗ₖ P t)
    (Cc : T → Matrix (WordIdx R.letterDim H) (WordIdx R.letterDim []) ℂ) :
    G * R.stateExt x (∑ t, F t ⊗ₖ Cc t) = ∑ t, F t ⊗ₖ (P t * colExt x (Cc t)) := by
  rw [hGp, stateExt_sum, Finset.sum_congr rfl fun t _ => stateExt_kron x (F t) (Cc t), Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, horth]
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (fun h => absurd (Finset.mem_univ s) h)]
  simp

/-- **The action of a copy with pinned columns through a pinned map** (Lemma 15.17). -/
theorem unitValC_stateActO_pinnedCopy {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (H ++ x) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) {T : Type} [Fintype T] [DecidableEq T]
    (F : T → Matrix R.Reg R.Reg ℂ) (horth : ∀ s t, F s * F t = if s = t then F s else 0)
    (P : T → Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim (H ++ x)) ℂ)
    (hGp : R.unitValC laws G = ∑ t, F t ⊗ₖ P t) {ι : Type} [Fintype ι]
    (Bc : ι → Matrix R.Reg R.Reg ℂ) (Cc : ι → T → Matrix (WordIdx R.letterDim H) (WordIdx R.letterDim []) ℂ)
    (hcf : R.unitValC laws c =
      ∑ j, (∑ t, F t ⊗ₖ Cc j t) * (Bc j ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) ℂ))) :
    R.unitValC laws (stateActO laws c G) =
      ∑ jl : (Σ _ : ι, T), (F jl.2 * Bc jl.1) ⊗ₖ (P jl.2 * colExt x (Cc jl.1 jl.2)) :=
  unitValC_stateActO_of_copyForm hc hG (fun j => ∑ t, F t ⊗ₖ Cc j t) Bc hcf (fun _ t => F t)
    (fun j t => P t * colExt x (Cc j t))
    (fun j => mul_stateExt_pinned F horth P _ hGp (Cc j))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
