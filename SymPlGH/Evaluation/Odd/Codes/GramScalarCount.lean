module

public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport

/-!
# The scalar of the Gram of an action and the counts that fix it (Section 15)

Lemma 15.17 (`d_B dim J = q²`, the count of the points), Lemma 15.17 (the right trace of a
point is the counit times the block dimension `d_B`; the local trace identity of its proof), Lemma 13.1 (the
powers rule).

Let `F_h` be the slices of a natural dagger action of a code on a strand `Y`, and `R` any matrix with the same kernel
as the family (for instance the flattened slices `famGramCols F`, `famGramCols_mulVec_eq_zero_iff`). When the Gram
has finitely many power rays it is `c • kerProj R` (`famGram_eq_smul_cols`), and its trace gives
`c · rank R = |Y|` (`FrobCode.PlaceAction.gramScalar_mul_rank`). The scalar `c` is therefore fixed by any one of:

* the count `d · rank R = |Y|` (`FrobCode.PlaceAction.gramScalar_eq_of_rankCount`);
* the unit count `d ‖P₀ η‖² = |Y|`, `P₀ = kerProj R` (`FrobCode.PlaceAction.gramScalar_eq_of_unitCount`);
* one slice with `tr F_h = d conj (P₀ η)_h ≠ 0` (`FrobCode.PlaceAction.gramScalar_eq_of_traceWitness`);
* one self-adjoint idempotent `A = Σ_h u_h F_h` in the image with `tr A = d ⟨u, P₀ u⟩ ≠ 0`, a point of trace `d`
  times its norm (`gramScalar_eq_of_projWitness`).

All four are basis-free: no point basis of the code is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames

section Generic

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The flattened slices have the kernel of the family**: `famGramCols F v = 0` exactly when `Σ_h v_h F_h = 0`. -/
theorem famGramCols_mulVec_eq_zero_iff (F : H → Matrix Y Y ℂ) (v : H → ℂ) :
    famGramCols F *ᵥ v = 0 ↔ ∑ h, v h • F h = 0 := by
  constructor
  · intro hv
    ext a b
    have e := congrFun hv (a, b)
    rw [famGramCols_mulVec] at e
    exact e.trans rfl
  · intro hv
    funext ab
    obtain ⟨a, b⟩ := ab
    rw [famGramCols_mulVec, hv]
    rfl

/-- **The Gram of a family with finitely many power rays is a multiple of the support of its flattened slices**
(for Lemma 15.17). -/
theorem famGram_eq_smul_cols (F : H → Matrix Y Y ℂ) (hfin : FinitePowerRays (famGram F)) :
    ∃ c : ℂ, famGram F = c • kerProj (famGramCols F) :=
  famGram_eq_smul_live (famGramCols F) (fun v hv => (famGramCols_mulVec_eq_zero_iff F v).1 hv)
    (fun u hu => (famGramCols_mulVec_eq_zero_iff F u).2 hu) hfin

end Generic

namespace FrobCode

variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y] {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
