module

public import SymPlGH.Hardness.Ordinary.ResidualAmplify
public import SymPlGH.Hardness.Ordinary.ResidualUnary

/-!
# No real binary of the residual calculus is a pump (Section 36)

Section 36 and the conclusion of 3.8:
`ResidualNoPump C ι`, the hypothesis `noPump` of the residual finite type
(`residualCalculus_finiteRays`).

Let `Q` be a real, nonnegative, positive semidefinite binary of `Σ`.

1. Its nonzero diagonal entries are one number `δ` (Lemma 31.1 on the lift,
   `ApproxEven.diag_eq`).
2. On every outer block its nonzero entries are `δ` (Lemma 36.3,
   `residual_amplify`).
3. The `O`-averages `M₁(i, j) = Σ_{p,r} Q((i,p),(j,r))` and `M₂` of `Q ∘ Q`
   have one support and diagonals `M₂(i,i) = δ M₁(i,i)`; the crossed test on
   the `O`-code (`OCodeCrossedTest`, Lemma 31.2 with the literal
   `O`-crossing of Section 34) makes both rank one on their support, so
   `M₂ = δ M₁`, and `Σ Q (δ - Q) = 0` forces every entry to be `0` or `δ`.
4. Then `Q / δ` is a direct sum of blocks of ones on its nonzero rows; the
   block sizes are the diagonal of `Q²` over `δ²`, one number by Lemma 31.1 on
   the lift of `Q²`, so `Q² = s Q` and `Q` is not a pump (`isPump_iff`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH Filter Topology
open scoped BigOperators Matrix ComplexConjugate
open NoPump

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The `O`-average of an `F`-label binary: `M(i, j) = Σ_{p,r} Q((i,p),(j,r))`
(the binary `s L^* Q L` on the outer code). -/
def outerAvg (C : SeparatedChart P L X) (Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ) :
    Matrix (Fin C.h) (Fin C.h) ℝ :=
  fun i j => ∑ p, ∑ r, Q (i, p) (j, r)

/-- A colour over an `F`-label. -/
def fRep (C : SeparatedChart P L X) (z : Fin C.h × Fin C.s) : Fin L.order :=
  C.label.symm (z.1, z.2, 0, ⟨0, by have := C.two_le_h; omega⟩)

/-- The `F`-class of the representative of an `F`-class is that class. -/
theorem fClass_fRep (C : SeparatedChart P L X) (z : Fin C.h × Fin C.s) : fClass C (fRep C z) = z := by
  simp [fRep, fClass]

/-- **(Lemma 31.1) for binaries of `Σ`**: their positive diagonal entries are equal. -/
theorem residual_diag_eq (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ)
    {f : List (Fin C.h × Fin C.s) → ℂ} (hf : f ∈ (residualCalculus C ι).mem 2)
    {Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ} (hQ : ∀ x y, f [x, y] = (Q x y : ℂ))
    {α β : Fin C.h × Fin C.s} (hα : 0 < Q α α) (hβ : 0 < Q β β) : Q α α = Q β β := by
  have hlift := residualCalculus_lift C ι (approxEven_fIndicator nh hX C) hf
  have e : ∀ z : Fin C.h × Fin C.s, (fun u : Fin 2 → Fin L.order =>
      f (List.ofFn fun j => fClass C (u j))) ![fRep C z, fRep C z] = (Q z z : ℂ) := by
    intro z
    simp [List.ofFn_succ, fClass_fRep, hQ]
  exact ApproxEven.diag_eq nh hlift (e α) (e β) hα hβ

end SymPlGH.Hardness.Ordinary
