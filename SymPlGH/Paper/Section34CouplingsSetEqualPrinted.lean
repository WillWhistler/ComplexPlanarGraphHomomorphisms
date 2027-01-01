module

public import SymPlGH.Paper.CouplingsSetEqual
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed

/-!
# All couplings set equal, with the hypotheses of the print (Lemma 34.7)

Let `ϱ₁ > ⋯ > ϱ_r` be the different numbers among the couplings of all the components of a
nonnegative endpoint `E` of `Y` (`couplingValues`, `coupling`). For `τ ∈ ℂ^r` the matrix
`Y^[τ]` (`bracketKernel`) is, on each component, `⊗_ι S(τ_{i(b, ι)}) ⊗ 1_h / h` with
`S(τ) = ½ [[1 + τ, 1 − τ], [1 − τ, 1 + τ]]`, and zero between components.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.CouplingsSetEqual

open SymPlGH SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix
open Classical

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}

/-- The different numbers among the couplings of all the components. -/
def couplingValues (E : NonnegEndpoint X) : Finset ℝ :=
  Finset.univ.image fun p : n × Fin E.e => E.ρ p.1 p.2

/-- `ϱ₁ > ⋯ > ϱ_r`: the different couplings in decreasing order. -/
def coupling (E : NonnegEndpoint X) (i : Fin (couplingValues E).card) : ℝ :=
  (couplingValues E).orderEmbOfFin rfl (Fin.rev i)

/-- The index `i` with `ϱ_i = x`, for a coupling `x`. -/
def couplingIndex (E : NonnegEndpoint X) {x : ℝ} (hx : x ∈ couplingValues E) :
    Fin (couplingValues E).card :=
  Fin.rev (((couplingValues E).orderIsoOfFin rfl).symm ⟨x, hx⟩)

theorem coupling_couplingIndex (E : NonnegEndpoint X) {x : ℝ} (hx : x ∈ couplingValues E) :
    coupling E (couplingIndex E hx) = x := by
  simp only [coupling, couplingIndex, Fin.rev_rev]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem coupling_strictAnti (E : NonnegEndpoint X) : StrictAnti (coupling E) := by
  intro i j hij
  simp only [coupling]
  exact ((couplingValues E).orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)

theorem mem_couplingValues (E : NonnegEndpoint X) (u : n) (l : Fin E.e) :
    E.ρ u l ∈ couplingValues E :=
  Finset.mem_image.mpr ⟨(u, l), Finset.mem_univ _, rfl⟩

/-- **The matrix `Y^[τ]`** for `τ ∈ ℂ^r`, one parameter for each of the different couplings:
the coupling `ϱ_i` is replaced by `τ_i`. -/
def bracketKernel (E : NonnegEndpoint X) (τ : Fin (couplingValues E).card → ℂ) : Matrix n n ℂ :=
  couplingKernel E fun x => if hx : x ∈ couplingValues E then τ (couplingIndex E hx) else 0

end Matrices

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Lemma 34.7 (couplings set equal).** Suppose that the problem is not `#P`-hard (with unit
diagonal), and let `Y` be an even gadget value that is real, has nonnegative entries, is positive
semidefinite and has no zero row. Then `Y` has a nonnegative endpoint (its components, couplings
and bijections), and for every such endpoint the matrix `Y^[τ]` is insertable for every `τ ∈ ℂ^r`
with algebraic coordinates, and `Y^(z)` is insertable for every algebraic number `z` (in
particular for every algebraic `z ≠ −1`). -/
theorem lemma_34_7 (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) :
    Nonempty (NonnegEndpoint X) ∧ ∀ E : NonnegEndpoint X,
      (∀ τ : Fin (couplingValues E).card → ℂ, (∀ i, IsAlgebraic ℚ (τ i)) →
        Insertable L (bracketKernel E τ)) ∧
      (∀ z : ℂ, IsAlgebraic ℚ z → Insertable L (isoKernel E z)) := by
  refine ⟨nonnegEndpoint_of_classActual actual_nonnegative_class_theorem hdiag nh hX nn psd full,
    fun E => ⟨fun τ hτ => ?_, fun z hz => insertable_isoKernel nh hX nn E z hz⟩⟩
  refine insertable_couplingKernel nh hX nn E _ fun u l => ?_
  simp only [mem_couplingValues E u l, ↓reduceDIte]
  exact hτ _

end SymPlGH.Paper.CouplingsSetEqual
