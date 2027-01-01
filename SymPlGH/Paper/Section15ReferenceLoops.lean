module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut

/-!
# The reference acts on the host by vacuum loops

Let `Hs` be a graded host of the balanced word category over a reference `K`, with a loop projection `Λ`.
For `x ∈ K` the left action `l(x)` of `x` on the flat host is the left multiplication by the vector
`l(x) η`. This vector has grade zero and is fixed by `Λ`, because the grade projections and `Λ` are
bimodule maps that fix the unit. So:

* `left_mem_hostLoopAlgebra`, `left_mem_hostVacuum`: **`l(x)` is a loop of grade zero**: it lies in the
  loop algebra of the host and in the vacuum of the matching cut of the host;
* `left_comm_of_vacuumLoops_central`: **if the vacuum loops commute with the vacuum, the left actions of
  the reference commute**: `l(x) l(y) = l(y) l(x)` for all `x`, `y ∈ K`.

So literal centrality of the vacuum loops in the vacuum holds only if the reference acts commutatively
on the host. For a reference with a matrix block of order at least two that acts faithfully on the host,
the vacuum loops are not literally central in the vacuum. The centrality of the paper is the centrality
in the sense of the passage.

* `FineCut.left_comm_of_vacuumLoops_central`: the same at a component of the fine opening, whose reference
  is the corner of the regular algebra at the component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine

section Host

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {Hs : GradedHost (BalObj.monoidalDagger Aw) Γ} (Lp : Hs.LoopProj) (laws : Hs.FrobeniusLaws)
  (hstd : Hs.FlatStandard)

/-- **The left action of an element of the reference is a loop of the host**: it is the left
multiplication by `l(x) η`, which the loop projection fixes. -/
theorem left_mem_hostLoopAlgebra (x : K) : Hs.H.bo.bim.left x ∈ hostLoopAlgebra Lp laws hstd := by
  refine (mem_hostLoopAlgebra Lp laws hstd _).mpr ⟨Hs.H.bo.bim.left x * hostFlatUnit Hs, ?_,
    hostFlat_mulLeft Hs laws x⟩
  have hc : mat (BalObj.hom Lp.Λ) * Hs.H.bo.bim.left x = Hs.H.bo.bim.left x * mat (BalObj.hom Lp.Λ) :=
    (BalObj.hom Lp.Λ).left_comm x
  change mat (BalObj.hom Lp.Λ) * (Hs.H.bo.bim.left x * hostFlatUnit Hs) = _
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  exact congrArg (Hs.H.bo.bim.left x * ·) (hostFlat_loop_unit Lp)

/-- **The left action of an element of the reference lies in the vacuum** of the matching cut of the
host: `l(x) η` has grade zero. -/
theorem left_mem_hostVacuum (x : K) : Hs.H.bo.bim.left x ∈ (hostMatchingCut Hs laws hstd).part 0 := by
  refine (hostFlatGraded Hs laws hstd).mem_part.mpr ⟨Hs.H.bo.bim.left x * hostFlatUnit Hs, ?_,
    hostFlat_mulLeft Hs laws x⟩
  have hc : mat (BalObj.hom (Hs.proj 0)) * Hs.H.bo.bim.left x =
      Hs.H.bo.bim.left x * mat (BalObj.hom (Hs.proj 0)) := (BalObj.hom (Hs.proj 0)).left_comm x
  change hostFlatProj Hs 0 * (Hs.H.bo.bim.left x * hostFlatUnit Hs) = _
  unfold hostFlatProj
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  exact congrArg (Hs.H.bo.bim.left x * ·) (hostFlat_unit_zero Hs)

/-- **If the vacuum loops of the host commute with the vacuum, the reference acts commutatively on the
host**: `l(x) l(y) = l(y) l(x)`. -/
theorem left_comm_of_vacuumLoops_central
    (hcent : ∀ z ∈ hostLoopAlgebra Lp laws hstd, z ∈ (hostMatchingCut Hs laws hstd).part 0 →
      (hostMatchingCut Hs laws hstd).Commutes z) (x y : K) :
    Hs.H.bo.bim.left x * Hs.H.bo.bim.left y = Hs.H.bo.bim.left y * Hs.H.bo.bim.left x :=
  hcent _ (left_mem_hostLoopAlgebra Lp laws hstd x) (left_mem_hostVacuum laws hstd x) _
    (left_mem_hostVacuum laws hstd y)

/-- The same for the products: `l(x y) = l(y x)`. -/
theorem left_mul_comm_of_vacuumLoops_central
    (hcent : ∀ z ∈ hostLoopAlgebra Lp laws hstd, z ∈ (hostMatchingCut Hs laws hstd).part 0 →
      (hostMatchingCut Hs laws hstd).Commutes z) (x y : K) :
    Hs.H.bo.bim.left (x * y) = Hs.H.bo.bim.left (y * x) := by
  rw [map_mul, map_mul]
  exact left_comm_of_vacuumLoops_central Lp laws hstd hcent x y

end Host

section Fine

open SymPlGH SymPlGH.TwoSorted

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

/-- **At a component of the fine opening, if the vacuum loops commute with the vacuum, the corner
reference acts commutatively on the host.** -/
theorem FineCut.left_comm_of_vacuumLoops_central (c : FineCut d)
    (hcent : ∀ z ∈ c.loopAlg, z ∈ c.cutAlg.part 0 → c.cutAlg.Commutes z) (x y : _) :
    c.strands.host.H.bo.bim.left (x * y) = c.strands.host.H.bo.bim.left (y * x) :=
  left_mul_comm_of_vacuumLoops_central c.vacuum.hostLoopProj c.laws c.std hcent x y

end Fine

end SymPlGH.Paper.Section15
