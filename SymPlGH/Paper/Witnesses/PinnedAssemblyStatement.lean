module

public import SymPlGH.Paper.Witnesses.PinnedSheetBridge
public import SymPlGH.Paper.Witnesses.PinnedSorted

/-!
# Pinned one-face evaluation of a block from its sheet: the statements

Theorem 4.1 with pins, as an algorithm, for Theorem 48.2: every pin stays at its old vertex, so it
suffices that the tests provide one-face evaluation of each periodic sheet.

* `pinnedIsingProduct`: the product over the bits `ν` of the pinned Ising sums
  of a pinned plane input, with coupling `κ_ν`, sign insertions at the
  vertices `v` with `site (deg v) ν`, and the spin of a vertex pinned to the
  colour `x` fixed to `word x ν`.
* `PinnedIsingOneFace`: for every fixed exact field, couplings, periodic site
  rule and word table, this product is computed in polynomial time.
* `OrdinaryBlockPinnedEvaluation`: for a zero-free symmetric block, at every
  passing data of the reduction, pinned one-face evaluation of the zero sheet
  gives pinned one-face evaluation of the block.
* `SortedBlockPinnedEvaluation`: the same in sorted mode, with shores: pinned
  evaluation with shores of the zero sheet gives pinned evaluation with
  shores of the block.
* `ShoresOfDouble`: pinned evaluation with shores of a rectangular block
  follows from pinned one-face evaluation of its bipartite double, and
  conversely.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem SymPlGH.Paper.Formula
open scoped BigOperators

/-- The product over the bits of the pinned Ising sums of a pinned plane
input: coupling `κ ν`, a sign at every vertex `v` with `site (deg v) ν`, and
at a vertex pinned to the colour `x` the spin fixed to `word x ν`. -/
def pinnedIsingProduct {K : Type} [Field K] {q e : ℕ} (κ : Fin e → K)
    (site : ℕ → Fin e → Bool) (word : Fin q → Fin e → Bool) (input : PinnedFaceInput q) : K :=
  ∏ ν, pinnedSiteIsingSum (input.graph.toGraph input.valid) (κ ν)
    (fun v => site ((input.graph.toGraph input.valid).degree v) ν)
    (fun v => (pinOfList input.pins v).map fun x => word x ν)

/-- **Pinned Ising sums on one face** (Section 48, signed Ising sums with pins on one face): for a fixed
exact field, fixed couplings, a site rule periodic in the degree and a fixed
word table, the product of the pinned Ising sums is computed in polynomial
time on pinned plane inputs. -/
def PinnedIsingOneFace : Prop :=
  ∀ (L : ExactFieldPresentation) {q e : ℕ} (κ : Fin e → L.K) (site : ℕ → Fin e → Bool)
    (N : ℕ), 0 < N → (∀ d, site d = site (d % N)) → ∀ word : Fin q → Fin e → Bool,
      PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedFaceInput (encodeValue L)
        (pinnedIsingProduct κ site word)

/-- **Pinned one-face evaluation of an ordinary block from its sheet** (Theorem 4.1 as an
algorithm). For a zero-free symmetric block `P` there are a
specialized block `P'` and the purification data of
`ordinary_evaluation_formula_explicit` such that, at every passing data with
an ordinary presentation `G` of the lift, pinned one-face evaluation of the
zero sheet of `G` gives pinned one-face evaluation of `P`. -/
def OrdinaryBlockPinnedEvaluation : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (hq : 0 < q) (_ : ∀ i j, P.interaction.table i j ≠ 0),
    ∃ (P' : Presentation q) (zf : (EdgeProblem.ordinary P').ZeroFree)
      (sp : (EdgeProblem.ordinary P').Specialized),
      Transfers (.ordinary P) (.ordinary P') ∧
      ∀ (pass : (EdgeProblem.ordinary P').M1Pass) (k : ℕ)
        (power : LiftPower (EdgeProblem.ordinary P').entry k)
        (G : GridPresentation (EdgeProblem.ordinary
          (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift).entry),
        G.IsOrdinary →
        PinnedSheetEvaluation (.ordinary (ordinaryZeroSheet
          (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift G)) →
        PinnedOneFaceEvaluation P

/-- **Pinned one-face evaluation with shores of a sorted block from its
sheet** (Theorem 4.1 as an algorithm, sorted mode). For a zero-free
rectangular block `A` there is a specialized block `B` such that, at every
passing data with a presentation `G` of the lift, pinned evaluation with
shores of the zero sheet of `G` gives pinned evaluation with shores of `A`. -/
def SortedBlockPinnedEvaluation : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (A : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r)
    (_ : ∀ x y, A x y ≠ 0),
    ∃ (B : Fin l → Fin r → F.K) (zf : (EdgeProblem.sorted F B).ZeroFree)
      (sp : (EdgeProblem.sorted F B).Specialized),
      Transfers (.sorted F A) (.sorted F B) ∧
      ∀ (pass : (EdgeProblem.sorted F B).M1Pass) (k : ℕ)
        (_ : LiftPower (EdgeProblem.sorted F B).entry k)
        (G : GridPresentation
          ((⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k).entry),
        ShorePinnedEvaluation F (fun i j =>
          ((⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).liftPres k 0).block
            (EdgeProblem.zeroRow
              (S := (⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k) G i)
            (EdgeProblem.zeroCol
              (S := (⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k) G j)) →
        ShorePinnedEvaluation F A

/-- **Shores from the bipartite double** (Section 48: a bipartite
component requires a bipartite input and has two orientations before
pinning): pinned evaluation with shores of a rectangular block and pinned
one-face evaluation of its bipartite double imply each other. -/
def ShoresOfDouble : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    ShorePinnedEvaluation F B ↔ PinnedSheetEvaluation (.sorted F B)

end SymPlGH.Paper.Witnesses
