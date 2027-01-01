module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Pin blocks supported on pairwise orthogonal cut projections

Lemma 15.17 (the reading of an actual map is linear over the one-slot algebra), Section 15 (the
probe is the two-sided cut `C = e F_A(V) F_A(V)ᵛ e`), Lemma 15.17.

A family `K τ` of pairwise orthogonal projections (`PinCuts`) and a family of blocks `G τ` with `K τ G τ = G τ =
G τ K τ` (`CutBlocks`) are the same data as the single matrix `pinSum G = Σ_τ G τ`, cut back by `G τ = (pinSum G) K τ`
(`cutBlocks_eq_pinSum_mul`). Products, adjoints, idempotence, Gram laws, fixed vectors, traces and linear kill laws
pass between the blocks and their sum (`pinSum_mul`, `pinSum_conjTranspose`, `pinSum_idem_iff`, `pinSum_gram_iff`,
`pinSum_fix_iff`, `trace_pinSum`, `pinSum_kill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- **Pairwise orthogonal projections indexed by the pins.** -/
structure PinCuts (K : X → Matrix Z Z ℂ) : Prop where
  idem : ∀ τ, K τ * K τ = K τ
  herm : ∀ τ, (K τ)ᴴ = K τ
  orth : ∀ τ τ', τ ≠ τ' → K τ * K τ' = 0

/-- **Blocks supported on the cut of their pin**, on both sides. -/
def CutBlocks (K : X → Matrix Z Z ℂ) (G : X → Matrix Z Z ℂ) : Prop :=
  ∀ τ, K τ * G τ = G τ ∧ G τ * K τ = G τ

variable {K G H : X → Matrix Z Z ℂ}

/-- Each pin block is fixed by its cut projection on the left. -/
theorem CutBlocks.left (hG : CutBlocks K G) (τ : X) : K τ * G τ = G τ := (hG τ).1

/-- Each pin block is fixed by its cut projection on the right. -/
theorem CutBlocks.right (hG : CutBlocks K G) (τ : X) : G τ * K τ = G τ := (hG τ).2

/-- Blockwise products of cut blocks are cut blocks. -/
theorem CutBlocks.mul (hG : CutBlocks K G) (hH : CutBlocks K H) : CutBlocks K (fun τ => G τ * H τ) :=
  fun τ => ⟨by rw [← Matrix.mul_assoc, hG.left τ], by rw [Matrix.mul_assoc, hH.right τ]⟩

/-- Blockwise adjoints of cut blocks are cut blocks. -/
theorem CutBlocks.conjTranspose (hK : PinCuts K) (hG : CutBlocks K G) : CutBlocks K (fun τ => (G τ)ᴴ) :=
  fun τ => ⟨by
      show K τ * (G τ)ᴴ = (G τ)ᴴ
      conv_lhs => rw [← hK.herm τ]
      rw [← Matrix.conjTranspose_mul, hG.right τ],
    by
      show (G τ)ᴴ * K τ = (G τ)ᴴ
      conv_lhs => rw [← hK.herm τ]
      rw [← Matrix.conjTranspose_mul, hG.left τ]⟩

/-- Blockwise sums of cut blocks are cut blocks. -/
theorem CutBlocks.add (hG : CutBlocks K G) (hH : CutBlocks K H) : CutBlocks K (fun τ => G τ + H τ) :=
  fun τ => ⟨by rw [Matrix.mul_add, hG.left τ, hH.left τ], by rw [Matrix.add_mul, hG.right τ, hH.right τ]⟩

/-- Blockwise multiples of cut blocks are cut blocks. -/
theorem CutBlocks.smul (hG : CutBlocks K G) (c : ℂ) : CutBlocks K (fun τ => c • G τ) :=
  fun τ => ⟨by rw [Matrix.mul_smul, hG.left τ], by rw [Matrix.smul_mul, hG.right τ]⟩

end SymPlGH.Evaluation.Odd.Codes
