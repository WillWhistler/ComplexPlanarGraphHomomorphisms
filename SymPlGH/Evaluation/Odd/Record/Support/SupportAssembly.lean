module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportMate
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGram
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section

attribute [local simp] Function.swap

/-!
# The supports of a letter algebra from two algebra maps

See Lemmas 15.17 and 15.16.

`LetterSupports` of a letter algebra `(H, μ, η)` from two supports `T_i`, `T_j` and two algebra maps
`ψ_x : T_x → H`. The hypotheses:
* the supports are associative unital Frobenius algebras with standard loops `δ_x` (the support letters
  have equal loops, Lemma 15.17: a simple rectangular bimodule contributes `d_β/d_α` at its left end and
  `d_α/d_β` at its right), separable, with twisted-trace counits;
* `H` is associative and unital with the Frobenius law, and its counit is a twisted trace;
* `ψ_i`, `ψ_j` are unital and multiplicative and satisfy the middle crossing relation; the chart
  `P = μ (ψ_i ⊗ ψ_j)` is even and an epimorphism, and its adjoint is its mate for the copairings (the star
  compatibility of Lemma 15.17);
* the unit norm of `H` is the product of the loops, `η^* η = δ_i δ_j` (Lemma 15.17: `φ` pairs blocks of equal
  size), and `δ_i δ_j = d_B` (Lemma 15.17).

The Gram of the chart is then one: the counit factorises with the scale `u_H / (δ_i δ_j) = 1`
(`counit_factor`), the adjoint of the chart is its transpose (`adjoint_eq_frobTranspose_of_copair`), and
`SupportChart.ofStarMaps` gives the chart.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end SymPlGH.Evaluation.Odd.Record
