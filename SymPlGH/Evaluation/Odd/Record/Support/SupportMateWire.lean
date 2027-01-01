module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLeft
public import SymPlGH.Evaluation.Odd.Record.LetterMapUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent adjoint of the cup of `V` in the middle of the wire word

Lemma 15.17
(standard bends).

On the wire word `V^v V` the map `B = 1_{V^v} ⊗ cup_V ⊗ 1_V` places the cup of `V` between the two letters. Its
adjoint, applied to the first two legs of the nested cap of `V^v V` in the middle of two wire words read backwards,
is `B` on the last two legs of the copairing of the letter algebra of `V^v` (`RecordDatum.wireB_mate`):

`(B^† ⊗ 1) (wireM2 wireM1)^† B = (1 ⊗ B) μ_{V^v}^†`

(`μ_{V^v} = wireMulD`) as maps `V^v V → (V^v V)³`. Both sides are completions of plain matrices; in coordinates both are
`[d₁ = d₀] [v₃ = v₀] conj(cap_{V^v}(v₁, d₂)) cup_V(v₂, d₃)`, the left side after the contraction
`∑_a conj(cup_V(a, x)) cup_V(a, y) = [x = y]` of the cup of `V` with its adjoint (`cup_coisometry`, standard
bends). Precomposed with the cup of `V^v` this is the mate relation of the left support map at a fused datum.

* `wireBMat`, `wireM1Mat`, `wireM2Mat`, `wireMulMat`: the plain matrices of `B`, of the caps of `V^v` and `V` in the
  middle of the wire words, and of the product of the letter algebra of `V^v` (`wireB_eq_ocomplete`, …);
* `wireMAdjBMat`: the closed form of `wireM1^† wireM2^† B`; `wireMateMat`: the closed form of both sides.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-! ## The cups and the product at `V^v` on the wire words -/

/-- The cup of `V^v`, on the word `V^v V`. -/
def wireCupD : (R.adjoinWire W).OMap [] [D, V] := ocup xl D

/-- The product `1_{V^v} ⊗ cap_{V^v} ⊗ 1_V` of the letter algebra of `V^v`, on the word `V^v V V^v V`. -/
def wireMulD : (R.adjoinWire W).OMap [D, V, D, V] [D, V] := physMul xl D

/-- The nested cup of `V^v V`, on the word `V^v V V^v V`. -/
def wireCupWord : (R.adjoinWire W).OMap [] [D, V, D, V] := cupWord xl [D, V]

/-- The cup of `V^v` is a bimodule map. -/
theorem obimod_wireCupD : (R.adjoinWire W).OBimod xl (wireCupD (laws := laws) hW) := obimod_ocup xl D

/-! ## The plain matrices -/

/-! ## The closed forms of the products -/

/-! ## The bent adjoint of `B` -/

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
