module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTrivialGauge
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg

/-!
# Multiplications on letters in a gauge trivial on the letters and the empty word

In a gauge of a regular fibre the multiplication of a letter by a letter through a generated action is the
multiplication in the fibre conjugated by the gauges of the letters (`gauge_leftMul`, `gauge_rightMul`). When the gauge
is trivial on the letters and on the empty word, the multiplications, their matrices, the unit vectors, the coproducts
of the unit and the stars of the fibre of a letter are those of the fibre (`gauge_leftMul_letter`,
`gauge_leftMulMat_letter`, `gauge_unitVec_letter`, `gauge_unitCoprod_letter`, `gauge_fibreStar_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  (g : FibreGauge R)

/-- **A multiplication in a gauge** is the multiplication of the fibre conjugated by the gauges of the words. -/
theorem gauge_leftMul {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a m : Lab} (x : R.Idx N a m → ℂ) (b : Lab)
    (v : R.Idx A m b → ℂ) :
    (R.gauge g).leftMul μ x b v = g.U A a b *ᵥ R.leftMul μ ((g.U N a m)ᴴ *ᵥ x) b ((g.U A m b)ᴴ *ᵥ v) := by
  simp only [leftMul]
  rw [R.gauge_J_mulVec g, R.gauge_map_mulVec g, FibreGauge.U_inv_mulVec]

/-- **A right multiplication in a gauge** is the right multiplication of the fibre conjugated by the gauges of the
words. -/
theorem gauge_rightMul {N A : Word L} (ν : F.homSpan (.tensor A N) A) {m b : Lab} (x : R.Idx N m b → ℂ) (a : Lab)
    (v : R.Idx A a m → ℂ) :
    (R.gauge g).rightMul ν x a v = g.U A a b *ᵥ R.rightMul ν ((g.U N m b)ᴴ *ᵥ x) a ((g.U A a m)ᴴ *ᵥ v) := by
  simp only [rightMul]
  rw [R.gauge_J_mulVec g, R.gauge_map_mulVec g, FibreGauge.U_inv_mulVec]

variable {g} (hL : g.LetterTrivial) (hE : ∀ a b, g.U .empty a b = 1)

include hL in
/-- In a gauge trivial on the letters a multiplication of a letter by a letter is that of the fibre. -/
theorem gauge_leftMul_letter {y z : L} (μ : F.homSpan (.tensor (.letter y) (.letter z)) (.letter z)) {a m : Lab}
    (x : R.Idx (.letter y) a m → ℂ) (b : Lab) (v : R.Idx (.letter z) m b → ℂ) :
    (R.gauge g).leftMul μ x b v = R.leftMul μ x b v := by
  simp only [R.gauge_leftMul g, hL.U_letter, conjTranspose_one, one_mulVec]

include hL in
/-- In a gauge trivial on the letters the matrix of a multiplication of a letter by a letter is that of the fibre. -/
theorem gauge_leftMulMat_letter {y z : L} (μ : F.homSpan (.tensor (.letter y) (.letter z)) (.letter z)) {a : Lab}
    (x : R.Idx (.letter y) a a → ℂ) (b : Lab) : (R.gauge g).leftMulMat μ x b = R.leftMulMat μ x b := by
  ext i j
  simp only [leftMulMat, of_apply, R.gauge_leftMul_letter hL]

include hL in
/-- In a gauge trivial on the letters a right multiplication of a letter by a letter is that of the fibre. -/
theorem gauge_rightMul_letter {y z : L} (ν : F.homSpan (.tensor (.letter z) (.letter y)) (.letter z)) {m b : Lab}
    (x : R.Idx (.letter y) m b → ℂ) (a : Lab) (v : R.Idx (.letter z) a m → ℂ) :
    (R.gauge g).rightMul ν x a v = R.rightMul ν x a v := by
  simp only [R.gauge_rightMul g, hL.U_letter, conjTranspose_one, one_mulVec]

include hL in
/-- In a gauge trivial on the letters the matrix of a right multiplication of a letter by a letter is that of the
fibre. -/
theorem gauge_rightMulMat_letter {y z : L} (ν : F.homSpan (.tensor (.letter z) (.letter y)) (.letter z)) {b : Lab}
    (x : R.Idx (.letter y) b b → ℂ) (a : Lab) : (R.gauge g).rightMulMat ν x a = R.rightMulMat ν x a := by
  ext i j
  simp only [rightMulMat, of_apply, R.gauge_rightMul_letter hL]

include hL hE in
/-- In a gauge trivial on the letters and the empty word the unit vector of a letter is that of the fibre. -/
theorem gauge_unitVec_letter {y : L} (η : F.homSpan .empty (.letter y)) (a : Lab) :
    (R.gauge g).unitVec η a = R.unitVec η a := by
  simp only [unitVec]
  rw [R.gauge_map_mulVec g, hL.U_letter, hE, conjTranspose_one, one_mulVec, one_mulVec]

include hL in
/-- The gauge on the relative tensor product of two letters is trivial when the gauge is trivial on the letters. -/
theorem gaugeSum_letter (y z : L) (a c : Lab) : g.sum (.letter y) (.letter z) a c = 1 := by
  simp only [FibreGauge.sum, hL.U_letter, one_kronecker_one]
  exact Matrix.blockDiagonal'_one

include hL hE in
/-- In a gauge trivial on the letters and the empty word the coproduct of the unit of a letter is that of the fibre. -/
theorem gauge_unitCoprod_letter {y : L} (μ : F.homSpan (.tensor (.letter y) (.letter y)) (.letter y))
    (η : F.homSpan .empty (.letter y)) (a : Lab) : (R.gauge g).unitCoprod μ η a = R.unitCoprod μ η a := by
  simp only [unitCoprod]
  change ((g.U (.tensor (.letter y) (.letter y)) a a * R.J (.letter y) (.letter y) a a *
      (g.sum (.letter y) (.letter y) a a)ᴴ)ᴴ *ᵥ
    ((g.U (.letter y) a a * R.map μ a a * (g.U (.tensor (.letter y) (.letter y)) a a)ᴴ)ᴴ *ᵥ
      ((g.U (.letter y) a a * R.map η a a * (g.U .empty a a)ᴴ) *ᵥ Pi.single (R.unitPt a) 1))) = _
  rw [gaugeSum_letter R hL, hL.U_letter, hE]
  simp only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← mulVec_mulVec]
  rw [FibreGauge.U_inv_mulVec]

include hL hE in
/-- In a gauge trivial on the letters and the empty word the star of the fibre of a letter is that of the fibre. -/
theorem gauge_fibreStar_letter {y : L} (μ : F.homSpan (.tensor (.letter y) (.letter y)) (.letter y))
    (η : F.homSpan .empty (.letter y)) {a : Lab} (x : R.Idx (.letter y) a a → ℂ) :
    (R.gauge g).fibreStar μ η x = R.fibreStar μ η x := by
  funext j
  simp only [fibreStar, R.gauge_unitCoprod_letter hL hE]

section Linear

variable (R : RegularFibre F Lab)

end Linear

end RegularFibre

end SymPlGH.Evaluation.Ordinary
