module

public import SymPlGH.Paper.ProcedureQuotient

/-!
# Steps 8 and 9: the remaining data by quotients, and the two laws

After Steps 1 to 7 every row `x` of the block carries a word `w(x)`, an index
`ι(x)` and a chosen magnitude `ρ(x)`, every column likewise, and one row and
one column are fixed in each class (word, index) (`Labelling`). Let
`K = A/(ρ ρ')` (Step 3), `o`, `o'` the fixed row and column of word `0` and the
base indices, and `κ_ν` a square root of the cross ratio
`K(j_ν, o') K(o, j'_ν) / (K(o, o') K(j_ν, j'_ν))` at the fixed row and column
of word `e_ν`. Step 8 computes (`Labelling.scalar`, `hadamardOf`, `rowGauge`,
`colGauge`, `rowPhaseOf`, `colPhaseOf`)

* `λ = K(o, o')`, `H(a, b) = K((a, 0), (b, 0))/λ`,
* `γ(a, s) = K((a, s), o') / (K((a, 0), o') ∏_{s_ν = 1} κ_ν)` and `δ` likewise,
* `θ(x) = ξ(x) γ(ι(x), w(x))` with `ξ(x) = K(x, o')/K(x̄, o')` the quotient of
  `x` and the fixed row of its class, and `θ'` likewise,

and tests that `κ_ν ∉ {0, ±1, ±i}`, that `H` is a complex Hadamard matrix with
root-of-unity entries, that `γ`, `δ`, `ξ`, `η` are roots of unity, and the
display `K(x, y) = λ ∏_ν κ_ν^{[w_ν(x) ≠ w'_ν(y)]} H(ι(x), ι'(y)) θ(x) θ'(y)` at
every entry (`Step8Pass`). Step 9 tests the profile law and the sign law of
the phases `θ` with the magnitudes `ρ` on each side (`Step9Pass`).

*Soundness* (`Labelling.toBipartiteNormalForm`): if the classes of proportional
rows are the classes (word, index), the magnitudes are aligned, and Steps 8
and 9 pass, the computed data are a bipartite normal form of the block.

*Completeness of Step 8* (`step8Pass_of_presented`): if `K` is presented with
the words and indices of the labelling by some scalar, couplings, Hadamard
factor and root-of-unity phases (`PresentedBy`), Step 8 passes for every
choice of the square roots, and the computed phases are the given ones times
a root of unity of the index and a sign character of the word
(`rowPhaseOf_eq`), so that the laws carry over (Step 9, `step9Pass_of_presented`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ}

/-- **The labelling found by Steps 1 to 7**, with the choices made: words and
indices on both sides, the chosen magnitudes, a fixed row and column in every
class, the base indices, and the chosen square roots of the couplings. -/
structure Labelling (A : Fin l → Fin r → ℂ) where
  bits : ℕ
  order : ℕ
  rowWord : Fin l → Fin bits → Bool
  rowIndex : Fin l → Fin order
  colWord : Fin r → Fin bits → Bool
  colIndex : Fin r → Fin order
  rowMag : Fin l → ℂ
  colMag : Fin r → ℂ
  rowRep : Fin order → (Fin bits → Bool) → Fin l
  colRep : Fin order → (Fin bits → Bool) → Fin r
  rowRep_word : ∀ a s, rowWord (rowRep a s) = s
  rowRep_index : ∀ a s, rowIndex (rowRep a s) = a
  colRep_word : ∀ a s, colWord (colRep a s) = s
  colRep_index : ∀ a s, colIndex (colRep a s) = a
  rowBase : Fin order
  colBase : Fin order
  coupling : Fin bits → ℂ

namespace Labelling

variable {A : Fin l → Fin r → ℂ} (L : Labelling A)

/-- `K = A/(ρ ρ')`. -/
abbrev K : Fin l → Fin r → ℂ := quotientTable A L.rowMag L.colMag

/-- The fixed row `o` and column `o'` of word `0`. -/
def o : Fin l := L.rowRep L.rowBase fun _ => false
def o' : Fin r := L.colRep L.colBase fun _ => false

/-- The word with the single bit `ν`. -/
def unitWord (ν : Fin L.bits) : Fin L.bits → Bool := fun j => decide (j = ν)

/-- The cross ratio whose square roots are the couplings. -/
def crossRatioAt (ν : Fin L.bits) : ℂ :=
  L.K (L.rowRep L.rowBase (L.unitWord ν)) L.o' * L.K L.o (L.colRep L.colBase (L.unitWord ν)) /
    (L.K L.o L.o' * L.K (L.rowRep L.rowBase (L.unitWord ν)) (L.colRep L.colBase (L.unitWord ν)))

/-- The product `∏_{s_ν = 1} κ_ν`. -/
def couplingProd (s : Fin L.bits → Bool) : ℂ := ∏ ν, if s ν then L.coupling ν else 1

/-- The scalar `λ = K(o, o')`. -/
def scalar : ℂ := L.K L.o L.o'

/-- The Hadamard factor `H(a, b) = K((a, 0), (b, 0))/λ`. -/
def hadamardOf : Matrix (Fin L.order) (Fin L.order) ℂ := fun a b =>
  L.K (L.rowRep a fun _ => false) (L.colRep b fun _ => false) / L.scalar

/-- The gauge `γ(a, s)` of the rows. -/
def rowGauge (a : Fin L.order) (s : Fin L.bits → Bool) : ℂ :=
  L.K (L.rowRep a s) L.o' / (L.K (L.rowRep a fun _ => false) L.o' * L.couplingProd s)

/-- The gauge `δ(b, u)` of the columns. -/
def colGauge (b : Fin L.order) (u : Fin L.bits → Bool) : ℂ :=
  L.K L.o (L.colRep b u) / (L.K L.o (L.colRep b fun _ => false) * L.couplingProd u)

/-- The quotient `ξ(x)` of a row and the fixed row of its class. -/
def rowTwin (x : Fin l) : ℂ := L.K x L.o' / L.K (L.rowRep (L.rowIndex x) (L.rowWord x)) L.o'

/-- The quotient `η(y)` of a column and the fixed column of its class. -/
def colTwin (y : Fin r) : ℂ := L.K L.o y / L.K L.o (L.colRep (L.colIndex y) (L.colWord y))

/-- The phase `θ(x) = ξ(x) γ(ι(x), w(x))` of a row. -/
def rowPhaseOf (x : Fin l) : ℂ := L.rowTwin x * L.rowGauge (L.rowIndex x) (L.rowWord x)

/-- The phase `θ'(y) = η(y) δ(ι'(y), w'(y))` of a column. -/
def colPhaseOf (y : Fin r) : ℂ := L.colTwin y * L.colGauge (L.colIndex y) (L.colWord y)

/-- **The tests of Step 8.** -/
structure Step8Pass : Prop where
  coupling_ne_zero : ∀ ν, L.coupling ν ≠ 0
  coupling_pow_four : ∀ ν, L.coupling ν ^ 4 ≠ 1
  coupling_sq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν
  hadamard : IsRootHadamard L.hadamardOf
  rowGauge_torsion : ∀ a s, IsOfFinOrder (L.rowGauge a s)
  colGauge_torsion : ∀ b u, IsOfFinOrder (L.colGauge b u)
  rowTwin_torsion : ∀ x, IsOfFinOrder (L.rowTwin x)
  colTwin_torsion : ∀ y, IsOfFinOrder (L.colTwin y)
  display : ∀ x y, L.K x y = L.scalar * wordFactor L.coupling (L.rowWord x) (L.colWord y) *
    L.hadamardOf (L.rowIndex x) (L.colIndex y) * L.rowPhaseOf x * L.colPhaseOf y

/-- **The tests of Step 9**: the profile law and the sign law on each side. -/
structure Step9Pass : Prop where
  rowProfile : ColourProfileLaw L.rowWord L.rowIndex L.rowMag L.rowPhaseOf
  rowSign : ColourSignLaw L.rowWord L.rowIndex L.rowMag L.rowPhaseOf
  colProfile : ColourProfileLaw L.colWord L.colIndex L.colMag L.colPhaseOf
  colSign : ColourSignLaw L.colWord L.colIndex L.colMag L.colPhaseOf

/-- **The tests of Steps 1, 2 and 7** used by the construction: the classes of
proportional rows are the classes (word, index), and the magnitudes are
aligned; the same on the columns. -/
structure ClassPass : Prop where
  rows : ∀ x x', RowsProportional A x x' ↔ L.rowWord x = L.rowWord x' ∧ L.rowIndex x = L.rowIndex x'
  cols : ∀ y y', RowsProportional (transposeTable A) y y' ↔
    L.colWord y = L.colWord y' ∧ L.colIndex y = L.colIndex y'
  rowAligned : AlignedMagnitudes A L.rowMag
  colAligned : AlignedMagnitudes (transposeTable A) L.colMag

end Labelling

end SymPlGH.Paper.Procedure
