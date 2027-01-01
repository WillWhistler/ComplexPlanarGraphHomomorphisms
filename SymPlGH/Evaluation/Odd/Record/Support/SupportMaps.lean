module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportTop

@[expose] public section

attribute [local simp] Function.swap

/-!
# The supports of the letter algebra of a selected piece from support maps

Lemma 15.17 (the product chart of the supports, both units mapped to the supported
unit; neutral maps compressed by the neutral projections).

At a verification component over the datum with the wire letters adjoined, the letter algebra of a selected piece
`a_b` over `b` has the supports `X[a_i]`, `X[a_j]` of the pieces over `V^v` and `V` as soon as the two diagrams `d_i`,
`d_j` read as the scales of their sources times maps `Ψ_i`, `Ψ_j` of opened words with four record laws:

* `FusedCoords.MapMul`: `Ψ` is multiplicative between the compressed letter algebras of its pieces;
* `FusedCoords.MapUnit`: `Ψ` carries the compressed unit of its source to the compressed unit of `b`;
* `FusedCoords.MapMate`: the adjoint of `Ψ` is its mate for the compressed copairings;
* `FusedCoords.MapCross`: the images of `Ψ_j` and `Ψ_i` commute through the passages of the piece over `V`.

Each law is read on the ranges of the component (`VWord.ranges_mul_of`, `VWord.ranges_unit_of'`,
`VWord.ranges_copair_of`, `VWord.ranges_cross_of`), and the letter-supports theorem follows as for the inclusions of the
fused wire letters (`VWord.letterSupportsOfMaps`).

The maps of the support generators are the compressions `P_b ψ Q` of the plane maps `ψ` by the neutral projections
(Section 15). The mate law of a compression follows from the mate relation of the plane map and the invariance of the
two copairings under the projections (`FusedCoords.mapMate_compress`): with `Ψ = P ψ Q`,
`(Ψ^† ⊗ P) c_y = (Q ψ^† ⊗ P) c_y = (Q ⊗ P)(ψ^† ⊗ 1) c_y = (Q Q' ⊗ P ψ) c_x = (Q ⊗ Ψ)(Q ⊗ Q) c_x`
whenever `(ψ^† ⊗ 1) c_y = (Q' ⊗ ψ) c_x` and `Q Q' = Q`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace FusedCoords

section Laws

variable (laws : R.Laws) {W : R.WireLetters} (hW : W.Laws)

local notation "xl" => adjoinWire_laws laws hW

/-- **A support map is multiplicative between the compressed letter algebras** (Lemma 15.17):
`P_y μ_y (P_y ⊗ P_y) (Ψ ⊗ Ψ) = Ψ Q_x μ_x (Q_x ⊗ Q_x)`. -/
def MapMul {x y : Fin (R.letters + 2)}
    (Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x])
    (Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y])
    (Ψ : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]) : Prop :=
  ocomp xl (cMul (laws := laws) (hW := hW) y Py) (otensor xl Ψ Ψ) = ocomp xl Ψ (cMul (laws := laws) (hW := hW) x Qx)

/-- **A support map carries the compressed unit of its source to the compressed unit of its target**
(Lemma 15.17: both units map to the supported unit): `Ψ (Q_x cup_x) = P_y cup_y`. -/
def MapUnit {x y : Fin (R.letters + 2)}
    (Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x])
    (Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y])
    (Ψ : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]) : Prop :=
  ocomp xl Ψ (ocomp xl Qx (ocup xl x)) = ocomp xl Py (ocup xl y)

/-- **The adjoint of a support map is its mate for the compressed copairings** (Lemma 15.17):
`(Ψ^† ⊗ P_y) (P_y μ_y (P_y ⊗ P_y))^† P_y cup_y = (Q_x ⊗ Ψ) (Q_x μ_x (Q_x ⊗ Q_x))^† Q_x cup_x`. -/
def MapMate {x y : Fin (R.letters + 2)}
    (Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x])
    (Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y])
    (Ψ : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]) : Prop :=
  ocomp xl (otensor xl (oadj xl Ψ) Py)
      (ocomp xl (oadj xl (ocomp xl Py (ocomp xl (physMul xl y) (otensor xl Py Py)))) (ocomp xl Py (ocup xl y))) =
    ocomp xl (otensor xl Qx Ψ)
      (ocomp xl (oadj xl (ocomp xl Qx (ocomp xl (physMul xl x) (otensor xl Qx Qx)))) (ocomp xl Qx (ocup xl x)))

/-- **The images of two support maps commute through a crossing** (Lemma 15.17):
`P_y μ_y (P_y ⊗ P_y) (Ψ_j ⊗ Ψ_i) = P_y μ_y (P_y ⊗ P_y) (Ψ_i ⊗ Ψ_j) (Q_z ⊗ Q_x) S (Q_x ⊗ Q_z)`. -/
def MapCross {x z y : Fin (R.letters + 2)}
    (Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x])
    (Qz : (R.adjoinWire W).OMap [z, (R.adjoinWire W).dual z] [z, (R.adjoinWire W).dual z])
    (Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y])
    (Ψj : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y])
    (Ψi : (R.adjoinWire W).OMap [z, (R.adjoinWire W).dual z] [y, (R.adjoinWire W).dual y])
    (S : (R.adjoinWire W).OMap ([x, (R.adjoinWire W).dual x] ++ [z, (R.adjoinWire W).dual z])
      ([z, (R.adjoinWire W).dual z] ++ [x, (R.adjoinWire W).dual x])) : Prop :=
  ocomp xl (cMul (laws := laws) (hW := hW) y Py) (otensor xl Ψj Ψi) =
    ocomp xl (cMul (laws := laws) (hW := hW) y Py)
      (ocomp xl (otensor xl Ψi Ψj) (ocomp xl (otensor xl Qz Qx) (ocomp xl S (otensor xl Qx Qz))))

variable {laws hW}

/-- The product law of a map is preserved along heterogeneous equality. -/
theorem MapMul.of_heq {x y x' y' : Fin (R.letters + 2)} (hx : x = x') (hy : y = y')
    {Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x]}
    {Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y]}
    {Ψ : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]}
    {Qx' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [x', (R.adjoinWire W).dual x']}
    {Py' : (R.adjoinWire W).OMap [y', (R.adjoinWire W).dual y'] [y', (R.adjoinWire W).dual y']}
    {Ψ' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [y', (R.adjoinWire W).dual y']}
    (hQ : HEq Qx Qx') (hP : HEq Py Py') (hΨ : HEq Ψ Ψ') (h : MapMul laws hW Qx Py Ψ) :
    MapMul laws hW Qx' Py' Ψ' := by
  subst hx hy
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hΨ
  exact h

/-- The unit law of a map is preserved along heterogeneous equality. -/
theorem MapUnit.of_heq {x y x' y' : Fin (R.letters + 2)} (hx : x = x') (hy : y = y')
    {Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x]}
    {Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y]}
    {Ψ : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]}
    {Qx' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [x', (R.adjoinWire W).dual x']}
    {Py' : (R.adjoinWire W).OMap [y', (R.adjoinWire W).dual y'] [y', (R.adjoinWire W).dual y']}
    {Ψ' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [y', (R.adjoinWire W).dual y']}
    (hQ : HEq Qx Qx') (hP : HEq Py Py') (hΨ : HEq Ψ Ψ') (h : MapUnit laws hW Qx Py Ψ) :
    MapUnit laws hW Qx' Py' Ψ' := by
  subst hx hy
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hΨ
  exact h

/-- The mate law of a map is preserved along heterogeneous equality. -/
theorem MapMate.of_heq {x y x' y' : Fin (R.letters + 2)} (hx : x = x') (hy : y = y')
    {Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x]}
    {Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y]}
    {Ψ : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]}
    {Qx' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [x', (R.adjoinWire W).dual x']}
    {Py' : (R.adjoinWire W).OMap [y', (R.adjoinWire W).dual y'] [y', (R.adjoinWire W).dual y']}
    {Ψ' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [y', (R.adjoinWire W).dual y']}
    (hQ : HEq Qx Qx') (hP : HEq Py Py') (hΨ : HEq Ψ Ψ') (h : MapMate laws hW Qx Py Ψ) :
    MapMate laws hW Qx' Py' Ψ' := by
  subst hx hy
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hΨ
  exact h

/-- The crossing law of a map is preserved along heterogeneous equality. -/
theorem MapCross.of_heq {x z y x' z' y' : Fin (R.letters + 2)} (hx : x = x') (hz : z = z') (hy : y = y')
    {Qx : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x]}
    {Qz : (R.adjoinWire W).OMap [z, (R.adjoinWire W).dual z] [z, (R.adjoinWire W).dual z]}
    {Py : (R.adjoinWire W).OMap [y, (R.adjoinWire W).dual y] [y, (R.adjoinWire W).dual y]}
    {Ψj : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x] [y, (R.adjoinWire W).dual y]}
    {Ψi : (R.adjoinWire W).OMap [z, (R.adjoinWire W).dual z] [y, (R.adjoinWire W).dual y]}
    {S : (R.adjoinWire W).OMap ([x, (R.adjoinWire W).dual x] ++ [z, (R.adjoinWire W).dual z])
      ([z, (R.adjoinWire W).dual z] ++ [x, (R.adjoinWire W).dual x])}
    {Qx' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [x', (R.adjoinWire W).dual x']}
    {Qz' : (R.adjoinWire W).OMap [z', (R.adjoinWire W).dual z'] [z', (R.adjoinWire W).dual z']}
    {Py' : (R.adjoinWire W).OMap [y', (R.adjoinWire W).dual y'] [y', (R.adjoinWire W).dual y']}
    {Ψj' : (R.adjoinWire W).OMap [x', (R.adjoinWire W).dual x'] [y', (R.adjoinWire W).dual y']}
    {Ψi' : (R.adjoinWire W).OMap [z', (R.adjoinWire W).dual z'] [y', (R.adjoinWire W).dual y']}
    {S' : (R.adjoinWire W).OMap ([x', (R.adjoinWire W).dual x'] ++ [z', (R.adjoinWire W).dual z'])
      ([z', (R.adjoinWire W).dual z'] ++ [x', (R.adjoinWire W).dual x'])}
    (hQx : HEq Qx Qx') (hQz : HEq Qz Qz') (hP : HEq Py Py') (hΨj : HEq Ψj Ψj') (hΨi : HEq Ψi Ψi') (hS : HEq S S')
    (h : MapCross laws hW Qx Qz Py Ψj Ψi S) : MapCross laws hW Qx' Qz' Py' Ψj' Ψi' S' := by
  subst hx hz hy
  obtain rfl := eq_of_heq hQx
  obtain rfl := eq_of_heq hQz
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hΨj
  obtain rfl := eq_of_heq hΨi
  obtain rfl := eq_of_heq hS
  exact h


end Laws

end FusedCoords

namespace VWord

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {D : VComponent (adjoinWire_laws laws hW)}

variable (H : CrossingLaws D)

end VWord

end SymPlGH.Evaluation.Odd.Record
