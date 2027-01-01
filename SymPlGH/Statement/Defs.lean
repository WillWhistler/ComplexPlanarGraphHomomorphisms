module

public import Mathlib
public import SymPlGH.Statement.PlanarCountingCore

/-! Finite signature tables, planar graph encodings and exact value oracles. -/

@[expose] public section

namespace SymPlGH.Statement

/-! ## 1. Finite signature palettes over algebraic numbers -/

/-- An algebraic closure of the rational numbers. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- A signature of arity `arity` on a domain of size `d`. The arguments to
`table` are the values on its ordered ports. -/
structure Signature (K : Type) (d : ℕ) where
  arity : ℕ
  table : (Fin arity → Fin d) → K

/-- A finite palette for each of the two vertex classes. -/
structure Palette (K : Type) (d : ℕ) where
  left : List (Signature K d)
  right : List (Signature K d)

/-- Apply a ring homomorphism to the table of a signature. -/
def Signature.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L] {d : ℕ}
    (f : K →+* L) (s : Signature K d) : Signature L d where
  arity := s.arity
  table := fun x => f (s.table x)

/-- Apply a ring homomorphism to every signature of both shores of a palette. -/
def Palette.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L] {d : ℕ}
    (f : K →+* L) (p : Palette K d) : Palette L d where
  left := p.left.map (Signature.map f)
  right := p.right.map (Signature.map f)

/-!
For a fixed algebraic palette, a number field `K` containing its entries is
part of the representation of the exact counting problem. `coordinates`
chooses a fixed rational basis; output is encoded by its finite tuple of
rational coordinates. The ring map identifies these exact values with the
intended elements of `Qbar`.
-/
/-- An exact presentation of a two-shore palette: a number field with rational coordinates and the
    palette over it. -/
structure Presentation (d : ℕ) where
  K : Type
  [field : Field K]
  [algebra : Algebra ℚ K]
  dimension : ℕ
  coordinates : K ≃ₗ[ℚ] (Fin dimension → ℚ)
  intoQbar : K →+* Qbar
  palette : Palette K d

attribute [instance] Presentation.field Presentation.algebra

/-- The palette of a presentation with its values in `Qbar`. -/
noncomputable def Presentation.denotation {d : ℕ}
    (P : Presentation d) : Palette Qbar d :=
  P.palette.map P.intoQbar

/-! ## 2. Concrete bipartite input codes and exact Holant values -/

/-- An ordered vertex row, referring to an edge at each port. -/
structure Row (edgeCount : ℕ) where
  label : ℕ
  ports : List (Fin edgeCount)

/-- A bipartite multigraph code. Parallel edges and isolated vertices are
allowed; the latter have empty port lists. -/
structure RawCode where
  edgeCount : ℕ
  left : List (Row edgeCount)
  right : List (Row edgeCount)

/-- The ports of all rows of a shore, in order. -/
def sidePorts {e : ℕ} (rows : List (Row e)) : List (Fin e) :=
  rows.flatMap Row.ports

/-- The signature label exists and has exactly the row's number of ports. -/
def Row.Valid {K : Type} {d e : ℕ}
    (side : List (Signature K d)) (row : Row e) : Prop :=
  ∃ h : row.label < side.length,
    row.ports.length = (side.get ⟨row.label, h⟩).arity

/-- Each row has a valid label and arity; every edge occurs exactly once on
each side of the bipartition. The `Fin` port type supplies edge bounds. -/
def RawCode.WellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode) : Prop :=
  (∀ row ∈ code.left, row.Valid palette.left) ∧
  (∀ row ∈ code.right, row.Valid palette.right) ∧
  (∀ edge : Fin code.edgeCount, (sidePorts code.left).count edge = 1) ∧
  (∀ edge : Fin code.edgeCount, (sidePorts code.right).count edge = 1)

/-- Evaluate a row. On a malformed row this returns zero; only well-formed
codes enter the counting problem. -/
def rowValue {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d)) (assignment : Fin e → Fin d)
    (row : Row e) : K :=
  if hlabel : row.label < side.length then
    let sig := side.get ⟨row.label, hlabel⟩
    if harity : row.ports.length = sig.arity then
      sig.table (fun i => assignment
        (row.ports.get ⟨i.val, by simp [harity, i.isLt]⟩))
    else 0
  else 0

/-- Sum over all edge assignments of the product of all vertex weights.
Empty products are one, including at isolated zero-arity vertices. -/
def holant {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode) : K :=
  ∑ assignment : Fin code.edgeCount → Fin d,
    (code.left.map (rowValue palette.left assignment)).prod *
    (code.right.map (rowValue palette.right assignment)).prod

/-! ## 3. Planarity of the ordered-port multigraph -/

/-- A dart is one end of an edge, tagged by its side of the bipartition.
`false` is left and `true` is right. -/
abbrev Dart (code : RawCode) := Fin code.edgeCount × Bool

/-- The other dart of the same edge. -/
def flipDart {code : RawCode} (dart : Dart code) : Dart code :=
  (dart.1, !dart.2)

/-- The involution exchanging the two darts of each edge. -/
def flipPerm (code : RawCode) : Equiv.Perm (Dart code) where
  toFun := flipDart
  invFun := flipDart
  left_inv := by
    intro dart
    cases dart with
    | mk edge side => cases side <;> rfl
  right_inv := by
    intro dart
    cases dart with
    | mk edge side => cases side <;> rfl

/-- Next incident edge in the row's cyclic port order. A port index proves
that the row is nonempty, so the modulo operation is well-defined. -/
def Row.nextPort {e : ℕ} (row : Row e)
    (i : Fin row.ports.length) : Fin e :=
  row.ports.get ⟨(i.val + 1) % row.ports.length,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The permutation rotates the left darts and right darts around their
vertices in exactly the supplied port order. -/
def RotationMatches (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) : Prop :=
  (∀ row ∈ code.left, ∀ i : Fin row.ports.length,
    rotation (row.ports.get i, false) = (row.nextPort i, false)) ∧
  (∀ row ∈ code.right, ∀ i : Fin row.ports.length,
    rotation (row.ports.get i, true) = (row.nextPort i, true))

/-- A dart's unique numeric rank, used to count each orbit once. -/
def dartRank {code : RawCode} (dart : Dart code) : ℕ :=
  2 * dart.1.val + if dart.2 then 1 else 0

/-- The orbit relation of a permutation. -/
def SameOrbit {α : Type} (perm : Equiv.Perm α) (x y : α) : Prop :=
  ∃ n : ℕ, ((fun z => perm z)^[n]) x = y

/-- Count permutation orbits by their least-ranked elements. In this file
the rank is `dartRank`, which assigns a different rank to every dart. -/
noncomputable def orbitCount (code : RawCode)
    (perm : Equiv.Perm (Dart code)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Dart code =>
    ∀ y : Dart code, SameOrbit perm x y → dartRank x ≤ dartRank y)).card

/-- The two allowed moves inside a graph component. Both rotation
directions are present; edge crossing is the involution `flipDart`. -/
def Adjacent (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (x y : Dart code) : Prop :=
  y = rotation x ∨ y = rotation.symm x ∨ y = flipDart x

/-- Two darts lie in the same component of the map generated by the rotation and the edge
    involution. -/
def SameComponent (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (x y : Dart code) : Prop :=
  Relation.ReflTransGen (Adjacent code rotation) x y

/-- Count connected components containing an edge, again by the least dart.
Isolated zero-port vertices are harmless for planarity and omitted from the
Euler equation. -/
noncomputable def componentCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Dart code =>
    ∀ y : Dart code,
      SameComponent code rotation x y → dartRank x ≤ dartRank y)).card

/-- A face step crosses the edge and then advances at the next vertex. -/
def facePerm (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) : Equiv.Perm (Dart code) :=
  (flipPerm code).trans rotation

/-- Number of vertices with at least one port. -/
def activeVertexCount (code : RawCode) : ℕ :=
  (code.left.filter (fun row => !row.ports.isEmpty)).length +
  (code.right.filter (fun row => !row.ports.isEmpty)).length

/-- A genus-zero rotation system, component by component. The number of
faces counts cycles of rotation after crossing an edge. For a disconnected
graph, the Euler value is `2 *` the number of edge-containing components. -/
def RawCode.IsPlane (code : RawCode) : Prop :=
  ∃ rotation : Equiv.Perm (Dart code),
    RotationMatches code rotation ∧
    (activeVertexCount code : ℤ) - (code.edgeCount : ℤ) +
        (orbitCount code (facePerm code rotation) : ℤ) =
      2 * (componentCount code rotation : ℤ)

/-- The actual input domain for a fixed palette. Proofs are erased from its
serialization; the code is checked against the fixed palette. -/
abbrev PlaneInput {d : ℕ} (P : Presentation d) :=
  { code : RawCode // code.WellFormed P.palette ∧ code.IsPlane }

/-! ## 4. Finite-alphabet encodings for exact bit complexity -/

/-- The alphabet of Turing-machine encodings. -/
abbrev Alphabet := @PlanarCounting.Statement.Alphabet

/-- A natural number in binary, as Mathlib's canonical bit list. Delimiters
in enclosing encodings make the end of each number unambiguous. -/
def encodeNat (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit

/-- A bracketed list. A comma starts each element, including the first.
Nested brackets make lists of lists unambiguous. -/
def encodeList {α : Type} (encode : α → List Alphabet)
    (xs : List α) : List Alphabet :=
  [Computability.Γ'.bra] ++
    xs.flatMap (fun x => Computability.Γ'.comma :: encode x) ++
    [Computability.Γ'.ket]

/-- The encoding of a pair, bracketed with a comma. -/
def encodePair {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet) (pair : α × β) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeA pair.1 ++ [Computability.Γ'.comma] ++
    encodeB pair.2 ++ [Computability.Γ'.ket]

/-- The encoding of a boolean as one bit. -/
def encodeBool (b : Bool) : List Alphabet := [Computability.Γ'.bit b]

/-- The encoding of a bit list letter by letter. -/
def encodeBits (bits : List Bool) : List Alphabet :=
  bits.map Computability.Γ'.bit

/-- The encoding of a pair of bit lists. -/
def encodeBitPair : List Bool × List Bool → List Alphabet :=
  encodePair encodeBits encodeBits

/-- The encoding of an integer: a sign bit followed by its absolute value. -/
def encodeInt (z : ℤ) : List Alphabet :=
  Computability.Γ'.bit (decide (z < 0)) :: encodeNat z.natAbs

/-- Reduced numerator and positive denominator are supplied by `Rat`. -/
def encodeRat (q : ℚ) : List Alphabet :=
  encodePair encodeInt encodeNat (q.num, q.den)

/-- The encoding of a field element by the list of its rational coordinates. -/
def encodeValue {d : ℕ} (P : Presentation d) (x : P.K) : List Alphabet :=
  encodeList encodeRat (List.ofFn (P.coordinates x))

/-- The encoding of a row: its label and its list of edge names. -/
def encodeRow {e : ℕ} (row : Row e) : List Alphabet :=
  encodePair encodeNat
    (encodeList (fun edge : Fin e => encodeNat edge.val))
    (row.label, row.ports)

/-- The encoding of a raw code: its edge count and its two shores of rows. -/
def encodeRawCode (code : RawCode) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat code.edgeCount ++
    [Computability.Γ'.comma] ++ encodeList encodeRow code.left ++
    [Computability.Γ'.comma] ++ encodeList encodeRow code.right ++
    [Computability.Γ'.ket]

/-- The encoding of a plane input: the encoding of its raw code. -/
def encodePlaneInput {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) : List Alphabet :=
  encodeRawCode input.val

/-- The encoding of a recovery input: a bit list and a list of field values. -/
def encodeRecoveryInput {d : ℕ} (P : Presentation d)
    (input : List Bool × List P.K) : List Alphabet :=
  encodePair encodeBits (encodeList (encodeValue P)) input

/-! ## 5. A concrete #P model and polynomial-time oracle reduction -/

/-!
A `CountingProblem` is a standard #P presentation: on input `x`, count
accepting certificates of *exactly* `witnessLength.eval x.length` bits.
The verifier has a Mathlib TM2 polynomial-time certificate under the bit-pair
encoding above. Fixed-length certificates can represent ordinary polynomially
bounded nondeterministic computations by padding their choices.
-/
/-- A `#P` problem: a polynomial witness length and a polynomial-time verifier. -/
structure CountingProblem where
  witnessLength : Polynomial ℕ
  accepts : List Bool → List Bool → Bool
  verifier : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBitPair encodeBool
      (fun xy : List Bool × List Bool => accepts xy.1 xy.2))

/-- The number of accepted witnesses of an input. -/
def CountingProblem.count (problem : CountingProblem)
    (input : List Bool) : ℕ :=
  ∑ witness : Fin (problem.witnessLength.eval input.length) → Bool,
    if problem.accepts input (List.ofFn witness) then 1 else 0

/-- A polynomial-time nonadaptive exact oracle reduction to the presented
planar Holant problem. The query machine writes the entire list of planar
queries. The recovery machine receives the original input and the ordered
list of exact oracle answers. The length bounds ensure that both the query
transcript and the actual response transcript have polynomial bit size. -/
structure TruthTableReduction {d : ℕ} (P : Presentation d)
    (source : List Bool → ℕ) where
  queries : List Bool → List (PlaneInput P)
  recover : List Bool × List P.K → ℕ
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList (encodePlaneInput P)) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeRecoveryInput P) encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodePlaneInput P) (queries input)).length ≤
      bound.eval (encodeBits input).length
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodeValue P)
      ((queries input).map (fun query => holant P.palette query.val))).length ≤
      bound.eval (encodeBits input).length
  correct : ∀ input : List Bool,
    recover (input,
      (queries input).map (fun query => holant P.palette query.val)) =
      source input

/-- Exact answer batches from an adaptive oracle strategy. A `none`
decision stops the trace; later unused rounds do not change it. -/
def adaptiveAnswerTrace {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : List Bool) :
    ℕ → List (List Answer)
  | 0 => []
  | rounds + 1 =>
      let previous := adaptiveAnswerTrace next oracle input rounds
      match next (input, previous) with
      | none => previous
      | some queries => previous ++ [queries.map oracle]

/-- Encode the next-batch decision with a leading option bit. -/
def encodeOption {α : Type} (encode : α → List Alphabet) :
    Option α → List Alphabet
  | none => [Computability.Γ'.bit false]
  | some value => Computability.Γ'.bit true :: encode value

/-- The encoding of an adaptive recovery input: a bit list and lists of field values. -/
def encodeAdaptiveInput {d : ℕ} (P : Presentation d) :
    List Bool × List (List P.K) → List Alphabet :=
  encodePair encodeBits (encodeList (encodeList (encodeValue P)))

/-- A polynomial-time adaptive exact oracle reduction. The next
batch may depend on all earlier exact answers. The polynomial round
count, actual query sizes and actual response transcript are all
bounded in the original source length. -/
structure AdaptiveOracleReduction {d : ℕ} (P : Presentation d)
    (oracle : PlaneInput P → P.K) (source : List Bool → ℕ) where
  next : List Bool × List (List P.K) → Option (List (PlaneInput P))
  recover : List Bool × List (List P.K) → ℕ
  roundPolynomial : Polynomial ℕ
  nextPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeAdaptiveInput P)
      (encodeOption (encodeList (encodePlaneInput P))) next)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeAdaptiveInput P)
      encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ,
    ∀ (input : List Bool) (round : ℕ),
      round < roundPolynomial.eval input.length →
      (encodeOption (encodeList (encodePlaneInput P))
        (next (input, adaptiveAnswerTrace next oracle input round))).length ≤
        bound.eval input.length
  responseLengthBound : ∃ bound : Polynomial ℕ,
    ∀ (input : List Bool) (round : ℕ),
      round ≤ roundPolynomial.eval input.length →
      (encodeList (encodeList (encodeValue P))
        (adaptiveAnswerTrace next oracle input round)).length ≤
        bound.eval input.length
  correct : ∀ input : List Bool,
    recover (input,
      adaptiveAnswerTrace next oracle input
        (roundPolynomial.eval input.length)) = source input

/-- #P-hardness under polynomial-time adaptive exact oracle
reductions. A source-only truth-table reduction is also accepted as a
stronger certificate. -/
def IsTuringHard {d : ℕ} (P : Presentation d) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (TruthTableReduction P problem.count) ∨
      Nonempty (AdaptiveOracleReduction P
        (fun query => holant P.palette query.val) problem.count)

/-- An exact polynomial-time evaluator for every well-formed planar input.
Its output is the rational-coordinate representation in the fixed field. -/
def HasPolynomialTimeAlgorithm {d : ℕ} (P : Presentation d) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (encodePlaneInput P) (encodeValue P)
    (fun input : PlaneInput P => holant P.palette input.val))

end SymPlGH.Statement
