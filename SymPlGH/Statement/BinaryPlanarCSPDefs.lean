module

public import SymPlGH.Statement.PlanarCountingCore

/-! Exact encodings for finite planar languages of unary and binary constraints. -/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

/-- One ordered unary or binary constraint. A binary table is not assumed
symmetric: slot zero and slot one remain distinct. -/
structure Signature (K : Type) (d : ℕ) where
  arity : ℕ
  arity_one_or_two : arity = 1 ∨ arity = 2
  table : (Fin arity → Fin d) → K

/-- A finite list of unary and binary signatures. -/
abbrev Palette (K : Type) (d : ℕ) := List (Signature K d)

/-- Apply a ring homomorphism to the table of a signature. -/
def Signature.map {K L : Type} [NonAssocSemiring K]
    [NonAssocSemiring L] {d : ℕ} (f : K →+* L)
    (s : Signature K d) : Signature L d where
  arity := s.arity
  arity_one_or_two := s.arity_one_or_two
  table x := f (s.table x)

/-- Apply a ring homomorphism to every signature of a palette. -/
def Palette.map {K L : Type} [NonAssocSemiring K]
    [NonAssocSemiring L] {d : ℕ} (f : K →+* L)
    (p : Palette K d) : Palette L d :=
  List.map (Signature.map f) p

/-- A fixed exact presentation of a finite unary/binary palette. -/
structure Presentation (d : ℕ) where
  field : ExactFieldPresentation
  palette : Palette field.K d

/-- The palette of a presentation with its values in `Qbar`. -/
noncomputable def Presentation.denotation {d : ℕ} (P : Presentation d) :
    Palette Qbar d :=
  Palette.map P.field.intoQbar P.palette

/-- An occurrence names a palette entry and gives its variables in slot
order. The same variable may occupy both slots of a binary constraint. -/
structure ConstraintOccurrence (variableCount : ℕ) where
  label : ℕ
  args : List (Fin variableCount)

/-- The variable vertices and constraint occurrences of a counting CSP
instance. Repeated occurrences of the same signature are distinct. -/
structure RawCode where
  variableCount : ℕ
  constraints : List (ConstraintOccurrence variableCount)

/-- Every constraint of the code uses a palette label whose arity matches its argument list. -/
def RawCode.WellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode) : Prop :=
  ∀ c : Fin code.constraints.length,
    ∃ h : (code.constraints.get c).label < palette.length,
      (code.constraints.get c).args.length =
        (palette.get ⟨(code.constraints.get c).label, h⟩).arity

/-- The incidence edge type keeps one edge for each constraint slot. Thus
an `(x,x)` binary occurrence gives two parallel incidence edges. -/
abbrev IncidenceEdge (code : RawCode) :=
  Σ c : Fin code.constraints.length,
    Fin (code.constraints.get c).args.length

/-- The bipartite variable-constraint incidence graph of a code. -/
def RawCode.incidenceGraph (code : RawCode) :
    MultiGraph (Fin code.variableCount ⊕ Fin code.constraints.length)
      (IncidenceEdge code) where
  src e := Sum.inl ((code.constraints.get e.1).args.get e.2)
  dst e := Sum.inr e.1

/-- Planarity means that the variable-constraint incidence multigraph has
a crossing-free plane drawing. The local slot order remains part of the
constraint occurrence, even though no cyclic rotation is supplied. -/
def RawCode.IsPlane (code : RawCode) : Prop :=
  code.incidenceGraph.IsPlane

/-- The value of one occurrence; malformed occurrences are assigned zero,
and the actual input type below requires well-formedness. -/
def occurrenceValue {K : Type} [Zero K] {d n : ℕ}
    (palette : Palette K d) (assignment : Fin n → Fin d)
    (c : ConstraintOccurrence n) : K :=
  if hlabel : c.label < palette.length then
    let s := palette.get ⟨c.label, hlabel⟩
    if harity : c.args.length = s.arity then
      s.table (fun i => assignment
        (c.args.get ⟨i.val, by simp [harity, i.isLt]⟩))
    else 0
  else 0

/-- Well-formed codes whose incidence graph is plane. -/
abbrev PlaneInput {d : ℕ} (P : Presentation d) :=
  {code : RawCode // code.WellFormed P.palette ∧ code.IsPlane}

/-- Sum over all variable assignments, multiplying each occurrence's
ordered table entry. Isolated variables contribute a factor of `d`. -/
noncomputable def value {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) : P.field.K := by
  classical
  exact ∑ assignment : Fin input.val.variableCount → Fin d,
    ∏ c : Fin input.val.constraints.length,
      occurrenceValue P.palette assignment (input.val.constraints.get c)

/-- A terminal marker makes each variable index self-delimiting inside an
occurrence's ordered argument list. -/
def encodeVariable {n : ℕ} (v : Fin n) : List Alphabet :=
  encodeNat v.val ++ [Computability.Γ'.ket]

/-- The encoding of a constraint occurrence: its label and its argument list. -/
def encodeConstraintOccurrence {n : ℕ}
    (c : ConstraintOccurrence n) : List Alphabet :=
  encodePair encodeNat
    (encodeList encodeVariable)
    (c.label, c.args)

/-- The encoding of a code: the variable count in unary and the list of constraint occurrences. -/
def encodeRawCode (code : RawCode) : List Alphabet :=
  encodePair encodeUnaryNat
    (encodeList encodeConstraintOccurrence)
    (code.variableCount, code.constraints)

/-- The encoding of a plane input: the encoding of its code. -/
def encodePlaneInput {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) : List Alphabet :=
  encodeRawCode input.val

/-- The planar CSP of the presentation is `#P`-hard under polynomial-time Turing reductions. -/
def IsTuringHard {d : ℕ} (P : Presentation d) : Prop :=
  PlanarCounting.Statement.IsTuringHard
    (encodePlaneInput P) (encodeValue P.field) (value P)

/-- The planar CSP of the presentation is computable in polynomial time. -/
def HasPolynomialTimeAlgorithm {d : ℕ} (P : Presentation d) : Prop :=
  PlanarCounting.Statement.HasPolynomialTimeAlgorithm
    (encodePlaneInput P) (encodeValue P.field) (value P)

end BinaryPlanarCSP.Statement
