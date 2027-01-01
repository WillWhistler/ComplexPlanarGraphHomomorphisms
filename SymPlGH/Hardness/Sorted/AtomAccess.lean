module

public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# Paid access to a palette of atoms

Theorem 28.6: the palette `{D, T, T⁺}` on the bit labels has
nonhard plane CSP. A palette of atoms on a finite set of colours is a
plane Holant problem (`SymPlGH.Statement.Presentation d`, atoms on the
left, equalities of small degree on the right). `AtomPaletteAccess host P`
says that its value on every plane input is computed by one costed finite
query of the public problem `host`. For the compressed palette of a
sorted sheet at one block this is supplied by the uncompressed network of
Theorem 28.6; its restriction to graphs whose atoms are binary gives the access
`PaletteAccess` of Theorem 21.8.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open SymPlGH.Bridge SymPlGH.Reduction.Exact PlanarHom.Complexity

/-- The plane Holant problem of the atom palette `P` is evaluated by one
costed finite query of the public problem `host`. -/
def AtomPaletteAccess {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) : Prop :=
  Nonempty (StructuredFiniteQuery (planeInputBitEncoding P)
    SymPlGH.GHStatement.publicInputBits.toFinEncoding (valueBitEncoding P)
    (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
    (planarHolantTarget P) (SymPlGH.GHStatement.value host))

end SymPlGH.Hardness.Sorted
