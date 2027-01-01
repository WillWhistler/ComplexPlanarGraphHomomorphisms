module

public import SymPlGH.Problem.Native.NativeHostFringeStripWords
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedArcs

/-!
# Read an opened host product with placed decoders at its leaves

The strips along a leaf path have their own old tensor coordinates.
At a product node the two children share the same intermediate
coordinate. At an identity leaf the two coordinates must coincide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}

namespace NativeArchivedHostStrip

/-- Select coordinates on the same packet and ordered cut. -/
def withEnds (strip : NativeArchivedHostStrip words letters sources one) (output input : strip.Carrier) : NativeArchivedHostStrip words letters sources one :=
  { strip with target := output, source := input }

end NativeArchivedHostStrip

namespace NativeHostStripPath

/-- The carrier reads the old strips in order from the new leaf
outwards. The empty path is the identity on the host. -/
@[reducible] def Carrier : List (NativeArchivedHostStrip words letters sources one) → Type
  | [] => Unit
  | first :: rest => first.Carrier × Carrier rest

/-- The carriers of every path are finite. -/
instance finiteCarrier : (path : List (NativeArchivedHostStrip words letters sources one)) → Fintype (Carrier path)
  | [] => inferInstanceAs (Fintype Unit)
  | first :: rest =>
    letI := finiteCarrier rest
    inferInstanceAs (Fintype (first.Carrier × Carrier rest))

/-- The carriers of every path have decidable equality. -/
instance equalCarrier : (path : List (NativeArchivedHostStrip words letters sources one)) → DecidableEq (Carrier path)
  | [] => inferInstanceAs (DecidableEq Unit)
  | first :: rest =>
    letI := equalCarrier rest
    inferInstanceAs (DecidableEq (first.Carrier × Carrier rest))

/-- Both old coordinate tuples refer to the same literal
placed packets. -/
def atEnds : (path : List (NativeArchivedHostStrip words letters sources one)) → Carrier path → Carrier path → List (NativeArchivedHostStrip words letters sources one)
  | [], _, _ => []
  | first :: rest, t, s => first.withEnds t.1 s.1 :: atEnds rest t.2 s.2

def identityPassage : RegularHostProductPassage (K := ℂ)
    (fun side => hostRegularVector (checkerboardRegularHost (sources one).matrix side)) Unit where
  whole := {
    block := fun _ _ => LinearMap.id
    unit := by intro t s; cases t; cases s; simp
    product := by intro t s f g; simp }
  shore := fun _ _ _ a => a
  read := by intro side t s a; rfl

/-- The path crosses its first strip and then all remaining
strips in their recorded tensor order. -/
def crossing : (path : List (NativeArchivedHostStrip words letters sources one)) → RegularHostProductPassage (K := ℂ)
    (fun side => hostRegularVector (checkerboardRegularHost (sources one).matrix side)) (Carrier path)
  | [] => identityPassage
  | first :: rest => first.packet.sourceOneArchiveRead.successive (crossing rest)

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

end NativeHostStripPath

/-- Left and right leaves retain the physical encoder of their
own shore. -/
def nativeFringeControl (L : CheckerboardEncoderControl R false lc embed)
    (V : CheckerboardEncoderControl R true rc embed) (side : Bool) :
    CheckerboardEncoderControl R side (if side then rc else lc) embed := by
  cases side
  · exact L
  · exact V

namespace SavedHostTree

open SymPlGH.Record.NativeHostStripPath

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

/-- Interpret the literal opened tree by its curried placed
leaves, with shared old coordinates at every multiplication.
This equality of matrix entries uses finite sums over the internal
coordinates of the displayed network. -/
def curriedValue (tree : SavedHostTree) (path : List (NativeArchivedHostStrip words letters sources one)) (t s : Carrier path) : Matrix I I ℂ :=
  match tree with
  | .leaf none _ => if t = s then 1 else 0
  | .leaf (some f) _ => (NativeHostFringeAt.throughStrips L V (fringe f) (atEnds path t s)).hostFactor
  | .unary address _ child =>
    let strip := directory address
    curriedValue child (strip :: path)
      (show Carrier (strip :: path) from (strip.target,t))
      (show Carrier (strip :: path) from (strip.source,s))
  | .binary _ _ first rest =>
    ∑ m : Carrier path, curriedValue first path t m * curriedValue rest path m s
termination_by structural tree

/-- The original read of a fringe. -/
def originalRead (f : ArchivedHostFringe) : I → ℂ := (fringe f).entry.placement.decoder.col (fringe f).input

end SavedHostTree

end SymPlGH.Record
