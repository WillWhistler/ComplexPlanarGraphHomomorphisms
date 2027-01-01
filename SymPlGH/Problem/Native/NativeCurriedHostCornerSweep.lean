module

public import SymPlGH.Problem.Native.NativeBareCornerReplay
public import SymPlGH.Problem.Native.NativeCurriedHostRoster

/-!
# Bring the two original black-face corners together

A trailing corner visits the first arc from right to left. At
an opposite fringe it carries the inverse passage of that same
old cut. Product nodes contract both the old intermediate
coordinate and the intermediate corner colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry Matrix
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}

local notation "H" => PlacedCheckerboardSource.matrix (sources one)

/-- The based contour reads the original projector at its
selected shore and colour. -/
def nativeBareCorner (matrix : Matrix I I ℂ) (side : Bool) (i : I) : Matrix I I ℂ :=
  if side then checkerboardColumnProjection matrix i else checkerboardRowProjection i

namespace NativeHostFringeAt

variable {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}

/-- This is the fringe read after a trailing physical corner
uses its actual inverse passage. On the same shore the output
colour stays fixed and there is no old crossing. -/
def trailingCornerFactor (F : NativeHostFringeAt (sources := sources) (one := one) host)
    (corner : Bool) (i j : I) : Matrix I I ℂ :=
  if corner = side then if i = j then F.hostFactor else 0
  else
    let pass := if corner then F.entry.packet.right.operator else F.entry.packet.left.operator
    ∑ t, passᴴ (j,t) (F.input,i) • ({F with input := t} : NativeHostFringeAt host).hostFactor

end NativeHostFringeAt

namespace SavedHostTree

open SymPlGH.Record.NativeHostStripPath

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

/-- Open value of the first arc while the old corner uses the
first argument colour and leaves at the second argument colour. -/
def sweptCornerValue (tree : SavedHostTree) (path : List (NativeArchivedHostStrip words letters sources one))
    (t s : Carrier path) (corner : Bool) (i j : I) : Matrix I I ℂ :=
  match tree with
  | .leaf none _ => if t = s ∧ i = j then 1 else 0
  | .leaf (some f) _ => ((fringe f).throughStrips L V (atEnds path t s)).trailingCornerFactor corner i j
  | .unary address _ child =>
    let strip := directory address
    sweptCornerValue child (strip :: path) (strip.target,t) (strip.source,s) corner i j
  | .binary _ _ first last => ∑ m : Carrier path, ∑ k : I,
      sweptCornerValue first path t m corner k j * sweptCornerValue last path m s corner i k
termination_by structural tree

end SavedHostTree

end SymPlGH.Record
