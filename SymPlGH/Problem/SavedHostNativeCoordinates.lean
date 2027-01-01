module

public import SymPlGH.Problem.SavedHostSignedNativeWord

/-!
# Read the original host value on its complete native carrier

A decoder reads its originally selected column. The two ends of a
saved strip occupy the dual and forward factors of the same paid
word, with the child's complete carrier between them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

theorem cat_index (A B : NativeSourceOneSegment sources one) :
    (A.cat L V B).val.Index = (A.val.Index × B.val.Index) := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,ha,hb⟩
  rcases B with ⟨⟨c,d,m,v,q,Y,G⟩,hc,hd⟩
  change a = one at ha
  change b = one at hb
  change c = one at hc
  change d = one at hd
  subst a b c d
  rfl

theorem dual_index (A : NativeSourceOneSegment sources one) : A.dual.val.Index = A.val.Index := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,ha,hb⟩
  change a = one at ha
  change b = one at hb
  subst a b
  rfl

/-- In the addressed join the coordinates occur in the two
original operand charts, with their literal parent association. -/
def catCoordinates (A B : NativeSourceOneSegment sources one) :
    (A.cat L V B).val.Index ≃ A.val.Index × B.val.Index := Equiv.cast (cat_index L V A B)

/-- A genuine mate keeps the same old carrier coordinates. -/
def dualCoordinates (A : NativeSourceOneSegment sources one) :
    A.dual.val.Index ≃ A.val.Index := Equiv.cast (dual_index A)

end SymPlGH.TwoSorted.NativeSourceOneSegment

namespace SymPlGH.Record.SavedHostTree

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

/-- The placed word of a saved host tree. -/
abbrev savedHostPlacedWord (tree : SavedHostTree) :=
  tree.nativePassageWord L V directory (fun f => (fringe f).entry.sourceOneSegment)

local notation "word" => savedHostPlacedWord L V directory fringe

/-- Read the host coefficient at an arbitrary choice on that exact
old carrier. A strip uses the two coordinates of one original
packet, and every child stays in its printed product position. -/
def nativeWordValue : (tree : SavedHostTree) → (word tree).val.Index → Matrix I I ℂ
  | .leaf none _, _ => 1
  | .leaf (some f) _, x => ({fringe f with input := x} : NativeHostFringeAt _).hostFactor
  | .unary address _ child, x =>
    let strip := directory address
    let X := strip.sourceOneSegment
    let Y := word child
    let ends := X.dual.catCoordinates L V (Y.cat L V X) x
    let own := Y.catCoordinates L V X ends.2
    strip.packet.sourceOneArchiveRead.whole.block (X.dualCoordinates ends.1) own.2
      (nativeWordValue child own.1)
  | .binary _ _ first last, x =>
    let ends := (word first).catCoordinates L V (word last) x
    nativeWordValue first ends.1 * nativeWordValue last ends.2

end SymPlGH.Record.SavedHostTree
