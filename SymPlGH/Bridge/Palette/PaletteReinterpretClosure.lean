module

public import SymPlGH.Bridge.Palette.PaletteMirrorClosure
/-!
# Reinterpreting actual palette closures

A change of coefficients that preserves indexed signature arities commutes
with the concrete operations used to close an arbitrary typed boundary.
The commutation is syntactic; it does not assert equality of values.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
variable {K L : Type} [Field K] [Field L] {d n m : ℕ}
variable {first : Palette K d} {second : Palette L d}
variable {gadget : OrderedGadget K d n}

/-- Reinterpretation commutes with casting the port count. -/
theorem reinterpretedGadget_castPortCount (cert : PaletteFlagGadget first gadget) (h : n = m) :
    (cert.castPortCount h).reinterpretedGadget second =
      (cert.reinterpretedGadget second).castPortCount h := by
  cases h
  rfl

/-- Reinterpretation commutes with closing a pair of ports. -/
theorem reinterpretedGadget_closePair (cert : PaletteFlagGadget first gadget)
    (p q : Fin n) (hpq : p ≠ q)
    (hop : cert.boundaryColour (gadget.codePort p) ≠
      cert.boundaryColour (gadget.codePort q)) :
    (cert.closePair p q hpq hop).reinterpretedGadget second =
      (cert.reinterpretedGadget second).closePair p q hpq := by
  rfl

private theorem cast_signature {a b : ℕ} (h : b = a)
    (label : Bool × ℕ) :
    SymPlGH.Tensor.castArity h
      (closedPaletteSignature second a label) =
      closedPaletteSignature second b label := by
  cases h
  rfl

/-- Reinterpretation commutes with juxtaposition. -/
theorem reinterpretedGadget_juxtapose {other : OrderedGadget K d m}
    (cert : PaletteFlagGadget first gadget)
    (otherCert : PaletteFlagGadget first other) :
    (cert.juxtapose otherCert).reinterpretedGadget second =
      (cert.reinterpretedGadget second).juxtapose
        (otherCert.reinterpretedGadget second) := by
  unfold PaletteFlagGadget.reinterpretedGadget OrderedGadget.juxtapose
  congr 1
  funext vertex
  refine Fin.addCases (fun old => ?_) (fun old => ?_) vertex
  · simp only [PaletteFlagGadget.juxtapose,
        ShapeCode.disjointUnionSignature, Fin.addCases_left]
    have harity := ShapeCode.disjointUnion_arity_castAdd
      gadget.shape other.shape old
    exact (cast_signature (second := second) harity (cert.labels old)).symm
  · simp only [PaletteFlagGadget.juxtapose,
        ShapeCode.disjointUnionSignature, Fin.addCases_right]
    have harity := ShapeCode.disjointUnion_arity_natAdd
      gadget.shape other.shape old
    exact (cast_signature (second := second) harity (otherCert.labels old)).symm

/-- Reinterpretation commutes with a mirror step. -/
theorem reinterpretedGadget_mirrorStep (word : ℕ → Bool) (k : ℕ)
    {source : OrderedGadget K d (0+(k+1)+(k+1)+0)}
    (cert : PaletteFlagGadget first source)
    (hm : cert.IsMirrorWord word) :
    (cert.mirrorStep k word hm).reinterpretedGadget second =
      (cert.reinterpretedGadget second).middleStep 0 0 k := by
  unfold PaletteFlagGadget.mirrorStep OrderedGadget.middleStep
  dsimp only
  rw [reinterpretedGadget_castPortCount, reinterpretedGadget_closePair]

/-- Reinterpretation commutes with the mirror fold. -/
theorem reinterpretedGadget_mirrorFold (word : ℕ → Bool) (width : ℕ)
    {source : OrderedGadget K d (0+width+width+0)}
    (cert : PaletteFlagGadget first source)
    (hm : cert.IsMirrorWord word) :
    (cert.mirrorFold word width hm).reinterpretedGadget second =
      (cert.reinterpretedGadget second).middleFold 0 0 width := by
  induction width with
  | zero => rfl
  | succ width ih =>
      change
        ((cert.mirrorStep width word hm).mirrorFold word width
          (cert.mirrorStep_isMirrorWord width word hm)).reinterpretedGadget second =
          (cert.reinterpretedGadget second).middleFold 0 0 (width+1)
      rw [ih]
      congr 1
      exact reinterpretedGadget_mirrorStep word width cert hm

end SymPlGH.Bridge.PaletteFlagGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {K L : Type} [Field K] [Field L] {d n : ℕ}

/-- Reinterpreting the certified mixed closure produces exactly the
closure of the two reinterpreted open gadgets. -/
theorem formalMixedClosedCert_reinterpretedGadget
    (first : Palette K d) (second : Palette L d)
    (colour : Fin n → Bool)
    (source : PaletteFormalBoundary first colour)
    (context : PaletteFormalBoundary first
      (oppositeReversedWord colour)) :
    (formalMixedClosedCert first colour source context).reinterpretedGadget second =
      ((source.cert.reinterpretedGadget second).castPortCount
        (Nat.zero_add n).symm).rectangularVerticalCompose
      ((context.cert.reinterpretedGadget second).castPortCount
        (Nat.add_zero n).symm) := by
  let firstCert := source.cert.castPortCount (Nat.zero_add n).symm
  let secondCert := context.cert.castPortCount (Nat.add_zero n).symm
  let hcount : (0+n)+(n+0) = 0+n+n+0 := by omega
  let combined := (firstCert.juxtapose secondCert).castPortCount hcount
  have hmirror : combined.IsMirrorWord (colourWordNat colour) :=
    formal_mirror_initial first colour source context
  change (combined.mirrorFold (colourWordNat colour) n hmirror).reinterpretedGadget second =
    ((source.cert.reinterpretedGadget second).castPortCount
      (Nat.zero_add n).symm).rectangularVerticalCompose
    ((context.cert.reinterpretedGadget second).castPortCount
      (Nat.add_zero n).symm)
  rw [PaletteFlagGadget.reinterpretedGadget_mirrorFold]
  unfold OrderedGadget.rectangularVerticalCompose
  rw [PaletteFlagGadget.reinterpretedGadget_castPortCount,
    PaletteFlagGadget.reinterpretedGadget_juxtapose,
    PaletteFlagGadget.reinterpretedGadget_castPortCount,
    PaletteFlagGadget.reinterpretedGadget_castPortCount]

end SymPlGH.Bridge
