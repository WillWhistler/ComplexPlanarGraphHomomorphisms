module

public import SymPlGH.Bridge.Palette.PaletteHomogeneousBoundaryClosure
public import SymPlGH.Diagram.OrderedGadgetMiddleFoldFullPlanarity
public import SymPlGH.Bridge.Palette.PaletteAlternatingMiddleFold

/-!
# Closing arbitrary opposite boundary words

A palette source and a context have opposite colours when their ordered
boundaries are glued in reverse. The nested middle fold closes each
adjacent opposite pair, preserving palette labels and planarity. Its
value equals the algebraic reversed-boundary contraction and is
recoverable from an actual planar Holant input.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

def mirrorColour (word : ℕ → Bool) (width index : ℕ) : Bool :=
  if index < width then word index
  else !word (width + width - 1 - index)

theorem mirrorColour_central_left (word : ℕ → Bool) (k : ℕ) :
    mirrorColour word (k+1) k = word k := by
  simp [mirrorColour]

theorem mirrorColour_central_right (word : ℕ → Bool) (k : ℕ) :
    mirrorColour word (k+1) (k+1) = !word k := by
  simp [mirrorColour]

private theorem mirrorColour_survivor (word : ℕ → Bool) (k old new : ℕ)
    (hleft : old ≠ k) (hright : old ≠ k+1)
    (hnew : new = if old < k then old else old - 2) :
    mirrorColour word (k+1) old = mirrorColour word k new := by
  by_cases hbefore : old < k
  · have heq : new = old := by simpa [hbefore] using hnew
    rw [heq]
    simp [mirrorColour, hbefore, show old < k+1 by omega]
  · have hlarge : k+2 ≤ old := by omega
    have heq : new = old - 2 := by simpa [hbefore] using hnew
    rw [heq]
    have hnot : ¬ old < k+1 := by omega
    have hnot2 : ¬ old-2 < k := by omega
    simp only [mirrorColour, ite_eq_right hnot, ite_eq_right hnot2]
    have hidx : (k+1)+(k+1)-1-old = k+k-1-(old-2) := by omega
    rw [hidx]

/-- A doubled boundary has opposite colours at ports joined by the nested fold. -/
def IsMirrorWord {width : ℕ}
    {source : OrderedGadget F d (0 + width + width + 0)}
    (cert : PaletteFlagGadget palette source)
    (word : ℕ → Bool) : Prop :=
  ∀ boundary : Fin source.shape.boundaryCount,
    cert.boundaryColour boundary = mirrorColour word width boundary.val

private theorem isMirrorWord_castPortCount_of_word
    {width m : ℕ}
    {source : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette source)
    (word : ℕ → Bool)
    (hcount : m = 0 + width + width + 0)
    (hword : ∀ port : Fin m,
      cert.typedColour port = mirrorColour word width port.val) :
    (cert.castPortCount hcount).IsMirrorWord word := by
  cases hcount
  intro boundary
  have h := hword (source.boundaryEquiv boundary)
  change cert.boundaryColour boundary =
    mirrorColour word width boundary.val
  change cert.boundaryColour
    (source.codePort (source.boundaryEquiv boundary)) =
      mirrorColour word width (source.boundaryEquiv boundary).val at h
  rw [show source.codePort (source.boundaryEquiv boundary) = boundary
    from source.boundaryEquiv.symm_apply_apply boundary] at h
  rw [source.boundaryEquiv_val boundary] at h
  exact h

/-- Certify the next adjacent pair of a mirrored, mixed-colour boundary. -/
def mirrorStep (k : ℕ) (word : ℕ → Bool)
    {source : OrderedGadget F d (0 + (k+1) + (k+1) + 0)}
    (cert : PaletteFlagGadget palette source)
    (hmirror : cert.IsMirrorWord word) :
    PaletteFlagGadget palette (source.middleStep 0 0 k) := by
  let first := OrderedGadget.middleLeftIndex 0 0 k
  let second := OrderedGadget.middleRightIndex 0 0 k
  have hopposite : cert.boundaryColour (source.codePort first) ≠
      cert.boundaryColour (source.codePort second) := by
    have hfirst := hmirror (source.codePort first)
    have hsecond := hmirror (source.codePort second)
    rw [codePort_val] at hfirst hsecond
    simp only [first, second, OrderedGadget.middleLeftIndex,
      OrderedGadget.middleRightIndex,
      Nat.zero_add, mirrorColour_central_left,
      mirrorColour_central_right] at hfirst hsecond
    simp only [first, second, OrderedGadget.middleLeftIndex,
      OrderedGadget.middleRightIndex, Nat.zero_add] at *
    rw [hfirst, hsecond]
    cases word k <;> decide
  let closed := cert.closePair first second
    (OrderedGadget.middleLeftIndex_ne_rightIndex 0 0 k) hopposite
  exact closed.castPortCount (by omega)

/-- A mirror step keeps the colour word a mirror word. -/
theorem mirrorStep_isMirrorWord (k : ℕ) (word : ℕ → Bool)
    {source : OrderedGadget F d (0 + (k+1) + (k+1) + 0)}
    (cert : PaletteFlagGadget palette source)
    (hmirror : cert.IsMirrorWord word) :
    (cert.mirrorStep k word hmirror).IsMirrorWord word := by
  let first := OrderedGadget.middleLeftIndex 0 0 k
  let second := OrderedGadget.middleRightIndex 0 0 k
  let p := source.codePort first
  let q := source.codePort second
  let hd := OrderedGadget.middleLeftIndex_ne_rightIndex 0 0 k
  let e := removeTwoEquivOfDistinct p q (source.codePort_ne hd)
  let closed := cert.closePair first second hd
    (by
      have hfirst := hmirror p
      have hsecond := hmirror q
      simp only [p, q, codePort_val, first, second,
        OrderedGadget.middleLeftIndex,
        OrderedGadget.middleRightIndex, Nat.zero_add,
        mirrorColour_central_left,
        mirrorColour_central_right] at hfirst hsecond
      simp only [first, second,
        OrderedGadget.middleLeftIndex,
        OrderedGadget.middleRightIndex, Nat.zero_add] at *
      rw [hfirst, hsecond]
      cases word k <;> decide)
  have hword (port : Fin
      ((0 + (k+1) + (k+1) + 0) - 2)) :
      closed.typedColour port = mirrorColour word k port.val := by
    let b := (source.closePair first second hd).codePort port
    let old := (e.symm b).val
    have hleft : old.val ≠ k := by
      intro heq
      have hp : old = p := Fin.ext (by simpa [p, first,
        OrderedGadget.middleLeftIndex, codePort_val] using heq)
      exact (e.symm b).property.1 hp
    have hright : old.val ≠ k+1 := by
      intro heq
      have hq : old = q := Fin.ext (by simpa [q, second,
        OrderedGadget.middleRightIndex, codePort_val] using heq)
      exact (e.symm b).property.2 hq
    have hcompress := compressTwo_removeTwoEquivOfDistinct_symm_val
      p q (source.codePort_ne hd) b
    change compressTwo p.val q.val old.val = b.val at hcompress
    have hnew : port.val =
        if old.val < k then old.val else old.val - 2 := by
      have hpval : p.val = k := by
        simp [p, first, OrderedGadget.middleLeftIndex]
      have hqval : q.val = k+1 := by
        simp [q, second, OrderedGadget.middleRightIndex]
      rw [hpval, hqval] at hcompress
      have hbval : b.val = port.val :=
        PaletteFlagGadget.codePort_val
          (gadget := source.closePair first second hd) port
      rw [hbval] at hcompress
      by_cases hbefore : old.val < k
      · have hpbelow : ¬ k < old.val := by omega
        have hqbelow : ¬ k+1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_false, Nat.zero_add, Nat.sub_zero] at hcompress
        simpa [hbefore] using hcompress.symm
      · have hlarge : k+2 ≤ old.val := by omega
        have hpbelow : k < old.val := by omega
        have hqbelow : k+1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_true] at hcompress
        simpa [hbefore] using hcompress.symm
    have hcolour := hmirror old
    have hsurvive := mirrorColour_survivor word k old.val
      port.val hleft hright hnew
    change cert.boundaryColour old =
      mirrorColour word (k+1) old.val at hcolour
    change cert.boundaryColour old = mirrorColour word k port.val
    exact hcolour.trans hsurvive
  have hcount : (0 + (k+1) + (k+1) + 0) - 2 =
      0 + k + k + 0 := by omega
  change (closed.castPortCount hcount).IsMirrorWord word
  exact isMirrorWord_castPortCount_of_word closed word hcount hword

/-- Close every pair of a mirrored boundary while retaining the fixed palette. -/
def mirrorFold (word : ℕ → Bool) : (width : ℕ) →
    {source : OrderedGadget F d (0 + width + width + 0)} →
    (cert : PaletteFlagGadget palette source) →
    cert.IsMirrorWord word →
    PaletteFlagGadget palette (source.middleFold 0 0 width)
  | 0, _, cert, _ => cert.castPortCount (by omega)
  | width + 1, _, cert, hmirror =>
      mirrorFold word width (cert.mirrorStep width word hmirror)
        (mirrorStep_isMirrorWord width word cert hmirror)

end SymPlGH.Bridge.PaletteFlagGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d n : ℕ}

/-- Extend a finite boundary colour word to natural indices. Only indices
below the boundary width are read by a mirror closure. -/
def colourWordNat (colour : Fin n → Bool) (index : ℕ) : Bool :=
  if h : index < n then colour ⟨index, h⟩ else false

/-- Juxtaposing a source with its reversed opposite context gives the
mirrored colour pattern required by nested closure. -/
theorem formal_mirror_initial
    (palette : Palette F d) (colour : Fin n → Bool)
    (source : PaletteFormalBoundary palette colour)
    (context : PaletteFormalBoundary palette
      (oppositeReversedWord colour)) :
    let firstCert := source.cert.castPortCount (Nat.zero_add n).symm
    let secondCert := context.cert.castPortCount (Nat.add_zero n).symm
    ((firstCert.juxtapose secondCert).castPortCount
      (by omega : (0+n)+(n+0) = 0+n+n+0)).IsMirrorWord
        (colourWordNat colour) := by
  dsimp
  let firstCert := source.cert.castPortCount (Nat.zero_add n).symm
  let secondCert := context.cert.castPortCount (Nat.add_zero n).symm
  let unionCert := firstCert.juxtapose secondCert
  let hcount : (0+n)+(n+0) = 0+n+n+0 := by omega
  change (unionCert.castPortCount hcount).IsMirrorWord
    (colourWordNat colour)
  apply PaletteFlagGadget.isMirrorWord_castPortCount_of_word
  intro port
  have hconcat := congrFun
    (PaletteFlagGadget.typedColour_juxtapose firstCert secondCert) port
  refine Fin.addCases (fun first => ?_) (fun second => ?_) port
  · let firstN : Fin n := Fin.cast (Nat.zero_add n) first
    have hsrc := congrFun source.word firstN
    change source.cert.typedColour firstN = colour firstN at hsrc
    have hpart := congrFun
      (PaletteFlagGadget.typedColour_juxtapose firstCert secondCert)
      (Fin.castAdd (n+0) first)
    rw [Fin.append_left] at hpart
    have hcast := congrFun
      (PaletteFlagGadget.typedColour_castPortCount_general
        source.cert (Nat.zero_add n).symm) first
    change firstCert.typedColour first = source.cert.typedColour firstN at hcast
    rw [hpart, hcast, hsrc]
    have hlt : first.val < n := by simpa using first.isLt
    simp only [Fin.val_castAdd, PaletteFlagGadget.mirrorColour,
      hlt, ite_true, colourWordNat]
    apply congrArg colour
    exact Fin.ext rfl
  · have hctx := congrFun context.word second
    change context.cert.typedColour second =
      oppositeReversedWord colour second at hctx
    have hpart := congrFun
      (PaletteFlagGadget.typedColour_juxtapose firstCert secondCert)
      (Fin.natAdd (0+n) second)
    rw [Fin.append_right] at hpart
    change unionCert.typedColour (Fin.natAdd (0+n) second) =
      context.cert.typedColour second at hpart
    rw [hpart, hctx]
    have hidx : n+n-1-(n+second.val) = (Fin.rev second).val := by
      simp only [Fin.val_rev]
      omega
    have hnot : ¬ n+second.val < n := by omega
    simp only [PaletteFlagGadget.mirrorColour, Fin.val_natAdd,
      Nat.zero_add, hnot, ite_false]
    rw [hidx]
    change (!colour (Fin.rev second)) =
      !colourWordNat colour (Fin.rev second).val
    congr 1
    have hn : 0 < n := by have := second.isLt; omega
    simp [colourWordNat, hn]
    apply congrArg colour
    exact Fin.ext rfl

end SymPlGH.Bridge

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d n : ℕ}

/-- The actual labelled closed gadget obtained by joining a source and
an opposite reversed context. Its certificate records all inherited
vertex labels and flag colours, including boundary-free components. -/
def formalMixedClosedCert
    (palette : Palette F d) (colour : Fin n → Bool)
    (source : PaletteFormalBoundary palette colour)
    (context : PaletteFormalBoundary palette
      (oppositeReversedWord colour)) :
    PaletteFlagGadget palette
      ((source.gadget.castPortCount (Nat.zero_add n).symm).rectangularVerticalCompose
        (context.gadget.castPortCount (Nat.add_zero n).symm)) := by
  let firstCert := source.cert.castPortCount (Nat.zero_add n).symm
  let secondCert := context.cert.castPortCount (Nat.add_zero n).symm
  let hcount : (0+n)+(n+0) = 0+n+n+0 := by omega
  let combined := (firstCert.juxtapose secondCert).castPortCount hcount
  have hmirror : combined.IsMirrorWord (colourWordNat colour) :=
    formal_mirror_initial palette colour source context
  exact combined.mirrorFold (colourWordNat colour) n hmirror

/-- A pair of formal diagrams with opposite reversed boundary words
closes to a genuine planar scalar diagram of the same palette. -/
theorem formal_mixed_closed_mem
    (palette : Palette F d) (colour : Fin n → Bool)
    (source : PaletteFormalBoundary palette colour)
    (context : PaletteFormalBoundary palette
      (oppositeReversedWord colour)) :
    ((source.gadget.castPortCount (Nat.zero_add n).symm).rectangularVerticalCompose
      (context.gadget.castPortCount (Nat.add_zero n).symm)) ∈
      (paletteRectangularGadgetClass palette).allowed 0 0 := by
  let first := source.gadget.castPortCount (Nat.zero_add n).symm
  let second := context.gadget.castPortCount (Nat.add_zero n).symm
  refine ⟨rectangularVerticalCompose_isComponentwiseOuterPlane
    first second
    (castPortCount_isComponentwiseOuterPlane _ _ source.planar)
    (castPortCount_isComponentwiseOuterPlane _ _ context.planar), ?_⟩
  refine ⟨formalMixedClosedCert palette colour source context, ?_⟩
  funext port
  exact port.elim0

end SymPlGH.Bridge
