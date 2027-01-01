module

public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Palette.PaletteMirrorClosure

/-!
# Partially closing a mirrored mixed-colour interface

The first two boundary blocks are a word and its reversed opposite;
an arbitrary suffix remains exposed. Adjacent middle-pair closure keeps
the suffix and a shorter mirrored interface, including when the suffix
is empty. This is the fixed-palette certificate for partial-context
gluing against an entangled context.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

/-- A mirrored interface followed by an arbitrary unchanged suffix. -/
def mirrorPrefixColour
    (word suffix : ℕ → Bool) (width index : ℕ) : Bool :=
  if index < width then word index
  else if index < width + width then
    !word (width + width - 1 - index)
  else suffix (index - (width + width))

theorem mirrorPrefixColour_central_left
    (word suffix : ℕ → Bool) (k : ℕ) :
    mirrorPrefixColour word suffix (k+1) k = word k := by
  simp [mirrorPrefixColour]

theorem mirrorPrefixColour_central_right
    (word suffix : ℕ → Bool) (k : ℕ) :
    mirrorPrefixColour word suffix (k+1) (k+1) = !word k := by
  simp [mirrorPrefixColour]

private theorem mirrorPrefixColour_survivor
    (word suffix : ℕ → Bool) (k old new : ℕ)
    (hleft : old ≠ k) (hright : old ≠ k+1)
    (hnew : new = if old < k then old else old - 2) :
    mirrorPrefixColour word suffix (k+1) old =
      mirrorPrefixColour word suffix k new := by
  by_cases hbefore : old < k
  · have heq : new = old := by simpa [hbefore] using hnew
    rw [heq]
    simp [mirrorPrefixColour, hbefore, show old < k+1 by omega]
  · have hlarge : k+2 ≤ old := by omega
    have heq : new = old - 2 := by simpa [hbefore] using hnew
    rw [heq]
    have hnot : ¬ old < k+1 := by omega
    have hnot2 : ¬ old-2 < k := by omega
    by_cases hmirror : old < (k+1)+(k+1)
    · have hmirror2 : old-2 < k+k := by omega
      simp only [mirrorPrefixColour, ite_eq_right hnot,
        ite_eq_right hnot2, ite_eq_left hmirror, ite_eq_left hmirror2]
      have hidx : (k+1)+(k+1)-1-old = k+k-1-(old-2) := by omega
      rw [hidx]
    · have htail : ¬ old-2 < k+k := by omega
      simp only [mirrorPrefixColour, ite_eq_right hnot,
        ite_eq_right hnot2, ite_eq_right hmirror, ite_eq_right htail]
      congr 1
      omega

/-- The certificate exposes the mirrored prefix and an arbitrary
suffix word on every boundary flag, not just vertices. -/
def IsMirrorPrefix {width right : ℕ}
    {source : OrderedGadget F d (0+width+width+right)}
    (cert : PaletteFlagGadget palette source)
    (word suffix : ℕ → Bool) : Prop :=
  ∀ boundary : Fin source.shape.boundaryCount,
    cert.boundaryColour boundary =
      mirrorPrefixColour word suffix width boundary.val

/-- Casting the port count keeps a certificate a mirror prefix. -/
theorem isMirrorPrefix_castPortCount_of_word
    {width right m : ℕ}
    {source : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette source)
    (word suffix : ℕ → Bool)
    (hcount : m = 0+width+width+right)
    (hword : ∀ port : Fin m,
      cert.typedColour port =
        mirrorPrefixColour word suffix width port.val) :
    (cert.castPortCount hcount).IsMirrorPrefix word suffix := by
  cases hcount
  intro boundary
  have h := hword (source.boundaryEquiv boundary)
  change cert.boundaryColour boundary =
    mirrorPrefixColour word suffix width boundary.val
  change cert.boundaryColour
    (source.codePort (source.boundaryEquiv boundary)) =
      mirrorPrefixColour word suffix width
        (source.boundaryEquiv boundary).val at h
  rw [show source.codePort (source.boundaryEquiv boundary) = boundary
    from source.boundaryEquiv.symm_apply_apply boundary] at h
  rw [source.boundaryEquiv_val boundary] at h
  exact h

/-- One adjacent contraction of a mirrored prefix preserves all
fixed-palette labels and flag colours. -/
def mirrorPrefixStep (k right : ℕ) (word suffix : ℕ → Bool)
    {source : OrderedGadget F d (0+(k+1)+(k+1)+right)}
    (cert : PaletteFlagGadget palette source)
    (hmirror : cert.IsMirrorPrefix word suffix) :
    PaletteFlagGadget palette (source.middleStep 0 right k) := by
  let first := OrderedGadget.middleLeftIndex 0 right k
  let second := OrderedGadget.middleRightIndex 0 right k
  have hopposite : cert.boundaryColour (source.codePort first) ≠
      cert.boundaryColour (source.codePort second) := by
    have hfirst := hmirror (source.codePort first)
    have hsecond := hmirror (source.codePort second)
    rw [codePort_val] at hfirst hsecond
    simp only [first, second, OrderedGadget.middleLeftIndex,
      OrderedGadget.middleRightIndex, Nat.zero_add,
      mirrorPrefixColour_central_left,
      mirrorPrefixColour_central_right] at hfirst hsecond
    simp only [first, second,
      OrderedGadget.middleLeftIndex,
      OrderedGadget.middleRightIndex, Nat.zero_add] at *
    rw [hfirst, hsecond]
    cases word k <;> decide
  let closed := cert.closePair first second
    (OrderedGadget.middleLeftIndex_ne_rightIndex 0 right k)
    hopposite
  exact closed.castPortCount (by omega)

/-- A mirror prefix step keeps the colour word a mirror prefix. -/
theorem mirrorPrefixStep_isMirrorPrefix
    (k right : ℕ) (word suffix : ℕ → Bool)
    {source : OrderedGadget F d (0+(k+1)+(k+1)+right)}
    (cert : PaletteFlagGadget palette source)
    (hmirror : cert.IsMirrorPrefix word suffix) :
    IsMirrorPrefix (cert.mirrorPrefixStep k right word suffix hmirror)
      word suffix := by
  let first := OrderedGadget.middleLeftIndex 0 right k
  let second := OrderedGadget.middleRightIndex 0 right k
  let p := source.codePort first
  let q := source.codePort second
  let hd := OrderedGadget.middleLeftIndex_ne_rightIndex 0 right k
  let e := removeTwoEquivOfDistinct p q (source.codePort_ne hd)
  let closed := cert.closePair first second hd
    (by
      have hfirst := hmirror p
      have hsecond := hmirror q
      simp only [p, q, codePort_val, first, second,
        OrderedGadget.middleLeftIndex,
        OrderedGadget.middleRightIndex, Nat.zero_add,
        mirrorPrefixColour_central_left,
        mirrorPrefixColour_central_right] at hfirst hsecond
      simp only [first, second,
        OrderedGadget.middleLeftIndex,
        OrderedGadget.middleRightIndex, Nat.zero_add] at *
      rw [hfirst, hsecond]
      cases word k <;> decide)
  have hword (port : Fin
      ((0+(k+1)+(k+1)+right)-2)) :
      closed.typedColour port =
        mirrorPrefixColour word suffix k port.val := by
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
    have hsurvive := mirrorPrefixColour_survivor word suffix k old.val
      port.val hleft hright hnew
    change cert.boundaryColour old =
      mirrorPrefixColour word suffix (k+1) old.val at hcolour
    change cert.boundaryColour old =
      mirrorPrefixColour word suffix k port.val
    exact hcolour.trans hsurvive
  have hcount : (0+(k+1)+(k+1)+right)-2 =
      0+k+k+right := by omega
  change IsMirrorPrefix (closed.castPortCount hcount) word suffix
  exact isMirrorPrefix_castPortCount_of_word
    closed word suffix hcount hword

/-- Close the mirrored interface, retaining the untouched right
boundary word as an actual fixed-palette open gadget. -/
def mirrorPrefixFold (right : ℕ) (word suffix : ℕ → Bool) :
    (width : ℕ) →
    {source : OrderedGadget F d (0+width+width+right)} →
    (cert : PaletteFlagGadget palette source) →
    cert.IsMirrorPrefix word suffix →
    PaletteFlagGadget palette (source.middleFold 0 right width)
  | 0, _, cert, _ => cert.castPortCount (by omega)
  | width+1, _, cert, hmirror =>
      mirrorPrefixFold right word suffix width
        (cert.mirrorPrefixStep width right word suffix hmirror)
        (mirrorPrefixStep_isMirrorPrefix width right word suffix
          cert hmirror)

/-- The mirror prefix fold has the colour of `suffix` at every port. -/
theorem mirrorPrefixFold_typedColour
    (right width : ℕ) (word suffix : ℕ → Bool)
    {source : OrderedGadget F d (0+width+width+right)}
    (cert : PaletteFlagGadget palette source)
    (hmirror : cert.IsMirrorPrefix word suffix) :
    (cert.mirrorPrefixFold right word suffix width hmirror).typedColour =
      fun port : Fin (0+right) => suffix port.val := by
  funext port
  let folded := cert.mirrorPrefixFold right word suffix width hmirror
  have hfold : IsMirrorPrefix (width := 0) (right := right)
      folded word suffix := by
    induction width with
    | zero => exact hmirror
    | succ width ih =>
        exact ih
          (cert.mirrorPrefixStep width right word suffix hmirror)
          (mirrorPrefixStep_isMirrorPrefix width right word suffix
            cert hmirror)
  have h := hfold ((source.middleFold 0 right width).codePort port)
  rw [codePort_val] at h
  change folded.typedColour port =
    mirrorPrefixColour word suffix 0 port.val at h
  simpa [mirrorPrefixColour] using h

end SymPlGH.Bridge.PaletteFlagGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d m right : ℕ}

/-- A source boundary followed by an opposite context block and an
unconstrained context tail has the mirrored-prefix colour pattern. -/
theorem formal_mirrorPrefix_initial
    (palette : Palette F d)
    (word : Fin m → Bool) (suffix : Fin right → Bool)
    (source : PaletteFormalBoundary palette word)
    (context : PaletteFormalBoundary palette
      (Fin.append (oppositeReversedWord word) suffix)) :
    let firstCert := source.cert.castPortCount (Nat.zero_add m).symm
    let hcount : (0+m)+(m+right)=0+m+m+right := by omega
    PaletteFlagGadget.IsMirrorPrefix
      ((firstCert.juxtapose context.cert).castPortCount hcount)
      (colourWordNat word) (colourWordNat suffix) := by
  dsimp
  let firstCert := source.cert.castPortCount (Nat.zero_add m).symm
  let hcount : (0+m)+(m+right)=0+m+m+right := by omega
  let joined := firstCert.juxtapose context.cert
  change (joined.castPortCount hcount).IsMirrorPrefix
    (colourWordNat word) (colourWordNat suffix)
  apply PaletteFlagGadget.isMirrorPrefix_castPortCount_of_word
  intro port
  refine Fin.addCases (fun sourcePort => ?_)
    (fun contextPort => ?_) port
  · have hpart := congrFun
      (PaletteFlagGadget.typedColour_juxtapose
        firstCert context.cert)
      (Fin.castAdd (m+right) sourcePort)
    rw [Fin.append_left] at hpart
    let sourcePortN : Fin m :=
      Fin.cast (Nat.zero_add m) sourcePort
    have hsrc := congrFun source.word sourcePortN
    have hcast := congrFun
      (PaletteFlagGadget.typedColour_castPortCount_general
        source.cert (Nat.zero_add m).symm) sourcePort
    change firstCert.typedColour sourcePort =
      source.cert.typedColour sourcePortN at hcast
    rw [hpart, hcast, hsrc]
    have hlt : sourcePort.val < m := by simpa using sourcePort.isLt
    simp [PaletteFlagGadget.mirrorPrefixColour,
      Fin.val_castAdd, hlt, colourWordNat, sourcePortN]
    apply congrArg word
    exact Fin.ext rfl
  · have hpart := congrFun
      (PaletteFlagGadget.typedColour_juxtapose
        firstCert context.cert)
      (Fin.natAdd (0+m) contextPort)
    rw [Fin.append_right] at hpart
    have hctx := congrFun context.word contextPort
    rw [hpart, hctx]
    refine Fin.addCases (fun mirrorPort => ?_)
      (fun tailPort => ?_) contextPort
    · rw [Fin.append_left]
      have hnot : ¬ 0+m+mirrorPort.val < m := by omega
      have hmirror : 0+m+mirrorPort.val < m+m := by
        have := mirrorPort.isLt
        omega
      have hidx : m+m-1-(0+m+mirrorPort.val) =
          (Fin.rev mirrorPort).val := by
        simp only [Fin.val_rev]
        omega
      simp only [PaletteFlagGadget.mirrorPrefixColour,
        Fin.val_natAdd, Fin.val_castAdd, hnot, ite_false,
        hmirror, ite_true]
      rw [hidx]
      change (!word (Fin.rev mirrorPort)) =
        !colourWordNat word (Fin.rev mirrorPort).val
      congr 1
      have hn : 0 < m := by have := mirrorPort.isLt; omega
      simp [colourWordNat, hn]
      apply congrArg word
      exact Fin.ext rfl
    · rw [Fin.append_right]
      have hnot : ¬ 0+m+(m+tailPort.val) < m := by omega
      have hnot2 : ¬ 0+m+(m+tailPort.val) < m+m := by omega
      simp only [PaletteFlagGadget.mirrorPrefixColour,
        Fin.val_natAdd, hnot, hnot2, ite_false]
      have hidx : 0+m+(m+tailPort.val)-(m+m) = tailPort.val := by
        omega
      rw [hidx]
      simp [colourWordNat]

namespace PaletteFormalBoundary

/-- Glue a mixed-colour probe to the matching initial block of a
context, leaving the remaining context boundary actual and planar. -/
def partialContextContract
    (palette : Palette F d)
    (word : Fin m → Bool) (suffix : Fin right → Bool)
    (probe : PaletteFormalBoundary palette word)
    (context : PaletteFormalBoundary palette
      (Fin.append (oppositeReversedWord word) suffix)) :
    PaletteFormalBoundary palette suffix := by
  let first := probe.gadget.castPortCount (Nat.zero_add m).symm
  let firstCert := probe.cert.castPortCount (Nat.zero_add m).symm
  let hcount : (0+m)+(m+right)=0+m+m+right := by omega
  let joined : OrderedGadget F d (0+m+m+right) :=
    (first.juxtapose context.gadget).castPortCount hcount
  let joinedCert : PaletteFlagGadget palette joined :=
    (firstCert.juxtapose context.cert).castPortCount hcount
  have hmirror : joinedCert.IsMirrorPrefix
      (colourWordNat word) (colourWordNat suffix) :=
    formal_mirrorPrefix_initial palette word suffix probe context
  let foldedCert := joinedCert.mirrorPrefixFold right
    (colourWordNat word) (colourWordNat suffix) m hmirror
  let hfinal : 0+right=right := Nat.zero_add right
  refine {
    gadget := (joined.middleFold 0 right m).castPortCount hfinal
    planar := ?_
    cert := foldedCert.castPortCount hfinal
    word := ?_ }
  · apply castPortCount_isComponentwiseOuterPlane
    apply middleFold_isComponentwiseOuterPlane_all
    apply castPortCount_isComponentwiseOuterPlane
    exact juxtapose_isComponentwiseOuterPlane
      first context.gadget
        (castPortCount_isComponentwiseOuterPlane _ _ probe.planar)
        context.planar
  · rw [PaletteFlagGadget.typedColour_castPortCount_general,
      PaletteFlagGadget.mirrorPrefixFold_typedColour]
    funext port
    simp [colourWordNat]

end PaletteFormalBoundary

end SymPlGH.Bridge
