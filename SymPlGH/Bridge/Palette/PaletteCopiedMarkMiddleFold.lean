module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Diagram.OrderedGadgetMiddleFoldBoundary
public import SymPlGH.Diagram.OrderedGadgetMiddleFoldFullPlanarity

/-!
# Closing a copied cable against a mark

The copied cable's input and surviving output already form a mixed-colour
outer boundary. This is why the standard rectangular vertical-composition
certificate, whose outer left block is all input, does not apply. The
adjacent middle pairs still have opposite colours. The fold below proves
that exact physical closure, including an empty cable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d}

/-- The boundary word after some copied output/mark input pairs have
been closed: input, surviving output, copied output to close, mark input
to close. -/
private def copiedMarkMiddleColour (width remaining index : ℕ) : Bool :=
  if index < width then false
  else if index < width + width + remaining then true
  else false

private def PaletteFlagGadget.IsCopiedMarkMiddle
    {width remaining : ℕ}
    {gadget : OrderedGadget F d
      ((width + width) + remaining + remaining + 0)}
    (cert : PaletteFlagGadget palette gadget) : Prop :=
  ∀ boundary : Fin gadget.shape.boundaryCount,
    cert.boundaryColour boundary =
      copiedMarkMiddleColour width remaining boundary.val

private theorem copiedMarkMiddleColour_leftSelected
    (width remaining : ℕ) :
    copiedMarkMiddleColour width (remaining + 1)
      (width + width + remaining) = true := by
  simp [copiedMarkMiddleColour]; omega

private theorem copiedMarkMiddleColour_rightSelected
    (width remaining : ℕ) :
    copiedMarkMiddleColour width (remaining + 1)
      (width + width + remaining + 1) = false := by
  simp [copiedMarkMiddleColour]; omega

private theorem copiedMarkMiddleColour_survivor
    (width remaining old new : ℕ)
    (hleft : old ≠ width + width + remaining)
    (hright : old ≠ width + width + remaining + 1)
    (hnew : new =
      if old < width + width + remaining then old else old - 2) :
    copiedMarkMiddleColour width (remaining + 1) old =
      copiedMarkMiddleColour width remaining new := by
  by_cases hbefore : old < width + width + remaining
  · have heq : new = old := by simpa [hbefore] using hnew
    rw [heq]
    simp only [copiedMarkMiddleColour]
    split_ifs <;> simp_all; omega
  · have heq : new = old - 2 := by simpa [hbefore] using hnew
    rw [heq]
    have hlarge : width + width + remaining + 2 ≤ old := by omega
    simp only [copiedMarkMiddleColour]
    split_ifs <;> simp_all <;> omega

private theorem PaletteFlagGadget.isCopiedMarkMiddle_castPortCount_of_word
    {width remaining m : ℕ}
    {source : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette source)
    (hcount : m =
      (width + width) + remaining + remaining + 0)
    (hword : ∀ port : Fin m,
      cert.typedColour port =
        copiedMarkMiddleColour width remaining port.val) :
    (cert.castPortCount hcount).IsCopiedMarkMiddle := by
  cases hcount
  intro boundary
  have h := hword (source.boundaryEquiv boundary)
  change cert.boundaryColour boundary =
    copiedMarkMiddleColour width remaining boundary.val
  change cert.boundaryColour
      (source.codePort (source.boundaryEquiv boundary)) =
    copiedMarkMiddleColour width remaining
      (source.boundaryEquiv boundary).val at h
  rw [show source.codePort (source.boundaryEquiv boundary) = boundary from
    source.boundaryEquiv.symm_apply_apply boundary] at h
  rw [source.boundaryEquiv_val boundary] at h
  exact h

private def PaletteFlagGadget.copiedMarkMiddleStep
    (width remaining : ℕ)
    {source : OrderedGadget F d
      ((width + width) + (remaining + 1) + (remaining + 1) + 0)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsCopiedMarkMiddle) :
    PaletteFlagGadget palette
      (source.middleStep (width + width) 0 remaining) := by
  let first := OrderedGadget.middleLeftIndex (width + width) 0 remaining
  let second := OrderedGadget.middleRightIndex (width + width) 0 remaining
  have hopposite : cert.boundaryColour (source.codePort first) ≠
      cert.boundaryColour (source.codePort second) := by
    have hfirst := hpattern (source.codePort first)
    have hsecond := hpattern (source.codePort second)
    rw [codePort_val] at hfirst hsecond
    simp only [first, second, OrderedGadget.middleLeftIndex,
      OrderedGadget.middleRightIndex,
      copiedMarkMiddleColour_leftSelected,
      copiedMarkMiddleColour_rightSelected] at hfirst hsecond
    change cert.boundaryColour (source.codePort first) = true at hfirst
    change cert.boundaryColour (source.codePort second) = false at hsecond
    rw [hfirst, hsecond]
    decide
  let closed := cert.closePair first second
    (OrderedGadget.middleLeftIndex_ne_rightIndex
      (width + width) 0 remaining) hopposite
  exact closed.castPortCount (by omega)

private theorem PaletteFlagGadget.copiedMarkMiddleStep_pattern
    (width remaining : ℕ)
    {source : OrderedGadget F d
      ((width + width) + (remaining + 1) + (remaining + 1) + 0)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsCopiedMarkMiddle) :
    (cert.copiedMarkMiddleStep width remaining hpattern).IsCopiedMarkMiddle := by
  let first := OrderedGadget.middleLeftIndex (width + width) 0 remaining
  let second := OrderedGadget.middleRightIndex (width + width) 0 remaining
  let p := source.codePort first
  let q := source.codePort second
  let hd := OrderedGadget.middleLeftIndex_ne_rightIndex
    (width + width) 0 remaining
  let e := removeTwoEquivOfDistinct p q (source.codePort_ne hd)
  let closed := cert.closePair first second hd
    (by
      have hfirst := hpattern p
      have hsecond := hpattern q
      simp only [p, q, codePort_val, first, second,
        OrderedGadget.middleLeftIndex,
        OrderedGadget.middleRightIndex,
        copiedMarkMiddleColour_leftSelected,
        copiedMarkMiddleColour_rightSelected] at hfirst hsecond
      change cert.boundaryColour (source.codePort first) = true at hfirst
      change cert.boundaryColour (source.codePort second) = false at hsecond
      rw [hfirst, hsecond]
      decide)
  have hword (port : Fin
      (((width + width) + (remaining + 1) + (remaining + 1) + 0) - 2)) :
      closed.typedColour port =
        copiedMarkMiddleColour width remaining port.val := by
    let b := (source.closePair first second hd).codePort port
    let old := (e.symm b).val
    have hleft : old.val ≠ width + width + remaining := by
      intro heq
      have hp : old = p := Fin.ext (by simpa [p, first,
        OrderedGadget.middleLeftIndex, codePort_val] using heq)
      exact (e.symm b).property.1 hp
    have hright : old.val ≠ width + width + remaining + 1 := by
      intro heq
      have hq : old = q := Fin.ext (by simpa [q, second,
        OrderedGadget.middleRightIndex, codePort_val] using heq)
      exact (e.symm b).property.2 hq
    have hcompress :=
      compressTwo_removeTwoEquivOfDistinct_symm_val p q
        (source.codePort_ne hd) b
    change compressTwo p.val q.val old.val = b.val at hcompress
    have hnew : port.val =
        if old.val < width + width + remaining then old.val
        else old.val - 2 := by
      have hpval : p.val = width + width + remaining := by
        simp [p, first, OrderedGadget.middleLeftIndex]
      have hqval : q.val = width + width + remaining + 1 := by
        simp [q, second, OrderedGadget.middleRightIndex]
      rw [hpval, hqval] at hcompress
      have hbval : b.val = port.val :=
        PaletteFlagGadget.codePort_val
          (gadget := source.closePair first second hd) port
      rw [hbval] at hcompress
      by_cases hbefore : old.val < width + width + remaining
      · have hpbelow : ¬ width + width + remaining < old.val := by omega
        have hqbelow : ¬ width + width + remaining + 1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_false, Nat.zero_add, Nat.sub_zero] at hcompress
        simpa [hbefore] using hcompress.symm
      · have hlarge : width + width + remaining + 2 ≤ old.val := by omega
        have hpbelow : width + width + remaining < old.val := by omega
        have hqbelow : width + width + remaining + 1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_true] at hcompress
        simpa [hbefore] using hcompress.symm
    have hcolour := hpattern old
    have hsurvive := copiedMarkMiddleColour_survivor
      width remaining old.val port.val hleft hright hnew
    change cert.boundaryColour old =
      copiedMarkMiddleColour width (remaining + 1) old.val at hcolour
    change cert.boundaryColour old =
      copiedMarkMiddleColour width remaining port.val
    exact hcolour.trans hsurvive
  have hcount :
      (((width + width) + (remaining + 1) + (remaining + 1) + 0) - 2) =
        (width + width) + remaining + remaining + 0 := by omega
  change (closed.castPortCount hcount).IsCopiedMarkMiddle
  exact isCopiedMarkMiddle_castPortCount_of_word closed hcount hword

private def PaletteFlagGadget.copiedMarkMiddleFold
    (width : ℕ) :
    (remaining : ℕ) →
    {source : OrderedGadget F d
      ((width + width) + remaining + remaining + 0)} →
    (cert : PaletteFlagGadget palette source) →
    cert.IsCopiedMarkMiddle →
    PaletteFlagGadget palette
      (source.middleFold (width + width) 0 remaining)
  | 0, _, cert, _ => cert.castPortCount (by omega)
  | remaining + 1, _, cert, hpattern =>
      copiedMarkMiddleFold width remaining
        (cert.copiedMarkMiddleStep width remaining hpattern)
        (cert.copiedMarkMiddleStep_pattern width remaining hpattern)

private theorem PaletteFlagGadget.copiedMarkMiddleFold_pattern
    (width remaining : ℕ)
    {source : OrderedGadget F d
      ((width + width) + remaining + remaining + 0)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsCopiedMarkMiddle) :
    PaletteFlagGadget.IsCopiedMarkMiddle
      (width := width) (remaining := 0)
      (cert.copiedMarkMiddleFold width remaining hpattern) := by
  induction remaining with
  | zero =>
      change PaletteFlagGadget.IsCopiedMarkMiddle
        (width := width) (remaining := 0)
        (cert.castPortCount (by omega))
      apply PaletteFlagGadget.isCopiedMarkMiddle_castPortCount_of_word
        cert (by omega)
      intro port
      have h := hpattern (source.codePort port)
      simpa only [PaletteFlagGadget.typedColour,
        PaletteFlagGadget.codePort_val] using h
  | succ remaining ih =>
      change PaletteFlagGadget.IsCopiedMarkMiddle
        (width := width) (remaining := 0)
        (PaletteFlagGadget.copiedMarkMiddleFold width remaining
          (cert.copiedMarkMiddleStep width remaining hpattern)
          (cert.copiedMarkMiddleStep_pattern width remaining hpattern))
      exact ih
        (cert.copiedMarkMiddleStep width remaining hpattern)
        (cert.copiedMarkMiddleStep_pattern width remaining hpattern)

private theorem PaletteFlagGadget.copiedMarkMiddleFold_isStandard
    (width remaining : ℕ)
    {source : OrderedGadget F d
      ((width + width) + remaining + remaining + 0)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsCopiedMarkMiddle) :
    ((cert.copiedMarkMiddleFold width remaining hpattern).castPortCount
      (by omega : (width + width) + 0 = width + width)).IsStandard := by
  let folded := cert.copiedMarkMiddleFold width remaining hpattern
  have hfinal := cert.copiedMarkMiddleFold_pattern width remaining hpattern
  apply PaletteFlagGadget.isStandard_castPortCount_of_boundary folded
  intro boundary
  have h := hfinal boundary
  have hval : boundary.val < width + width := by
    have hb := boundary.isLt
    have hc := (source.middleFold (width + width) 0 remaining).boundaryCount_eq
    omega
  by_cases hsmall : boundary.val < width
  · have hnot : ¬ width ≤ boundary.val := by omega
    simpa [folded, copiedMarkMiddleColour, hsmall, hnot] using h
  · have hlarge : width ≤ boundary.val := by omega
    simpa [folded, copiedMarkMiddleColour, hsmall, hval, hlarge]
      using h

/-- Join the last copied output block to a mark effect, leaving the
original input and the other copied output as a square boundary. -/
def copiedMarkDiagonalGadget (width : ℕ)
    (copy : OrderedGadget F d (width + (width + width)))
    (markEffect : OrderedGadget F d (width + 0)) :
    OrderedGadget F d (width + width) :=
  (((copy.juxtapose markEffect).castPortCount (by omega :
      (width + (width + width)) + (width + 0) =
        (width + width) + width + width + 0)).middleFold
          (width + width) 0 width).castPortCount (by omega)

omit [Field F] in
/-- The physical copied-mark closure adds no structural items beyond
the two supplied gadgets. -/
theorem copiedMarkDiagonalGadget_itemCount_le (width : ℕ)
    (copy : OrderedGadget F d (width + (width + width)))
    (markEffect : OrderedGadget F d (width + 0)) :
    (copiedMarkDiagonalGadget width copy markEffect).itemCount ≤
      copy.itemCount + markEffect.itemCount := by
  unfold copiedMarkDiagonalGadget
  rw [OrderedGadget.castPortCount_itemCount]
  have h := OrderedGadget.itemCount_middleFold_add_three_mul_le
    (width + width) 0 width
    ((copy.juxtapose markEffect).castPortCount (by omega))
  rw [OrderedGadget.castPortCount_itemCount,
    OrderedGadget.itemCount_juxtapose] at h
  omega

private theorem PaletteFlagGadget.copiedMark_juxtapose_pattern
    (width : ℕ)
    {copy : OrderedGadget F d (width + (width + width))}
    {markEffect : OrderedGadget F d (width + 0)}
    (copyCert : PaletteFlagGadget palette copy)
    (markCert : PaletteFlagGadget palette markEffect)
    (hcopy : copyCert.IsStandard)
    (hmark : markCert.IsStandard) :
    ((copyCert.juxtapose markCert).castPortCount (by omega :
      (width + (width + width)) + (width + 0) =
        (width + width) + width + width + 0)).IsCopiedMarkMiddle := by
  apply PaletteFlagGadget.isCopiedMarkMiddle_castPortCount_of_word
    (copyCert.juxtapose markCert) (by omega)
  intro port
  refine Fin.addCases (fun old => ?_) (fun old => ?_) port
  · have h := congrFun
      (PaletteFlagGadget.typedColour_juxtapose copyCert markCert)
        (Fin.castAdd (width + 0) old)
    have hs := congrFun hcopy old
    rw [PaletteFlagGadget.standardColour_apply] at hs
    simp only [Fin.append_left] at h
    rw [h, hs]
    simp only [Fin.val_castAdd, copiedMarkMiddleColour]
    have hbound : old.val < width + width + width := by
      have hb := old.isLt
      omega
    by_cases hsmall : old.val < width
    · have hnot : ¬ width ≤ old.val := by omega
      simp [hsmall, hnot]
    · have hlarge : width ≤ old.val := by omega
      simp [hsmall, hlarge, hbound]
  · have h := congrFun
      (PaletteFlagGadget.typedColour_juxtapose copyCert markCert)
        (Fin.natAdd (width + (width + width)) old)
    have hs := congrFun hmark old
    rw [PaletteFlagGadget.standardColour_apply] at hs
    simp only [Fin.append_right] at h
    rw [h, hs]
    simp only [Fin.val_natAdd, copiedMarkMiddleColour]
    have hsmall : old.val < width := by
      have hb := old.isLt
      omega
    have hnot : ¬ width ≤ old.val := by omega
    simp [hnot]; omega

/-- Exact physical closure of an actual cable-copy control against an
actual mark effect. The output is an actual planar palette gadget at
the same width; no span or adjoint is used. -/
theorem copiedMarkDiagonalGadget_actual
    (palette : Palette F d) (width : ℕ)
    (copy : OrderedGadget F d (width + (width + width)))
    (markEffect : OrderedGadget F d (width + 0))
    (hcopy : copy ∈
      (paletteRectangularGadgetClass palette).allowed
        width (width + width))
    (hmark : markEffect ∈
      (paletteRectangularGadgetClass palette).allowed width 0) :
    copiedMarkDiagonalGadget width copy markEffect ∈
      (paletteRectangularGadgetClass palette).allowed width width := by
  obtain ⟨hcopyPlanar, copyCert, hcopyStandard⟩ := hcopy
  obtain ⟨hmarkPlanar, markCert, hmarkStandard⟩ := hmark
  let joined := (copy.juxtapose markEffect).castPortCount (by omega :
      (width + (width + width)) + (width + 0) =
        (width + width) + width + width + 0)
  let joinedCert := (copyCert.juxtapose markCert).castPortCount (by omega :
      (width + (width + width)) + (width + 0) =
        (width + width) + width + width + 0)
  have hpattern : joinedCert.IsCopiedMarkMiddle :=
    PaletteFlagGadget.copiedMark_juxtapose_pattern
      width copyCert markCert hcopyStandard hmarkStandard
  let foldedCert := joinedCert.copiedMarkMiddleFold width width hpattern
  refine ⟨?_, ⟨foldedCert.castPortCount (by omega), ?_⟩⟩
  · unfold copiedMarkDiagonalGadget
    apply OrderedGadget.castPortCount_isComponentwiseOuterPlane
    apply OrderedGadget.middleFold_isComponentwiseOuterPlane_all
    apply OrderedGadget.castPortCount_isComponentwiseOuterPlane
    exact OrderedGadget.juxtapose_isComponentwiseOuterPlane
      copy markEffect hcopyPlanar hmarkPlanar
  · exact PaletteFlagGadget.copiedMarkMiddleFold_isStandard
      width width joinedCert hpattern

end SymPlGH.Bridge
