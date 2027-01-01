module

public import SymPlGH.Bridge.Palette.PaletteFlagGadgetBoundaryRemoval
public import SymPlGH.Bridge.Palette.PaletteFlagGadgetLabelList
public import SymPlGH.Bridge.Palette.PaletteJuxtapositionPairing

/-!
# Gluing a reversed opposite interface between two exposed blocks

The matched middle ports are closed from the centre outwards. Their
colours are opposite at every step, and the two outside words retain
their original order. The construction uses the rectangular
gadget gluing, including when either outside block is empty.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open scoped Classical

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

/-- Read the four physical boundary blocks by their numeric indices. -/
def mirrorMiddleColour (left width : ℕ)
    (initial common suffix : ℕ → Bool) (i : ℕ) : Bool :=
  if i < left then initial i
  else if i < left + width then common (i - left)
  else if i < left + width + width then
    !common (left + width + width - 1 - i)
  else suffix (i - (left + width + width))

private theorem mirrorMiddleColour_opposite (a m : ℕ)
    (initial common suffix : ℕ → Bool) :
    mirrorMiddleColour a (m+1) initial common suffix (a+m) ≠
    mirrorMiddleColour a (m+1) initial common suffix (a+m+1) := by
  have hfirst : mirrorMiddleColour a (m+1) initial common suffix (a+m) = common m := by
    simp [mirrorMiddleColour]
  have hsecond : mirrorMiddleColour a (m+1) initial common suffix (a+m+1) = !common m := by
    unfold mirrorMiddleColour
    rw [ite_eq_right (show ¬a+m+1 < a by omega),
      ite_eq_right (show ¬a+m+1 < a+(m+1) by omega),
      ite_eq_left (show a+m+1 < a+(m+1)+(m+1) by omega),
      show a+(m+1)+(m+1)-1-(a+m+1) = m by omega]
  rw [hfirst, hsecond]
  cases common m <;> decide

private theorem mirrorMiddleColour_insert (a m i : ℕ)
    (initial common suffix : ℕ → Bool) :
    mirrorMiddleColour a (m+1) initial common suffix
      (if i < a+m then i else i+2) =
      mirrorMiddleColour a m initial common suffix i := by
  by_cases hleft : i < a+m
  · simp only [mirrorMiddleColour, ite_eq_left hleft,
      ite_eq_left (show i < a+(m+1) by omega)]
  · have hbefore : ¬ i < a := by omega
    have hbefore' : ¬ i+2 < a := by omega
    have hleft' : ¬ i+2 < a+(m+1) := by omega
    by_cases hmiddle : i < a+m+m
    · have hmiddle' : i+2 < a+(m+1)+(m+1) := by omega
      simp only [mirrorMiddleColour, ite_eq_right hleft, ite_eq_right hbefore,
        ite_eq_right hbefore', ite_eq_right hleft', ite_eq_left hmiddle,
        ite_eq_left hmiddle']
      rw [show a+(m+1)+(m+1)-1-(i+2) = a+m+m-1-i by omega]
    · have hmiddle' : ¬ i+2 < a+(m+1)+(m+1) := by omega
      simp only [mirrorMiddleColour, ite_eq_right hleft, ite_eq_right hbefore,
        ite_eq_right hbefore', ite_eq_right hleft', ite_eq_right hmiddle,
        ite_eq_right hmiddle']
      rw [show i+2-(a+(m+1)+(m+1)) = i-(a+m+m) by omega]

namespace PaletteFlagGadget

def HasMirrorMiddle {a c m : ℕ}
    {gadget : OrderedGadget F d (a+m+m+c)}
    (cert : PaletteFlagGadget palette gadget) (first common last : ℕ → Bool) : Prop :=
  ∀ i, cert.typedColour i = mirrorMiddleColour a m first common last i.val

theorem HasMirrorMiddle.opposite {a c m : ℕ}
    {gadget : OrderedGadget F d (a+(m+1)+(m+1)+c)}
    {cert : PaletteFlagGadget palette gadget} {first common last : ℕ → Bool}
    (pattern : cert.HasMirrorMiddle first common last) :
    cert.typedColour (middleLeftIndex a c m) ≠
      cert.typedColour (middleRightIndex a c m) := by
  rw [pattern, pattern]
  exact mirrorMiddleColour_opposite a m first common last

def mirrorMiddleStep {a c m : ℕ}
    {gadget : OrderedGadget F d (a+(m+1)+(m+1)+c)}
    (cert : PaletteFlagGadget palette gadget) {first common last : ℕ → Bool}
    (pattern : cert.HasMirrorMiddle first common last) :
    PaletteFlagGadget palette (gadget.middleStep a c m) :=
  (cert.closePair (middleLeftIndex a c m) (middleRightIndex a c m)
    (middleLeftIndex_ne_rightIndex a c m) pattern.opposite).castPortCount (by omega)

theorem mirrorMiddleStep_pattern {a c m : ℕ}
    {gadget : OrderedGadget F d (a+(m+1)+(m+1)+c)}
    (cert : PaletteFlagGadget palette gadget) {first common last : ℕ → Bool}
    (pattern : cert.HasMirrorMiddle first common last) :
    (cert.mirrorMiddleStep pattern).HasMirrorMiddle first common last := by
  intro i
  let oldCount := a+(m+1)+(m+1)+c
  let newCount := a+m+m+c
  let hcount : oldCount - 2 = newCount := by
    dsimp [oldCount, newCount]
    omega
  change ((cert.closePair (middleLeftIndex a c m) (middleRightIndex a c m)
    (middleLeftIndex_ne_rightIndex a c m) pattern.opposite).castPortCount
      hcount).typedColour i = _
  rw [typedColour_castPortCount_general]
  have hlt : a+m+1 < oldCount := by
    dsimp [oldCount]
    omega
  have h := cert.typedColour_closeAdjacent (a+m) hlt pattern.opposite
    (Fin.cast hcount.symm i)
  change (cert.closePair (middleLeftIndex a c m) (middleRightIndex a c m)
    (middleLeftIndex_ne_rightIndex a c m) pattern.opposite).typedColour (Fin.cast hcount.symm i) =
      cert.typedColour ⟨if i.val < a+m then i.val else i.val+2, by
        have hi := i.isLt
        split_ifs <;> omega⟩ at h
  rw [Function.comp_apply, h, pattern]
  exact mirrorMiddleColour_insert a m i.val first common last

/-- Close the mirrored interface of a fixed palette gadget. Its
remaining boundary retains the initial and suffix in order. -/
def mirrorMiddleFold (a c : ℕ) (first common last : ℕ → Bool) :
    (m : ℕ) → {gadget : OrderedGadget F d (a+m+m+c)} →
    (cert : PaletteFlagGadget palette gadget) →
    cert.HasMirrorMiddle first common last →
    { result : PaletteFlagGadget palette (gadget.middleFold a c m) //
      ∀ i, result.typedColour i = if i.val < a then first i.val else last (i.val-a) }
  | 0, gadget, cert, pattern => by
      let hcount : a+0+0+c = a+c := by omega
      refine ⟨cert.castPortCount hcount, ?_⟩
      intro i
      have h := congrFun (typedColour_castPortCount_general cert hcount) i
      refine h.trans ((pattern (Fin.cast hcount.symm i)).trans ?_)
      by_cases hi : i.val < a <;> simp [mirrorMiddleColour, hi]
  | m+1, _, cert, pattern =>
      mirrorMiddleFold a c first common last m (cert.mirrorMiddleStep pattern)
        (mirrorMiddleStep_pattern cert pattern)

end PaletteFlagGadget

theorem mirrorMiddleColour_fourBlocks (a m c : ℕ)
    (first : Fin a → Bool) (common : Fin m → Bool) (last : Fin c → Bool)
    (i : Fin ((a+m)+(m+c))) :
    Fin.append (Fin.append first common)
      (Fin.append (oppositeReversedWord common) last) i =
      mirrorMiddleColour a m (colourWordNat first) (colourWordNat common)
        (colourWordNat last) i.val := by
  refine Fin.addCases (fun left => ?_) (fun right => ?_) i
  · refine Fin.addCases (fun prefixPort => ?_) (fun sharedPort => ?_) left
    · simp [mirrorMiddleColour, colourWordNat, prefixPort.isLt]
    · have hnot : ¬ a+sharedPort.val < a := by omega
      have hmiddle : a+sharedPort.val < a+m :=
        Nat.add_lt_add_left sharedPort.isLt a
      simp [mirrorMiddleColour, colourWordNat, hnot, hmiddle, sharedPort.isLt]
  · refine Fin.addCases (fun sharedPort => ?_) (fun suffixPort => ?_) right
    · have hnot : ¬ a+m+sharedPort.val < a := by omega
      have hnot' : ¬ a+m+sharedPort.val < a+m := by omega
      have hmiddle : a+m+sharedPort.val < a+m+m := by omega
      have hindex : a+m+m-1-(a+m+sharedPort.val) = (Fin.rev sharedPort).val := by
        rw [Fin.val_rev]
        omega
      have hm : 0 < m := by have := sharedPort.isLt; omega
      simp [mirrorMiddleColour, hnot, hnot', hmiddle, hindex,
        oppositeReversedWord, colourWordNat, hm]
      exact congrArg common (Fin.ext (by simp [Fin.val_rev]))
    · have hnot : ¬ a+m+(m+suffixPort.val) < a := by omega
      have hnot' : ¬ a+m+(m+suffixPort.val) < a+m := by omega
      have hnot'' : ¬ a+m+(m+suffixPort.val) < a+m+m := by omega
      have hindex : a+m+(m+suffixPort.val)-(a+m+m) = suffixPort.val := by omega
      simp [mirrorMiddleColour, colourWordNat, hnot, hnot', hnot'', hindex, suffixPort.isLt]

namespace PaletteFormalBoundary

/-- Glue the reversed opposite middle blocks of two actual diagrams. -/
def mirrorMiddleCompose {a m c : ℕ}
    (first : Fin a → Bool) (common : Fin m → Bool) (last : Fin c → Bool)
    (source : PaletteFormalBoundary palette (Fin.append first common))
    (context : PaletteFormalBoundary palette (Fin.append (oppositeReversedWord common) last)) :
    PaletteFormalBoundary palette (Fin.append first last) := by
  let hcount : (a+m)+(m+c) = a+m+m+c := by omega
  let joined := (source.cert.juxtapose context.cert).castPortCount hcount
  have pattern : joined.HasMirrorMiddle
      (colourWordNat first) (colourWordNat common) (colourWordNat last) := by
    intro i
    change ((source.cert.juxtapose context.cert).castPortCount hcount).typedColour i = _
    rw [PaletteFlagGadget.typedColour_castPortCount_general, Function.comp_apply,
      PaletteFlagGadget.typedColour_juxtapose, source.word, context.word]
    exact mirrorMiddleColour_fourBlocks a m c first common last (Fin.cast hcount.symm i)
  let folded := joined.mirrorMiddleFold a c (colourWordNat first)
    (colourWordNat common) (colourWordNat last) m pattern
  refine ⟨source.gadget.rectangularVerticalCompose context.gadget, ?_, folded.val, ?_⟩
  · exact rectangularVerticalCompose_isComponentwiseOuterPlane _ _ source.planar context.planar
  · funext i
    refine (folded.property i).trans ?_
    refine Fin.addCases (fun left => ?_) (fun right => ?_) i
    · simp [colourWordNat, left.isLt]
    · simp [colourWordNat, show ¬ a+right.val < a by omega, right.isLt]

/-- The gadget of the mirror middle composite is the gluing of the source and context along the
    common block. -/
@[simp] theorem mirrorMiddleCompose_gadget {a m c : ℕ}
    (first : Fin a → Bool) (common : Fin m → Bool) (last : Fin c → Bool)
    (source : PaletteFormalBoundary palette (Fin.append first common))
    (context : PaletteFormalBoundary palette (Fin.append (oppositeReversedWord common) last)) :
    (mirrorMiddleCompose first common last source context).gadget =
      source.gadget.rectangularVerticalCompose context.gadget := rfl

end PaletteFormalBoundary

end SymPlGH.Bridge
