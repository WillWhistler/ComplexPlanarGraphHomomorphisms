module

public import SymPlGH.Bridge.Palette.PaletteCodeLabelProvenance
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryPairAction
public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary
public import SymPlGH.Bridge.Palette.PaletteUniformMiddleCap

/-! Vertex label restrictions on the actual ordered boundary operations. -/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFormalBoundary

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {d m n : ℕ} {palette : Palette K d}
variable {allowed : Bool × ℕ → Prop}

/-- The boundary certificate uses only the supplied vertex labels. -/
abbrev UsesLabels {word : Fin n → Bool} (diagram : PaletteFormalBoundary palette word)
    (allowed : Bool × ℕ → Prop) : Prop :=
  PaletteCodeUsesLabels allowed diagram.cert.labelledCode

/-- A corolla with an allowed label uses only allowed labels. -/
theorem usesLabels_corolla (side : Bool) (index : Fin (paletteSide palette side).length)
    (arity : ℕ) (harity : ((paletteSide palette side).get index).arity = arity)
    (label : allowed (side, index.val)) :
    (paletteCorollaBoundaryAtArity palette side index arity harity).UsesLabels allowed := by
  cases harity
  intro vertex
  exact label

/-- A juxtaposition of diagrams using allowed labels uses allowed labels. -/
theorem usesLabels_juxtapose {firstWord : Fin m → Bool} {secondWord : Fin n → Bool}
    {first : PaletteFormalBoundary palette firstWord}
    {second : PaletteFormalBoundary palette secondWord}
    (hfirst : first.UsesLabels allowed) (hsecond : second.UsesLabels allowed) :
    (first.juxtapose second).UsesLabels allowed := by
  change ∀ v : Fin (first.gadget.shape.vertexCount + second.gadget.shape.vertexCount),
    allowed (Fin.addCases (motive := fun _ => Bool × ℕ) first.cert.labels second.cert.labels v)
  intro v
  refine Fin.addCases ?_ ?_ v
  · intro u
    rw [Fin.addCases_left]
    exact hfirst u
  · intro u
    rw [Fin.addCases_right]
    exact hsecond u

/-- Relabelling the colour word keeps the label restriction. -/
theorem usesLabels_relabelColour {old new : Fin n → Bool}
    {diagram : PaletteFormalBoundary palette old}
    (h : old = new) (uses : diagram.UsesLabels allowed) :
    (diagram.relabelColour h).UsesLabels allowed := by
  cases h
  exact uses

/-- Rotating a diagram keeps the label restriction. -/
theorem usesLabels_rotate {word : Fin n → Bool}
    {diagram : PaletteFormalBoundary palette word} (uses : diagram.UsesLabels allowed) :
    diagram.rotate.UsesLabels allowed :=
  uses

/-- Closing two adjacent ports keeps the label restriction. -/
theorem usesLabels_closeAdjacentCanonical {word : Fin n → Bool}
    {diagram : PaletteFormalBoundary palette word}
    (uses : diagram.UsesLabels allowed) (first second third : Fin n)
    (different : first ≠ second) (thirdFirst : third ≠ first)
    (thirdSecond : third ≠ second) (prevFirst : (finRotate n).symm first = third)
    (prevSecond : (finRotate n).symm second = first) (opposite : word first ≠ word second) :
    (diagram.closeAdjacentCanonical first second third different thirdFirst thirdSecond
      prevFirst prevSecond opposite).UsesLabels allowed := by
  unfold closeAdjacentCanonical
  exact usesLabels_relabelColour _ uses

/-- Extending the palette keeps the label restriction. -/
theorem usesLabels_extend {word : Fin n → Bool}
    {diagram : PaletteFormalBoundary palette word} (uses : diagram.UsesLabels allowed)
    (left right : List (Statement.Signature K d)) :
    (diagram.extend left right).UsesLabels allowed :=
  uses

/-- Casting the port count keeps a boundary within the allowed labels. -/
theorem usesLabels_castPortCount {word : Fin m → Bool}
    {diagram : PaletteFormalBoundary palette word} (uses : diagram.UsesLabels allowed) (h : m = n) :
    (diagram.castPortCount h).UsesLabels allowed := by
  cases h
  exact uses

/-- Attaching a two-port box at the last port, both using allowed labels, keeps the restriction. -/
theorem usesLabels_attachTwoPortAtLast {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    {host : PaletteFormalBoundary palette hostWord} {box : PaletteFormalBoundary palette boxWord}
    (hostUses : host.UsesLabels allowed) (boxUses : box.UsesLabels allowed)
    (opposite : hostWord (Fin.last n) ≠ boxWord 0) :
    (host.attachTwoPortAtLast box opposite).UsesLabels allowed := by
  unfold attachTwoPortAtLast attachTwoPortAtLastRaw
  have joined := usesLabels_juxtapose hostUses boxUses
  exact usesLabels_castPortCount
    (usesLabels_rotate (usesLabels_closeAdjacentCanonical joined _ _ _ _ _ _ _ _ _)) _

/-- Attaching a two-port box at the first port, both using allowed labels, keeps the restriction. -/
theorem usesLabels_attachTwoPortAtFirst {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    {host : PaletteFormalBoundary palette hostWord} {box : PaletteFormalBoundary palette boxWord}
    (hostUses : host.UsesLabels allowed) (boxUses : box.UsesLabels allowed)
    (opposite : hostWord 0 ≠ boxWord 0) :
    (host.attachTwoPortAtFirst box opposite).UsesLabels allowed := by
  unfold attachTwoPortAtFirst
  exact usesLabels_relabelColour _ (usesLabels_attachTwoPortAtLast
    (show host.rotateBack.UsesLabels allowed from hostUses) boxUses _)

/-- Applying a four-port block to the last pair, both using allowed labels, keeps the restriction. -/
theorem usesLabels_applyLastPair {inputShore outputShore : Bool}
    {block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore]}
    {source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)}
    (blockUses : block.UsesLabels allowed) (sourceUses : source.UsesLabels allowed) :
    (block.applyLastPair source).UsesLabels allowed := by
  unfold applyLastPair
  exact usesLabels_relabelColour _ (usesLabels_closeAdjacentCanonical
    (usesLabels_closeAdjacentCanonical (usesLabels_juxtapose sourceUses blockUses)
      _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _)

/-- Attaching an opposite binary cap at the last port keeps the allowed labels. -/
theorem usesLabels_attachOppositeBinaryCapLast (side : Bool)
    {host : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => side)}
    {cap : PaletteFormalBoundary palette (fun _ : Fin 2 => !side)}
    (hostUses : host.UsesLabels allowed) (capUses : cap.UsesLabels allowed) :
    (host.attachOppositeBinaryCapLast n side cap).UsesLabels allowed := by
  exact usesLabels_juxtapose hostUses capUses

end SymPlGH.Bridge.PaletteFormalBoundary
