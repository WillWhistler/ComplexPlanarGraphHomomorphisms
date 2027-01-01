module

public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition

/-!
# A fixed finite Boolean copy resource and a planar fork

The resource names one actual left unary, one actual left ternary copy,
and one actual right binary equality signature.  Its three labels are
fixed for a palette.  The fork joins the right equality pair to the
left ternary copy at adjacent boundary ports, exposing one input and
two outputs in their planar cyclic order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] (palette : Palette K 2)

/-- Three actual fixed labels suffice to build copy trees of any
external arity.  The table equalities include all Boolean states. -/
structure BooleanFiniteCopyResource where
  unary : Fin palette.left.length
  ternary : Fin palette.left.length
  pair : Fin palette.right.length
  unaryArity : (palette.left.get unary).arity = 1
  ternaryArity : (palette.left.get ternary).arity = 3
  pairArity : (palette.right.get pair).arity = 2
  unaryTable : ∀ states : Fin 1 → Fin 2,
    (palette.left.get unary).table
      (fun i => states (Fin.cast unaryArity i)) = 1
  ternaryTable : ∀ states : Fin 3 → Fin 2,
    (palette.left.get ternary).table
      (fun i => states (Fin.cast ternaryArity i)) =
        if states 0 = states 1 ∧ states 1 = states 2 then 1 else 0
  pairTable : ∀ states : Fin 2 → Fin 2,
    (palette.right.get pair).table
      (fun i => states (Fin.cast pairArity i)) =
        if states 0 = states 1 then 1 else 0

namespace BooleanFiniteCopyResource

variable (resource : BooleanFiniteCopyResource palette)

/-- The left unary is an actual planar one-port copy seed. -/
def unaryBoundary : PaletteFormalBoundary palette
    (fun _ : Fin 1 => true) :=
  ((PaletteFormalBoundary.paletteCorollaBoundary
    palette false resource.unary).castPortCount
      resource.unaryArity).relabelColour (by funext i; rfl)

/-- The left ternary is an actual planar three-port copy tensor. -/
def ternaryBoundary : PaletteFormalBoundary palette
    (fun _ : Fin 3 => true) :=
  ((PaletteFormalBoundary.paletteCorollaBoundary
    palette false resource.ternary).castPortCount
      resource.ternaryArity).relabelColour (by funext i; rfl)

/-- The right binary equality is an actual planar two-port connector. -/
def pairBoundary : PaletteFormalBoundary palette
    (fun _ : Fin 2 => false) :=
  ((PaletteFormalBoundary.paletteCorollaBoundary
    palette true resource.pair).castPortCount
      resource.pairArity).relabelColour (by funext i; rfl)

/-- The unary boundary of a copy resource has value `1` on both states. -/
theorem unaryBoundary_value (states : Fin 1 → Fin 2) :
    (resource.unaryBoundary palette).sourceValue states = 1 := by
  have hcorolla :
      (PaletteFormalBoundary.paletteCorollaBoundary
        palette false resource.unary).sourceValue =
        (palette.left.get resource.unary).table := by
    simpa [paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundary_sourceValue
        palette false resource.unary)
  change ((PaletteFormalBoundary.paletteCorollaBoundary
    palette false resource.unary).castPortCount
      resource.unaryArity).sourceValue states = 1
  calc
    _ = (PaletteFormalBoundary.paletteCorollaBoundary
          palette false resource.unary).sourceValue
            (states ∘ Fin.cast resource.unaryArity) := by
        exact congrFun
          (PaletteFormalBoundary.sourceValue_castPortCount
            resource.unaryArity _) states
    _ = (palette.left.get resource.unary).table
          (fun i => states (Fin.cast resource.unaryArity i)) := by
        rw [hcorolla]
        rfl
    _ = 1 := resource.unaryTable states

/-- The ternary boundary is the ternary equality. -/
theorem ternaryBoundary_value (states : Fin 3 → Fin 2) :
    (resource.ternaryBoundary palette).sourceValue states =
      if states 0 = states 1 ∧ states 1 = states 2 then 1 else 0 := by
  have hcorolla :
      (PaletteFormalBoundary.paletteCorollaBoundary
        palette false resource.ternary).sourceValue =
        (palette.left.get resource.ternary).table := by
    simpa [paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundary_sourceValue
        palette false resource.ternary)
  change ((PaletteFormalBoundary.paletteCorollaBoundary
    palette false resource.ternary).castPortCount
      resource.ternaryArity).sourceValue states = _
  calc
    _ = (PaletteFormalBoundary.paletteCorollaBoundary
          palette false resource.ternary).sourceValue
            (states ∘ Fin.cast resource.ternaryArity) := by
        exact congrFun
          (PaletteFormalBoundary.sourceValue_castPortCount
            resource.ternaryArity _) states
    _ = (palette.left.get resource.ternary).table
          (fun i => states (Fin.cast resource.ternaryArity i)) := by
        rw [hcorolla]
        rfl
    _ = _ := resource.ternaryTable states

/-- The pair boundary of a copy resource has value `1` on equal states and `0` otherwise. -/
theorem pairBoundary_value (states : Fin 2 → Fin 2) :
    (resource.pairBoundary palette).sourceValue states =
      if states 0 = states 1 then 1 else 0 := by
  have hcorolla :
      (PaletteFormalBoundary.paletteCorollaBoundary
        palette true resource.pair).sourceValue =
        (palette.right.get resource.pair).table := by
    simpa [paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundary_sourceValue
        palette true resource.pair)
  change ((PaletteFormalBoundary.paletteCorollaBoundary
    palette true resource.pair).castPortCount
      resource.pairArity).sourceValue states = _
  calc
    _ = (PaletteFormalBoundary.paletteCorollaBoundary
          palette true resource.pair).sourceValue
            (states ∘ Fin.cast resource.pairArity) := by
        exact congrFun
          (PaletteFormalBoundary.sourceValue_castPortCount
            resource.pairArity _) states
    _ = (palette.right.get resource.pair).table
          (fun i => states (Fin.cast resource.pairArity i)) := by
        rw [hcorolla]
        rfl
    _ = _ := resource.pairTable states

/-- The boundary word of the one-input/two-output fork. -/
abbrev forkWord : Fin (2 + 3 - 2) → Bool :=
  PaletteFormalBoundary.deleteBoundaryWord
    (Fin.append (fun _ : Fin 2 => false)
      (fun _ : Fin 3 => true))
    1 2 (by decide)

/-- The fork word is `false` at position `0`. -/
theorem forkWord_zero : forkWord 0 = false := by
  decide

/-- The fork word is `true` at position `1`. -/
theorem forkWord_one : forkWord 1 = true := by
  decide

/-- The fork word is `true` at position `2`. -/
theorem forkWord_two : forkWord 2 = true := by
  decide

private theorem fork_survivor_zero :
    (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (1 : Fin 5) 2 (by decide)) ⟨0, by decide⟩ =
        (0 : Fin 3) := by
  decide

private theorem fork_survivor_three :
    (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (1 : Fin 5) 2 (by decide)) ⟨3, by decide⟩ =
        (1 : Fin 3) := by
  decide

private theorem fork_survivor_four :
    (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (1 : Fin 5) 2 (by decide)) ⟨4, by decide⟩ =
        (2 : Fin 3) := by
  decide

private theorem fork_index_three_comp
    (states : Fin (2 + 3 - 2) → Fin 2) :
    states ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (1 : Fin (2 + 3)) 2 (by decide)) ⟨3, by decide⟩) =
      states 1 := by
  exact congrArg states fork_survivor_three

private theorem fork_index_zero_comp
    (states : Fin (2 + 3 - 2) → Fin 2) :
    states ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (1 : Fin (2 + 3)) 2 (by decide)) ⟨0, by decide⟩) =
      states 0 := by
  exact congrArg states fork_survivor_zero

private theorem fork_index_four_comp
    (states : Fin (2 + 3 - 2) → Fin 2) :
    states ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (1 : Fin (2 + 3)) 2 (by decide)) ⟨4, by decide⟩) =
      states 2 := by
  exact congrArg states fork_survivor_four

/-- A physical right identity pair joined to a physical left ternary
copy.  The closure is planar because its ports 1 and 2 are adjacent. -/
def forkBoundary : PaletteFormalBoundary palette
    (PaletteFormalBoundary.deleteBoundaryWord
      (Fin.append (fun _ : Fin 2 => false)
        (fun _ : Fin 3 => true)) 1 2 (by decide)) :=
  ((resource.pairBoundary palette).juxtapose
      (resource.ternaryBoundary palette)).closeAdjacentCanonical
        1 2 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)

/-- The actual planar fork copies its first external Boolean state to
both following boundary ports. -/
theorem forkBoundary_value (a b c : Fin 2) :
    (resource.forkBoundary palette).sourceValue ![a, b, c] =
      if a = b ∧ b = c then 1 else 0 := by
  unfold forkBoundary
  simp only [
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical,
    PaletteFormalBoundary.sourceValue_juxtapose,
    juxtaposeBoundaryTensor,
    SymPlGH.Diagram.HalfEdge.contractBoundaryPair]
  simp_rw [resource.pairBoundary_value,
    resource.ternaryBoundary_value]
  simp only [Nat.reduceAdd, Nat.reduceSub]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [SymPlGH.Diagram.HalfEdge.extendBoundaryAssignment,
      fork_index_zero_comp, fork_index_three_comp, fork_index_four_comp]

end BooleanFiniteCopyResource

end SymPlGH.Bridge
