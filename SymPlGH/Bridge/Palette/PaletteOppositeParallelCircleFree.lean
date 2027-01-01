module

public import SymPlGH.Bridge.Palette.PaletteHubFanAttach
public import SymPlGH.Bridge.Group.GroupActualInversionCircleFree
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBox

/-!
# Circle-free opposite-shore bundle operations

The exceptional M₂′ circuit uses many adjacent opposite-shore joins.
Every open end remains attached to a vertex, so none of these joins
creates an isolated free circle. These lemmas package that physical
invariant independently of any weight table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {d : ℕ}

/-- The boundary has no closed circles. -/
def CircleFreeVertexBoundary {palette : Palette K d} {n : ℕ}
    {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) : Prop :=
  diagram.gadget.shape.BoundaryVertexEnded ∧
    diagram.gadget.shape.circles = 0

/-- Relabelling the colour word keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.relabelColour
    {palette : Palette K d} {n : ℕ} {old new : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette old) (colour : old = new)
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary (diagram.relabelColour colour) :=
  ⟨diagram.relabelColour_boundaryVertexEnded colour safe.1,
    (diagram.relabelColour_circles colour).trans safe.2⟩

/-- Casting the port count keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.castPortCount
    {palette : Palette K d} {m n : ℕ} {word : Fin m → Bool}
    (diagram : PaletteFormalBoundary palette word) (h : m = n)
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary (diagram.castPortCount h) := by
  cases h
  exact safe

/-- Iterated rotation keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.rotateN
    {palette : Palette K d} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (steps : ℕ)
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary (diagram.rotateN steps) :=
  ⟨PaletteFormalBoundary.rotateN_boundaryVertexEnded steps diagram safe.1,
    (PaletteFormalBoundary.rotateN_circles steps diagram).trans safe.2⟩

/-- Rotation keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.rotate
    {palette : Palette K d} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary diagram.rotate :=
  ⟨diagram.rotate_boundaryVertexEnded safe.1,
    diagram.rotate_circles.trans safe.2⟩

/-- Casting a uniformly coloured boundary keeps it circle free. -/
theorem CircleFreeVertexBoundary.castUniform
    {palette : Palette K d} {m n : ℕ} {side : Bool}
    (diagram : PaletteFormalBoundary palette (fun _ : Fin m => side))
    (h : m = n) (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary (diagram.castUniform side h) := by
  unfold PaletteFormalBoundary.castUniform
  exact (safe.castPortCount diagram h).relabelColour _ _

/-- Swapping the two blocks of a boundary keeps it circle free. -/
theorem CircleFreeVertexBoundary.rotateBlockSwap
    {palette : Palette K d} {m n : ℕ}
    (left : Fin m → Bool) (right : Fin n → Bool)
    (diagram : PaletteFormalBoundary palette (Fin.append left right))
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary (diagram.rotateBlockSwap left right) := by
  unfold PaletteFormalBoundary.rotateBlockSwap
  exact ((safe.rotateN diagram n).castPortCount _ _).relabelColour _ _

/-- The juxtaposition of two circle-free boundaries is circle free. -/
theorem CircleFreeVertexBoundary.juxtapose
    {palette : Palette K d} {m n : ℕ}
    {left : Fin m → Bool} {right : Fin n → Bool}
    (first : PaletteFormalBoundary palette left)
    (second : PaletteFormalBoundary palette right)
    (firstSafe : CircleFreeVertexBoundary first)
    (secondSafe : CircleFreeVertexBoundary second) :
    CircleFreeVertexBoundary (first.juxtapose second) :=
  ⟨first.juxtapose_boundaryVertexEnded second firstSafe.1 secondSafe.1,
    by rw [PaletteFormalBoundary.juxtapose_circles,
      firstSafe.2, secondSafe.2]⟩

/-- Closing a middle adjacent pair keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.closeMiddleCanonical
    {palette : Palette K d} {a b : ℕ}
    {word : Fin ((a+b)+2) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (ha : 0 < a)
    (hcolour : word (middlePairFirst a b) ≠
      word (middlePairSecond a b))
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary
      (diagram.closeMiddleCanonical ha hcolour) := by
  unfold PaletteFormalBoundary.closeMiddleCanonical
  constructor
  · exact diagram.closeAdjacentCanonical_boundaryVertexEnded
      _ _ _ _ _ _ _ _ _ safe.1
  · rw [diagram.closeAdjacentCanonical_circles_of_boundaryVertexEnded
      _ _ _ _ _ _ _ _ _ safe.1]
    exact safe.2

/-- Closing two adjacent ports keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.closeAdjacentCanonical
    {palette : Palette K d} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (different : first ≠ second)
    (thirdFirst : third ≠ first) (thirdSecond : third ≠ second)
    (beforeFirst : (finRotate n).symm first = third)
    (beforeSecond : (finRotate n).symm second = first)
    (colour : word first ≠ word second)
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary
      (diagram.closeAdjacentCanonical first second third different
        thirdFirst thirdSecond beforeFirst beforeSecond colour) :=
  ⟨diagram.closeAdjacentCanonical_boundaryVertexEnded
      first second third different thirdFirst thirdSecond beforeFirst
      beforeSecond colour safe.1,
    (diagram.closeAdjacentCanonical_circles_of_boundaryVertexEnded
      first second third different thirdFirst thirdSecond beforeFirst
      beforeSecond colour safe.1).trans safe.2⟩

/-- Attaching a circle-free two-port box at the last port of a circle-free host gives a circle-free
    boundary. -/
theorem CircleFreeVertexBoundary.attachTwoPortAtLast
    {palette : Palette K d} {n : ℕ}
    {left : Fin (n+1) → Bool} {right : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette left)
    (box : PaletteFormalBoundary palette right)
    (colour : left (Fin.last n) ≠ right 0)
    (hostSafe : CircleFreeVertexBoundary host)
    (boxSafe : CircleFreeVertexBoundary box) :
    CircleFreeVertexBoundary (host.attachTwoPortAtLast box colour) := by
  have rawSafe : CircleFreeVertexBoundary
      (host.attachTwoPortAtLastRaw box colour) := by
    unfold PaletteFormalBoundary.attachTwoPortAtLastRaw
    apply CircleFreeVertexBoundary.rotate
    apply CircleFreeVertexBoundary.closeAdjacentCanonical
    exact hostSafe.juxtapose host box boxSafe
  unfold PaletteFormalBoundary.attachTwoPortAtLast
  exact rawSafe.castPortCount _ _

/-- Joining the last positive port of one circle-free boundary to the first negative port of
    another gives a circle-free boundary. -/
theorem CircleFreeVertexBoundary.lastFirstPositiveNegativeJoin
    {palette : Palette K d} {a b : ℕ} (ha : 0 < a)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (firstSafe : CircleFreeVertexBoundary first)
    (secondSafe : CircleFreeVertexBoundary second) :
    CircleFreeVertexBoundary
      (SymPlGH.Bridge.lastFirstPositiveNegativeJoin ha palette
        headWord suffix first second) := by
  unfold SymPlGH.Bridge.lastFirstPositiveNegativeJoin
  apply CircleFreeVertexBoundary.relabelColour
  apply CircleFreeVertexBoundary.closeMiddleCanonical
  apply CircleFreeVertexBoundary.relabelColour
  apply CircleFreeVertexBoundary.castPortCount
  exact firstSafe.juxtapose first second secondSafe

/-- One step of the opposite-parallel join keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.oppositeParallelJoinStep
    {palette : Palette K d} (a b : ℕ) (ha : 0 < a)
    (diagram : PaletteFormalBoundary palette
      (oppositeParallelWord (a+1) (b+1)))
    (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary
      (SymPlGH.Bridge.oppositeParallelJoinStep a b ha palette diagram) := by
  unfold SymPlGH.Bridge.oppositeParallelJoinStep
  apply CircleFreeVertexBoundary.relabelColour
  apply CircleFreeVertexBoundary.closeMiddleCanonical
  apply CircleFreeVertexBoundary.relabelColour
  exact safe.castPortCount diagram _

/-- Closing an opposite-parallel bundle of `m` strands keeps a boundary circle free. -/
theorem CircleFreeVertexBoundary.closeOppositeParallelBundle
    {palette : Palette K d} (a b : ℕ) (ha : 0 < a) :
    ∀ (m : ℕ) (diagram : PaletteFormalBoundary palette
      (oppositeParallelWord (a+m) (b+m))),
      CircleFreeVertexBoundary diagram →
      CircleFreeVertexBoundary
        (SymPlGH.Bridge.closeOppositeParallelBundle palette a b ha m diagram) := by
  intro m
  induction m with
  | zero =>
      intro diagram safe
      simpa only [SymPlGH.Bridge.closeOppositeParallelBundle,
        Nat.add_zero] using safe
  | succ m ih =>
      intro diagram safe
      change CircleFreeVertexBoundary
        (SymPlGH.Bridge.closeOppositeParallelBundle palette a b ha m
          (SymPlGH.Bridge.oppositeParallelJoinStep (a+m) (b+m) (by omega)
            palette diagram))
      exact ih _ (CircleFreeVertexBoundary.oppositeParallelJoinStep
        (a+m) (b+m) (by omega) diagram safe)

/-- Attaching a circle-free negative fan to a circle-free hub gives a circle-free boundary. -/
theorem CircleFreeVertexBoundary.attachNegativeFanToHub
    {palette : Palette K d} (k n l h : ℕ) (hn : 0 < n)
    (current : PaletteFormalBoundary palette
      (oppositeParallelWord k (l+h)))
    (fan : PaletteFormalBoundary palette (fun _ : Fin (n+h) => false))
    (currentSafe : CircleFreeVertexBoundary current)
    (fanSafe : CircleFreeVertexBoundary fan) :
    CircleFreeVertexBoundary
      (SymPlGH.Bridge.attachNegativeFanToHub palette k n l h hn
        current fan) := by
  unfold SymPlGH.Bridge.attachNegativeFanToHub
  apply CircleFreeVertexBoundary.closeOppositeParallelBundle
  apply CircleFreeVertexBoundary.relabelColour
  apply CircleFreeVertexBoundary.castPortCount
  apply CircleFreeVertexBoundary.relabelColour
  apply CircleFreeVertexBoundary.rotateBlockSwap
  apply CircleFreeVertexBoundary.relabelColour
  apply CircleFreeVertexBoundary.castPortCount
  apply CircleFreeVertexBoundary.juxtapose
  · apply CircleFreeVertexBoundary.rotateBlockSwap
    exact currentSafe.relabelColour current _
  · exact fanSafe

end SymPlGH.Bridge
