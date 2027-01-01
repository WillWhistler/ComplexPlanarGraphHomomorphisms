module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitCodeProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeCoordinateStarterBatch
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalActualQuery

/-!
# Fixed-degree interpolation from a paid three-coordinate orbit

The starter writer and the numeric columns share the same matrix
power. A fixed family of three literal finishers supplies the
diagonal queries and preserves the equality labels.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

variable {K : Type} [Field K]

/-- The labelled open boundaries of the orbit, with both ends on the left. -/
abbrev LeftOrbitCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

/-- The bit encoding of `LeftOrbitCode a b`. -/
abbrev leftOrbitCodeBits (a b : K) : BitEncoding (LeftOrbitCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

/-- The three fixed maps from a symmetric right boundary to a
left diagonal, with their physical words and exact tables. -/
structure OrbitFinishers (a b : K) (degree : ℕ) where
  matrix : Fin 3 → Matrix (Fin 2) (Fin 3) K
  boundary : Fin 3 → RightBoundary a b →
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)
  program : Program (ℕ × OrbitCode a b) (LeftOrbitCode a b)
    (prodBitEncoding natBitEncoding (orbitCodeBits a b)) (leftOrbitCodeBits a b)
  printExact : ∀ (label : Fin 3) (right : RightBoundary a b),
    program.run (label.val, PaletteLabelledOpenBoundary.ofBoundary right) =
      PaletteLabelledOpenBoundary.ofBoundary (boundary label right)
  value : ∀ (label : Fin 3) (right : RightBoundary a b),
    (∀ i j : Fin 2, right.sourceValue ![i,j] = right.sourceValue ![j,i]) →
    ∀ x y : Fin 2,
      let column := matrix label *ᵥ guoWilliamsBoundaryCoordinates right
      (boundary label right).sourceValue ![x,y] = guoWilliamsDiagonal (column 0) (column 1) x y
  circles : ∀ (label : Fin 3) (right : RightBoundary a b),
    right.gadget.shape.circles = 0 → (boundary label right).gadget.shape.circles = 0
  usesLabels : ∀ (label : Fin 3) (right : RightBoundary a b) {allowed : Bool × ℕ → Prop},
    allowed (false, degree) → allowed (true, 0) → right.UsesLabels allowed →
      (boundary label right).UsesLabels allowed

variable (P : Presentation 2) (a b : P.K) {degree : ℕ}
variable (finishers : OrbitFinishers a b degree)

abbrev BooleanCSPCaiFuGWOrbitDiagonalQuery.coordinate (operation : Transfer a b degree) (index : ℕ) :=
  operation.matrix ^ index *ᵥ starter a b
open BooleanCSPCaiFuGWOrbitDiagonalQuery

private theorem starter_nonzero : starter a b ≠ 0 := by
  intro zero
  have middle := congrFun zero (1 : Fin 3)
  simp [starter] at middle

theorem orbit_cross_ne (operation : Transfer a b degree)
    (orbit : OrbitConditions operation.matrix (starter a b)) (i j : ℕ) (different : i ≠ j) :
    coordinate P a b operation i ⨯₃ coordinate P a b operation j ≠ 0 := by
  have ordered (first second : ℕ) (earlier : first < second) :
      coordinate P a b operation first ⨯₃ coordinate P a b operation second ≠ 0 := by
    have nonzero : coordinate P a b operation first ≠ 0 := by
      intro zero
      apply starter_nonzero P a b
      apply Matrix.mulVec_injective_iff_isUnit.mpr (orbit.unit.pow first)
      simpa only [Matrix.mulVec_zero] using zero
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' nonzero]
    intro scalar equal
    exact guoWilliamsCyclicOrbit_ne_smul_of_lt operation.matrix (starter a b)
      orbit.unit orbit.cyclic orbit.noScalar earlier scalar equal.symm
  rcases Nat.lt_or_gt_of_ne different with earlier | later
  · exact ordered i j earlier
  · rw [← cross_anticomm]
    simpa only [neg_ne_zero] using ordered j i later

private def finishBoundary (left : List (Statement.Signature P.K 2)) (label : Fin 3)
    (right : RightBoundary a b) :
    PaletteFormalBoundary ((guoWilliamsGeneratorPresentation P a b).extend left []).palette
      (fun _ : Fin 2 => true) :=
  (finishers.boundary label right).extend left []

def BooleanCSPCaiFuGWOrbitDiagonalQuery.finishProgram (left : List (Statement.Signature P.K 2)) :=
  (PaletteLabelledOpenBoundary.extendProgram (guoWilliamsF2Palette a b)
    (fun _ : Fin 2 => true) left []).comp finishers.program

private theorem finishProgram_exact (operation : Transfer a b degree)
    (left : List (Statement.Signature P.K 2)) (label : Fin 3) (index : ℕ) :
    (finishProgram P a b finishers left).run (label.val, operation.orbitCodeProgram.run (List.replicate index ())) =
      PaletteLabelledOpenBoundary.ofBoundary (finishBoundary P a b finishers left label (operation.orbit index)) := by
  rw [finishProgram, Program.comp_run, operation.orbitCodeProgram_exact,
    List.length_replicate, finishers.printExact, PaletteLabelledOpenBoundary.extendProgram_ofBoundary]
  rfl

abbrev target_booleanCSPCaiFuGWOrbitDiagonalQuery (left : List (Statement.Signature P.K 2)) :=
  (guoWilliamsGeneratorPresentation P a b).extend left []

def queryEntry (operation : Transfer a b degree) (left : List (Statement.Signature P.K 2)) (u v : P.K) :=
  guoWilliamsMarkedDiagonalPhysicalQueryProgram (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v
    operation.orbitCodeProgram (finishProgram P a b finishers left)

theorem queryEntry_exact (operation : Transfer a b degree) (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (input : PlaneInput (guoWilliamsMarkedDiagonalPresentation (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v))
    (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
      (guoWilliamsMarkedDiagonalDegree (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left).palette input.val))) :
    let column := finishers.matrix label *ᵥ coordinate P a b operation i.val
    planarHolantTarget (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) ((queryEntry P a b finishers operation left u v).run
      ((input, label.val), i.val)) =
      planarHolantTarget (guoWilliamsMarkedDiagonalPresentation (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) (column 0) (column 1))
        (guoWilliamsMarkedDiagonalReweight (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v (column 0) (column 1) input) := by
  dsimp only
  let right := operation.orbit i.val
  let finish := finishBoundary P a b finishers left label right
  let column := finishers.matrix label *ᵥ coordinate P a b operation i.val
  refine guoWilliamsMarkedDiagonalPhysicalQueryProgram_value (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v
    operation.orbitCodeProgram (finishProgram P a b finishers left) input label i finish
    (finishProgram_exact P a b finishers operation left label i.val)
    (finishers.circles label right (operation.orbit_circles i.val))
    (column 0) (column 1) ?_
  intro x y
  have exactValue := finishers.value label right
    (operation.orbit_symmetric i.val) x y
  simp only [right, operation.orbit_coordinates] at exactValue
  exact exactValue

/-- The fixed-degree interpolation query built from a paid three-coordinate orbit. -/
def orbitFiniteQuery (operation : Transfer a b degree)
    (orbit : OrbitConditions operation.matrix (starter a b))
    (normals : (guoWilliamsFinisherNormalMatrix (finishers.matrix)).det ≠ 0)
    (left : List (Statement.Signature P.K 2)) (u v : P.K) :=
  guoWilliamsMarkedDiagonalFiniteQueryFromColumns (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v
    (coordinate P a b operation) (finishers.matrix)
    (guoWilliamsThreeCoordinateStarterBatchProgram P operation.matrix (starter a b) (finishers.matrix))
    (guoWilliamsThreeCoordinateStarterBatchProgram_exact P operation.matrix (starter a b) (finishers.matrix))
    normals (orbit_cross_ne P a b operation orbit) (queryEntry P a b finishers operation left u v)
    (queryEntry_exact P a b finishers operation left u v)

/-- If every left row label of the input satisfies `accept`, and `accept` holds at the operation's
    degree, then every left row label of every query of the finite orbit query satisfies `accept`. -/
theorem orbitFiniteQuery_leftLabels
    (operation : Transfer a b degree) (orbit : OrbitConditions operation.matrix (starter a b))
    (normals : (guoWilliamsFinisherNormalMatrix (finishers.matrix)).det ≠ 0)
    (accept : ℕ → Prop) (eqDegree : accept degree) (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (input : PlaneInput (guoWilliamsMarkedDiagonalPresentation (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v))
    (host : ∀ row ∈ input.val.left, accept row.label)
    (output : PlaneInput (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left))
    (member : output ∈ (orbitFiniteQuery P a b finishers operation orbit normals left u v).queries input) :
    ∀ row ∈ output.val.left, accept row.label := by
  unfold orbitFiniteQuery at member
  obtain ⟨label, i, printed⟩ := guoWilliamsMarkedDiagonalFiniteQueryFromColumns_mem_origin
    (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v (coordinate P a b operation) (finishers.matrix)
    (guoWilliamsThreeCoordinateStarterBatchProgram P operation.matrix (starter a b) (finishers.matrix))
    (guoWilliamsThreeCoordinateStarterBatchProgram_exact P operation.matrix (starter a b) (finishers.matrix))
    normals (orbit_cross_ne P a b operation orbit) (queryEntry P a b finishers operation left u v)
    (queryEntry_exact P a b finishers operation left u v) input output member
  rw [printed]
  apply guoWilliamsMarkedDiagonalPhysicalQueryProgram_leftLabels (target_booleanCSPCaiFuGWOrbitDiagonalQuery P a b left) u v
    operation.orbitCodeProgram (finishProgram P a b finishers left) input label i accept host
  change PaletteCodeUsesLabels (fun label => label.1 = false → accept label.2)
    ((finishProgram P a b finishers left).run
      (label.val, operation.orbitCodeProgram.run (List.replicate i.val ()))).val
  rw [finishProgram_exact P a b finishers operation left label i.val]
  let allowed : Bool × ℕ → Prop := fun label => label.1 = false → accept label.2
  have copy : allowed (false, degree) := fun _ => eqDegree
  have generator : allowed (true, 0) := by simp [allowed]
  have labels := finishers.usesLabels label (operation.orbit i.val)
    copy generator (operation.orbit_labels copy generator i.val)
  exact PaletteFormalBoundary.usesLabels_extend labels left []

end

end SymPlGH.Bridge.KowalczykQuartic
