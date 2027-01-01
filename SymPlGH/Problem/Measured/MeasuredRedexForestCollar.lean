module

public import SymPlGH.Problem.Ordered.OrderedRedexDiskGluing
public import SymPlGH.Problem.RedexAttachmentPortRoster

/-!
# Sew the collars of literal rooted redex branches

The collar of the current selection and the incoming branch disk
keep one ambient drawing. The boundary is read at the surviving
original ports and the ports at the newly reached site.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Kasteleyn

variable {V E : Type} {G : MultiGraph V E}

/-- A chosen closed region is a disk covering the selected
redex and the fixed filled cells. The boundary meets the
shared tracks at one ordered occurrence of each named port. -/
structure OrderedRedexCollar (D : PlaneDrawing G) (selected common : SelectedSubgraph G)
    (location : Dart E → Plane) (filled region : Set Plane) where
  chart : Plane ≃ₜ Plane
  disk : homeomorphicClosedDisk chart = region
  inside : D.selectedImage selected ∪ filled ⊆ interior region
  count : ℕ
  word : Fin count → Dart E
  names : range word = selected.departingCommonDarts common
  loop : ℝ → Schoenflies.Plane
  time : Fin count → ℝ
  simple : Schoenflies.IsLoop loop
  boundary : loop '' Icc 0 1 = euclideanCoordinates '' frontier region
  order : StrictMono time
  atPort : ∀ i, time i ∈ Ioo 0 1 ∧ loop (time i) = euclideanCoordinates (location (word i))
  exactPorts : frontier region ∩ D.selectedImage common = location '' selected.departingCommonDarts common

/-- A local branch patch. Its exposed arcs give the two parts
of the next boundary word. Its middle seam is covered by the
two disks, and the newly attached centre stroke is clear of
the exposed boundary. -/
structure OrderedRedexBranchPatch (D : PlaneDrawing G) (common : SelectedSubgraph G)
    (location : Dart E → Plane) (a : Dart E) (old fresh : Set (Dart E))
    (before after : Set Plane) where
  leftCount : ℕ
  rightCount : ℕ
  leftWord : Fin leftCount → Dart E
  rightWord : Fin rightCount → Dart E
  leftNames : range leftWord = old
  rightNames : range rightWord = fresh
  start : Plane
  finish : Plane
  left : OrderedRedexBoundaryArc (D.selectedImage common) (location ∘ leftWord) start finish
  right : OrderedRedexBoundaryArc (D.selectedImage common) (location ∘ rightWord) finish start
  chart : Plane ≃ₜ Plane
  seam : Set Plane
  meetArcs : range left.path ∩ range right.path ⊆ ({start,finish} : Set Plane)
  previousBoundary : frontier before = range left.path ∪ seam
  branchBoundary : frontier (homeomorphicClosedDisk chart) = range right.path ∪ seam
  meetDisks : before ∩ homeomorphicClosedDisk chart = seam
  openSeam : (seam \ (range left.path ∪ range right.path)).Nonempty
  union : after = before ∪ homeomorphicClosedDisk chart
  coversStroke : range (D.curve a.1) ⊆ after
  clearStroke : Disjoint (range (D.curve a.1)) (range left.path ∪ range right.path)

end PlanarHom.MultiGraph
