module

public import PlanarHom.RotationFaceCycleDuality

/-!
# Deleting an edge between two faces

The step of growing a tree of the dual (Section 48): an edge whose two
sides lie on different faces is not a bridge; deleting it keeps the graph
connected, merges the two faces into one and leaves every other face as it was,
and every corner of the two old faces, the endpoint corners included, lies on
the merged face. When the graph is connected with a genus-zero rotation system
and only one face, it is a tree: it has one edge fewer than vertices.

This file gives the deleted graph and its rotation system, and states the two
facts as propositions.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization

variable {V E : Type*}

/-- The multigraph with the edge occurrence `e` deleted. -/
def deleteEdge (G : PlanarHom.MultiGraph V E) (e : E) :
    PlanarHom.MultiGraph V {f : E // f ≠ e} where
  src f := G.src f.1
  dst f := G.dst f.1

/-- A dart of the deleted graph, read in the original graph. -/
def liftDart {e : E} (a : Dart {f : E // f ≠ e}) : Dart E := (a.1.1, a.2)

theorem liftDart_injective {e : E} : Function.Injective (liftDart (e := e)) := by
  rintro ⟨⟨f, hf⟩, b⟩ ⟨⟨g, hg⟩, c⟩ h
  simp only [liftDart, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A dart of the original graph off `e`, as a dart of the deleted graph. -/
def restrictDart [DecidableEq E] (e : E) (a : Dart E) : Option (Dart {f : E // f ≠ e}) :=
  if h : a.1 = e then none else some (⟨a.1, h⟩, a.2)

theorem restrictDart_eq_some [DecidableEq E] {e : E} {a : Dart E} {a' : Dart {f : E // f ≠ e}} :
    restrictDart e a = some a' ↔ liftDart a' = a := by
  rcases a with ⟨f, b⟩
  rcases a' with ⟨⟨g, hg⟩, c⟩
  unfold restrictDart liftDart
  by_cases h : f = e
  · subst h
    simp only [dite_true, reduceCtorEq, false_iff, Prod.mk.injEq, not_and]
    intro hgf
    exact absurd hgf hg
  · simp only [h, dite_false, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem dartPair_deleteEdge (G : PlanarHom.MultiGraph V E) {e : E} (a : Dart {f : E // f ≠ e}) :
    (deleteEdge G e).dartPair a = G.dartPair (liftDart a) := by
  unfold MultiGraph.dartPair liftDart deleteEdge
  rfl

/-- **The rotation system after deleting `e`**: each vertex keeps the cyclic
order of its other darts. -/
def deleteRotation [DecidableEq E] {G : PlanarHom.MultiGraph V E} (R : RotationRows G)
    (e : E) : RotationRows (deleteEdge G e) where
  row v := (R.row v).filterMap (restrictDart e)
  nodup v := by
    refine (R.nodup v).filterMap ?_
    intro a a' b ha ha'
    rw [Option.mem_def, restrictDart_eq_some] at ha ha'
    rw [← ha, ← ha']
  mem v a := by
    rw [List.mem_filterMap, dartPair_deleteEdge]
    constructor
    · rintro ⟨x, hx, hxa⟩
      rw [restrictDart_eq_some] at hxa
      subst hxa
      exact (R.mem v _).mp hx
    · intro h
      exact ⟨liftDart a, (R.mem v _).mpr h, restrictDart_eq_some.mpr rfl⟩

/-- **Deleting an edge between two faces** (Section 48). If the two
sides of `e` lie on different faces, then after deleting `e`: the graph has one
face fewer, except when `e` is a loop and the only edge at its vertex, where both
faces of `e` disappear and the vertex becomes isolated; vertices joined before
are joined after; two darts share a face exactly when they shared one before or
both lay on the two faces of `e`; and an endpoint of `e` that keeps a dart keeps
one on the merged face. -/
def EdgeDeletionMergesFaces : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : PlanarHom.MultiGraph V E)
    (R : RotationRows G) (e : E), R.faceOf (e, true) ≠ R.faceOf (e, false) →
    ((∃ a : Dart {f : E // f ≠ e}, (G.dartPair (liftDart a)).1 = (G.dartPair (e, true)).1) →
      Fintype.card (deleteRotation R e).Face + 1 = Fintype.card R.Face) ∧
    ((∀ a : Dart {f : E // f ≠ e}, (G.dartPair (liftDart a)).1 ≠ (G.dartPair (e, true)).1) →
      Fintype.card (deleteRotation R e).Face + 2 = Fintype.card R.Face) ∧
    (∀ u v, G.componentSetoid Finset.univ u v →
      (deleteEdge G e).componentSetoid Finset.univ u v) ∧
    (∀ a b : Dart {f : E // f ≠ e},
      (deleteRotation R e).faceOf a = (deleteRotation R e).faceOf b ↔
        (R.faceOf (liftDart a) = R.faceOf (liftDart b) ∨
          ((R.faceOf (liftDart a) = R.faceOf (e, true) ∨
              R.faceOf (liftDart a) = R.faceOf (e, false)) ∧
            (R.faceOf (liftDart b) = R.faceOf (e, true) ∨
              R.faceOf (liftDart b) = R.faceOf (e, false))))) ∧
    (∀ s : Bool, (∃ a : Dart {f : E // f ≠ e}, (G.dartPair (liftDart a)).1 = (G.dartPair (e, s)).1)
        →
      ∃ a : Dart {f : E // f ≠ e}, (G.dartPair (liftDart a)).1 = (G.dartPair (e, s)).1 ∧
        (R.faceOf (liftDart a) = R.faceOf (e, true) ∨ R.faceOf (liftDart a) = R.faceOf (e, false)))

/-- **One face makes a tree** (Section 48, by Euler's formula). A
connected multigraph with an edge, a genus-zero rotation system and a single
face has exactly one edge fewer than vertices. -/
def OneFaceTree : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : PlanarHom.MultiGraph V E)
    (R : RotationRows G),
    (∀ u v, G.componentSetoid Finset.univ u v) → 0 < Fintype.card E →
    Fintype.card V + Fintype.card R.Face = Fintype.card E + 2 →
    Fintype.card R.Face = 1 → Fintype.card E + 1 = Fintype.card V

end SymPlGH.Paper.Witnesses
