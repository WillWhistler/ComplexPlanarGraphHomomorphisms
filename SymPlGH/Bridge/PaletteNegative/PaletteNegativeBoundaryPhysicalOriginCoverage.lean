module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionOrder

/-!
# Coverage of actual physical gadget insertions

The cumulative substitution trace names inserted vertices by a path
through the official first-foreign recursion. Here every valid
foreign-occurrence ordinal gets such a stage, and every vertex of
that stage's selected gadget becomes a `PhysicalInsertedOrigin` at
exactly that ordinal. This is the coverage direction needed to match
the final physical right rows with all generated CSP constraints.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

/-- One actual stage of the official foreign-label scanner, indexed
by the number of substitutions already performed. The selected
gadget's vertex type is retained in the `now` constructor. -/
inductive PhysicalInsertionStage :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) → ℕ → Type where
  | now {host} (hpositive :
      0 < foreignVertexCount P.palette host.code) :
      PhysicalInsertionStage host 0
  | later {host} {ordinal : ℕ}
      (hpositive : 0 < foreignVertexCount P.palette host.code)
      (rest : PhysicalInsertionStage
        (nextForeignHost P newLeft newRight family host hpositive)
        ordinal) :
      PhysicalInsertionStage host (ordinal + 1)

namespace PhysicalInsertionStage

/-- Every ordinal below the initial foreign count reaches an actual
selected replacement. The proof follows the same count-decreasing
recursion as `eliminateForeignLabels`. -/
theorem exists_of_lt
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (ordinal : ℕ)
    (hordinal : ordinal < foreignVertexCount P.palette host.code) :
    Nonempty (PhysicalInsertionStage P newLeft newRight family host
      ordinal) := by
  induction ordinal generalizing host with
  | zero =>
      exact ⟨.now hordinal⟩
  | succ ordinal ih =>
      have hpositive : 0 < foreignVertexCount P.palette host.code := by
        omega
      let next := nextForeignHost P newLeft newRight family
        host hpositive
      have hnext : ordinal <
          foreignVertexCount P.palette next.code := by
        have hcount := nextForeignHost_count_add_one
          P newLeft newRight family host hpositive
        dsimp [next]
        omega
      obtain ⟨rest⟩ := ih next hnext
      exact ⟨.later hpositive rest⟩

/-- Choose the actual stage at an in-range foreign occurrence
ordinal. No source bytes are inferred from this semantic choice. -/
noncomputable def atOrdinal
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (ordinal : Fin (foreignVertexCount P.palette host.code)) :
    PhysicalInsertionStage P newLeft newRight family host ordinal.val :=
  Classical.choice (exists_of_lt P newLeft newRight family
    host ordinal.val ordinal.isLt)

/-- The scanner has one actual stage at a given ordinal. The only
constructor evidence apart from the recursive stage is a proposition,
so its choice cannot change the selected gadget. -/
theorem stage_unique
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (first second : PhysicalInsertionStage P newLeft newRight family
      host ordinal) : first = second := by
  induction first with
  | now hpositive =>
      cases second
      rfl
  | later hpositive rest ih =>
      cases second with
      | later hpositive' rest' =>
          have heq : hpositive = hpositive' := Subsingleton.elim _ _
          subst hpositive'
          congr 1
          exact ih rest'

/-- The ordered vertex type of the gadget selected at this actual
stage. It is dependent on the current host and its foreign label. -/
def GadgetVertex :
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} →
    {ordinal : ℕ} →
    PhysicalInsertionStage P newLeft newRight family host ordinal → Type
  | host, _, .now hpositive =>
      Fin ((host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.vertexCount)
  | _, _, .later _ rest => GadgetVertex rest

/-- Every vertex of a selected gadget is represented by an actual
path through the cumulative physical insertion trace. -/
noncomputable def toOrigin :
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} →
    {ordinal : ℕ} →
    (stage : PhysicalInsertionStage P newLeft newRight family host
      ordinal) → GadgetVertex P newLeft newRight family stage →
      PhysicalInsertedOrigin P newLeft newRight family host
  | _, _, .now hpositive, vertex =>
      .now hpositive vertex
  | _, _, .later hpositive rest, vertex =>
      .later hpositive (toOrigin rest vertex)

/-- The resulting physical origin has exactly the specified
foreign-occurrence ordinal. -/
theorem toOrigin_depth
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family host
      ordinal)
    (vertex : GadgetVertex P newLeft newRight family stage) :
    (toOrigin P newLeft newRight family stage vertex).depth =
      ordinal := by
  induction stage with
  | now hpositive =>
      rfl
  | later hpositive rest ih =>
      simp only [toOrigin, PhysicalInsertedOrigin.depth]
      exact congrArg (· + 1) (ih vertex)

/-- Distinct vertices of the same selected gadget remain distinct
in the cumulative origin type. -/
theorem toOrigin_injective
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family host
      ordinal) :
    Function.Injective
      (toOrigin P newLeft newRight family stage) := by
  induction stage with
  | now hpositive =>
      intro first second h
      injection h
  | later hpositive rest ih =>
      intro first second h
      apply ih
      injection h

/-- Conversely, every existing inserted origin comes from a vertex
of the actual stage at its own ordinal. This identifies the entire
origin type with the stage-wise gadget vertices. -/
theorem toOrigin_surjective
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight family host) :
    ∃ stage : PhysicalInsertionStage P newLeft newRight family
        host origin.depth,
      ∃ vertex : GadgetVertex P newLeft newRight family stage,
        toOrigin P newLeft newRight family stage vertex = origin := by
  induction origin with
  | now hpositive vertex =>
      exact ⟨.now hpositive, vertex, rfl⟩
  | later hpositive rest ih =>
      obtain ⟨stage, vertex, hvertex⟩ := ih
      refine ⟨.later hpositive stage, vertex, ?_⟩
      simp [toOrigin, hvertex]

/-- Each existing origin is a vertex of the canonical stage selected
by its recorded ordinal. This form avoids carrying an arbitrary
stage witness through final-row permutation arguments. -/
theorem atOrdinal_covers_origin
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight family host) :
    ∃ vertex : GadgetVertex P newLeft newRight family
        (atOrdinal P newLeft newRight family host origin.ordinal),
      toOrigin P newLeft newRight family
        (atOrdinal P newLeft newRight family host origin.ordinal)
        vertex = origin := by
  obtain ⟨stage, vertex, hvertex⟩ :=
    toOrigin_surjective P newLeft newRight family origin
  have hstage : stage =
      atOrdinal P newLeft newRight family host origin.ordinal :=
    stage_unique P newLeft newRight family stage _
  subst stage
  exact ⟨vertex, hvertex⟩

end PhysicalInsertionStage

end SymPlGH.Bridge
