module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafAt
public import SymPlGH.Paper.Section14RecordMoveShadedFacesMergedValue

/-!
# The ghost strips of the merged face after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

The property that the cleaning of the stripped state after the shaded doubled leaf removes, on a face, exactly the
sides of the removed crossings of the hub, with their cups (`SlAt.GhostSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The ghost strips of the cleaning on a face are the sides of the removed crossings of the hub**: for every
face form of the cleaning on the face `L₀` of the stripped state, when the names of the closed sides are legs of
its reading, they are the sides of its ghost strips, with the same atoms. -/
def GhostSides (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (L₀ : List k.Dart) : Prop :=
  ∀ ps : List (List ℕ × List ℕ), (∀ p ∈ ps, (k.next Kt).strip.HasStrip p) → (pairSides ps).Nodup →
    (∀ n ∈ pairSides ps, n ∈ itemLegs ((k.next Kt).strip.deco.reading L₀) ∧ n ∉ (k.final Kt).legs) →
    (k.final Kt).deco.reading L₀ = ((k.next Kt).strip.deco.reading L₀).filter (ghostKeep (pairSides ps)) →
    (∀ n ∈ closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d),
      n ∈ itemLegs ((k.next Kt).strip.deco.reading L₀)) →
    (closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d)).Perm
        (pairSides ps) ∧
      (atomsOf (closePairs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slStubsH d))).Perm (atomsOf ps)

end SlAt

end SymPlGH.Paper.Section14Record
