module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBlock

/-!
# The strings of the face `W` and of the other faces through the shaded doubled leaf (proof of Lemma 14.23, `Boxes`)

The facts about the strings of the readings that the pipeline of the shaded doubled leaf needs on the record: the
block `S_u B` of `W` merges to the entries `V` of the contour of the closed tree of the leaf (`Record.SLBlockCoarse`);
the merged reading before the normal forms spells the content left by the pipeline, its removed crossings of the hub
stand as their closings need, and without them it merges to the reading of the merged face after the move
(`Record.SLMergedWords`); a face other than `W` merges the strings of its reading to those after the move
(`Record.SLOtherWords`); in the final digon the content left by the leaf merges to the entries of the hub's closed tree
(`Record.SLDigonCoarse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The block `S_u B` of `W`, item by item, merges to the entries of `V`. -/
def Record.SLBlockCoarse (r : Record) (d : ℕ) : Prop :=
  ∃ B : List (List Word),
    B.flatten = (r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
    B.map List.flatten = (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2)

/-- The merged reading of `W` before the normal forms, its removed crossings of the hub, and its
coarsening to the merged face after the move (non-final branch; `r'` the record of the move, `N` the wire of the
leaf's box). -/
def Record.SLMergedWords (r r' : Record) (d : ℕ) {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)
    (N : ℕ) : Prop :=
  ∃ Vf : RItem → Word,
    (∃ B : List (List Word), B.flatten = (((r.slRho d ++ r.slA d).map fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ++ (r.slCfine d).map fun x => crossWord (r.slProgram d) x.1 x.2) ++
        (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slReading₀ d).map Vf) ∧
    (∀ x ∈ r.slReading₀ d, x.node < (r.slProgram d).length ∧ (Vf x).length = ((r.slProgram d).word x.node).length) ∧
    (∀ x ∈ r.slStubsH d, x.2.1 < (r.slProgram d).length) ∧
    SbClosesItems (r.slProgram d) Vf (r.slStubsH d) (r.slReading₀ d) ∧
    ∃ B : List (List Word), B.flatten = (stubsFilter (r.slStubsH d) (r.slReading₀ d)).map Vf ∧
      B.map List.flatten = (Record.faceReading (r.slMerged ops scale d N)).map r'.itemWord

/-- A face other than `W`, carried through the move, merges the strings of its reading. -/
def Record.SLOtherWords (r r' : Record) (d : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < r.faces.length), i ≠ Section14Record.faceOf r (r.graph.L d) →
    ∃ B : List (List Word), B.flatten = (Record.faceReading r.faces[i]).map r.itemWord ∧
      B.map List.flatten = (Record.faceReading (r.slFi d r.faces[i])).map r'.itemWord

/-- The final digon: no rest, and the content left by the leaf merges to the entries of the hub's closed tree. -/
def Record.SLDigonCoarse (r : Record) (d : ℕ) : Prop :=
  r.slRho d = [] ∧ ∃ B : List (List Word),
    B.flatten = (r.slSegR d ++ r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++
      (r.slCfine d).map (fun x => crossWord (r.slProgram d) x.1 x.2) ∧
    B.map List.flatten = (r.slTh₀ d).contour.map (fun x => crossWord (r.slProgram d) x.1 x.2)

/-- The output list of the box of the leaf reads the strings of the contour of the closed tree of the leaf after the
block `V`, on nodes of the program of the normal forms. -/
def Record.SLCfineString (r : Record) (d : ℕ) : Prop :=
  (∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length) ∧ itemsString (r.slProgram d) (r.slCfine d) =
    WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)))

end SymPlGH.Paper.Section14Record
