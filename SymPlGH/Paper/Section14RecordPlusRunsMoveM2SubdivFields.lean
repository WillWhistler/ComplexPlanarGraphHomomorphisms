module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move

/-!
# The fields of the subdivision of the contraction (Lemma 14.8)

The record of the subdivision of the contraction (`m2Subdiv`) written with the parts of the contraction
(`Record.m2Ra`, `Record.m2Fz`, `Record.m2Nf`, ...): its program is the program of the normal form, its expressions
are the expressions with the two chains of cups, and its faces keep the surviving darts with their new entries and
the content of the face of `ra` replaced by the top of the cups (`m2Subdiv_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace Record

variable (r : Record) (d : ℕ)

/-- The items of a dart of a face after the re-rooting. -/
def m2Old (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  (faceItems f i).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))

/-- **The items of a dart of a face in the subdivision.** -/
def m2SubdivE (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  if intervalPieces (r.m2Fz d) = [] then
    m2EntryBare (r.m2Old d f) (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
      (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
      (intervalItems (r.m2Fz d)) i
  else m2Entry (r.m2Old d f) (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
      (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
      (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 i

/-- **A face in the subdivision.** -/
def m2SubdivFace (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))),
    (f.1.filter (r.graph.m2Keep (r.m2z d))).map (r.m2SubdivE d f),
    if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2)

end Record

variable {r rs : Record} {d : ℕ} (hs : m2Subdiv r d = some rs)
include hs

theorem m2Subdiv_faces : rs.faces = r.faces.map (r.m2SubdivFace d) := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_program : rs.program = (r.m2Nf d).2.1.1 := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_exprs : rs.exprs = r.exprs ++ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d)
    r.exprs.length ++ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
      (r.exprs.length + (r.m2Pn d).length) := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_forms : rs.forms = if r.m2Pn d = [] then r.forms else
    r.forms.filter (fun fm => fm.node ≠ (r.m2CupFace d).2.2) ++
      [⟨cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length, (r.m2Form d).right, (r.m2Form d).left,
        cupChainTop (r.m2Pn d) (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length)⟩] := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_vertexTrees : rs.vertexTrees =
    (rankBelow (r.graph.m2Keep (r.m2z d)) (r.m2Ra d),
      m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)) ::
      (r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
        r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))).map
        fun v => (rankBelow (r.graph.m2Keep (r.m2z d)) v.1, v.2) := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_stretches : rs.stretches =
    ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).map fun i =>
      (rankBelow (r.graph.m2Keep (r.m2z d)) i, r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else []) := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_graph : rs.graph = r.graph.m2Code (r.m2z d) := by
  unfold m2Subdiv at hs
  cases hs
  rfl

theorem m2Subdiv_q : rs.q = r.q := by
  unfold m2Subdiv at hs
  cases hs
  rfl

end SymPlGH.Paper.Section14Record
