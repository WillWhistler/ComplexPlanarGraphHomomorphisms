module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHub
public import SymPlGH.Paper.Section14RecordMoveClearVertexVerts
public import SymPlGH.Paper.Section14RecordMoveClearVertexContent
public import SymPlGH.Paper.Section14OpenUnmarkedCleanSteps

/-!
# A state cleared at one vertex, and the record that describes it (proof of Theorem 14.10, `Clearing`)

`VertexClearedAt` lists what the clearing of the tree of the vertex of a black corner `x` does to an unmarked open
state `S`, giving `S₃`, as the record reads it: the map, the colouring, the names, the letters and the pieces are kept;
the record of the vertex becomes, rooted at `x`, one COPY vertex over chains matched by the chains of the record's
clearing; the leading chains without corner leaf end the fringes of the edge of `x`; the white corners of the vertex
read the contour of the chains cut at their leaves; the maps of the white regions read the old maps with the cups of
the clearing (`cu`) inserted, the legs that the clearing renamed (`σ`) read at their new names; the legs and the
corners are those of the trees. The chains are cut at their cups into middle parts (`ChainSplit`) that spell the old
contour of the vertex read from `x`, renamed.

From these facts the cleared record describes `S₃` (`VertexClearedAt.denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The number of grafts of a cleared tree: its leading chains without corner leaf. -/
def graftCount (ch : List RTree) : ℕ := (ch.takeWhile fun t => t.cornerNames.isEmpty).length

/-- The cups of a list whose first renamed leg is read in a list of legs. -/
def cupsIn (cu : List (Word × List ℕ × List ℕ)) (N : List ℕ) : List (Word × List ℕ × List ℕ) :=
  cu.filter fun x => x.2.1.head?.any fun y => decide (y ∈ N)

/-- **A state cleared at the vertex of the black corner `x`**, as the record `r` reads it with the naming `g` of the
cleared record (see the module comment). -/
structure VertexClearedAt (Kt : OpenKit) (K : RecordKit) (r : Record) (nm g : Naming) (e : Dt ≃ Fin r.graph.count)
    (S S₃ : OState Dt) (x : Dt) (u : VRec Dt) (dsx : List Dt) (chR : List RTree) (gpR : List (Option ℕ))
    (ws : WordProgram) (chS : List CTree) (cu : List (Word × List ℕ × List ℕ))
    (ms : List (List Decision.Even.Open.Item)) (σ : ℕ → ℕ) : Prop where
  data : r.clearData (e x).val = some ((e u.root).val, chR, gpR, ws)
  hub : u ∈ S.verts
  mem : x ∈ u.root :: u.ds
  black : S.black x = true
  cycle : IsCycleList S.S.left⁻¹ (x :: dsx)
  naming : ∀ κ, κ < r.freshKey → g κ = nm κ ∨ ∀ s i, g κ s i = σ (nm κ s i)
  keep_verts : ∀ (j : ℕ) (hj : j < r.vertexTrees.length), j ≠ r.hubIndex (e x).val →
    ∀ κ ∈ r.vertexTrees[j].2.keys, g κ = nm κ
  keep_str : ∀ s ∈ r.stretches, ∀ f ∈ s.2, ∀ κ ∈ f.2.keys, g κ = nm κ
  chains : List.Forall₂ (fun (rc : RTree) (c : CTree) => rc.NodesBelow ws.length ∧ rc.ReadoutsFit ws ∧
    CTree.Agrees Kt (S.C.shore x) c (rc.toCTree ws g) ∧ CTree.Merged (rc.toCTree ws g) c.clean) chR chS
  nonEmpty : ∀ c ∈ chS, c.clean.isEmptyCopy = false
  gaps : List.Forall₂ (fun (o : Option ℕ) (y : Word × List ℕ × List ℕ) => gapWord ws o = y.1 ∧
    y.2.1.length = y.1.length ∧ y.2.2.length = y.1.length) gpR cu
  split : ChainSplit [] [] chS cu ms
  old : ms.flatten = ((dsx.map S.cornerItems).flatten).map (Sum.map σ id)
  ren_ltr : ∀ n, S.ltr (σ n) = S.ltr n
  ren_id : ∀ n, (∀ y ∈ dsx, S.black y = false → n ∉ itemLegs (S.seg y)) → σ n = n
  base : S₃.base = S.base
  cname : S₃.cname = S.cname
  ltr : S₃.ltr = S.ltr
  pieces : S₃.pieces = S.pieces
  verts : ∃ L : List (VRec Dt), S.verts.Perm (u :: L) ∧
    S₃.verts.Perm (⟨x, dsx, .copy (CForest.ofList (chS.drop (graftCount chR)))⟩ :: L)
  fringes : S₃.fringes = Function.update S.fringes (S.S.right x)
    (S.fringes (S.S.right x) ++ (chS.take (graftCount chR)).map fun c => (S.C.shore x, c))
  seg_hub : ∀ (j : ℕ) (y : Dt), (evens dsx)[j]? = some y →
    S₃.seg y = ((splitInr (chS.flatMap CTree.items)).getD j []).drop
      (if j = 0 then ((chS.take (graftCount chR)).flatMap CTree.items).length else 0)
  seg_other : ∀ y, S.black y = false → y ∉ dsx → S₃.seg y = S.seg y
  whites : List.Forall₂ (fun (w w₃ : WRec Dt) => w₃.ds = w.ds ∧ ∀ ℓ : ℕ → ℕ,
    (∀ n ∈ itemLegs (S₃.deco.reading w.ds), ℓ n < Kt.dim (S₃.ltr n).1) →
    w₃.R ((itemLegs (S₃.deco.reading w.ds)).map ℓ) = w.R ((itemLegs (S.deco.reading w.ds)).map (ℓ ∘ σ)) *
      ((cupsIn cu (itemLegs (S₃.deco.reading w.ds))).map fun y => joinVal y.2.1 y.2.2 ℓ).prod) S.whites S₃.whites
  outer : ∀ ℓ : ℕ → ℕ, (∀ n ∈ itemLegs S₃.frame.outerReading, ℓ n < Kt.dim (S₃.ltr n).1) →
    S₃.outerMap ((itemLegs S₃.frame.outerReading).map ℓ) = S.outerMap ((itemLegs S.frame.outerReading).map (ℓ ∘ σ)) *
      ((cupsIn cu (itemLegs S₃.frame.outerReading)).map fun y => joinVal y.2.1 y.2.2 ℓ).prod
  letters : ∀ c ∈ chS, ∀ a ∈ c.legs.zip (c.word (Kt.strand (S.C.shore x))), S₃.ltr a.1 = a.2
  legs : (S₃.legs ++ u.tree.legs).Perm (S.legs ++ chS.flatMap CTree.legs)
  corners : S₃.corners.Perm S.corners
  legs_nodup : S₃.legs.Nodup

end SymPlGH.Paper.Section14Record
