module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubCleared

/-!
# The record cleared at a vertex describes the canonical cleared state (Theorem 14.10, `Clearing`)

The state re-rooted at the black corner `x` of a vertex, its root tree made bare and its grafts moved into the host:
when the tree of the vertex holds no mark, or holds the two marks as adjacent children of its root with the first
chain after the grafts not over a mark (`ClearAt`), the record cleared at `x` describes its canonical state, read
by the record of the canonical state before the re-rooting (`clearVertex_canon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The data of a clearing at the vertex of the black corner `x`**: the record `⟨x, ds, T⟩` of the state, its tree
without marks or with the two marks as adjacent children of its root, the normal form of the tree split into the
grafts `gs` and the rest. -/
structure ClearAt (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ)
    (X : OState Dt) (x : Dt) (ds : List Dt) (T : CTree) (blk : StripStack → List ℕ → List (List ℕ × List ℕ))
    (gs rest : List CTree) : Prop where
  inv : StateInv Kt letters decs PM X
  mem : (⟨x, ds, T⟩ : VRec Dt) ∈ X.verts
  marks : (markOne ∉ T.leaves ∧ markTwo ∉ T.leaves) ∨ (MarkPairIn T ∧ ∀ c ∈ rest.head?, c.isMarkChain = false)
  noGhost : T.hasGhost = false
  notGhost : T.isGhost = false
  hfr : ∀ e ∈ X.blacks.flatten, (X.fringes e).any fringeHasGhost = false
  fresh : BlockFresh X.ltr X.rootBareAvoid blk
  parts : (T.pushNF blk [] []).1 = gs ++ rest
  leafless : ∀ g ∈ gs, g.leaves = []
  restHead : ∀ c ∈ rest.head?, c.leaves ≠ []

/-- **Theorem 14.10 (`Clearing`), the record cleared at a vertex**: the record cleared at `x` describes the canonical
cleared state of the state re-rooted at `x`. -/
theorem clearVertex_canon {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    {gs rest : List CTree} (P : ClearAt Kt letters decs PM (X.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X) {K : RecordKit} {r : Record} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr)
    (hD : DenotesE Kt K r nm e (X.canon Kt)) (hI : StageInv K letters r) (hK : K.DetachedLocal)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    ∃ nm' : Naming, DenotesE Kt K (r.clearVertex (e x).val) nm' (clearEnum r (e x).val e)
      ((((X.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt) := by
  rcases P.marks with ⟨h₁, h₂⟩ | ⟨hpair, hnm⟩
  · exact PlainClear.denotesE_reroot ⟨P.inv, P.mem, h₁, h₂, P.noGhost, P.notGhost, P.hfr, P.fresh, P.parts,
      P.leafless, P.restHead⟩ hinv hp hsup hD hI hK hitm
  · exact HubClear.denotesE_hub ⟨P.inv, P.mem, hpair, hnm, P.noGhost, P.notGhost, P.hfr, P.fresh, P.parts,
      P.leafless, P.restHead⟩ hinv hp hsup hD hI hK hitm

end SymPlGH.Paper.Section14Record
