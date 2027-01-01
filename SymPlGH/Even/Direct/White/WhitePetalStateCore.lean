module

public import SymPlGH.Even.Direct.White.WhitePetalStateShape
public import SymPlGH.Even.Direct.White.WhitePetalStateFuses
public import SymPlGH.Even.Direct.White.WhitePetalCut
public import SymPlGH.Even.Direct.Leaf.LeafDigonState
public import SymPlGH.Even.Direct.Core.CoreRead
public import SymPlGH.Even.Direct.Core.CoreFuseData

/-!
# The move of tag 4 at a state and a row writes the live map after the cut

Lemmas 14.9, 14.11 and 14.34. At written data of a route-typed shape with a face assignment of its
stems, the state after the move of
a white petal whose hub has degree at least four is a shape of the live map after the cut
(`ReplayTable.Shape.tag4State_nextAt`). The move of tag 4 at a state and a row gives, on every written data of the
state, the state after the move of the white petal with its scale when the hub has degree at least four and the fusion
takes the interior of the petal, and the state after the move of the black leaf petal at the corner `rot d` of the leaf
with `q` to its exponent when the hub has degree two. Any state and scalar with these values are a route-typed shape of
the live map after the cut, of the value of the state up to the scalar, which is not zero, with the ledger multiplied by
the scalar (`CoreProg.tag4Next_of_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of a white petal whose hub has degree at least four gives a shape of the live map after the cut, at
given written data** (for Lemma 14.13): at written data of a
route-typed shape with a face assignment of its stems, the state after the move is a shape of the live map after the
cut, is route-typed, and has the value of the state up to `tag4Scale`, which is not zero. -/
theorem Shape.tag4State_nextAt [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word),[(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word),[(X.vacLetter ω,true),(T.L.strand s',false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      Shape T entrance M' (T.tag4State X M hostIn legs root stem fringe d s) hostIn' legs' [] physical' old' ∧
      (T.tag4State X M hostIn legs root stem fringe d s).RouteTyped T R ∧
      macroDenote T.alphabet s.1 = T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 *
        macroDenote T.alphabet (T.tag4State X M hostIn legs root stem fringe d s).1 ∧
      T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 ≠ 0 := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨ds,cB,dsMem,-⟩ := W.chainAt bB s.freshBase 2
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
  by_cases hb : Tag4Bare M stem fringe d
  · exact T.tag4Next_bare X entrance M M' s hostIn legs physical old shape w hub P typed col' sh' step W F cB dsMem Ob₁
      order hb
  · cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      exact T.tag4Next_clear X entrance M M' s hostIn legs physical old shape w hub P FR typed col' sh' step W F cB
        dsMem Ob₁ order kindsOld hb hf
    | some ω =>
      exact T.tag4Next_fold X entrance M M' s hostIn legs physical old shape w hub P FR typed decTyped col' sh' step W
        F cB dsMem Ob₁ order kindsOld hb hf

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

end Core

end CoreProg

end SymPlGH.Record.Direct
