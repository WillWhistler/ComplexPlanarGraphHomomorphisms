module

public import SymPlGH.Even.Direct.Tag3.Tag3Core
public import SymPlGH.Even.Direct.White.WhiteBigonChordTyped
public import SymPlGH.Even.Direct.White.WhiteBigonChordShape

/-!
# The move of tag 3 on a white bigon, as a function of the state

Theorem 14.10 and Lemmas 14.20 and 14.23. The move of
tag 3 on a white bigon is the clearing and the gather (`tag3GatherState`), then the move on the chord they read
(`tag3StateChord`): from the data of a state, `tag3StateFrom`; as a function of the state and its drawing data (the
host ribbons, the COPY legs, the roots, the stems and the fringe leaves), `tag3State`, which reads no old node list and
no face assignment (`tag3StateFrom_eq`). At a white bigon of a route-typed shape the clearing and the gather read the
bigon as one chord whose interior is attached to its inner sides and natural for the passage of `A_L`
(`ReplayTable.Shape.tag3Gather_next`); the move on the chord then gives a shape of the live map after the cut
(`tag3StateChord_shape`), takes the value to `q⁻¹` times the new value (`tag3WriteChord_value_written`) and keeps the
route typing (`tag3StateChord_routeTyped`). So the state `tag3State` at the drawing data of the shape has the value of
the state up to the product of the scale of the gather (`tag3Scale`, a unit, read off the drawing data of the state
only: `tag3Scale_eq`) and `q⁻¹`, writes the live map after the cut and is route-typed, at any written data of the shape
with a face assignment of its stems (`ReplayTable.Shape.tag3State_next_of`) and so at those of its physical material
(`ReplayTable.Shape.tag3State_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of tag 3 on a white bigon from the data `D₀` of a state** (Theorem 14.10): the
clearing and the gather, then
the move on the chord they read, the gathered interior with the unbundling junction between the inner sides `u` and the
new bundle of the stem of `Q`. -/
def tag3StateFrom (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d : ℕ) (rest : List MacroVertex)
    (s : MacroState) : MacroState :=
  T.tag3StateChord M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe d (sweepName s.freshBase 5 3)
    (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 3)
    (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 4)
    (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length rest)
    (T.tag3GatherInterior X M D₀ d s.freshBase s.1.1.length rest) (T.tag3GatherState X M D₀ d rest s)

/-- **The move of tag 3 on a white bigon, as a function of the state and its drawing data** (Theorem 14.10): the host
ribbons, the COPY legs, the roots, the stems and the fringe leaves of the written state; no old node list and no face
assignment enter. -/
def tag3State (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  T.tag3StateFrom X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s

/-- **The move of tag 3 reads only the drawing data of the state** (for Lemma 14.13): data with the same drawing
data give the same state, whatever their old nodes, face assignment and list `rest`. -/
theorem tag3StateFrom_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d : ℕ)
    (rest rest' : List MacroVertex) (s : MacroState) :
    T.tag3StateFrom X M D₀ d rest s = T.tag3StateFrom X M D₀' d rest' s := by
  have hG := T.tag3Gathered_sameCore X M h d s.freshBase s.1.1.length rest rest'
  unfold tag3StateFrom
  rw [hG.hostIn, hG.root, hG.legs, hG.fringe, T.tag3GatherPre_step X M h d _ _ rest rest',
    T.tag3GatherIO_eq X M h d _ _ rest rest', T.tag3GatherInterior_eq X M h d _ _ rest rest',
    T.tag3GatherState_eq X M h d rest rest' s]

/-- **The scale of the move of tag 3** (for Lemma 14.13): the scale of the gather of the interior of the chord the
clearing reads, at the drawing data of the state. -/
def tag3Scale (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : K :=
  X.chordGatherScale M (T.tag3ClearedD M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
      s.1.1.length) d s.freshBase (sweepName s.freshBase 5 4)
    (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length)
    (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length) []
    (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length)
      (sweepName s.freshBase 5 4)
      (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length))

/-- **The scale of the move of tag 3 is the scale of its gather** (Section 14) at the data of the state
with any old nodes, face assignment and list `rest`. -/
theorem tag3Scale_eq (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (d : ℕ) (s : MacroState) (rest : List MacroVertex) :
    T.tag3Scale X M hostIn legs root stem fringe d s =
      T.tag3GatherScale X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest :=
  T.tag3GatherScale_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d _ _ [] rest

/-- **The move of tag 3 on a white bigon of a route-typed shape, at written data of the shape** (for
Lemma 14.13): at the host ribbons and COPY legs of the shape and roots, stems and fringe
leaves of written data of it, with a face assignment of its stems, the state `tag3State` has the value of the state up
to `tag3Scale · q⁻¹`, the scale a unit, is a shape of the live map after the cut, and is route-typed. The typing data
take the physical coupons and the fusion, the vacua are not of list `1` and are typed at their current only, and the
node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3State_next_of [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      macroDenote T.alphabet s.1 = T.tag3Scale X M hostIn legs root stem fringe d s * (T.q : K)⁻¹ *
        macroDenote T.alphabet (T.tag3State X M hostIn legs root stem fringe d s).1 ∧
      T.tag3Scale X M hostIn legs root stem fringe d s ≠ 0 ∧
      Shape T entrance M' (T.tag3State X M hostIn legs root stem fringe d s) hostIn' legs' [] physical' old' ∧
      (T.tag3State X M hostIn legs root stem fringe d s).RouteTyped T R := by
  obtain ⟨rest, val, unit, shape₂, W₂, F₂, C, att, nat, typed₂, -, -, -⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      vacPorts cupsOld W F
  have hsc := T.tag3Scale_eq X M hostIn legs old root stem fringe rf d s rest
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  set G := T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest with hG
  set s₂ := T.tag3GatherState X M D₀ d rest s with hs₂
  have Wg : WrittenData T M s₂.1 G.hostIn G.legs (T.stemPhysical M G.root G.stem G.fringe) G.old G.root G.stem
      G.fringe := W₂
  have darts : M.count ≠ 0 → ∀ e ∈ s₂.1.ribbonNames, (∃ a ∈ macroWord s₂.1 e, a.1 ∈ T.oldLetters) →
      G.rf e ∈ M.darts ∧ M.black (G.rf e) = false := F₂.darts
  have v := tag3WriteChord_value_written T Wg bg s₂.freshBase (fun _ hx => s₂.drawingName_lt_freshBase hx)
    s₂.freshBase_mod C nat
  have e : T.tag3State X M hostIn legs root stem fringe d s = T.tag3StateFrom X M D₀ d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  rw [e]
  exact ⟨_, _, _, _, by rw [hsc, val, v, mul_assoc]; rfl, by rw [hsc]; exact unit,
    T.tag3StateChord_shape entrance M M' s₂ G.hostIn G.legs (T.stemPhysical M G.root G.stem G.fringe) G.old G.root
      G.stem G.fringe shape₂ Wg d bg C col' sh' step att ⟨G.rf, darts, F₂.olds, F₂.leaves, F₂.stems⟩,
    T.tag3StateChord_routeTyped R P M s₂ G.hostIn G.legs (T.stemPhysical M G.root G.stem G.fringe) G.old G.root
      G.stem G.fringe Wg bg C typed₂⟩

end ReplayTable

end SymPlGH.Record.Direct
