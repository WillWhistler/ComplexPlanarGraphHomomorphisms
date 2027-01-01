module

public import SymPlGH.Even.Direct.Tag3.Tag3GrowthAux

/-!
# The events of the move of tag 3

See Section 14. Every event of the record touches at most three intervals: a turn and a
continuation two, a join three (`evSize`). A bundled wire on `k` crossings takes at most `2k + 1` events, a pass adds a
continuation for every old ribbon of the passed leaves, a clearing a continuation for every middle of the moved chain;
the chord continues the word of the stem of `Q` onto every new `Y` ribbon; the exit of a vacuum continues its born wire
through the strip of the exit, and every wire born in the gather, one for every vacuum that leaves, continues onto
itself and starts one strand (`tag3GatherState_counts`). So the record of the move grows by a fixed multiple of the
stems, the fringe leaves and the black darts and of the corners of the segment (`evSize_tag3GatherEvents`,
`evSize_chordContEvents`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The entries of a list of events: an entry per event and per interval it touches. -/
def evSize (E : List WiringEvent) : ℕ := E.length + (E.map fun ev => ev.2.length).sum

/-- The empty record has size zero. -/
@[simp] theorem evSize_nil : evSize [] = 0 := rfl

/-- The size of a concatenation of records is the sum of the sizes. -/
theorem evSize_append (E E' : List WiringEvent) : evSize (E ++ E') = evSize E + evSize E' := by
  simp only [evSize, List.length_append, List.map_append, List.sum_append]
  omega

/-- The size of a record headed by an event adds its intervals plus one. -/
theorem evSize_cons (ev : WiringEvent) (E : List WiringEvent) : evSize (ev :: E) = ev.2.length + 1 + evSize E := by
  simp only [evSize, List.length_cons, List.map_cons, List.sum_cons]
  omega

/-- The continuations of the born wires onto themselves: three entries for every born wire. -/
theorem evSize_bornEvents : ∀ B : List (ℕ × Word), evSize (bornEvents B) = 3 * B.length
  | [] => rfl
  | p :: B => by
    have ih := evSize_bornEvents B
    simp only [bornEvents, List.map_cons, evSize_cons, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- A turn part has size at most three. -/
theorem evSize_turnPart (len tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) : evSize (turnPart len tmp i p) ≤ 3 := by
  unfold turnPart
  split_ifs <;> simp [evSize]

/-- The crossing steps have size linear in the crossings. -/
theorem evSize_crossSteps (len tmp : ℕ → ℕ) (B : ℕ) : ∀ (i acc c : ℕ) (ξ : List (ℕ × Bool)),
    evSize (crossSteps len tmp B i acc c ξ) ≤ 7 * ξ.length + 3
  | _, acc, c, [] => by simp [crossSteps, evSize]
  | i, acc, c, p :: ξ => by
      have ih := evSize_crossSteps len tmp B (i + 1) (tmp (2 * i + 1)) (c + len p.1) ξ
      have ht := evSize_turnPart len tmp i p
      simp only [crossSteps, evSize_append, evSize_cons, evSize_nil, List.length_cons, List.length_nil] at ih ⊢
      omega

/-- The bundle events have size linear in the crossings. -/
theorem evSize_bundleEvents (len tmp : ℕ → ℕ) (B : ℕ) (ξ : List (ℕ × Bool)) :
    evSize (bundleEvents len tmp B ξ) ≤ 7 * ξ.length + 3 := by
  cases ξ with
  | nil => simp [bundleEvents]
  | cons p ξ =>
      have h₁ := evSize_turnPart len tmp 0 p
      have h₂ := evSize_crossSteps len tmp B 1 (crossPiece tmp 0 p) (len p.1) ξ
      simp only [bundleEvents, evSize_append, List.length_cons] at h₂ ⊢
      omega

/-- The continuation events have size three per output. -/
theorem evSize_contEvents (src n : ℕ) (outs : List ℕ) : evSize (contEvents src n outs) = 3 * outs.length := by
  induction outs with
  | nil => rfl
  | cons o outs ih =>
      have e : contEvents src n (o :: outs) =
          (WiringEvent.continuation, [(src, 0, n), (o, 0, n)]) :: contEvents src n outs := rfl
      rw [e, evSize_cons, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega

/-- The copy events have size three per ribbon. -/
theorem evSize_copies (len σ : ℕ → ℕ) (es : List ℕ) :
    evSize (es.map fun e => (WiringEvent.continuation, [(e, 0, len e), (σ e, 0, len e)])) = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      rw [List.map_cons, evSize_cons, ih, List.length_cons]
      simp
      omega

/-- The pass events have size linear in the leaf weight. -/
theorem evSize_passEvents (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) :
    evSize (passEvents len tmp σ fs B B') ≤ 20 * (fs.map fun f => f.links.length + 2).sum + 6 := by
  unfold passEvents
  rw [evSize_append, evSize_append, evSize_contEvents, evSize_copies]
  have h₁ := evSize_bundleEvents len tmp B (pathCrossings fs)
  have h₂ := length_pathCrossings fs
  have h₃ := length_flatMap_leafOld fs
  have h₄ := sum_double_le fs
  simp only [List.length_singleton]
  omega

/-- The clearing events have size linear in the links and names. -/
theorem evSize_clearEvents (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) :
    evSize (clearEvents len tmp links ts B B') ≤ 7 * links.length + 3 * ts.length + 6 := by
  unfold clearEvents
  rw [evSize_append, evSize_contEvents]
  have h₁ := evSize_bundleEvents len tmp B (chainCross links)
  have h₂ : (chainCross links).length = links.length := by simp [chainCross]
  have h₃ := length_chainMiddles_le ts
  simp only [List.length_append, List.length_singleton]
  omega

/-- The pass events of the data have size linear in the leaf weight. -/
theorem evSize_passEventsD (D : ClearData) (i b kk : ℕ) :
    evSize (passEventsD D i b kk) ≤ 20 * ((D.fringe i).map fun f => f.links.length + 2).sum + 6 := by
  unfold passEventsD
  split_ifs
  · simp
  · exact evSize_passEvents _ _ _ _ _ _

/-- The clearing step events have size linear in the links and names. -/
theorem evSize_clearStepEvents (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) :
    evSize (clearStepEvents m base k os links) ≤ 7 * links.length + 3 * os.length + 6 := by
  unfold clearStepEvents
  split_ifs
  · simp
  · have := evSize_clearEvents (fun e => (macroWord m e).length) (clearAux base k os) links (clearChain base k os 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k os 0))
    rw [length_clearChain] at this
    exact this

/-- The bundle events of the data have size linear in the links. -/
theorem evSize_bundleEventsD (m : Macro) (links : List StripLink) (b kk : ℕ) :
    evSize (bundleEventsD m links b kk) ≤ 7 * links.length + 6 := by
  have := evSize_clearEvents (fun e => (macroWord m e).length) (fun j => sweepName b kk (5 + j)) links []
    (sweepName b kk 3) (sweepName b kk 4)
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this
  exact this

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The bundle events of the preparation have size linear in the stems. -/
theorem evSize_tag3BundleEventsP (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b e₀ : ℕ) :
    evSize (T.tag3BundleEventsP M D i b e₀) ≤ 7 * stemTotal M D.stem + 13 := by
  have hs := stem_le_stemTotal M D.stem hi
  unfold tag3BundleEventsP
  split_ifs with h
  · refine (evSize_bundleEventsD _ _ _ _).trans ?_
    have := stem_le_stemTotal M (T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i)
      (D.legs (M.vertex i)))) i (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 4 e₀).stem hi
    rw [T.insertRootD_stemTotal M _ hi, rotateD_stem] at this
    omega
  · refine (evSize_bundleEventsD _ _ _ _).trans ?_
    omega

/-- The second bundle events have size linear in the stems. -/
theorem evSize_tag3BundleEventsQ (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b : ℕ) :
    evSize (tag3BundleEventsQ D i b) ≤ 7 * stemTotal M D.stem + 6 := by
  have hs := stem_le_stemTotal M D.stem hi
  unfold tag3BundleEventsQ
  split_ifs
  · simp
  · refine (evSize_bundleEventsD _ _ _ _).trans ?_
    rw [length_revLinks]
    omega

/-- **The events of the clearing of a white bigon**: at most a fixed multiple of the fringe leaves, the stems and the
black darts. -/
theorem evSize_tag3ClearEvents (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hx : dsx.length ≤ M.blackDarts.length) (hy : dsy.length ≤ M.blackDarts.length) :
    evSize (T.tag3ClearEvents M D₀ d b e₀ dsx dsy) ≤
      60 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4) := by
  have SP := T.tag3ClearP_stemTotal M D₀ d b e₀ dsx dsy pDB qDB
  have hQ := evSize_tag3BundleEventsQ M (T.tag3ClearP M D₀ d b e₀ dsx dsy) qDB b
  unfold tag3ClearEvents tag3ClearEventsP
  dsimp only
  rw [evSize_append]
  have l₁ := leaves_le_leafTotal M D₀.fringe (· + 2) pDB
  have p₁ := evSize_passEventsD D₀ (M.bigonP d) b 0
  have s₁ := T.clearPassD_stemTotal M D₀ pDB b 0 e₀
  have f₁ := T.clearPassD_leafTotal M col sh D₀ pDB b 0 e₀ (· + 2)
  generalize T.clearPassD M D₀ (M.bigonP d) b 0 e₀ = D₁ at s₁ f₁ ⊢
  have l₂ := leaves_le_leafTotal M D₁.fringe (· + 2) qDB
  have p₂ := evSize_passEventsD D₁ (M.bigonQ d) b 1
  have s₂ := T.clearPassD_stemTotal M D₁ qDB b 1 e₀
  generalize T.clearPassD M D₁ (M.bigonQ d) b 1 e₀ = D₂ at s₂ ⊢
  have r₂ : (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)).stem =
    D₂.stem := rfl
  have c₃ := evSize_clearStepEvents (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map D₂.root)).m b 2 (dsx.map (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map D₂.root)).root) ((T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map D₂.root)).stem (M.face (M.bigonQ d)))
  have st₃ : ((T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)).stem
      (M.face (M.bigonQ d))).length ≤ stemTotal M D₂.stem := stem_le_stemTotal M D₂.stem pSB
  rw [List.length_map] at c₃
  have s₃ := T.clearRootD_stemTotal M (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map D₂.root)) (M.face (M.bigonQ d)) dsx b 2 e₀
  rw [r₂] at s₃
  generalize T.clearRootD M (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map D₂.root)) (M.face (M.bigonQ d)) dsx b 2 e₀ = D₃ at s₃ ⊢
  have r₃ : (T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)).stem =
    D₃.stem := rfl
  have c₄ := evSize_clearStepEvents (T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map D₃.root)).m b 3 (dsy.map (T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map D₃.root)).root) ((T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map D₃.root)).stem (M.face (M.bigonP d)))
  have st₄ : ((T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)).stem
      (M.face (M.bigonP d))).length ≤ stemTotal M D₃.stem := stem_le_stemTotal M D₃.stem qSB
  rw [List.length_map] at c₄
  have s₄ := T.clearRootD_stemTotal M (T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map D₃.root)) (M.face (M.bigonP d)) dsy b 3 e₀
  rw [r₃] at s₄
  generalize T.clearRootD M (T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map D₃.root)) (M.face (M.bigonP d)) dsy b 3 e₀ = D₄ at s₄ ⊢
  have b₅ := T.evSize_tag3BundleEventsP M D₄ pDB b e₀
  simp only [evSize_append]
  rw [f₁] at l₂
  omega

/-- **The record and the starts after the clearing and the gather of a white bigon** (Section 14): the events
of the clearing and the gather, then a continuation onto itself for every born wire, one for every vacuum that leaves,
at most two; every born wire starts one new strand. -/
theorem tag3GatherState_counts (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d : ℕ)
    (rest : List MacroVertex) (s : MacroState) :
    evSize (T.tag3GatherState X M D₀ d rest s).wiring =
      evSize s.wiring + evSize (T.tag3GatherEvents X M D₀ d s.freshBase s.1.1.length rest) +
        3 * (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest).length ∧
    (T.tag3GatherState X M D₀ d rest s).strands.length =
      s.strands.length + (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest).length ∧
    (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest).length ≤ 2 := by
  obtain ⟨l, one⟩ := T.tag3Born_size X M D₀ d s.freshBase s.1.1.length rest
  refine ⟨?_, ?_, l⟩
  · show evSize (s.wiring ++ T.tag3GatherEvents X M D₀ d s.freshBase s.1.1.length rest ++
      bornEvents (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)) = _
    rw [evSize_append, evSize_append, evSize_bornEvents]
  · show (s.strands ++ bornStarts (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)).length = _
    rw [List.length_append, length_bornStarts_of_one one]

/-- **The strand starts after the move of tag 3 on a white bigon** (Lemma 14.34): those of the state and one for
every wire born in the gather, at most four more. -/
theorem tag3State_strands_length (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) :
    (T.tag3State X M hostIn legs root stem fringe d s).strands.length ≤ s.strands.length + 4 := by
  obtain ⟨-, hs, hb⟩ := T.tag3GatherState_counts X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s
  unfold tag3State tag3StateFrom
  rw [tag3StateChord_strands, hs]
  omega

/-- **The events of the gather of the interior of a chord**: at most two continuations, of three entries each. -/
theorem evSize_tag3InteriorEvents (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : evSize (T.tag3InteriorEvents X M D₀ d b e₀ rest) ≤ 6 := by
  obtain ⟨l, two⟩ := X.chordEvents_length M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))
  unfold tag3InteriorEvents evSize
  rw [List.map_congr_left two, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- **The events of the clearing and the gather of a white bigon**. -/
theorem evSize_tag3GatherEvents (X : T.FoldedExtraction) (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (rest : List MacroVertex) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts) :
    evSize (T.tag3GatherEvents X M D₀ d b e₀ rest) ≤
      80 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4) := by
  have h₁ := T.evSize_tag3ClearEvents M col sh D₀ d b e₀ (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) pDB qDB pSB qSB (length_vertexAfter_le M _) (length_vertexAfter_le M _)
  have h₂ := evSize_bundleEventsD (T.tag3GatherPre X M D₀ d b e₀ rest).1.m
    (revLinks ((T.tag3GatherPre X M D₀ d b e₀ rest).1.root (M.bigonQ d))
      ((T.tag3GatherPre X M D₀ d b e₀ rest).1.stem (M.bigonQ d))) b (T.tag3GatherPre X M D₀ d b e₀ rest).2.1
  rw [length_revLinks] at h₂
  have h₃ := T.tag3GatherIO_length_le X M D₀ d b e₀ rest pDB qDB
  unfold tag3GatherIO at h₃
  rw [List.length_map] at h₃
  have h₄ := T.evSize_tag3InteriorEvents X M D₀ d b e₀ rest
  unfold tag3GatherEvents
  rw [evSize_append, evSize_append]
  omega

end ReplayTable

/-- The continuations of the chord: one for every new `Y` ribbon, at most two for every corner of the segment. -/
theorem evSize_chordContEvents (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d e₃ len : ℕ) :
    evSize (contEvents e₃ len (chordNewYs M fringe base d)) ≤ 6 * (chordSeg M fringe base d).length := by
  rw [evSize_contEvents]
  unfold chordNewYs
  simp only [List.length_append, List.length_map, List.length_dropLast]
  omega

end SymPlGH.Record.Direct
