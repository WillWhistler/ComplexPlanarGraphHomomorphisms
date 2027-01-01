module

public import SymPlGH.Even.Direct.RetireKeeps
public import SymPlGH.Even.Direct.NodesAvoid
public import SymPlGH.Even.Direct.RetireLabels
public import SymPlGH.Even.Direct.Replay.ReplayFits
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.White.WhitePetalFuseOwnerLabels
public import SymPlGH.Even.Direct.TerminalAssembly
public import SymPlGH.Even.Direct.RetireLeafHistory

/-!
# The invariant of the replay at the route

Lemmas 14.22, 14.23, 14.34 and 14.37.

The replay invariant `ReplayGood` holds after the core of a move once the core writes a route-typed state carrying the
anchor, grows the state as Lemma 14.23 asks, writes its numbers below the bound of the half step and its nesting record
within its ports, and names no ribbon by the leg of a white dart of the live map after the cut
(`ReplayGood.coreHalf`); it holds at the seed from the same facts at the seed (`ReplayGood.seed`); and a state with the
invariant has at most `replaySizeBound` bits (`ReplayGood.fits`). The table sources of the route give the tables the
retirement reads (`ReplayTable.retireTables_letterSrcAt`): the island tables of the charts, the cups of the strips,
and no source at the vacua and the decoders.

At the route the anchor (`RouteAnchor`, `routeGood`) is the label invariants, the absence of host passages, the
labels the owners avoid and the history of the leaves. The further labels of the route, the decoders and the closures
of the charts, are neither COPY, nor a corner, nor a strip (`routeExtra_physicalApart`), so the physical labels are of
list `1` (`routeTyping_physicalOne`); an island label not of list `1` is a closure, a further label listed at its shape
(`routeTyping_retireIsl`). So the retirement step of a move keeps the invariant at the route (`routeGood_retire`), the
retirement carrying the label invariants through the tables of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record

section Generic

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The table sources of the route give the tables the retirement reads** (Lemmas 14.22 and 14.37): with the labels
of the island cores distinct, the island tables of the charts of both shores; with the strips of list `1`, the cups of
their far words; no source at the vacua, which are old, and at the decoders, which are neither the transport nor island
labels. -/
theorem ReplayTable.retireTables_letterSrcAt (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    {listOne : ℕ → Bool} (hl : ∀ b, listOne (T.islandLabel (.sl (T.L.strand b) [])) = true) :
    (∀ b, TreeAddrs.StripCups T.islandLabel (T.L.strand b) listOne
      (letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel))) ∧
    (∀ b N ch, ch ∈ T.charts b →
      IslandTables T.islandLabel (T.L.strand b) N ch (letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel))) ∧
    (∀ b, ∀ ω ∈ T.vacua b, ∀ i, letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) ω 0 1 i = none) ∧
    ∀ b, ∀ d ∈ T.decoders b, ∀ m' i, letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) d 0 m' i = none := by
  have hsrc : letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) =
      tableSrcAt T.transportLabel (routeCoreOf T T.islandLabel) :=
    funext fun l => funext fun n => funext fun m => funext fun j => letterSrcAt_eq_tableSrcAt _ _ l n m j
  refine ⟨fun b Y => ⟨hl b, fun i hi => ?_⟩, fun b N ch hch => ?_,
    fun b ω hω i => T.letterSrcAt_old (T.vacuaOld b ω hω) 0 1 i,
    fun b d hd m' i => T.letterSrcAt_apart (fun e => (T.transportApart.2.2.2.2 b).2 (e ▸ hd))
      (fun s hs => ((T.apart_of_mem_islandLabels hs).2.2.2.2.2.2 b).2.1 hd) 0 m' i⟩
  · have hc : routeCoreOf T T.islandLabel (T.islandLabel (.sl (T.L.strand b) Y)) = some (.sl b) :=
      routeCoreOf_coreLabel (k := .sl b) hnd (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    rw [letterSrcAt_sl (T.islandLabel_ne_transportLabel _) hc]
    exact slLetterSrc_far hi
  · rw [hsrc]
    exact islandTables_tableSrcAt T.islandLabel_ne_transportLabel
      ⟨b, ch, routeCoreOf_coreLabel (k := .cl b ch) hnd (mem_coreKinds (Or.inr ⟨ch, hch, rfl⟩))⟩
      ⟨b, routeCoreOf_coreLabel (k := .cu b) hnd (mem_coreKinds (Or.inl (Or.inl rfl)))⟩
      ⟨b, routeCoreOf_coreLabel (k := .dp b) hnd (mem_coreKinds (Or.inl (Or.inr (Or.inl rfl))))⟩
      (fun _ => ⟨b, routeCoreOf_coreLabel (k := .sl b) hnd (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))⟩)
      (fun _ => ⟨b, routeCoreOf_coreLabel (k := .dl b) hnd (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))⟩)

/-- **The retirement keeps the ports of the vacua** (Lemma 14.22): its coupon nodes are coupon nodes of the state. -/
theorem ReplayTable.retireAll_vacPorts [DecidableEq K] (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b)
    {s : MacroState} (hs : ∀ v ∈ s.1.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)])) :
    ∀ v ∈ (T.retireAll X I s).1.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]) := by
  intro v hv hvac
  obtain ⟨-, l, -, hl⟩ := id hvac
  have hm : v ∈ (T.retireAll X I s).1.2.2.filter fun v => v.1.isLeft := List.mem_filter.mpr ⟨hv, by simp [hl]⟩
  exact hs v (List.mem_filter.mp ((T.retireRun_keeps X I s.1.2.2.length s).coupons.subset hm)).1 hvac

/-- **The retirement keeps the cups of the owners on words of old letters**
(Lemmas 14.22 and 14.23): it keeps the owners
of the state, whose words lie below the word program, which only extends; and the owner of a retired tree is fed by its
vacuum next to an identity, with no cup. -/
theorem ReplayTable.retireAll_cupsOld [DecidableEq K] {X : T.FoldedExtraction} (ι : K →+* ℂ)
    (hι : ∀ a, ι (star a) = star (ι a)) (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b))
    (cubes : T.OldWordCubes) (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState}
    {M : LiveMap} (col : M.Coloured) {s : MacroState} (h : StateWithDetached T entrance M s)
    (hs : ∀ v ∈ s.1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) :
    ∀ v ∈ (T.retireAll X I s).1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters ((T.retireAll X I s).1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters ((T.retireAll X I s).1.1.word w) := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := h
  refine T.retireRun_induction ι hι I cand cubes apart col
    (fun a b => (∀ v ∈ a.1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (a.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (a.1.1.word w)) →
      ∀ v ∈ b.1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
        (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (b.1.1.word w)) ∧
          ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (b.1.1.word w))
    (fun _ h => h) (fun _ _ _ h₁ h₂ h => h₂ (h₁ h)) ?_ ?_ s.1.2.2.length detached s physical old
    shape.detached_length_le shape hs
  · intro a _ _ _ _ _ ha v hv vb va J₀ hr
    exact ha v (List.mem_of_mem_erase hv) vb va J₀ hr
  · intro a _ _ _ t ω ℓ shape' _ _ _ _ _ ha v hv vb va J₀ hr
    have hv' : v ∈ eraseAll a.1.2.2 (t.nodes T) ++
        [t.owner T T.islandLabel a.1 (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ] := hv
    rcases List.mem_append.mp hv' with hvk | hvo
    · -- a kept owner: its cups lie on old addresses of the extended program
      have hva : v ∈ a.1.2.2 := (eraseAll_sublist' _ _).subset hvk
      have hw := shape'.wellFormed.recipes v hva _ hr
      obtain ⟨hb, ha'⟩ := ha v hva vb va J₀ hr
      obtain ⟨more, hmore⟩ :=
        (T.retireState_keeps T.islandLabel a t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).words
      refine ⟨fun w e => ?_, fun w e => ?_⟩
      · subst e
        rw [hmore, WordProgram.word_append _ _ hw.1.1]
        exact hb w rfl
      · subst e
        rw [hmore, WordProgram.word_append _ _ hw.1.2]
        exact ha' w rfl
    · -- the owner of the retired tree: its vacuum next to an identity
      rw [List.mem_singleton] at hvo
      subst hvo
      simp only [RootTree.owner, Sum.inr.injEq, Expr.comp.injEq, islandVacua] at hr
      obtain ⟨e, -⟩ := hr
      split_ifs at e <;> (simp only [Expr.tensor.injEq] at e; obtain ⟨rfl, rfl⟩ := e) <;>
        exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

variable {T}
variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The invariant after the core of a move** (for Lemma 14.13): from a state good at `clock`, a core that writes a
route-typed state carrying the anchor, grows the state as Lemma 14.23 asks, writes its numbers below
the bound of the half
step `2·clock + 1` and its nesting record within its ports, and names no ribbon by the leg of a white dart of the live
map after the cut, gives a state good at the half step `2·clock + 1`. -/
theorem ReplayGood.coreHalf {Rt : RouteTyping} {anchor : MacroState → Prop} {Λ c : ℕ}
    {shoreBit : Input D → ℕ → Bool} {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    {x : Input D} {clock : ℕ} {s u : DirectState MacroState G k}
    (good : ReplayGood T Rt anchor Λ c shoreBit design x clock s) (active : clock < (trace D x).length)
    (typed : u.1.RouteTyped T Rt) (anchored : anchor u.1) (growth : MoveGrowth T c (inputMeasure shoreBit x) s u)
    (numbers : u.1.NumbersBelow
      (T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1)))
    (nested : u.1.nesting.length ≤ (portList u.1.1.2.2).length)
    (whiteLegs : ∀ i < (liveMapAt shoreBit x (clock + 1)).count, (liveMapAt shoreBit x (clock + 1)).black i = false →
      legName ((liveMapAt shoreBit x (clock + 1)).name i) ∉ u.1.1.ribbonNames) :
    ReplayGoodDetached T Rt anchor Λ c shoreBit design x clock u :=
  ⟨typed, anchored, numbers, nested, whiteLegs, good.bounds.step growth (by omega)⟩

/-- **The invariant at the seed** (Lemma 14.23): a route-typed seed carrying the anchor, with its
numbers below the bound at
the start, its nesting record within its ports and no ribbon named by the leg of a white dart of the live map, is good
at clock `0`. -/
theorem ReplayGood.seed {Rt : RouteTyping} {anchor : MacroState → Prop} {Λ c : ℕ}
    {shoreBit : Input D → ℕ → Bool} {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    {x : Input D} (typed : (design.seed.run x).1.RouteTyped T Rt) (anchored : anchor (design.seed.run x).1)
    (numbers : (design.seed.run x).1.NumbersBelow
      (T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) 0))
    (nested : (design.seed.run x).1.nesting.length ≤ (portList (design.seed.run x).1.1.2.2).length)
    (whiteLegs : ∀ i < (liveMapAt shoreBit x 0).count, (liveMapAt shoreBit x 0).black i = false →
      legName ((liveMapAt shoreBit x 0).name i) ∉ (design.seed.run x).1.1.ribbonNames) :
    ReplayGood T Rt anchor Λ c shoreBit design x 0 (design.seed.run x) :=
  ⟨typed, anchored, numbers, nested, whiteLegs,
    ReplayBounds.start c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x)⟩

/-- **A good state has at most `replaySizeBound` bits** (for Lemma 14.13): its counts at the half step `2·clock`,
its numbers and its nesting record bound its encoding. -/
theorem ReplayGood.fits {Rt : RouteTyping} {anchor : MacroState → Prop} {Λ c : ℕ}
    {shoreBit : Input D → ℕ → Bool} {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    {x : Input D} {clock : ℕ} {s : DirectState MacroState G k}
    (good : ReplayGood T Rt anchor Λ c shoreBit design x clock s) (hclock : clock ≤ (trace D x).length) :
    (directStateBits macroStateBits G k).size s ≤
      T.replaySizeBound Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) :=
  directState_size_le Λ c _ _ _ (by omega) good.bounds good.numbers good.nested

end Generic

/-! ## The invariant at the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

/-- **The anchor of the route** (for Lemma 14.13): the label
invariants (`ReplayTable.RouteLabels`) at the table of the route, the list `1` of its node tables and its table
sources; no node is a host passage; the owners read no label that no writer of an owner reads
(`ReplayTable.OwnerFree`: COPY and the charts); a vacuum node has one port, at the start of its ribbon; the cups
of the factors of an owner lie on words of old letters; and the state has the history of the leaves
(`MacroState.LeafHistory`): labelled words at its starts, each letter a letter node of its program read forward, whose
replay along the record reproduces every leaf-labelled ribbon of old letters. -/
structure RouteAnchor (s : MacroState) : Prop where
  labels : (routeTable X (routeTyping X)).RouteLabels (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) s
  noHostPass : ∀ v ∈ s.1.2.2, v.1 ≠ .inl (routeTable X (routeTyping X)).hostPass
  avoid : ∀ l₀, (routeTable X (routeTyping X)).OwnerFree l₀ → NodesAvoid l₀ s.1.2.2
  vacPorts : ∀ v ∈ s.1.2.2, (routeTable X (routeTyping X)).VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)])
  cupsOld : ∀ v ∈ s.1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
    (∀ w, vb = .cup w → MagicBlocks.OnWord (routeTable X (routeTyping X)).oldLetters (s.1.1.word w)) ∧
      ∀ w, va = .cup w → MagicBlocks.OnWord (routeTable X (routeTyping X)).oldLetters (s.1.1.word w)
  leaves : s.LeafHistory (routeTable X (routeTyping X)).oldLetters

/-- **The invariant of the replay at the route** (for Lemma 14.13): `ReplayGood` at the table and the typing of the
route, anchored by the anchor of the route (`RouteAnchor`). -/
abbrev routeGood (Λ c : ℕ) (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits) :
    Input D → ℕ → DirectState MacroState G kG → Prop :=
  ReplayGood (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c shoreBit design

/-- **The further labels of the route are neither COPY, nor a corner, nor a strip** (for Lemma 14.13): they are the
decoders of both shores and the closures of the charts. -/
theorem routeExtra_physicalApart (R : RouteTyping) : ∀ l ∈ (routeKeyData X R).extraLabels,
    l ≠ (routeTable X R).L.copy ∧ (∀ s, l ≠ (routeTable X R).L.corner s) ∧ ∀ s, l ≠ (routeTable X R).strip s := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact absurd hl List.not_mem_nil
    · obtain ⟨s, hs⟩ : ∃ s, l ∈ (routeTable X R).decoders s := by
        rcases List.mem_append.mp hl with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨-, hcp, hP, hQ, h0, h1⟩ := (routeTable X R).decodersApart s l hs
      exact ⟨hcp, PhysicalLabels.ne_corner hP hQ, fun s' => by cases s' <;> assumption⟩
  · unfold closureLabels at hl
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hl
    obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hs
    obtain ⟨-, hcp, hP, hQ, -, -, hst⟩ := (routeTable X R).islandLabel_apart (.cl ((routeTable X R).L.strand s) 0 ch)
    exact ⟨hcp, PhysicalLabels.ne_corner hP hQ, fun s' => (hst s').1⟩

/-- **The physical labels are of list `1` at the typing of the route** (for Lemma 14.13): COPY, the
corners and the strips are
no further labels. -/
theorem routeTyping_physicalOne : (routeTable X (routeTyping X)).PhysicalOne (routeTyping X) :=
  EvenTableInputs.physicalOne_routeTypingAt (route_fd X) (routeTyping X) (routeExtra_physicalApart X (routeTyping X))

/-- **An island label not of list `1` at the typing of the route is a further label listed at its shape**
(for Lemma 14.13): it is the closure of a chart, a further label of the key data, and its shape
lists its type; the unit,
the split, the strip and the leaf are neither old, nor decoders, nor closures (the labels of the island cores are
distinct), so of list `1`. -/
theorem routeTyping_retireIsl : ∀ k ∈ coreKinds (routeTable X (routeTyping X)), ∀ p,
    coreShapeAt (routeTable X (routeTyping X)) (routeTyping X).types (routeTable X (routeTyping X)).islandLabel k p →
    (routeTyping X).listOne (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) =
      false →
    p ∈ (routeTyping X).types (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) ∧
      coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k ∈
        (routeTyping X).extraLabels := by
  intro k hk p hp h1
  have hnd := routeCoreNodup X (routeTyping X)
  by_cases hkc : ∃ s ch, k = .cl s ch
  · obtain ⟨s, ch, rfl⟩ := hkc
    have hch : ch ∈ (routeTable X (routeTyping X)).charts s := by
      unfold coreKinds at hk
      obtain ⟨s', -, hs'⟩ := List.mem_flatMap.mp hk
      rcases List.mem_append.mp hs' with h | h
      · simp at h
      · obtain ⟨ch', hch', e⟩ := List.mem_map.mp h
        cases e
        exact hch'
    obtain ⟨-, hty⟩ := hp
    exact ⟨hty, routeClosureExtra X (routeTyping X) s ch hch⟩
  · exfalso
    obtain ⟨s', hs'⟩ := coreLabel_mem_islandLabels hk
    have hold := coreLabel_islandLabel_not_old hk
    have hx : coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k ∉
        (routeKeyData X (routeTyping X)).extraLabels := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact List.not_mem_nil hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact (((routeTable X (routeTyping X)).apart_of_mem_islandLabels hs').2.2.2.2.2.2 false).2.1 hm
          · exact (((routeTable X (routeTyping X)).apart_of_mem_islandLabels hs').2.2.2.2.2.2 true).2.1 hm
      · unfold closureLabels at hm
        obtain ⟨s'', -, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨ch'', hch'', e⟩ := List.mem_map.mp hm
        have e2 : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
            (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) =
              some (.cl s'' ch'') := by
          rw [← e]
          exact routeCoreOf_coreLabel (k := .cl s'' ch'') hnd (mem_coreKinds (Or.inr ⟨ch'', hch'', rfl⟩))
        rw [routeCoreOf_coreLabel hnd hk] at e2
        exact hkc ⟨s'', ch'', Option.some.inj e2⟩
    have h1' : (routeTyping X).listOne
        (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) = true :=
      EvenTableInputs.routeTypingAt_listOne_of hold hx
    simp [h1'] at h1

/-- **The retirement step of a move at the route** (for Lemma 14.13): `ReplayTable.retireAll_good`
at the table and the typing of the route, whose physical labels are of list `1` (`routeTyping_physicalOne`), whose
island labels not of list `1` are further labels listed at their shapes (`routeTyping_retireIsl`) and which contains
the shapes of the kinds of the island cores. The retirement carries the anchor: the label invariants of the route
(`ReplayTable.retireAll_routeLabels`) through the tables its table sources give
(`ReplayTable.retireTables_letterSrcAt`), no host passage, as it removes coupon nodes and adds only owners
(`ReplayTable.retireRun_keeps`), the labels its owners avoid (`ReplayTable.nodesAvoid_retireAll`), and the history of
the leaves (`ReplayTable.retireAll_leafHistory`). -/
theorem routeGood_retire [DecidableEq (routeLetters X).K.K] {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (ι : (routeLetters X).K.K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {Λ c : ℕ} {shoreBit : Input D → ℕ → Bool} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    {x : Input D} {clock : ℕ} {s : DirectState MacroState G kG}
    (good : ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c shoreBit design x
      clock s)
    (h : StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt shoreBit x (clock + 1)) s.1)
    (col : (liveMapAt shoreBit x (clock + 1)).Coloured) (hclock : 2 * clock + 1 < 2 * (trace D x).length)
    (hc : 100 ≤ c)
    (hvac : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, (routeTyping X).listOne ω = false →
      (([] : Word), [(Xf.vacLetter ω, true)]) ∈ (routeTyping X).types ω)
    (hcl : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ([(Xf.vacLetter ω, true)],
      [((routeTable X (routeTyping X)).L.strand b, true), ((routeTable X (routeTyping X)).L.strand b, false)]) ∈
        (routeTyping X).types ((routeTable X (routeTyping X)).islandLabel
          (.cl ((routeTable X (routeTyping X)).L.strand b) 0 ((I b).chartRaw ω))))
    (hΛ : ∀ b, (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ Xf.vacLetter ω ≤ Λ) :
    StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt shoreBit x (clock + 1))
        ((routeTable X (routeTyping X)).retireAll Xf I s.1) ∧
      stateDenote (routeTable X (routeTyping X)).alphabet ((routeTable X (routeTyping X)).retireAll Xf I s.1) =
        stateDenote (routeTable X (routeTyping X)).alphabet s.1 ∧
      routeGood X Λ c shoreBit design x (clock + 1) ((routeTable X (routeTyping X)).retireAll Xf I s.1, s.2) ∧
      ∃ more, ((routeTable X (routeTyping X)).retireAll Xf I s.1).1.1 = s.1.1.1 ++ more := by
  obtain ⟨cups, tabs, vac, decFresh⟩ := (routeTable X (routeTyping X)).retireTables_letterSrcAt
    (routeCoreNodup X (routeTyping X)) (listOne := (routeTableSide X).NT.listOne) fun b =>
      (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) _ _ (k := .sl b) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have keep := (routeTable X (routeTyping X)).retireRun_keeps Xf I s.1.1.2.2.length s.1
  refine (routeTable X (routeTyping X)).retireAll_good ι hι I cand cubes apart good h col hclock hc
    ⟨(routeTable X (routeTyping X)).retireAll_routeLabels _ _ ι hι I cand cubes apart col h cups tabs vac decFresh
      good.anchored.labels, fun v hv e => ?_,
      fun l₀ free => (routeTable X (routeTyping X)).nodesAvoid_retireAll free ι hι I cand cubes apart col h
        (good.anchored.avoid l₀ free),
      (routeTable X (routeTyping X)).retireAll_vacPorts Xf I good.anchored.vacPorts,
      (routeTable X (routeTyping X)).retireAll_cupsOld ι hι I cand cubes apart col h good.anchored.cupsOld,
      ReplayTable.retireAll_leafHistory ι hι I cand cubes apart col h good.anchored.leaves⟩
    (routeTyping_physicalOne X) (routeTyping_retireIsl X) hvac
    (EvenTableInputs.routeTypingAt_coreShape_of_shapeAt (route_fd X) (routeTyping X)) hcl hΛ
  -- the retirement removes coupon nodes and adds only owners
  have hl : v ∈ ((routeTable X (routeTyping X)).retireAll Xf I s.1).1.2.2.filter fun v => v.1.isLeft :=
    List.mem_filter.mpr ⟨hv, by simp [e]⟩
  exact good.anchored.noHostPass v (List.mem_filter.mp (keep.coupons.subset hl)).1 e

end Route

end SymPlGH.Record.Direct
