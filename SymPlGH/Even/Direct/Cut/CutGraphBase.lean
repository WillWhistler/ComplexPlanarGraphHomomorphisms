module

public import SymPlGH.Even.Direct.Cut.CutGraphFinal

/-!
# The values read by the starting nodes

Lemmas 14.23 and 14.34 and Section 14 (an entering end reads the frame of its run
and the leaving end reads the group term computed by that node; the position of a strand at a piece is its start
variable carried along the strand).

The starting node of a vertex sits at its frame base (the runs of the earlier vertices, `frameBase`) and at the
variable offset of the vertex in the compiled expression. At every assignment of frames to the starting nodes the
values of the ends (`wOf`) are read off the nodes: at an end of an owner the value of the anchor of its cut strand
carried along the strand (`ownerVal`), at an end of a coupon node the member of its run, both at the frames of the node
of the vertex and at the variables of the vertex; the letter and the start are those of the program at the end.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The starting nodes in closed form -/

section Closed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **The frame base of a vertex**: the runs of the vertices before it. -/
def frameBase (i : ℕ) : ℕ :=
  ((p.1.2.2.take i).map fun v =>
    ((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p v).map List.length).sum).sum

/-- **The starting node of the vertex `i`.** -/
def nodeAt (i : ℕ) : List (ℕ × Bool) × NodeC R :=
  ((vertexAt p i).2,
    (wNodeOf X NT T Dd p (decoTurnsOf X NT Dd hpos transportLabel coreOf rail) (frameBase NT Dd p i) (vertexAt p i),
      wNodeOf X NT T Dd p (decoInputsOf NT Dd transportLabel) (frameBase NT Dd p i) (vertexAt p i),
      kNodeOf X NT T Dd hpos transportLabel coreOf rail p i (vertexAt p i)))

/-- The frame base of the next node adds the number of frames of this node. -/
theorem frameBase_succ {i : ℕ} (hi : i < p.1.2.2.length) :
    frameBase NT Dd p (i + 1) = frameBase NT Dd p i +
      ((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).map List.length).sum := by
  unfold frameBase
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append,
    vertexAt_eq p hi]
  simp

/-- The nodes from index `i` are the starting nodes of the remaining vertices. -/
theorem initFrom_drop : ∀ (n i : ℕ), i + n = p.1.2.2.length →
    initFrom X NT T Dd hpos transportLabel coreOf rail p (frameBase NT Dd p i) i (p.1.2.2.drop i) =
      (List.range' i n).map (nodeAt X NT T Dd hpos transportLabel coreOf rail p)
  | 0, i, h => by
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | n + 1, i, h => by
      have hi : i < p.1.2.2.length := by omega
      have hv : p.1.2.2[i] = vertexAt p i := (vertexAt_eq p hi).symm
      rw [List.drop_eq_getElem_cons hi, initFrom, List.range'_succ, List.map_cons, hv, ← frameBase_succ NT Dd p hi,
        initFrom_drop n (i + 1) (by omega)]
      rfl

/-- **The starting nodes of a state**, one per vertex. -/
theorem initC_eq :
    initC X NT T Dd hpos transportLabel coreOf rail p =
      (List.range p.1.2.2.length).map (nodeAt X NT T Dd hpos transportLabel coreOf rail p) := by
  have h := initFrom_drop X NT T Dd hpos transportLabel coreOf rail p p.1.2.2.length 0 (by simp)
  have h0 : frameBase NT Dd p 0 = 0 := by simp [frameBase]
  rw [List.drop_zero, h0] at h
  rw [initC, h, List.range'_eq_map_range, List.map_map]
  congr 1
  funext j
  simp

/-- Every starting node is the node at some vertex of the state. -/
theorem mem_initC {n : List (ℕ × Bool) × NodeC R} (hn : n ∈ initC X NT T Dd hpos transportLabel coreOf rail p) :
    ∃ i < p.1.2.2.length, n = nodeAt X NT T Dd hpos transportLabel coreOf rail p i := by
  rw [initC_eq] at hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  exact ⟨i, List.mem_range.mp hi, rfl⟩

end Closed

/-! ## The values read off the starting nodes -/

section Values

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)
  (Zf : List (ℕ × Bool) × NodeC R → ℕ → ℕ → G)

/-- **The frames of the vertex `i`**: those of its starting node, at its frame base. -/
def zLoc (i : ℕ) : ℕ → G := fun f =>
  Zf (nodeAt X NT T Dd hpos transportLabel coreOf rail p i)
    (varOffset X NT T Dd hpos transportLabel coreOf rail p i) (f + frameBase NT Dd p i)

/-- **The member read off the starting nodes at an end**: at an end of an owner the value of its cut strand, at an
end of a coupon node the member of its run, at the frames and the variables of its vertex. -/
def memberAt : CEnd → G
  | .own x b =>
      match ownerOf p x.1 with
      | some (i, r) =>
          (ownerVal listOne tsrc rail NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p
            (anchorValue listOne tsrc rail NT p (vertexAt p i) r) (vertexAt p i) r (x, b)).eval
            (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
            (zLoc X NT T Dd hpos transportLabel coreOf rail p Zf i)
      | none => 1
  | .term i m j =>
      (((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).getD m []).getD j .one).eval
        (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
        (zLoc X NT T Dd hpos transportLabel coreOf rail p Zf i)

/-- **The values read off the starting nodes**: the letter and the start of the program at the end, with the member
read off the node of its vertex. -/
def wOf (e : CEnd) : CutValG G :=
  ((endLetter Dd p e).1, (endLetter Dd p e).2.1,
    memberAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf Zf e)

end Values

/-! ## The starting node of a vertex reads the values -/

section Node

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- Pointwise related lists give related entries with default. -/
theorem forall₂_getD_length {α β : Type} {Rel : α → List β → Prop} (da : α) :
    ∀ {l₁ : List α} {l₂ : List (List β)}, List.Forall₂ Rel l₁ l₂ → ∀ m < l₁.length, Rel (l₁.getD m da) (l₂.getD m [])
  | [], [], .nil, _, h => absurd h (by simp)
  | _ :: _, _ :: _, .cons hab _, 0, _ => by simpa using hab
  | _ :: _, _ :: _, .cons _ t, m + 1, h => by
      simpa using forall₂_getD_length da t m (by simpa using h)

/-- The runs of the ports of a node of a decorated replay have one member per segment. -/
theorem lens_portsDeco (v : MacroVertex) :
    List.Forall₂ (fun q ms => ms.length = (Dd.portSegs p q).length) v.2
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p v) :=
  forall₂_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.resetFlags NT p) 0 v.2 _
    (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2)

/-- **The starting node of a vertex reads values** whose members at its exposed ends are those of its runs, when its
oracle values, its inputs and its carried positions read them. -/
theorem simAt_nodeAt (w : CEnd → CutValG G) {i : ℕ} (Z : ℕ → G)
    (hlen : ∀ q ∈ (vertexAt p i).2, (Dd.portSegs p q).length = portLen p q)
    (hunit : ∀ q, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1)
    (hvert : ∀ m < (vertexAt p i).2.length, portVertex p (portOf p i m) = some (i, m))
    (hports : ∀ m < (vertexAt p i).2.length, ∀ j < portLen p (portOf p i m),
      (((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).getD m []).getD j .one).eval
        (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) (fun f => Z (f + frameBase NT Dd p i)) =
        (w (exposedEnd p i m j)).2.2)
    (hkI : ∀ t ∈ decoInputsOf NT Dd transportLabel p (vertexAt p i),
      t.1 < wordCount (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p i)))
    (hturns : List.Forall₂ (fun (tW : ℕ × DecoSel R AccTerm) (tK : ℕ × KeyOrigin) => tW.1 = tK.1 ∧
        ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv
          (tW.2.map (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z)) =
          (originRead X NT Dd hpos transportLabel coreOf rail p
            (tK.2.shift (varOffset X NT T Dd hpos transportLabel coreOf rail p i))).flatMap (readSlot leaf w))
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.1.2.2.1
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2.2.2.1)
    (hinp : ∀ tI ∈ (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.1.2.2.1,
      ∀ tK ∈ (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2.2.2.1, tI.1 = tK.1 → ∀ u k,
        tK.2 = .word u k → inputOrigin NT Dd transportLabel p (.word u k) = true → ∀ dv : ℕ → G,
          DecoSel.slots (Dd.prog p) dv
            (tI.2.map (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z)) =
            (inputItems NT Dd transportLabel p u k).flatMap (readSlot leaf w))
    (hcar : List.Forall₂ (fun (cW : AccTerm × (ℕ × ℕ × Bool) × ℕ) (cK : MemberRead × (ℕ × ℕ × Bool) × ℕ) =>
        cW.2 = cK.2 ∧ cW.1.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z =
          memberEval leaf w (cK.1.shift (varOffset X NT T Dd hpos transportLabel coreOf rail p i)))
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.1.2.2.2
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2.2.2.2.1) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf w (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).1
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.1
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.1
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2
      (varOffset X NT T Dd hpos transportLabel coreOf rail p i) Z := by
  have hl := lens_portsDeco NT Dd p (vertexAt p i)
  have hlenP : (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).length =
      (vertexAt p i).2.length := hl.length_eq.symm
  have hrun : ∀ m < (vertexAt p i).2.length,
      ((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).getD m []).length =
        portLen p (portOf p i m) := by
    intro m hm
    rw [forall₂_getD_length (0, false) hl m hm]
    exact hlen _ (List.getElem_mem hm |> fun h => by rw [show (vertexAt p i).2.getD m (0, false) =
      (vertexAt p i).2[m] from List.getD_eq_getElem _ _ hm]; exact h)
  refine
    { expr := rfl
      exprI := rfl
      portsI := rfl
      carriedI := rfl
      lenW := by simp [nodeAt, wNodeOf, hlenP]
      lenK := by simp [nodeAt, kNodeOf]
      pfree := by
        intro P hP
        simp only [nodeAt, kNodeOf, List.mem_map] at hP
        obtain ⟨_, _, rfl⟩ := hP
        rfl
      runs := by
        intro m hm
        simp only [nodeAt, wNodeOf]
        rw [getD_map_map, List.length_map]
        exact hrun m hm
      ports := by
        intro m hm j hj
        have hm' : m < (vertexAt p i).2.length := hm
        simp only [nodeAt, wNodeOf, kNodeOf] at hj ⊢
        rw [getD_map_map, List.length_map] at hj
        rw [getD_map_map, getD_map_of_lt _ hj .one, AccTerm.eval_shiftFrame]
        have h1 : ((vertexAt p i).2.map fun _ => AccTerm.one).getD m .one = .one := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (vertexAt p i).2[m]? <;> rfl
        have h2 : portEnd p ((vertexAt p i).2.getD m (0, false)) j = exposedEnd p i m j := by
          show portEnd p (portOf p i m) j = _
          simp [portEnd, hvert m hm']
        rw [h1, h2, hports m hm' j (by rw [← hrun m hm']; exact hj)]
        simp [AccTerm.eval]
      reads := by
        intro m hm j hj he hr
        have hm' : m < (vertexAt p i).2.length := hm
        simp only [nodeAt, wNodeOf] at hj ⊢
        change (Dd.entOf p (portOf p i m)).getD j false = true at he
        change readAt NT Dd p (portOf p i m) j = true at hr
        rw [getD_map_map, List.length_map] at hj
        rw [getD_map_map, getD_map_of_lt _ hj .one]
        have hq : (vertexAt p i).2[m]? = some (portOf p i m) := by
          rw [List.getElem?_eq_getElem hm', portOf_eq p hm']
        have hjs : j < (Dd.portSegs p (portOf p i m)).length := by
          have := forall₂_getD_length (0, false) hl m hm'
          rw [show portOf p i m = (vertexAt p i).2.getD m (0, false) from rfl, ← this]
          exact hj
        obtain ⟨s, hs⟩ : ∃ s, (portSegsAt (Dd.segsAt p) (Dd.addrOf p) (portOf p i m))[j]? = some s :=
          ⟨_, List.getElem?_eq_getElem hjs⟩
        have hent : s.2.2.1 = false := by
          have h1 : (Dd.entOf p (portOf p i m)).getD j false = !s.2.2.1 := by
            simp only [ReplayDeco.entOf, List.getD_eq_getElem?_getD, List.getElem?_map]
            rw [show (Dd.portSegs p (portOf p i m))[j]? = some s from hs]
            rfl
          rw [h1] at he
          simpa using he
        have hrd : (Dd.resetFlags NT p (portOf p i m))[j]?.getD false = true := by
          rw [← List.getD_eq_getElem?_getD, ← readAt_of_unit NT Dd p (hunit _) hjs]
          exact hr
        rw [show nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i) =
            enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.resetFlags NT p) 0 (vertexAt p i).2
              (runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p (vertexAt p i)) (vertexAt p i).2) from rfl,
          enterFrames_getD _ _ 0 _ _ m _ j s (forall₂_runsDeco _ _ _ _) hq hs]
        simp only [hent, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, hrd]
        rfl
      keysI := by
        intro t ht
        simp only [nodeAt, wNodeOf, List.mem_map] at ht
        obtain ⟨t', ht', rfl⟩ := ht
        exact hkI t' ht'
      keysK := (keysOK_kNodeOf X NT T Dd hpos transportLabel coreOf rail p i (vertexAt p i)).1
      turns := hturns
      inputs := hinp
      carried := hcar
      ribs := by
        intro t ht q0 P0 q1 P1 heq
        simp only [nodeAt, kNodeOf, List.mem_map] at ht
        obtain ⟨t', _, rfl⟩ := ht
        simp at heq }

end Node

end CutGraph

end SymPlGH.Record.Direct
