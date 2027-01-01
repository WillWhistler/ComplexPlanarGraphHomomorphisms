module

public import SymPlGH.Even.Direct.Cut.CutGraphSteps

/-!
# The elimination reads one value function

Lemmas 14.23, 14.34 and 14.37.

Every node of the three runs is read at frames of its own (`SimNodes`): for every assignment of frames to the nodes and
their offsets there is one value function that every node reads at its frames and the variables placed after its
offset in the compiled expression. One step of the elimination keeps this (`simNodes_elimStepC`): the frames of the two
nodes of a fusion, or of the node of a capped loop, are those of the node after the step pulled back through its cap;
the other nodes keep their frames. The tensor product of the nodes at the end reads the same values at one assignment
of frames (`simAt_closeC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The structure of the nodes -/

section Structure

variable {L : ExactFieldPresentation} {R : RecordDatum L} (e0 : ℕ) (addr : ℕ → ℕ)

/-- The offsets of the vertices of a node of the three runs. -/
abbrev offsC (n : List (ℕ × Bool) × NodeC R) : List (ℕ × ℕ) := n.2.2.2.2.2.2.2

/-- Iterated tracking rotation keeps the variable kinds. -/
theorem varKinds_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R),
    CExpr.varKinds (rotKKt e0 addr k x).2.1 = CExpr.varKinds x.2.1
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKKt, varKinds_rotKKt k]
      exact varKinds_rotNode e0 addr q row c.1

/-- Iterated tracking rotation keeps the offsets. -/
theorem offs_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R), (rotKKt e0 addr k x).2.2.2.2.2 = x.2.2.2.2.2
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKKt, offs_rotKKt k]
      rfl

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState)

/-- The tracking fusion projects to the fusion. -/
theorem fuseNodesKt_map (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) :
    mapSnd Prod.fst (fuseNodesKt NT Dd p e0 addr e b x y) =
      fuseNodes e0 addr e b (mapSnd Prod.fst x) (mapSnd Prod.fst y) := by
  set X := rotKKt e0 addr (x.1.idxOf (e,b) + 1) x with hX
  set Y := rotKKt e0 addr (y.1.idxOf (e,!b)) y with hY
  have hx : rotK e0 addr ((mapSnd Prod.fst x).1.idxOf (e,b) + 1) (mapSnd Prod.fst x) = (X.1, X.2.1) :=
    (rotKKt_map e0 addr _ x).symm
  have hy : rotK e0 addr ((mapSnd Prod.fst y).1.idxOf (e,!b)) (mapSnd Prod.fst y) = (Y.1, Y.2.1) :=
    (rotKKt_map e0 addr _ y).symm
  have ht : rotK e0 addr (X.1.length - 1) (X.1 ++ Y.1, .tensor X.2.1 Y.2.1) =
      ((rotKKt e0 addr (X.1.length - 1) (X.1 ++ Y.1, tensorKt X.2 Y.2)).1,
        (rotKKt e0 addr (X.1.length - 1) (X.1 ++ Y.1, tensorKt X.2 Y.2)).2.1) :=
    (rotKKt_map e0 addr (X.1.length - 1) (X.1 ++ Y.1, tensorKt X.2 Y.2)).symm
  simp only [fuseNodes, hx, hy, ht]
  rfl

/-- The tracking loop cap projects to the loop cap. -/
theorem capLoopKt_map (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) :
    mapSnd Prod.fst (capLoopKt NT Dd p e0 addr e b x) = capLoop e0 addr e b (mapSnd Prod.fst x) := by
  have hx := rotKKt_map e0 addr (x.1.idxOf (e,b)) x
  simp only [capLoopKt, capLoop, mapSnd] at hx ⊢
  rw [Prod.mk.injEq] at hx
  rw [← hx.1, ← hx.2]
  rfl

variable (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool)

/-- The offsets of fused combined nodes are those of the first node followed by the shifted offsets
of the second. -/
theorem offsC_fuseC (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeC R) :
    offsC (fuseC NT Dd p segs ent e0 addr e b x y) =
      offsC x ++ (offsC y).map fun t => (t.1, t.2 + (CExpr.varKinds x.2.2.2.1).length) := by
  simp only [offsC, fuseC, fuseNodesKt, capNodeKt, tensorKt, offs_rotKKt, varKinds_rotKKt]

/-- Capping a loop keeps the offsets. -/
theorem offsC_capLoopC (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeC R) :
    offsC (capLoopC NT Dd p segs ent e0 addr e b x) = offsC x := by
  simp only [offsC, capLoopC, capLoopKt, capNodeKt, offs_rotKKt]

/-- Fusion keeps the combined expression equal to its word expression. -/
theorem expr_fuseC (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeC R} (hx : x.2.2.2.1 = x.2.1.1)
    (hy : y.2.2.2.1 = y.2.1.1) :
    (fuseC NT Dd p segs ent e0 addr e b x y).2.2.2.1 = (fuseC NT Dd p segs ent e0 addr e b x y).2.1.1 := by
  have h1 := congrArg Prod.snd (fuseNodesW_map segs e0 addr ent e b (x.1, x.2.1) (y.1, y.2.1))
  have h2 := congrArg Prod.snd (fuseNodesKt_map e0 addr NT Dd p e b (x.1, x.2.2.2) (y.1, y.2.2.2))
  simp only [mapSnd] at h1 h2
  simp only [fuseC]
  rw [h1, h2, hx, hy]

/-- Capping a loop keeps the combined expression equal to its word expression. -/
theorem expr_capLoopC (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeC R} (hx : x.2.2.2.1 = x.2.1.1) :
    (capLoopC NT Dd p segs ent e0 addr e b x).2.2.2.1 = (capLoopC NT Dd p segs ent e0 addr e b x).2.1.1 := by
  have h1 := congrArg Prod.snd (capLoopW_map segs e0 addr ent e b (x.1, x.2.1))
  have h2 := congrArg Prod.snd (capLoopKt_map e0 addr NT Dd p e b (x.1, x.2.2.2))
  simp only [mapSnd] at h1 h2
  simp only [capLoopC]
  rw [h1, h2, hx]

/-- Every port of a fused node comes from one of the two nodes. -/
theorem mem_fuseC_rows {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × NodeC R} {q : ℕ × Bool}
    (hq : q ∈ (fuseC NT Dd p segs ent e0 addr e b x y).1) : q ∈ x.1 ∨ q ∈ y.1 := by
  simp only [fuseC, fuseNodesW_fst] at hq
  have h := List.mem_rotate.mp (List.mem_of_mem_drop hq)
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (List.mem_rotate.mp h)
  · exact Or.inr (List.mem_rotate.mp h)

/-- Every port of a capped node comes from the node. -/
theorem mem_capLoopC_rows {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × NodeC R} {q : ℕ × Bool}
    (hq : q ∈ (capLoopC NT Dd p segs ent e0 addr e b x).1) : q ∈ x.1 := by
  simp only [capLoopC, capLoopW_fst] at hq
  exact List.mem_rotate.mp (List.mem_of_mem_drop hq)

/-! ### The keys of the tracked nodes -/

/-- **The keys of a tracked node** are word nodes of its expression, one key per word node. -/
def KeysOK (x : NodeKt R) : Prop := (∀ t ∈ x.2.2.1, t.1 < wordCount x.1) ∧ (x.2.2.1.map Prod.fst).Nodup

/-- Rotating a node keeps the keys admissible. -/
theorem keysOK_rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeKt R} (h : KeysOK x) :
    KeysOK (rotNodeKt e0 addr q row x) := by
  obtain ⟨hlt, hnd⟩ := h
  have hwc : ∀ k < wordCount x.1, k + 2 < wordCount (rotNode e0 addr q row x.1) ∧
      wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
        (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) x.1) (.identity (portAt addr q)))) ≠
        k + 2 := by
    intro k hk
    simp only [rotNode, rotateExpr, wordCount, wordCount_idRow]
    omega
  have hwc0 : 0 < wordCount (rotNode e0 addr q row x.1) ∧
      wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
        (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) x.1) (.identity (portAt addr q)))) <
        wordCount (rotNode e0 addr q row x.1) ∧
      wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
        (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) x.1) (.identity (portAt addr q)))) ≠
        0 := by
    simp only [rotNode, rotateExpr, wordCount, wordCount_idRow]
    omega
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at ht
    rcases ht with (rfl | ⟨t', ht', rfl⟩) | rfl
    · exact hwc0.1
    · exact (hwc t'.1 (hlt t' ht')).1
    · exact hwc0.2.1
  · simp only [rotNodeKt, List.map_append, List.map_cons, List.map_nil, List.map_map]
    have hm : (x.2.2.1.map ((Prod.fst ∘ fun t : ℕ × KeyOrigin => (t.1 + 2, t.2)))) =
        (x.2.2.1.map Prod.fst).map (· + 2) := by
      rw [List.map_map]
      rfl
    rw [hm]
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨?_, (hnd.map fun a b e => by omega)⟩, List.nodup_singleton _,
      fun a ha b hb e => ?_⟩
    · simp
    · rw [List.mem_singleton] at hb
      subst hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hwc0.2.2 e.symm
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
        exact (hwc t.1 (hlt t ht)).2 e.symm

/-- Iterated rotation keeps the keys admissible. -/
theorem keysOK_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R), KeysOK x.2 → KeysOK (rotKKt e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (q :: row, c), h => by
      rw [rotKKt]
      exact keysOK_rotKKt k _ (keysOK_rotNodeKt e0 addr q row h)

/-- The tensor of nodes with admissible keys has admissible keys. -/
theorem keysOK_tensorKt {x y : NodeKt R} (hx : KeysOK x) (hy : KeysOK y) : KeysOK (tensorKt x y) := by
  obtain ⟨hxl, hxn⟩ := hx
  obtain ⟨hyl, hyn⟩ := hy
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [tensorKt, List.mem_append, List.mem_map] at ht
    show t.1 < wordCount x.1 + wordCount y.1
    rcases ht with ht | ⟨t', ht', rfl⟩
    · have := hxl t ht; omega
    · have := hyl t' ht'; simp only; omega
  · simp only [tensorKt, List.map_append, List.map_map]
    have hm : (y.2.2.1.map (Prod.fst ∘ fun t : ℕ × KeyOrigin =>
        (t.1 + wordCount x.1, t.2.shift (CExpr.varKinds x.1).length))) =
        (y.2.2.1.map Prod.fst).map (· + wordCount x.1) := by
      rw [List.map_map]
      rfl
    rw [hm]
    refine List.nodup_append.mpr ⟨hxn, hyn.map fun a b e => by omega, fun a ha b hb e => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    have := hxl t ht
    omega

/-- Capping a node keeps the keys admissible. -/
theorem keysOK_capNodeKt (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (p' : ℕ × Bool) (row : List
    (ℕ × Bool)) {x : NodeKt R}
    (h : KeysOK x) : KeysOK (capNodeKt NT Dd p e0 addr p' row x) := by
  obtain ⟨hl, hn⟩ := h
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [capNodeKt, List.mem_append, List.mem_singleton] at ht
    show t.1 < wordCount (capNode e0 addr p' row x.1)
    rw [wordCount_capNode]
    rcases ht with ht | rfl
    · have := hl t ht; omega
    · simp only; omega
  · simp only [capNodeKt, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨hn, List.nodup_singleton _, fun a ha b hb e => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have := hl t ht
    omega

/-- Fusing nodes keeps the keys admissible. -/
theorem keysOK_fuseC (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeC R} (hx : KeysOK x.2.2.2)
    (hy : KeysOK y.2.2.2) : KeysOK (fuseC NT Dd p segs ent e0 addr e b x y).2.2.2 := by
  simp only [fuseC, fuseNodesKt]
  exact keysOK_capNodeKt e0 addr NT Dd p _ _ (keysOK_rotKKt e0 addr _ _
    (keysOK_tensorKt (keysOK_rotKKt e0 addr _ _ hx) (keysOK_rotKKt e0 addr _ _ hy)))

/-- Capping a loop keeps the keys admissible. -/
theorem keysOK_capLoopC (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeC R} (hx : KeysOK x.2.2.2) :
    KeysOK (capLoopC NT Dd p segs ent e0 addr e b x).2.2.2 := by
  simp only [capLoopC, capLoopKt]
  exact keysOK_capNodeKt e0 addr NT Dd p _ _ (keysOK_rotKKt e0 addr _ _ hx)

end Structure

/-- **The structure of the nodes along the elimination**: their ports are ports of vertices of the state, the oracle
run and the tracking run have one expression, and the vertices of the nodes are distinct, every node with one at
least. -/
structure NodesOK {L : ExactFieldPresentation} {R : RecordDatum L} (p : MacroState)
    (nodes : List (List (ℕ × Bool) × NodeC R)) : Prop where
  ports : ∀ n ∈ nodes, ∀ q ∈ n.1, ∃ vk, portVertex p q = some vk
  expr : ∀ n ∈ nodes, n.2.2.2.1 = n.2.1.1
  verts : (nodes.flatMap fun n => (offsC n).map Prod.fst).Nodup
  nonempty : ∀ n ∈ nodes, offsC n ≠ []
  keys : ∀ n ∈ nodes, KeysOK n.2.2.2

/-- Nodes with nonempty offsets and distinct vertex keys are distinct. -/
theorem nodup_of_verts {L : ExactFieldPresentation} {R : RecordDatum L} :
    ∀ {nodes : List (List (ℕ × Bool) × NodeC R)}, (nodes.flatMap fun n => (offsC n).map Prod.fst).Nodup →
      (∀ n ∈ nodes, offsC n ≠ []) → nodes.Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hv, hne => by
      rw [List.flatMap_cons] at hv
      obtain ⟨-, h2, h3⟩ := List.nodup_append.mp hv
      refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_verts h2 fun n hn => hne n (List.mem_cons_of_mem _ hn)⟩
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (hne a List.mem_cons_self)
      have hk : u.1 ∈ (offsC a).map Prod.fst := List.mem_map_of_mem hu
      exact h3 _ hk _ (List.mem_flatMap.mpr ⟨a, ha, hk⟩) rfl

/-! ## The run -/

section Run

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- **A node placed at the variable offset `o`**: every vertex of it at its variable offset in the compiled
expression. -/
def OffOK (n : List (ℕ × Bool) × NodeC R) (o : ℕ) : Prop :=
  ∀ ul ∈ offsC n, varOffset X NT T Dd hpos transportLabel coreOf rail p ul.1 = o + ul.2

/-- **The nodes read one value function**, of the property `Q`, at every assignment of frames to the nodes and their
offsets. -/
def SimNodes (Q : (CEnd → CutValG G) → Prop) (nodes : List (List (ℕ × Bool) × NodeC R)) : Prop :=
  ∀ Zf : List (ℕ × Bool) × NodeC R → ℕ → ℕ → G, ∃ w, Q w ∧ ∀ n ∈ nodes, ∀ o,
    OffOK X NT T Dd hpos transportLabel coreOf rail p n o →
      SimAt X NT Dd hpos transportLabel coreOf rail p leaf w n.1 n.2.1 n.2.2.1 n.2.2.2 o (Zf n o)

open Classical in
/-- **One step of the elimination keeps the nodes reading one value function** (Lemma 14.23): the frames of
the nodes of the step are those of the node after it, pulled back through its cap. -/
theorem simNodes_elimStepC (Q : (CEnd → CutValG G) → Prop) (hQ : ∀ w, Q w → PortLetters Dd p w)
    (hOK : PortsOK NT Dd p) (e0 : ℕ) (addr : ℕ → ℕ) {nodes : List (List (ℕ × Bool) × NodeC R)}
    (hN : NodesOK p nodes)
    (hag : AgreeStepR (Dd.segsOf p) e0 addr (Dd.entOf p) (Dd.resetFlags NT p) (nodes.map projW) G)
    (h : SimNodes X NT T Dd hpos transportLabel coreOf rail p leaf Q nodes) :
    SimNodes X NT T Dd hpos transportLabel coreOf rail p leaf Q
        (elimStepC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr nodes) ∧
      NodesOK p (elimStepC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr nodes) := by
  have hnd := nodup_of_verts hN.verts hN.nonempty
  unfold AgreeStepR at hag
  rw [show nodes.map projW = nodes.map (mapSnd Prod.fst) from rfl, fuseSplit_mapSnd] at hag
  unfold elimStepC
  rcases hf : fuseSplit nodes with _ | ⟨⟨e, b⟩, x, y, rest⟩
  · simp only [hf, Option.map_none] at hag
    rw [capSplit_mapSnd] at hag
    rcases hc : capSplit nodes with _ | ⟨⟨e, b⟩, x, rest⟩
    · exact ⟨h, hN⟩
    · simp only [hc, Option.map_some] at hag
      obtain ⟨hperm, hex, hadj⟩ := capSplit_spec hc
      obtain ⟨rest', hrot⟩ := rotate_of_adjacentIn hex hadj
      have hnd' : (x :: rest).Nodup := hperm.nodup_iff.mp hnd
      have hxr : x ∉ rest := (List.nodup_cons.mp hnd').1
      have hmx : x ∈ nodes := hperm.symm.subset List.mem_cons_self
      have hmr : ∀ m ∈ rest, m ∈ nodes := fun m hm => hperm.symm.subset (List.mem_cons_of_mem _ hm)
      obtain ⟨ps, hps⟩ : ∃ ps, ps = capPairs (Dd.entOf p) (e, !b)
          (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b)) (projW x)).2 := ⟨_, rfl⟩
      have hoffs := offsC_capLoopC e0 addr NT Dd p (Dd.segsOf p) (Dd.entOf p) e b x
      refine ⟨fun Zf' => ?_, ?_⟩
      · obtain ⟨w, hQw, hw⟩ := h fun n o =>
          if n = x then capPb (lo leaf o) ps (Zf' (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x) o)
          else Zf' n o
        refine ⟨w, hQw, fun n hn o hoff => ?_⟩
        rcases List.mem_cons.mp hn with rfl | hn
        · have hox : OffOK X NT T Dd hpos transportLabel coreOf rail p x o := fun ul hul =>
            hoff ul (by rw [hoffs]; exact hul)
          have h1 := hw x hmx o hox
          simp only [↓reduceIte, hps] at h1
          exact simAt_capLoopC X NT Dd hpos transportLabel coreOf rail p leaf w e0 addr hOK (hQ w hQw) e b
            (by simpa using hrot) (hN.ports x hmx) (by simpa using hag) h1
        · have h1 := hw n (hmr n hn) o hoff
          have hnx : n ≠ x := fun e => hxr (e ▸ hn)
          simpa only [hnx, ↓reduceIte] using h1
      · refine ⟨fun n hn => ?_, fun n hn => ?_, ?_, fun n hn => ?_, fun n hn => ?_⟩
        · rcases List.mem_cons.mp hn with rfl | hn
          · exact fun q hq => hN.ports x hmx q (mem_capLoopC_rows e0 addr NT Dd p _ _ hq)
          · exact hN.ports n (hmr n hn)
        · rcases List.mem_cons.mp hn with rfl | hn
          · exact expr_capLoopC e0 addr NT Dd p _ _ e b (hN.expr x hmx)
          · exact hN.expr n (hmr n hn)
        · have hv := (hperm.flatMap_right fun n => (offsC n).map Prod.fst).nodup_iff.mp hN.verts
          simp only [List.flatMap_cons] at hv ⊢
          rw [hoffs]
          exact hv
        · rcases List.mem_cons.mp hn with rfl | hn
          · rw [hoffs]; exact hN.nonempty x hmx
          · exact hN.nonempty n (hmr n hn)
        · rcases List.mem_cons.mp hn with rfl | hn
          · exact keysOK_capLoopC e0 addr NT Dd p _ _ e b (hN.keys x hmx)
          · exact hN.keys n (hmr n hn)
  · simp only [hf, Option.map_some] at hag
    obtain ⟨hperm, hex, hey⟩ := fuseSplit_spec hf
    have hnd' : (x :: y :: rest).Nodup := hperm.nodup_iff.mp hnd
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hnd').1 (e ▸ List.mem_cons_self)
    have hxr : x ∉ rest := fun hm => (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ hm)
    have hyr : y ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
    have hmx : x ∈ nodes := hperm.symm.subset List.mem_cons_self
    have hmy : y ∈ nodes := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmr : ∀ m ∈ rest, m ∈ nodes := fun m hm =>
      hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    obtain ⟨ps, hps⟩ : ∃ ps, ps = capPairs (Dd.entOf p) (e, !b)
        (rotKW (Dd.segsOf p) e0 addr ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1.length - 1)
          ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1 ++
            (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).1,
            tensorW (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).2
              (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).2)).2 := ⟨_, rfl⟩
    have hoffs : offsC (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y) =
        offsC x ++ (offsC y).map fun t => (t.1, t.2 + (CExpr.varKinds x.2.1.1).length) := by
      rw [offsC_fuseC, hN.expr x hmx]
    refine ⟨fun Zf' => ?_, ?_⟩
    · obtain ⟨w, hQw, hw⟩ := h fun n o =>
        if n = x then capPb (lo leaf o) ps (Zf' (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y) o)
        else if n = y then capPb (lo leaf (o - (CExpr.varKinds x.2.1.1).length)) ps
          (Zf' (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y) (o - (CExpr.varKinds x.2.1.1).length))
        else Zf' n o
      refine ⟨w, hQw, fun n hn o hoff => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · have hox : OffOK X NT T Dd hpos transportLabel coreOf rail p x o := fun ul hul =>
          hoff ul (by rw [hoffs]; exact List.mem_append_left _ hul)
        have hoy : OffOK X NT T Dd hpos transportLabel coreOf rail p y (o + (CExpr.varKinds x.2.1.1).length) :=
          fun ul hul => by
            have := hoff (ul.1, ul.2 + (CExpr.varKinds x.2.1.1).length)
              (by rw [hoffs]; exact List.mem_append_right _ (List.mem_map.mpr ⟨ul, hul, rfl⟩))
            simp only at this
            rw [this]
            omega
        have h1 := hw x hmx o hox
        have h2 := hw y hmy _ hoy
        simp only [↓reduceIte, hps] at h1
        simp only [Ne.symm hxy, ↓reduceIte, Nat.add_sub_cancel, hps] at h2
        exact simAt_fuseC X NT Dd hpos transportLabel coreOf rail p leaf w e0 addr hOK (hQ w hQw) e b hex hey
          (hN.ports x hmx) (hN.ports y hmy) (by simpa using hag) h1 h2
      · have h1 := hw n (hmr n hn) o hoff
        have hnx : n ≠ x := fun e => hxr (e ▸ hn)
        have hny : n ≠ y := fun e => hyr (e ▸ hn)
        simpa only [hnx, hny, ↓reduceIte] using h1
    · refine ⟨fun n hn => ?_, fun n hn => ?_, ?_, fun n hn => ?_, fun n hn => ?_⟩
      · rcases List.mem_cons.mp hn with rfl | hn
        · intro q hq
          rcases mem_fuseC_rows e0 addr NT Dd p _ _ hq with hq | hq
          · exact hN.ports x hmx q hq
          · exact hN.ports y hmy q hq
        · exact hN.ports n (hmr n hn)
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact expr_fuseC e0 addr NT Dd p _ _ e b (hN.expr x hmx) (hN.expr y hmy)
        · exact hN.expr n (hmr n hn)
      · have hv := (hperm.flatMap_right fun n => (offsC n).map Prod.fst).nodup_iff.mp hN.verts
        simp only [List.flatMap_cons] at hv ⊢
        rw [hoffs, List.map_append, List.map_map]
        have e : (Prod.fst ∘ fun t : ℕ × ℕ => (t.1, t.2 + (CExpr.varKinds x.2.1.1).length)) = Prod.fst := rfl
        rw [e, List.append_assoc]
        exact hv
      · rcases List.mem_cons.mp hn with rfl | hn
        · rw [hoffs]
          exact fun h0 => hN.nonempty x hmx (List.append_eq_nil_iff.mp h0).1
        · exact hN.nonempty n (hmr n hn)
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact keysOK_fuseC e0 addr NT Dd p _ _ e b (hN.keys x hmx) (hN.keys y hmy)
        · exact hN.keys n (hmr n hn)

/-- **The elimination keeps the nodes reading one value function.** -/
theorem simNodes_eliminateC (Q : (CEnd → CutValG G) → Prop) (hQ : ∀ w, Q w → PortLetters Dd p w)
    (hOK : PortsOK NT Dd p) (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeC R)), NodesOK p nodes →
      AgreeAllR (Dd.segsOf p) e0 addr (Dd.entOf p) (Dd.resetFlags NT p) k (nodes.map projW) G →
      SimNodes X NT T Dd hpos transportLabel coreOf rail p leaf Q nodes →
      SimNodes X NT T Dd hpos transportLabel coreOf rail p leaf Q
          (eliminateC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr k nodes) ∧
        NodesOK p (eliminateC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr k nodes)
  | 0, _, hN, _, h => ⟨h, hN⟩
  | k + 1, nodes, hN, hag, h => by
      obtain ⟨ha1, ha2⟩ := hag
      obtain ⟨h1, h2⟩ := simNodes_elimStepC X NT T Dd hpos transportLabel coreOf rail p leaf Q hQ hOK e0 addr hN ha1 h
      have ha2' : AgreeAllR (Dd.segsOf p) e0 addr (Dd.entOf p) (Dd.resetFlags NT p) k
          ((elimStepC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr nodes).map projW) G := by
        rw [(elimStepC_proj NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr nodes).1]
        exact ha2
      exact simNodes_eliminateC Q hQ hOK e0 addr k _ h2 ha2' h1

/-! ## The closure -/

/-- The simulation holds at the closing of no nodes. -/
theorem simAt_nilC (w : CEnd → CutValG G) (e0 o : ℕ) (Z : ℕ → G) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf w [] (closeNodesW e0 []) (closeNodesW e0 [])
      (closeNodesKt e0 []) o Z :=
  { expr := rfl
    exprI := rfl
    portsI := rfl
    carriedI := rfl
    lenW := rfl
    lenK := rfl
    pfree := by simp [closeNodesKt]
    runs := by simp
    ports := by simp
    reads := by simp
    keysI := by simp [closeNodesW]
    keysK := by simp [closeNodesKt]
    turns := List.Forall₂.nil
    inputs := by simp [closeNodesW]
    carried := List.Forall₂.nil
    ribs := by simp [closeNodesKt] }

/-- The offsets of closed nodes are those of the first node followed by the shifted offsets of the
rest. -/
theorem offs_closeNodesKt (e0 : ℕ) (n : List (ℕ × Bool) × NodeC R) (rest : List (List (ℕ × Bool) × NodeC R)) :
    (closeNodesKt e0 ((n :: rest).map projK)).2.2.2.2 =
      offsC n ++ (closeNodesKt e0 (rest.map projK)).2.2.2.2.map fun t =>
        (t.1, t.2 + (CExpr.varKinds n.2.2.2.1).length) := rfl

/-- The keys of the closed nodes are the keys of the offsets of the nodes. -/
theorem keys_closeNodesKt (e0 : ℕ) : ∀ nodes : List (List (ℕ × Bool) × NodeC R),
    (closeNodesKt e0 (nodes.map projK)).2.2.2.2.map Prod.fst = nodes.flatMap fun n => (offsC n).map Prod.fst
  | [] => rfl
  | n :: rest => by
      rw [offs_closeNodesKt, List.map_append, List.map_map, List.flatMap_cons, ← keys_closeNodesKt e0 rest]
      rfl

/-- **The tensor product of the nodes at the end reads the values of the nodes.** -/
theorem simAt_closeC (w : CEnd → CutValG G) (Z : ℕ → G) (e0 : ℕ) :
    ∀ (nodes : List (List (ℕ × Bool) × NodeC R)) (o : ℕ), (∀ n ∈ nodes, n.2.2.2.1 = n.2.1.1) →
      (∀ ul ∈ (closeNodesKt e0 (nodes.map projK)).2.2.2.2,
        varOffset X NT T Dd hpos transportLabel coreOf rail p ul.1 = o + ul.2) →
      (∀ n ∈ nodes, ∀ o', OffOK X NT T Dd hpos transportLabel coreOf rail p n o' →
        SimAt X NT Dd hpos transportLabel coreOf rail p leaf w n.1 n.2.1 n.2.2.1 n.2.2.2 o' Z) →
      SimAt X NT Dd hpos transportLabel coreOf rail p leaf w (nodes.flatMap Prod.fst)
        (closeNodesW e0 (nodes.map projW)) (closeNodesW e0 (nodes.map projI)) (closeNodesKt e0 (nodes.map projK)) o Z
  | [], o, _, _, _ => simAt_nilC X NT Dd hpos transportLabel coreOf rail p leaf w e0 o Z
  | n :: rest, o, hE, hoff, h => by
      have hn : OffOK X NT T Dd hpos transportLabel coreOf rail p n o := fun ul hul =>
        hoff ul (by rw [offs_closeNodesKt]; exact List.mem_append_left _ hul)
      have hr := simAt_closeC w Z e0 rest (o + (CExpr.varKinds n.2.1.1).length)
        (fun m hm => hE m (List.mem_cons_of_mem _ hm))
        (fun ul hul => by
          have := hoff (ul.1, ul.2 + (CExpr.varKinds n.2.2.2.1).length)
            (by rw [offs_closeNodesKt]; exact List.mem_append_right _ (List.mem_map.mpr ⟨ul, hul, rfl⟩))
          simp only at this
          rw [this, hE n List.mem_cons_self]
          omega)
        (fun m hm => h m (List.mem_cons_of_mem _ hm))
      exact simAt_tensorW X NT Dd hpos transportLabel coreOf rail p leaf w (h n List.mem_cons_self o hn) hr

end Run

end CutGraph

end SymPlGH.Record.Direct
