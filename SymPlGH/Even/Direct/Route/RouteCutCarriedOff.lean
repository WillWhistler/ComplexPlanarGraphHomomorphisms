module

public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.DerivedWords
public import SymPlGH.Even.Direct.Cut.CutFinal

/-!
# The carried positions of the cut graph of the route are off the rails

For Lemmas 14.34, 14.35 and 14.37: in the replay only old letters are retained, and the rails are never selected at
a block.

The carried positions of the tracking elimination lie in a set `S` of letter positions when those of the nodes of the
state do and the first letters of the runs of the ports do (`posIn_finalKt`): the tracked rotations and tensor
products keep the carried positions, and a cap carries an entry to the first letter of a run of one of the two ports
it caps.

At the respelled terminal state of the route, in the decorated replay of the route, the letter at such a position is
off the rails, or there is none (`RouteOff`). The address `0` reads the empty word (`routeOff_zero`). A segment of a
port is a leaf occurrence of the word of its ribbon, of old letters (`routeOff_port`). A segment of a recipe word reads
the letter of the word at its place (`segLetter_route`, `routeOff_seg`). An owner carries the empty source and the old
letters of the target of an occurrence, the strand leg of a decoder being dropped, the old and the new current of a
transport (its read input, Lemma 14.24, and its fresh output), bank letters, and both readings of the cut letters of
its
caps, off the rails (`routeOff_passCarried`). A coupon node
carries the letters of its ports, and a read layer the letter of its start in its port, or the address `0`
(`routeOff_nodeCarried`). So every carried flag of the tracking elimination of the route is true
(`routeCut_carriedOffAt`), and the cut reads carry all its carried positions (`cutReads_carried_route`).

The place of the letter of a strand start in its port lies among the letter references of the port at a terminal
state (`readRef_mem_terminal`, and at a coupon node `readRef_mem_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The positions carried along the elimination -/

section Positions

variable {L : ExactFieldPresentation} {R : RecordDatum L} (Dd : ReplayDeco) (p : MacroState)
  (A : List (ℕ × Bool)) (S : ℕ × ℕ × Bool → Prop)

/-- **The carried positions of a tracked node lie in `S`.** -/
def PosIn (x : NodeKt R) : Prop := ∀ c ∈ x.2.2.2.1, S c.2.1

/-- **A tracked node over the ports `A`**, with its carried positions in `S`. -/
def NodePosIn (x : List (ℕ × Bool) × NodeKt R) : Prop := (∀ q ∈ x.1, q ∈ A) ∧ PosIn S x.2

/-- **The first letters of the runs of the ports `A` lie in `S`**, with every port its other end. -/
structure RunsPos : Prop where
  dual : ∀ q ∈ A, (q.1, !q.2) ∈ A
  run : ∀ q ∈ A, ∀ j, S (runLetterW (Dd.segsOf p) q j)

variable {Dd p A S} {NT : NodeTables R.signature} {e0 : ℕ} {addr : ℕ → ℕ}

/-- **The tracked rotations keep the ports and the carried positions.** -/
theorem nodePosIn_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R), NodePosIn A S x →
    NodePosIn A S (rotKKt e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (q :: row, c), h => by
      rw [rotKKt]
      refine nodePosIn_rotKKt k _ ⟨fun q' hq' => ?_, h.2⟩
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact h.1 q' (List.mem_cons_of_mem _ hq')
      · rw [List.mem_singleton.mp hq']
        exact h.1 q List.mem_cons_self

/-- **The tracked tensor product keeps the carried positions of its two factors.** -/
theorem posIn_tensorKt {x y : NodeKt R} (hx : PosIn S x) (hy : PosIn S y) : PosIn S (tensorKt x y) := by
  intro c hc
  simp only [tensorKt] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact hy c' hc'

/-- **A read entry of a cap is carried at the first letter of a run of one of its two ports.** -/
theorem readEntryKt_pos {p' : ℕ × Bool} {x : NodeKt R} {i : ℕ} {c : MemberRead × (ℕ × ℕ × Bool) × ℕ}
    (h : readEntryKt NT Dd p p' x i = some c) :
    c.2.1 = runLetterW (Dd.segsOf p) p' ((Dd.portSegs p p').length - 1 - i) ∨
      c.2.1 = runLetterW (Dd.segsOf p) (p'.1, !p'.2) i := by
  unfold readEntryKt at h
  dsimp only at h
  split_ifs at h <;> first
    | cases h
    | (obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
       simp)

/-- **The tracked cap keeps the carried positions of its node** and carries its read entries to first letters of runs
of its two ports. -/
theorem posIn_capNodeKt (hR : RunsPos Dd p A S) {p' : ℕ × Bool} (hp : p' ∈ A) {row : List (ℕ × Bool)}
    {x : NodeKt R} (hx : PosIn S x) : PosIn S (capNodeKt NT Dd p e0 addr p' row x) := by
  intro c hc
  simp only [capNodeKt] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc
  · obtain ⟨i, -, hci⟩ := List.mem_filterMap.mp hc
    rcases readEntryKt_pos hci with h | h <;> rw [h]
    · exact hR.run p' hp _
    · exact hR.run _ (hR.dual p' hp) _

/-- **The tracked fusion of two nodes over the ports keeps them over the ports.** -/
theorem nodePosIn_fuseNodesKt (hR : RunsPos Dd p A S) {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × NodeKt R}
    (hx : NodePosIn A S x) (hy : NodePosIn A S y) (hm : (e, !b) ∈ A) :
    NodePosIn A S (fuseNodesKt NT Dd p e0 addr e b x y) := by
  have hx' := nodePosIn_rotKKt (e0 := e0) (addr := addr) (x.1.idxOf (e, b) + 1) x hx
  have hy' := nodePosIn_rotKKt (e0 := e0) (addr := addr) (y.1.idxOf (e, !b)) y hy
  have ht := nodePosIn_rotKKt (e0 := e0) (addr := addr)
    ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotKKt e0 addr (y.1.idxOf (e, !b)) y).1,
      tensorKt (rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotKKt e0 addr (y.1.idxOf (e, !b)) y).2)
    ⟨fun q hq => (List.mem_append.mp hq).elim (hx'.1 q) (hy'.1 q), posIn_tensorKt hx'.2 hy'.2⟩
  exact ⟨fun q hq => ht.1 q (List.mem_of_mem_drop hq), posIn_capNodeKt hR hm ht.2⟩

/-- **The tracked cap of a loop of a node over the ports keeps it over the ports.** -/
theorem nodePosIn_capLoopKt (hR : RunsPos Dd p A S) {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × NodeKt R}
    (hx : NodePosIn A S x) (hq : (e, b) ∈ x.1) : NodePosIn A S (capLoopKt NT Dd p e0 addr e b x) := by
  have hx' := nodePosIn_rotKKt (e0 := e0) (addr := addr) (x.1.idxOf (e, b)) x hx
  exact ⟨fun q hq' => hx'.1 q (List.mem_of_mem_drop hq'), posIn_capNodeKt hR (hR.dual _ (hx.1 _ hq)) hx'.2⟩

/-- **A tracked step of the elimination keeps the nodes over the ports.** -/
theorem nodePosIn_elimStepKt (hR : RunsPos Dd p A S) {nodes : List (List (ℕ × Bool) × NodeKt R)}
    (h : ∀ x ∈ nodes, NodePosIn A S x) : ∀ x ∈ elimStepKt NT Dd p e0 addr nodes, NodePosIn A S x := by
  unfold elimStepKt
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨q, x, y, rest⟩ := q
    obtain ⟨perm, hq, hmate⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact nodePosIn_fuseNodesKt hR (h x hxm) (h y hym) ((h y hym).1 _ hmate)
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨q, x, rest⟩ := q
      obtain ⟨perm, hq, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nodePosIn_capLoopKt hR (h x (perm.symm.subset List.mem_cons_self)) hq
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The tracked elimination keeps the nodes over the ports.** -/
theorem nodePosIn_eliminateKt (hR : RunsPos Dd p A S) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)), (∀ x ∈ nodes, NodePosIn A S x) →
      ∀ x ∈ eliminateKt NT Dd p e0 addr k nodes, NodePosIn A S x
  | 0, _, h => h
  | k + 1, _, h => nodePosIn_eliminateKt hR k _ (nodePosIn_elimStepKt hR h)

/-- **The tracked closure keeps the carried positions of its nodes.** -/
theorem posIn_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R), (∀ x ∈ nodes, NodePosIn A S x) →
    PosIn S (closeNodesKt e0 nodes)
  | [], _ => fun c hc => by simp [closeNodesKt] at hc
  | x :: rest, h => posIn_tensorKt (h x List.mem_cons_self).2
      (posIn_closeNodesKt rest fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The carried positions of the tracking elimination lie in `S`** when the first letters of the runs of the ports
of the state do and the carried positions of every node of the state do. -/
theorem posIn_finalKt {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (NT : NodeTables R.signature) (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (hR : RunsPos Dd p A S)
    (hA : ∀ v < p.1.2.2.length, ∀ q ∈ (vertexAt p v).2, q ∈ A)
    (hbase : ∀ v < p.1.2.2.length, ∀ c ∈ decoCarriedOf X NT T Dd p (vertexAt p v), S c.2.1) :
    PosIn S (finalKt X NT T Dd hpos transportLabel coreOf rail p) := by
  unfold finalKt
  refine posIn_closeNodesKt _ (nodePosIn_eliminateKt hR _ _ fun x hx => ?_)
  unfold trackNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  refine ⟨hA v (List.mem_range.mp hv), fun c hc => ?_⟩
  obtain ⟨cm, hcm, rfl⟩ := List.mem_map.mp hc
  exact hbase v (List.mem_range.mp hv) cm.1 (List.of_mem_zip hcm).1

end Positions

/-! ## The positions of the reader layers -/

section Layers

variable {P : DecoProgram}

/-- **A letter reference of a segment list is a letter position of one of its segments.** -/
theorem mem_letterRefs_pos {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm} {e : AccTerm × (ℕ × ℕ × Bool)}
    (he : e ∈ letterRefs P l ms) : ∃ j, ∃ hj : j < l.length, ∃ i, e.2 = (l[j].1, i, l[j].2.1) := by
  unfold letterRefs at he
  obtain ⟨L', hL, heL⟩ := List.mem_flatten.mp he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hL
  rw [List.getElem_zipWith] at heL
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp heL
  have hk' : k < l.length := by
    simp only [List.length_zipWith] at hk
    omega
  exact ⟨k, hk', i, rfl⟩

/-- **A carried position of a reader layer is a letter position of one of its segments.** -/
theorem mem_carriedAt_pos {base : ℕ} {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}
    {c : AccTerm × (ℕ × ℕ × Bool) × ℕ} (hc : c ∈ carriedAt P base l ms) :
    ∃ j, ∃ hj : j < l.length, ∃ i, c.2.1 = (l[j].1, i, l[j].2.1) := by
  unfold carriedAt at hc
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hc
  exact mem_letterRefs_pos (List.getElem_mem hk)

/-- **The letter read at a place of a port** is a letter position of a segment of the port, or the address `0`. -/
theorem readRef_pos (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (n : ℕ) :
    (∃ j, ∃ hj : j < l.length, ∃ i, (readRef P l ms n).2 = (l[j].1, i, l[j].2.1)) ∨
      (readRef P l ms n).2 = (0, 0, false) := by
  unfold readRef
  by_cases hn : n < (letterRefs P l ms).length
  · rw [List.getD_eq_getElem _ _ hn]
    exact Or.inl (mem_letterRefs_pos (List.getElem_mem hn))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Or.inr rfl

variable {segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)}

/-- **A carried position of a read layer at the port `q0`** is a letter position of a segment of `q0`, a port of the
row, or the address `0`. -/
theorem mem_layerCarried_pos {q0 : ℕ × Bool} {n : ℕ} :
    ∀ {base : ℕ} {row : List (ℕ × Bool)} {mss : List (List AccTerm)} {c : AccTerm × (ℕ × ℕ × Bool) × ℕ},
      c ∈ layerCarried P segsQ q0 n base row mss → q0 ∈ row ∧
        ((∃ j, ∃ hj : j < (segsQ q0).length, ∃ i, c.2.1 = ((segsQ q0)[j].1, i, (segsQ q0)[j].2.1)) ∨
          c.2.1 = (0, 0, false))
  | _, [], _, _, hc => by simp [layerCarried] at hc
  | _, _ :: _, [], _, hc => by simp [layerCarried] at hc
  | base, q :: row, ms :: mss, c, hc => by
      simp only [layerCarried] at hc
      rcases List.mem_append.mp hc with hc | hc
      · by_cases hq : q = q0
        · subst hq
          simp only [ite_true, List.mem_singleton] at hc
          subst hc
          exact ⟨List.mem_cons_self, readRef_pos _ _ _⟩
        · simp [hq] at hc
      · obtain ⟨h1, h2⟩ := mem_layerCarried_pos hc
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- **A carried position of the read layers of a node** is a letter position of a segment of a port of the row, or
the address `0`. -/
theorem mem_readsCarried_pos {L : ExactFieldPresentation} {R : RecordDatum L} {ws : WordProgram}
    {letter : ℕ × Bool → Fin R.letters} {endOf : ℕ → Bool} {e0 : ℕ}
    {addr : ℕ → ℕ} {row : List (ℕ × Bool)} {mss : List (List AccTerm)} :
    ∀ {pieces : List (StrandStart × (ℕ × ℕ × ℕ))} {cx : CExpr R.signature} {c : AccTerm × (ℕ × ℕ × Bool) × ℕ},
      c ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces cx → ∃ q0 ∈ row,
        (∃ j, ∃ hj : j < (segsQ q0).length, ∃ i, c.2.1 = ((segsQ q0)[j].1, i, (segsQ q0)[j].2.1)) ∨
          c.2.1 = (0, 0, false)
  | [], _, _, hc => by simp [readsCarried] at hc
  | st :: rest, cx, c, hc => by
      simp only [readsCarried] at hc
      split_ifs at hc
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨h1, h2⟩ := mem_layerCarried_pos hc
          exact ⟨_, h1, h2⟩
        · exact mem_readsCarried_pos hc
      · exact mem_readsCarried_pos hc

/-- **A carried position of the fresh outputs of a table** is the first letter of a fresh segment of its target. -/
theorem mem_freshCarried_pos {base : ℕ} {segsT : List (ℕ × Bool × Bool × ℕ)} {msT : List AccTerm}
    {fresh : ℕ → Bool} {c : AccTerm × (ℕ × ℕ × Bool) × ℕ} (hc : c ∈ freshCarried P base segsT msT fresh) :
    ∃ j, ∃ hj : j < segsT.length, fresh j = true ∧ c.2.1 = (segsT[j].1, 0, segsT[j].2.1) := by
  suffices H : ∀ e ∈ ((segsT.zip msT).zipIdx).filter (fun e => fresh e.2),
      ∃ j, ∃ hj : j < segsT.length, fresh j = true ∧ (e.1.1.1, 0, e.1.1.2.1) = (segsT[j].1, 0, segsT[j].2.1) by
    unfold freshCarried at hc
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hc
    exact H _ (List.getElem_mem hk)
  rintro ⟨⟨σ, m⟩, j⟩ he
  rw [List.mem_filter, List.mem_zipIdx_iff_getElem?] at he
  obtain ⟨hz, hjf⟩ := he
  obtain ⟨h1, -⟩ := List.getElem?_zip_eq_some.mp hz
  obtain ⟨hj, hσ⟩ := List.getElem?_eq_some_iff.mp h1
  exact ⟨j, hj, hjf, by rw [← hσ]⟩

end Layers

/-! ## The letters at the carried positions of the route -/

/-- **Related lists**: an entry of the first has a related entry in the second. -/
theorem exists_of_forall₂_mem {α β : Type} {Rel : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ Rel l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, Rel a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, h⟩ := ih ha
        exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A letter position off the rails in the decorated replay of the route**: the decorated letter there, if any, is
not a rail. -/
def RouteOff (p : MacroState) (pos : ℕ × ℕ × Bool) : Prop :=
  ((decoWordAt ((routeDeco X p).prog (respellState p)) pos.1 pos.2.2)[pos.2.1]?).all (fun t => !routeRail X t.1) =
    true

/-- **A position reads a letter off the rails when every letter of its word is off the rails**, in either
orientation. -/
theorem routeOff_of_word {p : MacroState} {a : ℕ}
    (h : ∀ t ∈ ((routeDeco X p).prog (respellState p)).word a, routeRail X t.1 = false) (i : ℕ) (b : Bool) :
    RouteOff X p (a, i, b) := by
  unfold RouteOff
  dsimp only
  cases hget : (decoWordAt ((routeDeco X p).prog (respellState p)) a b)[i]? with
  | none => rfl
  | some t =>
    rw [Option.all_some]
    have ht := List.mem_of_getElem? hget
    unfold decoWordAt at ht
    have hr : routeRail X t.1 = false := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_map, List.mem_reverse] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        exact (show routeRail X (DecoLetter.dual u).1 = routeRail X u.1 from rfl).trans (h u hu)
      · simp only [ite_true] at ht
        exact h t ht
    rw [hr]
    rfl

/-- **The address `0` reads the empty word.** -/
theorem routeOff_zero (p : MacroState) (i : ℕ) (b : Bool) : RouteOff X p (0, i, b) := by
  refine routeOff_of_word X (fun t ht => ?_) i b
  have h0 : ((routeDeco X p).prog (respellState p)).word 0 = [] := word_compressDeco_zero _ _
  rw [h0] at ht
  exact absurd ht List.not_mem_nil

/-- **A word read as one letter in some orientation has only that letter or its dual**, off the rails with it. -/
theorem rail_of_decoWordAt_singleton {P : DecoProgram} {a : ℕ} {b : Bool} {t₀ : DecoLetter}
    (h : decoWordAt P a b = [t₀]) (h₀ : routeRail X t₀.1 = false) : ∀ u ∈ P.word a, routeRail X u.1 = false := by
  intro u hu
  unfold decoWordAt at h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    have hmem : DecoLetter.dual u ∈ (P.word a).reverse.map DecoLetter.dual :=
      List.mem_map_of_mem (List.mem_reverse.mpr hu)
    rw [h, List.mem_singleton] at hmem
    rw [← h₀, ← hmem]
    rfl
  · simp only [ite_true] at h
    rw [h, List.mem_singleton] at hu
    rw [hu]
    exact h₀

variable {X}

section Facts

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (hSeg : SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
  (hF : PortFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))

include hT hprobes in
/-- **A segment of a port of the respelled terminal state reads a letter off the rails** (Lemma 14.34): it is a leaf
occurrence of the word of its ribbon, of old letters, read in either orientation. -/
theorem routeOff_port {qp : ℕ × Bool} (hq : qp ∈ (respellState p).1.2.2.flatMap Prod.snd)
    {s : ℕ × Bool × Bool × ℕ} (hs : s ∈ (routeDeco X p).portSegs (respellState p) qp) (i : ℕ) (b : Bool) :
    RouteOff X p (s.1, i, b) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
  have he : qp.1 ∈ (respellState p).1.ribbonNames := hT'.wellFormed.ports v hv qp hqv
  set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
  have hw : (((routeDeco X p).prog (respellState p)).word (wrapperAddr (respellState p) qp.1)).map Prod.fst =
      macroWord (respellState p).1 qp.1 := by
    rw [word_eraseDecorated]
    exact words_wrapperAddr dd hT'.history he
  rw [routeDeco_eq_termDeco] at hs
  obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal hs
  have hplain : ((routeDeco X p).prog (respellState p)).Plain := plain_compressDeco (plain_derivedProg dd _)
  obtain ⟨t₀, ht₀, hxt⟩ := exists_of_forall₂_mem (forall₂_occs_word hplain (wrapperAddr (respellState p) qp.1)) hx
  have hrail : routeRail X t₀.1 = false := by
    have hm : t₀.1 ∈ macroWord (respellState p).1 qp.1 := by
      rw [← hw]
      exact List.mem_map_of_mem ht₀
    exact routeRail_old X _ (hT'.oldLetters _ he _ hm)
  rw [hsx]
  exact routeOff_of_word X (rail_of_decoWordAt_singleton X hxt hrail) i b

include hSeg in
/-- **Every segment of a recipe word of an owner of the respelled terminal state reads the letter of the word at its
place** (Lemma 14.34). -/
theorem segLetter_route {v : ℕ} (hv : v < (respellState p).1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt (respellState p) v).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    List.Forall₂ (SegLetter ((routeDeco X p).prog (respellState p)) (respellState p))
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a))
      ((respellState p).1.1.word a) := by
  have hvm := vertexAt_mem _ hv
  have h := segLetter_terminalSegs hSeg
    (rkTerminal (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
    (terminalMem (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (routeTableSide X).NT (respellState p))
    (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p)) hvm hr ha
  have e : (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a) =
      terminalSegs (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (rkTerminal (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
        (respellState p) a :=
    derivedSegs_derivedRa_eq_segs (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
      (recipeAddrs_of_owner hvm hr ha) h.length_eq
  rw [e]
  exact h

include hSeg in
/-- **A segment of a recipe word of an owner reads the letter of the word at its place**, so it is off the rails when
that letter is. -/
theorem routeOff_seg {v : ℕ} (hv : v < (respellState p).1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt (respellState p) v).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) {j : ℕ}
    (hj : j < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length)
    (hrail : routeRail X (Expr.letterOf (respellState p).1.1 (a, j)) = false) (i : ℕ) (b : Bool) :
    RouteOff X p
      (((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a))[j].1, i, b) := by
  have h := segLetter_route hSeg hv hr ha
  have hj' : j < ((respellState p).1.1.word a).length := h.length_eq ▸ hj
  have hs : SegLetter ((routeDeco X p).prog (respellState p)) (respellState p)
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a))[j]
      ((respellState p).1.1.word a)[j] := by
    simpa using h.get hj hj'
  refine routeOff_of_word X (rail_of_decoWordAt_singleton X hs ?_) i b
  unfold Expr.letterOf at hrail
  rw [List.getD_eq_getElem _ _ hj'] at hrail
  exact hrail

variable (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p)

include hT hSeg typed hs in
/-- **The carried positions of an owner of the respelled terminal state read letters off the rails**
(Lemmas 14.34 and 14.37): an occurrence carries the empty source and the letters of its target, old letters but the
strand leg of a decoder, which it drops; a table of list `1` carries a read input and a fresh output only at the
transport, its old and new currents, bank letters (Lemma 14.24); a cap carries both readings of its cut letters, off
the
rails. -/
theorem routeOff_passCarried {v : ℕ} (hv : v < (respellState p).1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt (respellState p) v).1 = .inr r) (cw cv : ℕ → List AccTerm) :
    ∀ r' : SymPlGH.Record.Direct.Expr, (∀ c ∈ recipeTriples r', c ∈ recipeTriples r) →
      (∀ a ∈ r'.addresses, a ∈ r.addresses) → ∀ (offW offV : ℕ) (ms : List AccTerm),
      ∀ c ∈ passCarried (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
        ((routeDeco X p).segsAt (respellState p)) cw cv ((routeDeco X p).prog (respellState p)) r' offW offV ms,
        RouteOff X p c.2.1 := by
  have hvm := vertexAt_mem _ hv
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have occE := RouteOwnerShapes.occEmpty_respell hs hT.wellFormed.recipes _ hvm r hr
  have legsP := RouteOwnerShapes.legs_respell hs hT.wellFormed.recipes
  have hwa : ∀ a ∈ r.addresses, a ∈ recipeAddrs (respellState p) := fun a ha => recipeAddrs_of_owner hvm hr ha
  have hwords : ∀ a ∈ r.addresses, ((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) a) = (respellState p).1.1.word a :=
    fun a ha => words_derivedRa _ _ (hwa a ha)
  have hlenA : ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p)
      ((routeDeco X p).raOf (respellState p) a)).length = ((respellState p).1.1.word a).length :=
    fun a ha => (segLetter_route hSeg hv hr ha).length_eq
  have hlet : ∀ a j (hj : j < ((respellState p).1.1.word a).length),
      Expr.letterOf (respellState p).1.1 (a, j) = ((respellState p).1.1.word a)[j] := by
    intro a j hj
    unfold Expr.letterOf
    exact List.getD_eq_getElem _ _ hj
  intro r'
  induction r' with
  | coupon l s t =>
      intro hTr hAd offW offV ms c hc
      have hc' : (l, s, t) ∈ recipeTriples r := hTr _ (by simp [recipeTriples])
      have hs' : s ∈ r.addresses := hAd s (by simp [Expr.addresses])
      have ht' : t ∈ r.addresses := hAd t (by simp [Expr.addresses])
      simp only [passCarried] at hc
      split_ifs at hc with hl1
      · rcases List.mem_append.mp hc with hc | hc
        · unfold inCarried at hc
          split at hc
          · obtain ⟨j, hj, hjf, hpos⟩ := mem_freshCarried_pos hc
            rw [hpos]
            simp only [segInFresh, segInFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.getD_some] at hjf
            change (routeInFlags (routeTable X (routeTyping X)).transportLabel l _
              ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length).getD j
                false = true at hjf
            obtain ⟨htl, hjl⟩ := routeInFlags_spec hjf
            obtain ⟨htr, -, -, -, -, -, -⟩ := typed'.2.2.2 _ hvm r hr _ hc'
            obtain ⟨Y, M, -, hM, hsrc, -⟩ := htr htl
            have hls := hlenA s hs'
            have hjw : j < ((respellState p).1.1.word s).length := by omega
            have hjY : j = Y.length := by
              have := congrArg List.length hsrc
              simp only [List.length_append, List.length_singleton] at this
              omega
            refine routeOff_seg hSeg hv hr hs' hj ?_ 0 _
            rw [hlet s j hjw]
            simp only [show ((respellState p).1.1.word s) = _ from hsrc, hjY, List.getElem_concat_length]
            refine routeRail_old X _ ?_
            have hMb : M ∈ (routeLetters X).bankLetterList := hM
            obtain ⟨s'', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
            change M ∈ (routeLetters X).oldLetters
            rw [← hA]
            exact (routeLetters X).bankKey_mem s'' A
          · simp at hc
        obtain ⟨j, hj, hjf, hpos⟩ := mem_freshCarried_pos hc
        rw [hpos]
        change (routeFreshFlags (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeChartL (routeTable X (routeTyping X))) l _ _).getD j false = true at hjf
        rw [getD_routeFreshFlags] at hjf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjf
        obtain ⟨⟨rfl, -⟩, hf⟩ := hjf
        obtain ⟨htr, -, -, -, -, nochart, -⟩ := typed'.2.2.2 _ hvm r hr _ hc'
        have htl : l = (routeTable X (routeTyping X)).transportLabel := by
          rcases eq_or_chart_of_headFresh hf with e | e
          · exact e
          · simp only [routeChartL, decide_eq_true_eq] at e
            rcases e with e | e
            · exact absurd e (nochart false)
            · exact absurd e (nochart true)
        obtain ⟨Y, M, -, hM, -, htgt⟩ := htr htl
        have h0 : 0 < ((respellState p).1.1.word t).length := by
          rw [show ((respellState p).1.1.word t) = _ from htgt]
          simp
        refine routeOff_seg hSeg hv hr ht' hj ?_ 0 _
        rw [hlet t 0 h0]
        simp only [show ((respellState p).1.1.word t) = _ from htgt, List.getElem_cons_zero]
        refine routeRail_old X _ ?_
        have hbank := TransportLabel.trW_mem (routeLetters X).letterTr {N | N ∈ (routeLetters X).bankLetterList}
          (fun y N hN => (routeLetters X).letterTr_mem_bankLetterList y hN) Y M hM
        obtain ⟨s'', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hbank
        change trW (routeLetters X).letterTr Y M ∈ (routeLetters X).oldLetters
        rw [← hA]
        exact (routeLetters X).bankKey_mem s'' A
      · have hl1' : (routeTableSide X).NT.listOne l = false := by simpa using hl1
        split at hc
        · rename_i k hk
          rw [hwords s hs', hwords t ht'] at hk
          obtain ⟨-, -, hlab, hty⟩ := routeNT_occOf X hk
          rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨j, hj, -, -⟩ := mem_carriedAt_pos hc
            rw [hlenA s hs', occE _ hc' hl1'] at hj
            exact absurd hj (Nat.not_lt_zero _)
          · split at hc
            · obtain ⟨j, hj, i, hpos⟩ := mem_carriedAt_pos hc
              rw [hpos, List.getElem_dropLast]
              rw [List.length_dropLast] at hj
              have hjw : j < ((respellState p).1.1.word t).length := by rw [← hlenA t ht']; omega
              refine routeOff_seg hSeg hv hr ht' (by omega) ?_ i _
              rw [hlet t j hjw]
              refine routeRail_old X _ ?_
              rcases hlab with hold | hext
              · exact (routeOldType X hold hty).2 _ (List.getElem_mem hjw)
              · obtain ⟨s'', hd⟩ := routeExtra_decoder X hext hl1'
                refine (routeDecoderType X hd hty).2 _ ?_
                rw [List.mem_iff_getElem]
                refine ⟨j, ?_, by rw [List.getElem_dropLast]⟩
                rw [List.length_dropLast, ← hlenA t ht']
                omega
            · rename_i hnone
              obtain ⟨j, hj, i, hpos⟩ := mem_carriedAt_pos hc
              rw [hpos]
              have hjw : j < ((respellState p).1.1.word t).length := by rw [← hlenA t ht']; exact hj
              rcases hlab with hold | hext
              · refine routeOff_seg hSeg hv hr ht' hj ?_ i _
                rw [hlet t j hjw]
                exact routeRail_old X _ ((routeOldType X hold hty).2 _ (List.getElem_mem hjw))
              · exfalso
                obtain ⟨s'', hd⟩ := routeExtra_decoder X hext hl1'
                have hrel := decoderLeg_copyRel (routeTableSide X).NT
                  (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (hwa t ht')) l k
                have hst := routeDecoderLeg_state X legsP hvm hr hc' hd hk
                cases hl : decoderLeg (routeTableSide X).NT (respellState p).1.1 l t k with
                | none => exact hst hl
                | some b =>
                    rw [hl] at hrel
                    have hnone' : decoderLeg (routeTableSide X).NT
                        (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)) l
                        (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) t) k = none := hnone
                    rw [hnone'] at hrel
                    cases hrel
        · simp at hc
  | identity _ => intro _ _ _ _ _ c hc; simp [passCarried] at hc
  | cup _ => intro _ _ _ _ _ c hc; simp [passCarried] at hc
  | cap w =>
      intro _ hAd offW offV ms c hc
      have hw : w ∈ r.addresses := hAd w (by simp [Expr.addresses])
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨ci, hci, hcc⟩ := hc
      have hcm : ci.1 ∈ (routeDeco X p).cutsAt (respellState p) w := by
        rw [List.mem_zipIdx_iff_getElem?] at hci
        exact List.mem_of_getElem? hci
      have hcut := derivedCuts_of_mem_cutsAt (dd := fun _ => routeRecipeDatum X p) hcm
      have hrl := rail_eq_false_of_mem_circleCuts _ _ hcut
      have hlt := lt_of_mem_circleCuts _ _ _ hcut
      have hlt' : ci.1.1 < ((routeDeco X p).segsAt (respellState p)
          ((routeDeco X p).raOf (respellState p) w)).length := by rw [hlenA w hw]; exact hlt
      have hseg : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w)).getD ci.1.1
          (0, false, false, 0) = ((routeDeco X p).segsAt (respellState p)
            ((routeDeco X p).raOf (respellState p) w))[ci.1.1] := List.getD_eq_getElem _ _ hlt'
      rcases hcc with rfl | rfl <;> (dsimp only; rw [hseg]; exact routeOff_seg hSeg hv hr hw hlt' hrl _ _)
  | comp f g ihf ihg =>
      intro hTr hAd offW offV ms c hc
      simp only [passCarried] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ihf (fun c hc => hTr c (List.mem_append_left _ hc))
          (fun a ha => hAd a (List.mem_append_left _ ha)) _ _ _ c hc
      · exact ihg (fun c hc => hTr c (List.mem_append_right _ hc))
          (fun a ha => hAd a (List.mem_append_right _ ha)) _ _ _ c hc
  | tensor f g ihf ihg =>
      intro hTr hAd offW offV ms c hc
      simp only [passCarried] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ihf (fun c hc => hTr c (List.mem_append_left _ hc))
          (fun a ha => hAd a (List.mem_append_left _ ha)) _ _ _ c hc
      · exact ihg (fun c hc => hTr c (List.mem_append_right _ hc))
          (fun a ha => hAd a (List.mem_append_right _ ha)) _ _ _ c hc

include hT hprobes hSeg typed hs in
/-- **The carried positions of every node of the respelled terminal state read letters off the
rails** (Lemma 14.34): at a coupon node the letters of its ports, at an owner those of its recipe,
at a read layer the letter of
its start in its port, or the address `0`. -/
theorem routeOff_nodeCarried {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K') {v : ℕ}
    (hv : v < (respellState p).1.2.2.length) :
    ∀ c ∈ decoCarriedOf X' (routeTableSide X).NT T' (routeDeco X p) (respellState p) (vertexAt (respellState p) v),
      RouteOff X p c.2.1 := by
  intro c hc
  simp only [decoCarriedOf, nodeCarriedOf] at hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · obtain ⟨j, hj, i, hpos⟩ := mem_carriedAt_pos hc
      rw [hpos]
      obtain ⟨qp, hqp, hsq⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
      exact routeOff_port hT hprobes (List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hqp⟩) hsq i _
    · rename_i r hr
      exact routeOff_passCarried hT hSeg typed hs hv hr _ _ r (fun _ h => h) (fun _ h => h) 0 0 [] c hc
  · obtain ⟨q0, hq0, h⟩ := mem_readsCarried_pos hc
    rcases h with ⟨j, hj, i, hpos⟩ | hpos <;> rw [hpos]
    · exact routeOff_port hT hprobes (List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hq0⟩) (List.getElem_mem hj) i _
    · exact routeOff_zero X p 0 false

include hT hprobes hF in
/-- **The first letters of the runs of the ports of the respelled terminal state are off the rails**, with every port
its other end. -/
theorem routeOff_runsPos :
    RunsPos (routeDeco X p) (respellState p) ((respellState p).1.2.2.flatMap Prod.snd) (RouteOff X p) := by
  refine ⟨fun qp hq => ?_, fun qp hq j => ?_⟩
  · obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact hF.dual v hv qp hqv
  · have hsw : portSegsW ((routeDeco X p).segsOf (respellState p)) qp =
        segPairs ((routeDeco X p).portSegs (respellState p) qp) :=
      portSegsW_segPairs ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) qp
    unfold runLetterW
    rw [hsw]
    by_cases hj : j < ((routeDeco X p).portSegs (respellState p) qp).length
    · have hj' : j < (segPairs ((routeDeco X p).portSegs (respellState p) qp)).length := by
        simpa [segPairs] using hj
      rw [List.getD_eq_getElem _ _ hj']
      simp only [segPairs, List.getElem_map]
      exact routeOff_port hT hprobes hq (List.getElem_mem hj) 0 _
    · rw [List.getD_eq_default _ _ (by simp [segPairs]; omega)]
      exact routeOff_zero X p 0 false

include hT hprobes hSeg hF typed hs in
/-- **Every carried flag of the tracking elimination of the route is true** (Lemmas 14.34 and 14.37): the letter at
every carried position of the respelled terminal state is off the rails. -/
theorem routeCut_carriedOffAt {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K')
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (tl : ℕ) (coreOf : ℕ → Option CoreKind) :
    ∀ c ∈ (finalKt X' (routeTableSide X).NT T' (routeDeco X p) hpos tl coreOf (routeRail X)
        (respellState p)).2.2.2.1, carriedOffAt (routeRail X) ((routeDeco X p).prog (respellState p)) c.2 = true :=
  posIn_finalKt X' (routeTableSide X).NT T' hpos tl coreOf (routeRail X) (routeOff_runsPos hT hprobes hF)
    (fun _ hv _ hq => List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hq⟩)
    (fun _ hv => routeOff_nodeCarried hT hprobes hSeg typed hs X' T' hv)

include hT hprobes hSeg hF typed hs in
/-- **The cut reads of the route carry every carried position of the tracking elimination**, each with its member
read at coordinates: the filter off the rails keeps them all. -/
theorem cutReads_carried_route {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K')
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (tl : ℕ) (coreOf : ℕ → Option CoreKind)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) :
    (cutReadsOf X' (routeTableSide X).NT T' (routeDeco X p) hpos tl coreOf (routeRail X) listOne tsrc (respellState p)
        TP ss rd).carried =
      (finalKt X' (routeTableSide X).NT T' (routeDeco X p) hpos tl coreOf (routeRail X) (respellState p)).2.2.2.1.map
        fun c => (memberAtOf (routeRail X) (respellState p) c.1, c.2) := by
  simp only [cutReadsOf]
  rw [List.filter_eq_self.mpr (routeCut_carriedOffAt hT hprobes hSeg hF typed hs X' T' hpos tl coreOf)]

end Facts

end Route

/-! ## The place of the letter of a strand start in its port -/

section ReadRef

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

end ReadRef

end CutGraph

end SymPlGH.Record.Direct
