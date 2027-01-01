module

public import SymPlGH.Even.Direct.TypingMarksNode
public import SymPlGH.Even.Direct.Replay.ReplayElimOK
public import SymPlGH.Even.Direct.LabelsCoveredReads
public import SymPlGH.Even.Direct.NodeStartedMarks
public import SymPlGH.Even.Direct.Replay.ReplayDecoRanks
public import SymPlGH.Even.Direct.NodeRunFlow
public import SymPlGH.Even.Direct.StripPositions

/-!
# The node data of the route's live vertices and their read runs

Lemma 14.34 (one start is chosen and every further start equals its
transported slot), Lemma 14.34. At a decorated replay the nodes of a state carry the compiled caps of their cuts
(`decoCapOf`), the members of their runs from the decorations, entering read runs exactly at the reads of
labels no node starts (`decoRd`, the reset flags), the oracle values and carried positions of their recipes and reads,
and the typing starts (`decoTypingNodeMarks`).

A read strand start at a port of one-letter segments, at the place in the word of the port of the run `i`, is the start
at the place of that run (`startPieces_place`): the prefix of a start has the length of its position, its suffix the
letters after it. So every entering reset run is one letter read by a strand start whose read variable is a typing
start (`decoRd_readRuns`): the start is the representative start of the run, its letter piece carries the label of its
place, which no node starts, and the typing starts keep the reads of such labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Data

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco)

/-- **The read runs of the nodes of a decorated replay** (Lemma 14.34): the read runs of the labels no node
starts. -/
abbrev decoRd : MacroState → ℕ × Bool → List Bool := fun p => Dd.resetFlags NT p

/-- The members of the runs of the nodes of a decorated replay, the reset runs entering at their reads. -/
abbrev decoNodePorts : MacroState → MacroVertex → List (List AccTerm) :=
  nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (decoRd NT Dd)

/-- The oracle values of the nodes of a decorated replay. -/
abbrev decoNodeTurns (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel R AccTerm)) (rail : Letter → Bool) : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm) :=
  nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) tabVOf rail

/-- The carried positions of the nodes of a decorated replay. -/
abbrev decoNodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (decoRd NT Dd)

end Data

section Place

variable (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- The letters of the first runs of a list of one-letter segments are as many as the runs. -/
theorem sum_take_len_one (P : DecoProgram) : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (i : ℕ), (∀ s ∈ l, P.len s.1 = 1) →
    i ≤ l.length → ((l.take i).map fun s => P.len s.1).sum = i
  | [], i, _, hi => by simp at hi; subst hi; rfl
  | _ :: _, 0, _, _ => rfl
  | s :: l, i + 1, h, hi => by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, h s List.mem_cons_self,
        sum_take_len_one P l i (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) (by simp at hi; omega)]
      omega

/-- **A read strand start at the place of a run is the start at the place of that run** (Lemma 14.34): at a port of
one-letter segments, as many as the letters of the word of its ribbon, a strand start read at the port at the place in
the word of the port of the run `i` starts at the place of that run. -/
theorem startPieces_place (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length)
    (st : StrandStart × (ℕ × ℕ × ℕ)) (hst : st ∈ startPieces progOf addrOf p)
    (hone : ∀ s ∈ portSegsAt segsAt (addrOf p) (readPort (readEnd (compressDeco progOf addrOf p)) st),
      (compressDeco progOf addrOf p).len s.1 = 1)
    (hW : ((compressWords progOf addrOf p).word (addrOf p st.1.1)).length = (segsAt (addrOf p st.1.1)).length)
    (i : ℕ) (hi : i < (portSegsAt segsAt (addrOf p) (readPort (readEnd (compressDeco progOf addrOf p)) st)).length)
    (hn : (portWordAt (compressWords progOf addrOf p)
        (readPorts st.2 (readEnd (compressDeco progOf addrOf p) st.2.2.1)).1).length =
      (((portSegsAt segsAt (addrOf p) (readPort (readEnd (compressDeco progOf addrOf p)) st)).take i).map
        fun s => (compressDeco progOf addrOf p).len s.1).sum) :
    st.1 = (st.1.1, if readEnd (compressDeco progOf addrOf p) st.2.2.1 then (segsAt (addrOf p st.1.1)).length - 1 - i
      else i) := by
  rw [sum_take_len_one _ _ i hone hi.le] at hn
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  have hpre := startPieces_prefix progOf addrOf p starts inWord st hst
  have hsuf := startPieces_suffix progOf addrOf p starts st hst
  have hlt : st.1.2 < ((compressWords progOf addrOf p).word (addrOf p st.1.1)).length := by
    rw [compressWords_word progOf addrOf p starts (starts st.1 hs)]
    exact inWord st.1 hs
  cases hb : readEnd (compressDeco progOf addrOf p) st.2.2.1
  · simp only [readPorts, hb, Bool.false_eq_true, ↓reduceIte, portWordAt] at hn
    rw [hpre] at hn
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hn]
  · simp only [readPorts, hb, ↓reduceIte, portWordAt, length_dualWord] at hn
    rw [hsuf] at hn
    simp only [↓reduceIte]
    ext
    · rfl
    · simp only
      omega

end Place

section ReadRuns

variable {K : Type} [Field K] [StarRing K] (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)

/-- **The entering reset runs of a node are read by typing starts** (Lemma 14.34): at a decorated replay
whose program extends the ribbon program, addressed by the wrapper, with its entering read runs read
(`DecoReadRuns`), at a node of one-letter port segments, as many as the letters of the words of their ribbons, every
entering reset run is one letter read by a strand start at its port, at its place in the word of the port, whose read
variable is a typing start of the node. -/
theorem decoRd_readRuns (hprog : ∀ p, ∃ more, Dd.progOf p = ribbonProgram p ++ more)
    (haddr : Dd.addrOf = wrapperAddr) (p : MacroState) (hruns : Dd.DecoReadRuns p)
    (starts : ∀ s ∈ labelStarts p, Dd.addrOf p s.1 < (Dd.progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (Dd.progOf p)).word (Dd.addrOf p s.1)).length)
    (v : MacroVertex) (hv : v ∈ p.1.2.2)
    (hone : ∀ q ∈ v.2, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1)
    (hW : ∀ q ∈ v.2, ((Dd.words p).word (Dd.addrOf p q.1)).length = (Dd.segsAt p (Dd.addrOf p q.1)).length) :
    ∀ q ∈ v.2, ∀ i < (Dd.segsOf p q.1).length, (Dd.entOf p q).getD i false = true →
      (decoRd NT Dd p q).getD i false = true →
      ∃ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st = q ∧
        (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length =
          (((portSegsW (Dd.segsOf p) q).take i).map fun s => (Dd.prog p).len s.1).sum ∧
        (Dd.prog p).len ((portSegsW (Dd.segsOf p) q).getD i (0, false)).1 = 1 ∧
        ∀ w, ((((Dd.prog p).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, w) ∈
          readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2 (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf
            Dd.cutsAt p v) (startPieces Dd.progOf Dd.addrOf p) →
          w ∈ (decoTypingNodeMarks NT T Dd p v).1.map Prod.snd := by
  intro q hq i hi hent hrd
  have hsegsW : portSegsW (Dd.segsOf p) q = segPairs (Dd.portSegs p q) :=
    portSegsW_segPairs (Dd.segsAt p) (Dd.addrOf p) q
  have hiS : i < (Dd.portSegs p q).length := by
    rw [Dd.length_portSegs]; simpa [ReplayDeco.segsOf, segPairs] using hi
  obtain ⟨-, hreset⟩ := (Dd.resetFlags_getD NT p q i).mp hrd
  obtain ⟨st, hst, hport, hn, t, ht, -, hlab⟩ := hruns v hv q hq i hiS hent
    ((Dd.readFlags_getD p q i).mpr ⟨hiS, hreset.1⟩)
  have hsum : ((((Dd.portSegs p q).take i).map fun s => (Dd.prog p).len s.1).sum) =
      (((portSegsW (Dd.segsOf p) q).take i).map fun s => (Dd.prog p).len s.1).sum := by
    rw [hsegsW]
    simp only [segPairs, ← List.map_take, List.map_map]
    rfl
  have hone1 : (Dd.prog p).len ((portSegsW (Dd.segsOf p) q).getD i (0, false)).1 = 1 := by
    rw [hsegsW, List.getD_eq_getElem _ _ (by simpa [segPairs] using hiS)]
    simpa [segPairs] using hone q hq _ (List.getElem_mem hiS)
  refine ⟨st, hst, hport, hn.trans hsum, hone1, fun w hw => ?_⟩
  -- the read is the representative start of the run
  have hplace := startPieces_place Dd.progOf Dd.addrOf (Dd.segsAt p) p starts inWord st hst
    (by rw [hport]; exact hone q hq) (by rw [show st.1.1 = q.1 from congrArg Prod.fst hport]; exact hW q hq) i
    (by rw [hport]; exact hiS) (by rw [hn, hport])
  have hq2 : readEnd (Dd.prog p) st.2.2.1 = q.2 := congrArg Prod.snd hport
  have hq1 : st.1.1 = q.1 := congrArg Prod.fst hport
  rw [hq2, hq1] at hplace
  -- its letter piece carries the label of its place, which no node starts
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨ℓ, -, hℓ⟩ := labelStarts_label hs
  have hpl : ((Dd.prog p).word st.2.2.1).headD ((0, false), (0, 0), []) |>.2.1 = ℓ := by
    have hst' : st ∈ startPieces Dd.progOf wrapperAddr p := by rw [← haddr]; exact hst
    have := pieceLabel_startPieces (progOf := Dd.progOf) hprog p hst' hℓ
    simpa [ReplayDeco.prog, haddr] using this
  have hnot : ¬ Dd.NodeStarted NT p ℓ := hreset.2 ℓ (by rw [← hplace]; exact hℓ)
  -- the typing starts keep the reads of such labels
  rw [hpl] at hw
  have hmk : ((ℓ, w) : (ℕ × ℕ) × ℕ) ∈ (nodeMarksOfF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p
      v).1 := by
    rw [nodeMarksOfF_split]
    exact List.mem_append_right _ hw
  classical
  refine List.mem_map.mpr ⟨(ℓ, w), ?_, rfl⟩
  unfold decoTypingNodeMarks
  rw [mem_typingMarks]
  exact ⟨hmk, Or.inr (by simpa using hnot)⟩

end ReadRuns

section Derived

variable {K : Type} [Field K] [StarRing K] (NT : NodeTables R.signature) (T : ReplayTable K)
  (dd : MacroState → RecipeDatum)

/-- **At a derived decorated replay the entering reset runs of a node are read by typing starts** (Lemma 14.34), the
route's decorated replay `routeDeco X p` being the derived replay of the recipe datum of the route: its program extends
the ribbon program and its entering read runs are read. -/
theorem decoRd_readRuns_derived (p : MacroState)
    (starts : ∀ s ∈ labelStarts p, (derivedDeco NT dd).addrOf p s.1 < ((derivedDeco NT dd).progOf p).length)
    (inWord : ∀ s ∈ labelStarts p,
      s.2 < ((eraseDecorated ((derivedDeco NT dd).progOf p)).word ((derivedDeco NT dd).addrOf p s.1)).length)
    (v : MacroVertex) (hv : v ∈ p.1.2.2)
    (hone : ∀ q ∈ v.2, ∀ s ∈ (derivedDeco NT dd).portSegs p q, ((derivedDeco NT dd).prog p).len s.1 = 1)
    (hW : ∀ q ∈ v.2, (((derivedDeco NT dd).words p).word ((derivedDeco NT dd).addrOf p q.1)).length =
      ((derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p q.1)).length) :
    ∀ q ∈ v.2, ∀ i < ((derivedDeco NT dd).segsOf p q.1).length, ((derivedDeco NT dd).entOf p q).getD i false = true →
      (decoRd NT (derivedDeco NT dd) p q).getD i false = true →
      ∃ st ∈ startPieces (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf p,
        readPort (readEnd ((derivedDeco NT dd).prog p)) st = q ∧
        (portWordAt ((derivedDeco NT dd).words p)
          (readPorts st.2 (readEnd ((derivedDeco NT dd).prog p) st.2.2.1)).1).length =
          (((portSegsW ((derivedDeco NT dd).segsOf p) q).take i).map
            fun s => ((derivedDeco NT dd).prog p).len s.1).sum ∧
        ((derivedDeco NT dd).prog p).len ((portSegsW ((derivedDeco NT dd).segsOf p) q).getD i (0, false)).1 = 1 ∧
        ∀ w, (((((derivedDeco NT dd).prog p).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, w) ∈
          readsMarks ((derivedDeco NT dd).prog p) (readEnd ((derivedDeco NT dd).prog p)) v.2
            (nodeReadsBaseF NT T (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
              (derivedDeco NT dd).cutsAt p v) (startPieces (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf p) →
          w ∈ (decoTypingNodeMarks NT T (derivedDeco NT dd) p v).1.map Prod.snd :=
  decoRd_readRuns NT T (derivedDeco NT dd) (fun p' => derivedProg_eq dd p') rfl p (derivedDeco_readRuns NT dd p)
    starts inWord v hv hone hW

end Derived

end SymPlGH.Record.Direct
