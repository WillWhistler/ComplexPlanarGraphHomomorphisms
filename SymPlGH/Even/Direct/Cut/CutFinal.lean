module

public import SymPlGH.Even.Direct.Cut.CutKeySegs
public import SymPlGH.Even.Direct.Cut.CutPiecesB3
public import SymPlGH.Even.Direct.Cut.CutAssemble
public import SymPlGH.Algorithm.Bands.FnValues

/-!
# The positions with sharing from the cut graph

See Lemmas 14.34 and 14.37. The values come from operation 2 on the permutation of the cut graph, with the
specified constant at the missing partner of the starting end and the identity at the other missing partners; the
resources are the unexpanded ribbon program, the starts, the requested decorated words and the shared group
instructions. The band system of the cut graph from a list of its starting ends and lists of intervals of the read
positions of the ports (`cutSystemOf`, `StartsList`, `ReadsList`: the pieces through the joins and across the ribbons,
`bPieces`, the pieces across the letters, the codes at the steps arriving at the starting ends) realizes it, whatever
the order and the repetitions of the lists; operation 2 by run steps gives its value word (`valueWordF`); the segments
at the keys and at the inputs and the members of the carried positions read at coordinates complete the reads
(`cutReadsOf`). The values of the reads are those of a solution of the cut graph at a leaf assignment in any group
with one (`vals_cutReadsOf_of_sol`). When the cut graph is correct, the output holds the compact form of the
instrumented elimination (`positionsSharedAt_cutOf`); with all starting ends and all read positions it is
`positionsSharedAt_cut`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- **Filtering two lists with equal second components by a test on them** keeps the equality of their images. -/
theorem map_filter_snd {α β γ δ : Type} (q : γ → Bool) {f₁ : α × γ → δ} {f₂ : β × γ → δ} :
    ∀ {l₁ : List (α × γ)} {l₂ : List (β × γ)}, l₁.map Prod.snd = l₂.map Prod.snd → l₁.map f₁ = l₂.map f₂ →
      (l₁.filter fun c => q c.2).map f₁ = (l₂.filter fun c => q c.2).map f₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, h, h' => by
      simp only [List.map_cons, List.cons.injEq] at h h'
      have ih := map_filter_snd q h.2 h'.2
      by_cases hq : q a.2 = true
      · have hq' : q b.2 = true := by rw [← h.1]; exact hq
        simp only [List.filter_cons, hq, hq', ↓reduceIte, List.map_cons, h'.1, ih]
      · have hq' : ¬ q b.2 = true := by rw [← h.1]; exact hq
        simp only [List.filter_cons, hq, hq', Bool.false_eq_true, ↓reduceIte, ih]

/-- A list whose values depend on the keys alone has at a key the value of the key. -/
theorem lookup_map_key {β γ : Type} (g : ℕ → γ) (k : ℕ) :
    ∀ ts : List (ℕ × β), (ts.map fun t => (t.1, g t.1)).lookup k = (ts.lookup k).map fun _ => g k
  | [] => rfl
  | t :: ts => by
      by_cases h : k = t.1
      · subst h
        simp [List.lookup]
      · have hb : (k == t.1) = false := beq_false_of_ne h
        simp only [List.map_cons, List.lookup, hb]
        exact lookup_map_key g k ts

/-- **The test of a carried position off the rails**: its decorated letter of the program is not a letter of `rail`. -/
def carriedOffAt (rail : Letter → Bool) (P : DecoProgram) (pos : (ℕ × ℕ × Bool) × ℕ) : Bool :=
  ((decoWordAt P pos.1.1 pos.1.2.2)[pos.1.2.1]?).all fun t => !rail t.1

/-- The carried-off cuts are the cuts carried off at their positions. -/
theorem carriedOff_eq (rail : Letter → Bool) (P : DecoProgram) (cs : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    carriedOff rail P cs = cs.filter fun c => carriedOffAt rail P c.2 := rfl

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (TP : TablePieces listOne tsrc)

/-- **The starts list**: exactly the starting ends off the rails. -/
def StartsList (ss : List CEnd) : Prop :=
  ∀ s, s ∈ ss ↔ s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s

/-- **The band system of the cut graph** from a list of its starting ends and the read lists of the ports: the pieces
through the joins and across the ribbons and the pieces across the letters, with the codes at the steps arriving at
the starting ends set. -/
def cutSystemOf (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) : System CutCode :=
  ofCoded (cutPieces NT Dd rail listOne tsrc p ss
    (bPieces X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP rd))

/-- **The reads of the cut graph**: the value word of operation 2 by run steps on its band system from a starts list
and read lists; at every key of the tracking elimination the segments of its origin; at every input of a transport the
run of its source word; at every carried position off the rails its member read at coordinates. -/
def cutReadsOf (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) : CutReads R where
  fp := (valueWordF (cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd)).2.2
  wp := (valueWordF (cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd)).1
  root := (valueWordF (cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd)).2.1
  keys := (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.map fun t =>
    (t.1, originSegs X NT Dd hpos transportLabel coreOf rail p t.2)
  inputs := (inputsOf X NT T Dd hpos transportLabel coreOf rail p).map fun t =>
    (t.1, ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup t.1).bind
      (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)))
  carried := (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.filter fun c =>
    carriedOffAt rail (Dd.prog p) c.2).map fun c => (memberAtOf rail p c.1, c.2))

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP}

/-- The entries of the input segments of an owner recipe are runs. -/
theorem passInputSegs_run {vi : ℕ} {r : SymPlGH.Record.Direct.Expr} :
    ∀ (r' : SymPlGH.Record.Direct.Expr) (offW : ℕ), ∀ e ∈ passInputSegs NT Dd transportLabel rail p vi r r' offW,
      ∃ st len rev dual g, e.2 = (.run st len rev dual g : ReadSeg R)
  | .coupon l s t, offW, e, he => by
      simp only [passInputSegs] at he
      split_ifs at he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨_, _, _, _, _, rfl⟩
      · simp at he
  | .identity _, _, e, he => by simp [passInputSegs] at he
  | .cup _, _, e, he => by simp [passInputSegs] at he
  | .cap _, _, e, he => by simp [passInputSegs] at he
  | .comp f g, offW, e, he => by
      simp only [passInputSegs, List.mem_append] at he
      rcases he with he | he
      · exact passInputSegs_run f offW e he
      · exact passInputSegs_run g _ e he
  | .tensor f g, offW, e, he => by
      simp only [passInputSegs, List.mem_append] at he
      rcases he with he | he
      · exact passInputSegs_run f offW e he
      · exact passInputSegs_run g _ e he

/-- The segment at an input is a run. -/
theorem inputSegOf_run {o : KeyOrigin} {sg : ReadSeg R}
    (h : inputSegOf NT Dd transportLabel rail p o = some sg) : ∃ st len rev dual g, sg = .run st len rev dual g := by
  cases o with
  | word v k =>
      simp only [inputSegOf] at h
      split at h
      · exact passInputSegs_run _ 0 _ (mem_of_lookup _ _ _ h)
      · cases h
  | rotCup _ _ => cases h
  | rotCap _ _ => cases h
  | ribCap _ _ _ _ => cases h

/-- **The segment at the input of an origin has the slots of the letters of the input** off the rails, at every leaf
assignment in any group. -/
theorem inputSegOf_slots (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) (off : ℕ) :
    ((inputRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readSlot leaf v)).filter (offRail rail) =
      (segSlots leaf vals ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup
        off).bind (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one))).filter
          (offRail rail) := by
  have hnil : (segSlots (R := R) leaf vals (.run 0 0 false false .one)).filter (offRail rail) = [] := by
    simp [segSlots]
  unfold inputRead
  cases hk : (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off with
  | none => exact hnil.symm
  | some o =>
      cases o with
      | word vi k =>
          cases hvt : (vertexAt p vi).1 with
          | inl c =>
              simp only [Option.bind_some, inputSegOf, hvt]
              exact hnil.symm
          | inr r =>
              have hvi := lt_of_vertexAt_inr hvt
              have h2 := passInputSegs_slots (NT := NT) (transportLabel := transportLabel) (leaf := leaf) hRl.dual
                hrailv hvals hF.addrs hvi hvt (hseg vi hvi r hvt) r 0 (fun a ha => ha)
              simp only [Option.bind_some, inputSegOf, hvt]
              rcases lookup_forall₂ (fun a b h => h.1) h2 k with ⟨h1, h1'⟩ | ⟨x, y, h1, h1', hxy⟩
              · rw [h1, h1']
                exact hnil.symm
              · rw [h1, h1']
                exact hxy.2
      | rotCup _ _ => exact hnil.symm
      | rotCap _ _ => exact hnil.symm
      | ribCap _ _ _ _ => exact hnil.symm

/-- **The segment at the input of an origin reads the letters of the input** off the summed letters. -/
theorem inputSegOf_spec (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {sm : Fin R.letters → Bool} {D : DecoReading R} (hR : ∀ a, rail a = true → sm (D.lo a) = true)
    {leaf : ℕ → R.Perms} {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) (off : ℕ) :
    eraseSummed sm ((inputRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readItem D leaf v)) =
      eraseSummed sm (segLetters D leaf vals ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup
        off).bind (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one))) := by
  have h := eraseSummed_of_slotsOff (sm := sm) (D := D) (leaf := leaf) (segs := [(((finalKt X NT T Dd hpos
    transportLabel coreOf rail p).2.2.1.lookup off).bind (inputSegOf NT Dd transportLabel rail p)).getD
      (.run 0 0 false false .one)]) hR
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact inputSegOf_slots (leaf := leaf) hF hRl hseg hrailv hvals off)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  exact h

variable (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
  ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)

include hseg in
/-- **The band system of the cut graph from a starts list and read lists realizes it.** -/
theorem realizes_cutSystemOf {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT Dd rail listOne tsrc p ss) (hrd : ReadsList NT Dd p rd)
    (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) :
    Realizes X NT T Dd hpos transportLabel coreOf rail listOne tsrc p
      (cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd) (cutCoord rail p) := by
  obtain ⟨hB, hBc⟩ := tilingOn_bPieces (X := X) (NT := NT) (T := T) (hpos := hpos)
    (transportLabel := transportLabel) (coreOf := coreOf) (TP := TP) hseg hF hRl hpr hrd
  exact realizes_assembled hC hE hF.addrs hss hB hBc

include hseg in
/-- **The values of the reads of the cut graph are those of a solution** at the coordinates of its ends off the rails,
at a leaf assignment in any group with a solution of the cut graph; they fill the coordinates of the band system. -/
theorem vals_cutReadsOf_of_sol {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT Dd rail listOne tsrc p ss) (hrd : ReadsList NT Dd p rd)
    (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {G : Type} [Group G] (leaf : ℕ → G)
    (hsolG : ∃ v, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    ∃ v, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v ∧
      (∀ e ∈ endsOf rail p, ((cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).vals
        leaf)[cutCoord rail p e false]? = some (v e)) ∧
      ((cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).vals leaf).length =
        (cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).size := by
  set S := cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hS
  have hR := realizes_cutSystemOf (TP := TP) hseg hss hrd hC hE hF hRl hpr
  have hvalsEq : (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).vals leaf =
      opVals S leaf :=
    valueWordF_word hR.wf (CutCode.eval leaf) unitVal
  obtain ⟨v, hv⟩ := hsolG
  have hw : opVals S leaf = doubled rail S p (cutCoord rail p) v :=
    valueWord_eq_of_solves hR.wf (CutCode.eval leaf) (fun _ => ((0, false), (0, 0), 1))
      (constMet_of_realizes hC hE hR leaf) (length_doubled v) (solves_doubled hE hR hv)
  refine ⟨v, hv, fun e he => ?_, ?_⟩
  · rw [hvalsEq, hw]
    exact doubled_coord hR v he false
  · rw [hvalsEq, hw, length_doubled]

include hseg in
/-- **The positions with sharing from the cut graph**, from a starts list and read lists: when the cut graph of the
state is correct, its ports are off the rails, the keys and the carried positions of the instrumented elimination are
those of the tracking elimination, an end of the state on the rails starts at a letter of the rails, the members of the
carried positions off the rails read ends off the rails, and every island strip of the expression comes from a strip of
an owner recipe, the output of the reads holds the compact form of the instrumented elimination over the decorated
program. -/
theorem positionsSharedAt_cutOf {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT Dd rail listOne tsrc p ss) (hrd : ReadsList NT Dd p rd)
    (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hkeys : (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.1.map Prod.fst =
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (hcar : (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.2.map Prod.snd =
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.map Prod.snd)
    (hF4 : ∀ c ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1, carriedOffAt rail (Dd.prog p) c.2 →
      ∀ e ∈ c.1.ends, e ∈ endsOf rail p)
    {isStrip : ℕ → Bool}
    (hstrips : ∀ off l s t, StripAt isStrip (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).1 off l s t →
      ∃ v k r, (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.word v k) ∧
        (vertexAt p v).1 = .inr r ∧ StripAt isStrip (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) k l s t ∧
        NT.listOne l = true ∧ l ≠ transportLabel ∧ ∃ b, coreOf l = some (.sl b))
    (sm : Fin R.letters → Bool) :
    PositionsSharedAt rail sm (Dd.prog p) (decoFinalW X NT T Dd hpos transportLabel coreOf rail p) isStrip
      (inputsOf X NT T Dd hpos transportLabel coreOf rail p)
      (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build := by
  set S := cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hS
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  have hR := realizes_cutSystemOf (TP := TP) hseg hss hrd hC hE hF hRl hpr
  -- a solution of the cut graph and the values at the coordinates of its ends
  have hsol : ∀ leaf : ℕ → R.Perms, ∃ v, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v ∧
      (∀ e ∈ endsOf rail p, (c.vals leaf)[cutCoord rail p e false]? = some (v e)) ∧
      (c.vals leaf).length = S.size := fun leaf =>
    vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hF hRl hpr leaf (hC.sol leaf)
  have hwlen : WProg.wlen c.wp c.root = S.size := by
    obtain ⟨v, -, -, hl⟩ := hsol (fun _ => 1)
    rw [← hl]
    exact (WProg.length_word _ _ _ _).symm
  refine c.positionsSharedAt_build (valueWordF_root S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the keys
    show ((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.map fun t =>
      (t.1, originSegs X NT Dd hpos transportLabel coreOf rail p t.2)).map Prod.fst = _
    rw [List.map_map, hkeys]
    rfl
  · -- the compact values at the keys
    intro off σ segs hσ hsegs leaf D hD
    obtain ⟨v, hv, hvals, -⟩ := hsol leaf
    have hkl : c.keys.lookup off = ((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off).map
        (originSegs X NT Dd hpos transportLabel coreOf rail p) :=
      lookup_map_snd _ off _
    rw [hkl] at hsegs
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hsegs
    have hkr : keyRead X NT T Dd hpos transportLabel coreOf rail p off =
        originRead X NT Dd hpos transportLabel coreOf rail p o := by
      simp only [keyRead, ho, Option.map_some, Option.getD_some]
    rw [hC.keys leaf v hv off σ hσ D, hkr]
    refine originSegs_spec hF hRl hpr hseg hD (rail_of_pathSol hC hE hRl.dual hstart hv) hvals o
      fun e d g he => hC.reads.1 off e d g ?_
    rw [hkr]
    exact List.mem_append_left _ he
  · -- the strips
    intro off l s t hst
    obtain ⟨v, k, r, ho, hvt, hs, hL, ht, b, hcb⟩ := hstrips off l s t hst
    obtain ⟨st, len, h⟩ := stripAt_passReadSegs (X := X) (hpos := hpos) (rail := rail) (vi := v) (r := r) isStrip
      hL ht hcb r 0 k s t hs
    rw [Nat.zero_add] at h
    refine ⟨st, len, ?_⟩
    show ((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.map fun t =>
      (t.1, originSegs X NT Dd hpos transportLabel coreOf rail p t.2)).lookup off = _
    rw [lookup_map_snd, ho, Option.map_some]
    simp only [originSegs, hvt, h, Option.getD_some]
  · -- the positions of the carried members
    show ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.filter fun c =>
      carriedOffAt rail (Dd.prog p) c.2).map fun c => (memberAtOf rail p c.1, c.2)).map fun m => m.2) = _
    rw [List.map_map, carriedOff_eq]
    exact map_filter_snd (carriedOffAt rail (Dd.prog p)) hcar.symm hcar.symm
  · -- the values of the carried members
    intro leaf
    obtain ⟨v, hv, hvals, -⟩ := hsol leaf
    show ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.filter fun c =>
      carriedOffAt rail (Dd.prog p) c.2).map fun c => (memberAtOf rail p c.1, c.2)).map
        fun m => m.1.eval (c.vals leaf) leaf) = _
    rw [List.map_map, carriedOff_eq]
    have hmem : ∀ x ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.filter (fun c =>
        carriedOffAt rail (Dd.prog p) c.2), ((fun m : MemberAt × (ℕ × ℕ × Bool) × ℕ => m.1.eval (c.vals leaf) leaf) ∘
          fun c => (memberAtOf rail p c.1, c.2)) x = memberEval leaf v x.1 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      exact eval_memberAtOf hvals x.1 (hF4 x hx1 hx2)
    rw [List.map_congr_left hmem]
    exact (map_filter_snd (carriedOffAt rail (Dd.prog p)) hcar.symm (hC.carried leaf v hv).symm)
  · -- the coordinates of the carried members
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    rw [hwlen]
    exact below_memberAtOf (fun e he => hR.lt e he false) x.1 (hF4 x hx1 hx2)
  · -- the keys of the inputs
    show ((inputsOf X NT T Dd hpos transportLabel coreOf rail p).map fun t =>
      (t.1, ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup t.1).bind
        (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)))).map Prod.fst = _
    rw [List.map_map]
    rfl
  · -- the inputs are runs
    intro t ht
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    cases hb : (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup u.1).bind
        (inputSegOf NT Dd transportLabel rail p)) with
    | none => exact ⟨0, 0, false, false, .one, by simp only [Option.getD_none]⟩
    | some sg =>
        obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨st, len, rev, dual, g, hsg⟩ := inputSegOf_run ho
        exact ⟨st, len, rev, dual, g, by simp only [Option.getD_some, hsg]⟩
  · -- the compact values at the inputs
    intro off σ sg hσ hsg leaf D hD
    obtain ⟨v, hv, hvals, -⟩ := hsol leaf
    have hil : c.inputs.lookup off = ((inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off).map
        fun _ => ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off).bind
          (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)) := by
      show ((inputsOf X NT T Dd hpos transportLabel coreOf rail p).map fun t =>
        (t.1, ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup t.1).bind
          (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)))).lookup off = _
      exact lookup_map_key (fun k => (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup k).bind
        (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)) off _
    rw [hil, hσ, Option.map_some, Option.some.injEq] at hsg
    rw [hC.inputs leaf v hv off σ hσ D, ← hsg]
    exact inputSegOf_spec hF hRl hseg hD (rail_of_pathSol hC hE hRl.dual hstart hv) hvals off

end State

end CutGraph

end SymPlGH.Record.Direct
