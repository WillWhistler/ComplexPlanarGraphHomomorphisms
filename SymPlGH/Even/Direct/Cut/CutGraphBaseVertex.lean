module

public import SymPlGH.Even.Direct.Cut.CutGraphCarriedNode
public import SymPlGH.Even.Direct.PositionsStrips

/-!
# The starting nodes of a terminal state read the values

See Section 12.

At a terminal state every starting node reads the values read off the starting nodes (`wOf`), at every assignment of
frames (`simAt_vertex`). Its runs read the values at its exposed ends (`ports_nodeAt`). The words of its recipe carry
the letters of the values and the values at their ends (`wordVals_terminal`: one letter per segment, the owner of every
address its own owner). Its strips and transports have the shapes of the route (`tableVals_terminal`: the table sends
the far output `j` of a strip to the output `m - 1 - j`). So its oracle values, its inputs and its carried positions
read the values (`turnsRead`, `inputsRead`, `carriedRead`), and the starting nodes read one value function
(`simNodes_initC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Letters of one segment -/

/-- An oriented letter carries no decorations. -/
theorem orientedLetter_decos (P : DecoProgram) (s : ℕ × Bool × Bool × ℕ) : (orientedLetter P s).2.2 = [] := by
  unfold orientedLetter
  split
  · split <;> rfl
  · rfl

/-- A one-letter list with no decorations is its undecorated form. -/
theorem singleton_of_decos {t : DecoLetter} (h : t.2.2 = []) : [t] = [(t.1, t.2.1, [])] := by
  obtain ⟨a, b, c⟩ := t
  simp only at h
  subst h
  rfl

/-! ## The words of an owner at a terminal state -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **A word of an owner has one segment per letter** at a terminal state. -/
theorem segsLen_terminal (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
      (p.1.1.word a).length := by
  rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord]

/-- **Every cut of a word of an owner is a letter of the word** at a terminal state. -/
theorem cutsAt_lt_terminal (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) :
    ∀ a ∈ r.addresses, ∀ c ∈ (termDeco NT listOne tsrc rail p).cutsAt p a,
      c.1 < ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length := by
  intro a ha c hc
  change c ∈ derivedCutsAt (fun _ => terminalDatum listOne tsrc rail NT p) p a at hc
  unfold derivedCutsAt at hc
  obtain ⟨y, hy, hyc⟩ := List.mem_filterMap.mp hc
  split_ifs at hyc with hya
  obtain rfl := Option.some.inj hyc
  have hy1 : y.1 ∈ circleCuts listOne tsrc rail p := (List.of_mem_zip hy).1
  have hlt := lt_of_mem_circleCuts listOne tsrc rail hy1
  rw [hya] at hlt
  rw [segsLen_terminal hF hv hr ha]
  exact hlt

end Terminal

/-! ## The facts of a terminal state -/

section Facts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The facts of a terminal state read by its starting nodes**: the facts of its segments and its coupons, its ports
distinct and its ends opposite, the laws of the recipes of its terminal datum, and the island strips of the route,
whose tables send every far output segment to its mirror. -/
structure BaseFacts (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
    (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
    (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) : Prop where
  segs : SegFacts listOne tsrc p
  opp : p.1.OppositeEnds
  coupons : CouponFacts listOne X NT carries transportLabel coreOf chartL p
  once : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc
  ports : (p.1.2.2.flatMap Prod.snd).Nodup
  laws : RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail (termDeco NT listOne tsrc rail p) p
  stripKind : ∀ l, NT.listOne l = true → l ≠ transportLabel → (∃ b, coreOf l = some (.sl b)) → stripL l = true
  stripSrc : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, stripL c.1 = true →
    ∀ j < (((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p c.2.2)).length -
        ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p c.2.1)).length) / 2,
      tableSrc c.1 ((termDeco NT listOne tsrc rail p).raOf p c.2.1)
          ((termDeco NT listOne tsrc rail p).raOf p c.2.2) j =
        some (((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p c.2.1)).length +
          (((termDeco NT listOne tsrc rail p).segsAt p
            ((termDeco NT listOne tsrc rail p).raOf p c.2.2)).length - 1 - j))

end Facts

/-! ## The starting node of a vertex -/

section Vertex

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G]
  (leaf : ℕ → G) (Zf : List (ℕ × Bool) × NodeC R → ℕ → ℕ → G)

/-- **The words of an owner carry the letters of the values read off the starting nodes, and its values at their
ends**: one letter per segment, and the owner of every address of the recipe is the vertex. -/
theorem wordVals_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p i).1 = .inr r) :
    WordVals (termDeco NT listOne tsrc rail p) p
      (wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf Zf)
      (ownerVal listOne tsrc rail NT ((termDeco NT listOne tsrc rail p).words p)
        ((termDeco NT listOne tsrc rail p).raOf p) ((termDeco NT listOne tsrc rail p).cutsAt p)
        ((termDeco NT listOne tsrc rail p).segsAt p) p (anchorValue listOne tsrc rail NT p (vertexAt p i) r)
        (vertexAt p i) r)
      (lo leaf (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i))
      (zLoc X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p Zf i) r.addresses := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hvm := vertexAt_mem p hi
  have hone := hB.laws.oneLetter _ hvm r hr
  have hwords : ∀ a ∈ r.addresses, segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.raOf p a)) =
      (Dd.prog p).word (Dd.raOf p a) := wordsOK_atom r (hB.laws.owners _ hvm r hr).1
  refine ⟨fun a ha j hj b => ?_, fun a ha j hj b => ?_⟩
  · obtain ⟨t, ht⟩ := hone a ha _ (List.getElem_mem hj)
    have hw : decoWordAt (Dd.prog p) (Dd.raOf p a) true =
        (Dd.segsAt p (Dd.raOf p a)).map (orientedLetter (Dd.prog p)) := by
      simp only [decoWordAt, ↓reduceIte]
      rw [← hwords a ha, segDecoWord_of_letters (hone a ha)]
    show decoWordAt (Dd.prog p) _ _ =
      [((endLetter Dd p (.own (a, j) b)).1, (endLetter Dd p (.own (a, j) b)).2.1, [])]
    simp only [endLetter, hw]
    rw [decoWordAt_of_letter ht, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    exact singleton_of_decos (orientedLetter_decos _ _)
  · show _ = memberAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf Zf (.own (a, j) b)
    simp only [memberAt, ownerOf_vertex hB.segs.nodup hi hr ha]

/-- **The strips and the transports of an owner have the shapes of the route**: the far word, the source and the dual
of the far word at a strip, its two halves with mirror members; a nonempty target at a transport. -/
theorem tableVals_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p i).1 = .inr r) (leaf' fr' : ℕ → G) :
    TableVals NT (termDeco NT listOne tsrc rail p) transportLabel coreOf p
      ((termDeco NT listOne tsrc rail p).memOf p (vertexAt p i)) leaf' fr' (recipeTriples r) := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hvm := vertexAt_mem p hi
  refine ⟨fun c hc hL hne hsl => ?_, fun c hc _ ht => ?_⟩
  · have hS : stripL c.1 = true := hB.stripKind c.1 hL hne hsl
    obtain ⟨σs, hσ⟩ := hB.laws.strips _ hvm r hr c hc hS
    rw [← hDd] at hσ
    have hlenT : (Dd.segsAt p (Dd.raOf p c.2.2)).length =
        σs.length + (Dd.segsAt p (Dd.raOf p c.2.1)).length + σs.length := by
      rw [hσ]
      simp [dualSegs]
      omega
    have hf : ((Dd.segsAt p (Dd.raOf p c.2.2)).length - (Dd.segsAt p (Dd.raOf p c.2.1)).length) / 2 =
        σs.length := by omega
    refine ⟨by omega, fun k hk => ?_⟩
    rw [hf] at hk ⊢
    have ht := tablesSrc_coupon r (hB.laws.table _ hvm r hr) c hc
    have hj : σs.length - 1 - k < (Dd.segsAt p (Dd.raOf p c.2.2)).length := by omega
    have key := ht hL (σs.length - 1 - k) hj _
      (hB.stripSrc _ hvm r hr c hc hS (σs.length - 1 - k) (by rw [← hDd]; omega)) leaf' fr'
    rw [← hDd] at key
    rw [List.getD_append_right _ _ _ _ (by omega)] at key
    have e : (Dd.segsAt p (Dd.raOf p c.2.1)).length +
        ((Dd.segsAt p (Dd.raOf p c.2.2)).length - 1 - (σs.length - 1 - k)) -
          (Dd.segsAt p (Dd.raOf p c.2.1)).length = σs.length + (Dd.segsAt p (Dd.raOf p c.2.1)).length + k := by
      omega
    rw [e] at key
    exact key.symm
  · obtain ⟨Xs, μ, ν, -, h2⟩ := hB.laws.transports _ hvm r hr c hc ht
    rw [h2]
    exact List.cons_ne_nil _ _

/-- **The starting node of a vertex reads the values read off the starting nodes** (Section 12),
at the frames assigned to it and its variable offset. -/
theorem simAt_vertex
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) :
    SimAt X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p leaf
      (wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf Zf)
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).1
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).2.1
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).2.2.1
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).2.2.2
      (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i)
      (Zf (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i)
        (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i)) := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set w := wOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf Zf with hw
  set Z := Zf (nodeAt X NT T Dd hpos transportLabel coreOf rail p i)
    (varOffset X NT T Dd hpos transportLabel coreOf rail p i) with hZ
  have hF := hB.segs
  have hvm := vertexAt_mem p hi
  have hunit : ∀ q, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1 := fun q =>
    len_portSegs_terminal (NT := NT) (listOne := listOne) (tsrc := tsrc) (rail := rail) (p := p) q
  have hlen : ∀ q ∈ (vertexAt p i).2, (Dd.portSegs p q).length = portLen p q :=
    fun q hq => length_portSegs_terminal' hF (hF.wf.ports _ hvm q hq)
  have hnd : (vertexAt p i).2.Nodup := (List.nodup_flatMap.mp hB.ports).1 _ hvm
  have hports := ports_nodeAt (rail := rail) X T hpos transportLabel coreOf leaf Zf hF hB.opp carries hB.coupons
    hB.once hB.ports hi
  have hn : ∀ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st ∈ (vertexAt p i).2 →
      (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length <
        portLen p (readPort (readEnd (Dd.prog p)) st) :=
    fun st hst _ => readPos_lt_terminal (NT := NT) (rail := rail) hF hst _
  rcases hv : (vertexAt p i).1 with l | r
  · -- a coupon node: no oracle value, no input; its carried positions are those of its runs and its reads
    refine simAt_nodeAt X NT T Dd hpos transportLabel coreOf rail p leaf w Z hlen hunit
      (fun m hm => portVertex_eq hB.ports hi hm) hports ?_ ?_ ?_ ?_
    · intro t ht
      simp [decoInputsOf, hv] at ht
    · exact turns_nodeAt X NT T Dd hpos transportLabel coreOf rail p leaf w Z fun t ht => by
        simp [decoTurnsOf, nodeTurnsOf, hv] at ht
    · exact inputs_nodeAt X NT T Dd hpos transportLabel coreOf rail p leaf w Z fun t ht => by
        simp [decoInputsOf, hv] at ht
    · refine hcar_nodeAt X NT T Dd p leaf w hpos transportLabel coreOf rail Z
        (carried_nodeAt X NT T Dd p leaf w _ _ hunit hlen hnd ?_ hports hn fun r' hr' => by rw [hv] at hr'; cases hr')
      have e : nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p (vertexAt p i) =
          couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) (vertexAt p i).2 := by
        simp only [nodePortsOf, hv]
      rw [e]
      exact couponMembers_eval_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p (vertexAt p i)) (Dd.resetFlags NT p)
        (vertexAt p i).2
        (fun k q j s hk hs hd leaf fr =>
          derivedDeco_couponFresh NT _ p (vertexAt p i) hvm l hv k q j s hk hs hd leaf fr)
        (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) (fun f => Z (f + frameBase NT Dd p i))
  · -- an owner: its recipe reads the values at its words
    set mem := Dd.memOf p (vertexAt p i) with hmem
    set cw := cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p i) with hcw
    set cv := cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p i) with hcv
    set val := ownerVal listOne tsrc rail NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p
      (anchorValue listOne tsrc rail NT p (vertexAt p i) r) (vertexAt p i) r with hval
    have hTy : r.Typed p.1.1 := (hF.words _ hvm r hv).1
    have hlenr : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length :=
      fun a ha => segsLen_terminal hF hvm hv ha
    have hCr : CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv r 0 0 := by
      have e1 : cw = cwAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem r 0 := by
        simp only [hcw, cwDecoOf, hv]
        rfl
      have e2 : cv = cvAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem r 0 := by
        simp only [hcv, cvDecoOf, hv]
        rfl
      rw [e1, e2]
      exact creatorsAt_self _ _ _ _ _ _ r
    have hFl := flowLaws_terminal (rail := rail) hF X carries hB.coupons hvm hv (hB.once _ hvm r hv)
    have hsrc0 : r.srcPos p.1.1 = [] := by
      obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hvm hv
      have h := congrArg List.length hSrc
      rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
      simp only [List.length_map, List.length_nil] at h
      exact List.eq_nil_of_length_eq_zero h
    have hin : FlowIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val r 0 [] :=
      ⟨by simp [hsrc0], fun j hj => by simp [hsrc0] at hj⟩
    have hW := wordVals_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
      leaf Zf hB hi hv
    have hT := tableVals_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hi hv
      (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) (fun f => Z (f + frameBase NT Dd p i))
    refine simAt_nodeAt X NT T Dd hpos transportLabel coreOf rail p leaf w Z hlen hunit
      (fun m hm => portVertex_eq hB.ports hi hm) hports ?_ ?_ ?_ ?_
    · -- the keys of the inputs are word nodes of the expression
      intro t ht
      simp only [decoInputsOf, hv] at ht
      have hk := (passInputs_keys NT _ _ _ _ _ _ transportLabel r 0 0 [] t ht).2
      refine lt_of_lt_of_le hk ?_
      rw [Nat.zero_add]
      refine le_trans (le_of_eq ?_) (wordCount_withReads _ _ _ _ _ _ _)
      simp only [nodeExprC, hv]
      rfl
    · -- the oracle values
      have hA := turnsRead X NT Dd hpos transportLabel coreOf rail p leaf w (vertexAt p i) mem cw cv val
        (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) (fun f => Z (f + frameBase NT Dd p i))
        r.addresses (recipeTriples r) hW hT r 0 0 [] hTy hlenr hCr hFl hin (fun _ h => h) (fun _ h => h)
      have hkeys := passTurns_nodup NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
          (vertexAt p i)) rail r 0 0 []
      refine turns_nodeAt X NT T Dd hpos transportLabel coreOf rail p leaf w Z fun t ht dv => ?_
      have ht' : t ∈ passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
            (vertexAt p i)) rail r 0 0 [] := by
        simpa [decoTurnsOf, nodeTurnsOf, hv] using ht
      rw [read_of_forall₂ Dd p leaf w _ _ hA hkeys t ht' dv]
      simp only [originRead, hv]
    · -- the inputs of the transports
      have hA := inputsRead NT Dd transportLabel p leaf w mem cw cv val
        (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) (fun f => Z (f + frameBase NT Dd p i))
        r.addresses hW r 0 0 [] hTy hlenr hCr hFl hin (fun _ h => h)
      have hkeys := passInputs_nodup NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv transportLabel r
        0 0 []
      refine inputs_nodeAt X NT T Dd hpos transportLabel coreOf rail p leaf w Z fun t ht dv => ?_
      have ht' : t ∈ passInputs NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv transportLabel r 0 0
          [] := by
        simpa [decoInputsOf, hv] using ht
      rw [read_of_forall₂ Dd p leaf w _ _ hA hkeys t ht' dv]
      simp only [inputItems, hv]
    · -- the carried positions
      refine hcar_nodeAt X NT T Dd p leaf w hpos transportLabel coreOf rail Z
        (carried_nodeAt X NT T Dd p leaf w _ _ hunit hlen hnd ?_ hports hn fun r' hr' => ?_)
      · have hth := hB.laws.thread _ hvm r hv
        have e : nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p (vertexAt p i) =
            ownerMembers NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.addrOf p) (Dd.resetFlags NT
                p) r
              (vertexAt p i).2 := by
          simp only [nodePortsOf, hv]
          rfl
        rw [e]
        exact ownerMembers_eval_runsDeco NT _ _ _ _ _ _ _ mem (Dd.resetFlags NT p) r _ (fun leaf fr => hth leaf fr) _ _
      · rw [hv] at hr'
        cases hr'
        exact carriedRead NT Dd p leaf w mem cw cv val _ _ r.addresses hW (cutsAt_lt_terminal hF hvm hv) r 0 0 []
          hTy hlenr hCr hFl hin fun _ h => h

/-- **The starting nodes of a terminal state read one value function** (Lemma 14.34): at every assignment of frames, the
values read off the starting nodes, of every property they have at every assignment. -/
theorem simNodes_initC (Q : (CEnd → CutValG G) → Prop)
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hQ : ∀ Zf, Q (wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf
      Zf)) :
    SimNodes X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p leaf Q
      (initC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) := by
  intro Zf
  refine ⟨_, hQ Zf, fun n hn o hoff => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_initC X NT T _ hpos transportLabel coreOf rail p hn
  have ho : varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i = o := by
    have h := hoff (i, 0) (by simp [offsC, nodeAt, kNodeOf])
    simpa using h
  subst ho
  exact simAt_vertex X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p leaf Zf hB hi

end Vertex

end CutGraph

end SymPlGH.Record.Direct
