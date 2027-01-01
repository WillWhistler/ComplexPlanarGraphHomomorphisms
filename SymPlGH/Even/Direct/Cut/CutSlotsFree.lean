module

public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Cut.CutSlotData

/-!
# The slots of the compact values at the keys without rails

Lemmas 14.22, 14.23 and 14.37. The values of the reads of the cut graph are values of every solution at
ends off the rails (`mem_vals_cutReadsOf`), so when the letters of the program at the ends off the rails are off the
rails, every slot of a segment is off the rails (`offRail_segSlots`). The slots of a value without repeated references
carry its letters (`map_letter_slots`). At a key of the tracking elimination none of whose pieces carries a rail, the
compact value of the positions with sharing from the cut graph has, in any group, the slots of the value of the
instrumented elimination (`compactSlots_railFree`): both agree off the rails (`originSegs_slots`), the compact slots
are all off the rails, and the two have as many letters (`compactLetters_railFree`). So at such a key the merged value
has the slot data of the value of the elimination (`mergedSlotData_railFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Lists filtered to themselves -/

/-- **A list as long as its filter is its filter.** -/
theorem filter_eq_self_of_length {α : Type} (f : α → Bool) {l : List α} (h : (l.filter f).length = l.length) :
    l.filter f = l :=
  List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp h)

/-! ## The letters of the slots -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The slots of a value without repeated references carry its letters.** -/
theorem map_letter_slots {G : Type} [Group G] (lo : Letter → Fin R.letters) (P : DecoProgram) (dv : ℕ → G) :
    ∀ σ : DecoSel R G, NoDupRef σ → (DecoSel.slots P dv σ).map (SlotItem.letter lo) = decoSelLetters lo P σ
  | .lit s, _ => by
      simp only [DecoSel.slots, decoSelLetters, List.map_map]
      rfl
  | .ref j g b, _ => by
      simp only [DecoSel.slots, decoSelLetters, List.map_map]
      rfl
  | .cat x y, h => by
      simp only [DecoSel.slots, decoSelLetters, List.map_append, map_letter_slots lo P dv x h.1,
        map_letter_slots lo P dv y h.2]
  | .dupRef _ _ _ _, h => h.elim

/-- Shifting references keeps a selection free of repeated references. -/
theorem noDupRef_shiftRefs {G : Type} (n : ℕ) : ∀ σ : DecoSel R G, NoDupRef σ → NoDupRef (σ.shiftRefs n)
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨noDupRef_shiftRefs n x h.1, noDupRef_shiftRefs n y h.2⟩
  | .dupRef _ _ _ _, h => h.elim

/-- Joined selections free of repeated references are free of them. -/
theorem noDupRef_joinSels {G : Type} : ∀ l : List (DecoSel R G), (∀ x ∈ l, NoDupRef x) → NoDupRef (joinSels l)
  | [], _ => trivial
  | [x], h => h x List.mem_cons_self
  | x :: y :: rest, h => ⟨h x List.mem_cons_self,
      noDupRef_joinSels (y :: rest) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- **The compact values of the positions with sharing from the cut graph repeat no reference.** -/
theorem noDupRef_compactTurns (c : CutReads R) (n off : ℕ) :
    NoDupRef (((compactTurns c.build n).lookup off).getD (.lit [])) := by
  rw [lookup_compactTurns, lookup_build_turns]
  cases c.keys.lookup off with
  | none => trivial
  | some segs =>
      refine noDupRef_shiftRefs _ _ (noDupRef_joinSels _ fun x hx => ?_)
      obtain ⟨sg, -, rfl⟩ := List.mem_map.mp hx
      cases sg <;> trivial

/-- **The slots of a segment are off the rails** when the values are. -/
theorem offRail_segSlots {rail : Letter → Bool} (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G]
    (leaf : ℕ → G) {vals : List (CutValG G)} (hv : ∀ x ∈ vals, rail x.1 = false) (sg : ReadSeg R) :
    ∀ s ∈ segSlots leaf vals sg, offRail rail s = true := by
  intro s hs
  cases sg with
  | lit t =>
      simp only [segSlots, List.mem_singleton] at hs
      subst hs
      rfl
  | run st len rev dual g =>
      have hmem : s ∈ ((vals.drop st).take len).map fun v =>
          valSlot (R := R) (g.eval leaf (fun _ => 1)) (if dual then dualV v else v) := by
        simp only [segSlots] at hs
        cases rev
        · simpa using hs
        · simpa using hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
      rw [offRail_valSlot hdual, hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]
      rfl

end Letters

/-! ## The values of the reads -/

section Vals

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState} {TP : TablePieces listOne tsrc}

/-- **The values of the reads of the cut graph are values of every solution at ends off the rails**, at a leaf
assignment in any group. -/
theorem mem_vals_cutReadsOf
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT Dd rail listOne tsrc p ss) (hrd : ReadsList NT Dd p rd)
    (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G} (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    ∀ x ∈ (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).vals leaf,
      ∃ e ∈ endsOf rail p, x = v e := by
  set S := cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hS
  have hR := realizes_cutSystemOf (TP := TP) hseg hss hrd hC hE hF hRl hpr
  have hvalsEq : (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).vals leaf =
      opVals S leaf :=
    valueWordF_word hR.wf (CutCode.eval leaf) unitVal
  have hw : opVals S leaf = doubled rail S p (cutCoord rail p) v :=
    valueWord_eq_of_solves hR.wf (CutCode.eval leaf) (fun _ => ((0, false), (0, 0), 1))
      (constMet_of_realizes hC hE hR leaf) (length_doubled v) (solves_doubled hE hR hv)
  intro x hx
  rw [hvalsEq, hw, doubled, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨e, he, u, hu⟩ := hR.onto i i.isLt
  refine ⟨e, he, ?_⟩
  show v (endAt rail p (cutCoord rail p) i) = v e
  rw [← hu, endAt_coord hR he u]

end Vals

/-! ## The compact slots at a key without rails -/

section KeyRoute

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **At a key whose pieces carry no rail the compact value of the positions with sharing has the slots of the value
of the instrumented elimination** (Lemmas 14.22, 14.23 and 14.37), at every leaf assignment in any
group, over the program
with the standalone nodes after it, its members read at the shared group words: the letters of the program at the ends
off the rails being off the rails. -/
theorem compactSlots_railFree
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {off : ℕ} {σ : DecoSel R AccTerm}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hrf : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).any
        (pieceHasRail (compactProg
          (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
            rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false)
    {G : Type} [Group G] (leaf : ℕ → G) (dv : ℕ → G) :
    DecoSel.slots (compactProg
        (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
          rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).members.1 leaf)
        ((((compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length).lookup off).getD (.lit [])).map
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).members.1 leaf)) =
      DecoSel.slots ((termDeco NT listOne tsrc rail p).prog p) dv (σ.map (AccTerm.eval leaf (fun _ => 1))) := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  have hroot : c.root < c.wp.length := root_cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP
  obtain ⟨o, ho⟩ := exists_lookup_of_keys _ _ hkeys.symm off σ hσ
  have hletters := compactLetters_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
    tsrc rail p hB hC hF hRl hpr hseg hstart hkeys c rfl hroot
    (vals_cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP hseg hss hrd hC hE hF hRl hpr
      (fun _ => 1)) X.letterOf hσ hrf
  obtain ⟨v, hv, hvals, -⟩ := vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hF hRl hpr leaf (hC.sol leaf)
  have hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1 :=
    letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      (fun e he => by
        obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
        exact ⟨s, hs, hst, hl⟩) hv
  have hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true := fun e he hne => by
    rw [hlet e he]
    exact hstart e he hne
  have hvoff : ∀ x ∈ c.vals leaf, rail x.1 = false := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_vals_cutReadsOf (TP := TP) hseg hss hrd hC hE hF hRl hpr hv x hx
    rw [hlet e (mem_endsOf_all he)]
    exact hoff e he
  have hkr : keyRead X NT T Dd hpos transportLabel coreOf rail p off =
      originRead X NT Dd hpos transportLabel coreOf rail p o := by
    simp only [keyRead, ho, Option.map_some, Option.getD_some]
  have hmemk : (off, originSegs X NT Dd hpos transportLabel coreOf rail p o) ∈ c.keys :=
    List.mem_map.mpr ⟨(off, o), mem_of_lookup _ off o ho, rfl⟩
  have hsegs : ∀ sg ∈ originSegs X NT Dd hpos transportLabel coreOf rail p o, sg ∈ c.segs := fun sg hsg =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hmemk, hsg⟩)
  have hturn : c.build.turns.lookup off =
      some (joinSels ((originSegs X NT Dd hpos transportLabel coreOf rail p o).map c.segSel)) := by
    rw [lookup_build_turns]
    have e2 : c.keys.lookup off = some (originSegs X NT Dd hpos transportLabel coreOf rail p o) :=
      (lookup_map_snd (originSegs X NT Dd hpos transportLabel coreOf rail p) off _).trans (by rw [ho]; rfl)
    rw [e2]
    rfl
  have hQ : DecoSel.slots (compactProg c.build (Dd.prog p)) (groupWordValue c.members.1 leaf)
      ((((compactTurns c.build (Dd.prog p).length).lookup off).getD (.lit [])).map
        (groupWordValue c.members.1 leaf)) =
      (originSegs X NT Dd hpos transportLabel coreOf rail p o).flatMap (segSlots leaf (c.vals leaf)) := by
    rw [lookup_compactTurns, hturn, Option.map_some, Option.getD_some, DecoSel.map_shiftRefs, compactProg,
      slots_append_shiftRefs]
    exact c.slots_joinSels_segSel hroot hsegs leaf
  have hW := hC.keySlots leaf v hv off σ hσ dv
  rw [hkr] at hW
  have hends : ∀ e d g, ReadItem.letter e d g ∈ originRead X NT Dd hpos transportLabel coreOf rail p o →
      e ∈ endsOf (fun _ => false) p := fun e d g he =>
    hC.reads.1 off e d g (by rw [hkr]; exact List.mem_append_left _ he)
  have hfilt := originSegs_slots (X := X) (NT := NT) (Dd := Dd) (hpos := hpos) (transportLabel := transportLabel)
    (coreOf := coreOf) (leaf := leaf) (v := v) (vals := c.vals leaf) hF hRl hpr hseg hrailv hvals o hends
  have hall : ((originSegs X NT Dd hpos transportLabel coreOf rail p o).flatMap
      (segSlots leaf (c.vals leaf))).filter (offRail rail) =
      (originSegs X NT Dd hpos transportLabel coreOf rail p o).flatMap (segSlots leaf (c.vals leaf)) := by
    refine List.filter_eq_self.mpr fun s hs => ?_
    obtain ⟨sg, -, hs'⟩ := List.mem_flatMap.mp hs
    exact offRail_segSlots hRl.dual leaf hvoff sg s hs'
  have hndQ : NoDupRef ((((compactTurns c.build (Dd.prog p).length).lookup off).getD (.lit [])).map
      (groupWordValue c.members.1 leaf)) :=
    (noDupRef_map_iff _ _).mpr (noDupRef_compactTurns c _ off)
  have hndW : NoDupRef (σ.map (AccTerm.eval leaf (fun _ => 1))) :=
    (noDupRef_map_iff _ σ).mpr (noDupRef_decoFinalW X NT T Dd hpos transportLabel coreOf rail hσ)
  have hlen : (DecoSel.slots (compactProg c.build (Dd.prog p)) (groupWordValue c.members.1 leaf)
      ((((compactTurns c.build (Dd.prog p).length).lookup off).getD (.lit [])).map
        (groupWordValue c.members.1 leaf))).length =
      (DecoSel.slots (Dd.prog p) dv (σ.map (AccTerm.eval leaf (fun _ => 1)))).length := by
    have e1 := congrArg List.length (map_letter_slots X.letterOf (compactProg c.build (Dd.prog p))
      (groupWordValue c.members.1 leaf) _ hndQ)
    have e2 := congrArg List.length (map_letter_slots X.letterOf (Dd.prog p) dv _ hndW)
    rw [List.length_map] at e1 e2
    rw [e1, e2, decoSelLetters_map, decoSelLetters_map, hletters]
  rw [hQ] at hlen ⊢
  rw [hW] at hlen ⊢
  rw [hall] at hfilt
  rw [← hfilt]
  exact filter_eq_self_of_length _ (by rw [hfilt]; exact hlen)

variable {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] {TL : LiftedLetters RT R.letters H}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R.readerCount a}
  {τ' : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act R.readerCount hreaders τ')

omit [Fintype H] in
include T in
/-- **At a key whose pieces carry no rail the merged value has the slot data of the value of the instrumented
elimination** (Lemmas 14.22, 14.23 and 14.37) at the typed datum, its members read at the shared group words at a leaf
assignment in `RT.Perms ⋊ H`. -/
theorem mergedSlotData_railFree
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origT : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horig : origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hrf : (origT off).any (pieceHasRail (compactProg
          (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
            rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf)
        (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
          p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
            rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).members.1 leaf) rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off) =
      slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p)
        (σ.map (AccTerm.eval leaf (fun _ => 1))) := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  have hrf' : ∀ q ∈ origT off, pieceHasRail (compactProg c.build (Dd.prog p)) rail q = false := fun q hq => by
    have h := List.any_eq_false.mp hrf q hq
    simpa using h
  have hslots := compactSlots_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc
    rail p hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd hσ (by rw [← horig]; exact hrf) leaf
    (groupWordValue c.members.1 leaf)
  rw [mergedOracle, mergeKey_of_railFree _ _ rail _ _ hrf',
    slotDataM_eq_slots hτ _ _ _ ((noDupRef_map_iff _ _).mpr (noDupRef_compactTurns c _ off)),
    slotDataM_eq_slots hτ _ _ _ ((noDupRef_map_iff _ σ).mpr
      (noDupRef_decoFinalW X NT T Dd hpos transportLabel coreOf rail hσ)), hslots]

end KeyRoute

end CutGraph

end SymPlGH.Record.Direct
