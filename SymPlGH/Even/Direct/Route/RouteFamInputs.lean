module

public import SymPlGH.Even.Direct.Cut.CutInputPuts
public import SymPlGH.Even.Direct.Cut.CutRailKeys
public import SymPlGH.Even.Direct.Route.RouteElimNodes
public import SymPlGH.Even.Direct.Route.RouteFamSlots
public import SymPlGH.Even.Direct.Elim.ElimValueTyped
public import SymPlGH.Even.Direct.MarksTrack
public import SymPlGH.Even.Direct.TypingMarksTables
public import SymPlGH.Even.Direct.Replay.ReplayLiveLift
public import SymPlGH.Even.Direct.Elim.ElimValueDeco

/-!
# The merged inputs of the route at the data of a state

Lemma 14.34 (one start of a strand is chosen and its slot transported), Lemma 14.37, read on sorts at the typed
datum (Lemma 14.24).

The walk of the route reads the merged inputs over the compressed program with the pieces, at the input lifts of the
expression of an entry, the starts read by the start readers of the typing starts. These are the objects of the
elimination of the respelled state moved by the address map:

* a merged value of rail-free pieces is its compact value, whose references lie past the program, so the lifts it uses
  do not depend on the program (`usedLifts_placed`, `usedLifts_mergeKey_moved`); the input of a read item carries no
  rail (`inputPieces_railFree_of_read`), so every solution of the cut graph puts the read letters of the inputs at the
  lifts the moved merged inputs use (`inputPuts_terminal_moved`);
* the offsets of the variables, the twists of the occurrence leaves and the input lifts are those of the compiled
  expression when its ports move to ports carrying the same words (`routeStart_mapAddr`, `occLifts_outPC_mapAddr`,
  `CutGraph.inLiftsC_mapAddr`), the typing starts are the starts of the decorated replay (`routeFamMarks_decoFinal`)
  and its compiled expression is the compiled respelled state (`routeDecoFinal_expr`), so the start readers, the leaf
  twists and the input lifts of the walk are those of the elimination (`routeFam_start`, `routeFam_leafTw`,
  `routeFam_inLifts`);
* so the data of the merged inputs of the walk off the summed letters are typed (`routeFam_hputI`, the hypothesis
  `hputI` of `routeTypedMerged_build` at the route).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The offsets, leaves and starts of an expression with its ports moved -/

section Moved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the right lifts of the occurrences.** -/
alias occLifts_outPC_mapAddr := SymPlGH.Record.Direct.occLifts_mapAddr

/-- **The twist of the leaf of a variable at the lifts is its twist at the twists of the occurrences** from the root
lift `1`. -/
theorem liftLeafTwist_eq_leafTwAt (c : CExpr R₀.signature) (j : ℕ) :
    liftLeafTwist T (EvenProg.outPC T X ws) c j = leafTwAt T X ws c 1 j := by
  unfold liftLeafTwist leafTwAt
  rw [List.getD_eq_getElem?_getD]
  cases (CExpr.occLifts (EvenProg.outPC T X ws) 1 c)[j]? with
  | none => rfl
  | some o => rcases o with _ | ⟨k, ρ⟩ <;> rfl

end Moved

namespace CutGraph

/-! ## The lifts used by a merged value of moved rail-free pieces -/

section Used

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)

/-- **A term placed after a program uses the lifts it used over its own program.** -/
theorem usedLifts_placed {M : Type} (P Q : DecoProgram) :
    ∀ (σ : DecoSel R₀ M) (ls : List H),
      usedLifts T lo (P ++ Q.shiftRefs P.length) (σ.shiftRefs P.length) ls = usedLifts T lo Q σ ls
  | .lit _, _ => rfl
  | .ref j _ b, ls => by
      simp only [DecoSel.shiftRefs, usedLifts, refLiftL, decoWordAt_append_shiftRefs]
  | .cat x y, ls => by
      simp only [DecoSel.shiftRefs, usedLifts, usedLifts_placed P Q x, decoSelLetters_placed,
        usedLifts_placed P Q y]
  | .dupRef _ _ _ _, _ => rfl

/-- **A merged value of rail-free pieces moved to a program with the same words uses the lifts it used**: it is the
compact value, whose references lie past the program. -/
theorem usedLifts_mergeKey_moved (S : SharedPositions R₀) (P₀ Pc : DecoProgram) (ψ : ℕ → ℕ) {G : Type} [Group G]
    (dv : ℕ → G) (rail : Letter → Bool) (tbl : List (ℕ × DecoSel R₀ ℕ)) (off : ℕ) {pieces : List (KeyPiece R₀)}
    (hmv : MovedFits P₀ Pc ψ pieces) (hfree : pieces.any (pieceHasRail (compactProg S P₀) rail) = false)
    (ls : List H) :
    usedLifts T lo (compactProg S Pc)
        (mergeKey (compactProg S Pc) dv rail (compactAt tbl Pc.length off) (pieces.map (movePiece ψ))) ls =
      usedLifts T lo (compactProg S P₀) (mergeKey (compactProg S P₀) dv rail (compactAt tbl P₀.length off) pieces)
        ls := by
  have hany : (pieces.map (movePiece ψ)).any (pieceHasRail (compactProg S Pc) rail) = false := by
    rw [List.any_map]
    exact (any_congr_mem fun q hq => pieceHasRail_moved S P₀ Pc ψ rail hmv q hq).trans hfree
  unfold mergeKey
  rw [hany, hfree]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [usedLifts_map, usedLifts_map]
  unfold compactAt
  cases tbl.lookup off with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, compactProg]
      rw [usedLifts_placed, usedLifts_placed]

end Used

/-! ## The read letters of the moved inputs -/

section Puts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)
  {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

set_option quotPrecheck false in
local notation "WS" => compressWords (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p

include carries tableSrc stripL chartL in
/-- **The input of a key reading an item carries no rail** (Lemma 14.37): the item is a letter of the source
word of a transport of an owner (`inputRead_item_key`, `passInputReads_key`), whose piece is the whole source word
(`inputPieces_railFree`), when the sources of the transports carry no rail. -/
theorem inputPieces_railFree_of_read
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hsrc : ∀ v r, (vertexAt p v).1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
      ∀ j < (p.1.1.word c.2.1).length, rail (Expr.letterOf p.1.1 (c.2.1, j)) = false)
    (S : SharedPositions R) {off k : ℕ} {e : CEnd} {d : Bool} {g : AccTerm}
    (hk : (inputRead X NT T DT hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g)) :
    ((((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (inputPieces NT DT transportLabel p)).getD []).any (pieceHasRail (compactProg S ((DT).prog p)) rail) = false := by
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  obtain ⟨v, r, k', items, hko, hvr, hl, -⟩ := inputRead_item_key X NT T DT hpos transportLabel coreOf rail p hk
  have hv := lt_of_vertexAt_inr hvr
  have hndr := addresses_nodup_of_owner hPF hv hvr
  obtain ⟨c, hc, -, hct, -, -, -, hpcm⟩ :=
    passInputReads_key NT DT transportLabel p rail v r r hndr 0 (mem_of_lookup_eq hl)
  have hca := recipeTriples_addresses r c hc
  have hndS : ((passInputSegs NT DT transportLabel rail p v r r 0).map Prod.fst).Nodup := by
    rw [← keys_passInputs NT DT transportLabel rail p (fun _ => []) (fun _ => []) v r r 0 0 []]
    exact passInputs_nodup NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) ((DT).segsAt p) (fun _ => []) (fun _ => [])
      transportLabel r 0 0 []
  exact inputPieces_railFree X NT T hpos transportLabel coreOf listOne tsrc rail p S hko hvr hca.1
    (lookup_of_mem_nodup (passInputPieces_nodup NT DT transportLabel rail p hndS) hpcm) (hsrc v r hvr c hc hct)

include carries tableSrc stripL chartL in
/-- **Every solution of the cut graph puts the read letters of the inputs at the lifts the moved merged inputs use**
(the hypothesis `hputs` of `mergedInputsTyped_moved`): `inputPuts_terminal`, the merged inputs of rail-free pieces
moved to a program with the same words using the lifts they used (`inputPieces_railFree_of_read`,
`usedLifts_mergeKey_moved`). -/
theorem inputPuts_terminal_moved [Fintype H]
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T DT hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT DT rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((DT).segsAt p ((DT).raOf p a)).length = (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT DT rail listOne tsrc p ss) (hrd : ReadsList NT DT p rd)
    (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (WS).word ((DT).progOf p).length = [])
    (hout : ∀ v < p.1.2.2.length, OutOK X WS ((DT).addrOf p) (vertexAt p v).2
      (exprNodeW R (nodeExprReadsC X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT) p (vertexAt p v))))
    (hsrc : ∀ v r, (vertexAt p v).1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
      ∀ j < (p.1.1.word c.2.1).length, rail (Expr.letterOf p.1.1 (c.2.1, j)) = false)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hrailSort : ∀ (m u : H) (y : Letter), rail y = true →
      RT.letterSort (TL.lo u (X.letterOf y)) = RT.letterSort (TL.lo m (X.letterOf y)) ∧
        RT.letterSort (TL.lo u (X.letterOf (dualLetter y))) = RT.letterSort (TL.lo m (X.letterOf y)))
    (hS : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      OwnerWalkShape TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) ((DT).prog p) ((DT).segsAt p) ((DT).addrOf p)
        ((DT).segsAt p) p.1.1 listOne tsrc rail r (vertexAt p v).2)
    (hok : ∀ v < p.1.2.2.length, KtExprOK R TL X WS ((DT).addrOf p) (vertexAt p v).2 (vertexExpr X NT T DT p v))
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt WS (portAt ((DT).addrOf p) (portOf p v k))).length = portLen p (portOf p v k))
    (st : ℕ × ℕ → H × Fin R.letters) (tw : ℕ → H)
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DT).prog p) j b, rail u.1 = true → ∀ m w : H,
      RT.letterSort (TL.lo w (st u.2.1).2) = RT.letterSort (TL.lo m (X.letterOf u.1)))
    (hcoup : ∀ v < p.1.2.2.length, (∃ l, (vertexAt p v).1 = .inl l) → ∀ k < (vertexAt p v).2.length,
      ∀ i < portLen p (portOf p v k), CutStart NT DT rail listOne tsrc p (.term v k i) →
        SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
          (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k)) i 1)
    (hown : ∀ x b v r, ownerOf p x.1 = some (v, r) → x ∈ Expr.positions p.1.1 r →
      rail (endLetter DT p (.own x b)).1 = false → CutStart NT DT rail listOne tsrc p (.own x b) →
        EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
          (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b))
    {G : Type} [Group G] (pv : ℕ → G) {Pc : DecoProgram} {ψ : ℕ → ℕ} (origI : ℕ → List (KeyPiece R))
    (horigI : ∀ off, origI off = ((((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (inputPieces NT DT transportLabel p)).getD []).map (movePiece ψ))
    (hmvI : ∀ off, MovedFits ((DT).prog p) Pc ψ ((((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup
      off).map (inputPieces NT DT transportLabel p)).getD []))
    (ls : ℕ → List H)
    (hlsW : ∀ off, ls off = (inLiftsC (inPC TL X WS) (outPC TL X WS) 1
      (finalKt X NT T DT hpos transportLabel coreOf rail p).1).getD off [])
    (q : Fin RT.letters → Bool) (leafH : ℕ → H)
    (hleafH : leafH = leafTwAt TL X WS (finalKt X NT T DT hpos transportLabel coreOf rail p).1 1) :
    ∀ off σ, (inputsOf X NT T DT hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ v : CEnd → CutValG H, PathSol X NT T DT hpos transportLabel coreOf rail listOne tsrc p leafH v →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T DT hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g) →
        q (TL.lo ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel
          coreOf rail listOne tsrc p TP ss rd).build Pc) pv rail (compactInputs (cutReadsOf X NT T DT hpos
          transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origI off) (ls off)).getD k 1)
          (X.letterOf (if d then dualLetter (v e).1 else (v e).1))) = false →
        PutsAtLift TL X.letterOf st (if d then dualLetter (v e).1 else (v e).1) (v e).2.1
          (g.eval leafH (fun _ => 1) * (v e).2.2)
          ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p
            TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf
            rail listOne tsrc p TP ss rd).build Pc) pv rail (compactInputs (cutReadsOf X NT T DT hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origI off) (ls off)).getD
            k 1) := by
  intro off σ hσ v hv k e d g hk
  have hfree := inputPieces_railFree_of_read X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
    tsrc rail p hB hsrc (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build hk
  have hu : usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p
      TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne
      tsrc p TP ss rd).build Pc) pv rail (compactInputs (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne
      tsrc p TP ss rd).build Pc.length) origI off) (ls off) =
      usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build ((DT).prog p)) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((DT).prog p)) pv rail (compactInputs (cutReadsOf X NT T DT hpos transportLabel
        coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p).length)
        (fun off => (((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off).map
          (inputPieces NT DT transportLabel p)).getD []) off) (ls off) := by
    rw [mergedOracle, mergedOracle, horigI, compactInputs_getD, compactInputs_getD]
    exact usedLifts_mergeKey_moved TL X.letterOf _ _ _ ψ pv rail _ off (hmvI off) hfree (ls off)
  rw [hu]
  exact inputPuts_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p TL
    hB hC hE hF hRl hpr hseg TP hss hrd hT hP empty hout hsrc hsortR hlo hdual hsd hmate hrailSort hS hok hlenW st tw
    hrailSt hcoup hown pv _ (fun _ => rfl) ls hlsW q leafH hleafH off σ hσ v hv k e d g hk

end Puts

/-! ## The stretches of the inputs -/

section InputStretches

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (transportLabel : ℕ) (p : MacroState)

/-- **Every piece of the inputs of an owner recipe is the whole source word of a transport of the recipe.** -/
theorem passInputPieces_stretch : ∀ (r : Recipe) (offW : ℕ),
    ∀ x ∈ passInputPieces (R := R) NT Dd transportLabel p r offW, ∃ c ∈ recipeTriples r,
      x.2 = .inr (Dd.raOf p c.2.1, true, 0, (Dd.segsAt p (Dd.raOf p c.2.1)).length, true)
  | .coupon l s t, offW => by
      intro x hx
      simp only [passInputPieces] at hx
      split_ifs at hx
      · rw [List.mem_singleton.mp hx]
        exact ⟨(l, s, t), by simp [recipeTriples], rfl⟩
      · exact absurd hx List.not_mem_nil
  | .identity _, _ => fun _ h => absurd h List.not_mem_nil
  | .cup _, _ => fun _ h => absurd h List.not_mem_nil
  | .cap _, _ => fun _ h => absurd h List.not_mem_nil
  | .comp f g, offW => by
      intro x hx
      simp only [passInputPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨c, hc, h⟩ := passInputPieces_stretch f _ x hx
        exact ⟨c, List.mem_append_left _ hc, h⟩
      · obtain ⟨c, hc, h⟩ := passInputPieces_stretch g _ x hx
        exact ⟨c, List.mem_append_right _ hc, h⟩
  | .tensor f g, offW => by
      intro x hx
      simp only [passInputPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨c, hc, h⟩ := passInputPieces_stretch f _ x hx
        exact ⟨c, List.mem_append_left _ hc, h⟩
      · obtain ⟨c, hc, h⟩ := passInputPieces_stretch g _ x hx
        exact ⟨c, List.mem_append_right _ hc, h⟩

/-- **The stretch of an input is the whole source word of a transport of an owner.** -/
theorem inputPieces_stretch (o : KeyOrigin) {w : ℕ} {b : Bool} {s e : ℕ} {x : Option ℕ}
    (h : (.inr (w, b, s, e, x) : KeyPiece R) ∈ inputPieces NT Dd transportLabel p o) :
    ∃ v r, (vertexAt p v).1 = .inr r ∧ ∃ c ∈ recipeTriples r, w = Dd.raOf p c.2.1 ∧ b = true ∧ s = 0 ∧
      e = (Dd.segsAt p (Dd.raOf p c.2.1)).length := by
  cases o with
  | word v k =>
      rcases hv : (vertexAt p v).1 with l | r
      · simp [inputPieces, hv] at h
      · simp only [inputPieces, hv] at h
        rcases hl : (passInputPieces (R := R) NT Dd transportLabel p r 0).lookup k with _ | y
        · simp [hl, numberPieces] at h
        · obtain ⟨c, hc, hy⟩ := passInputPieces_stretch NT Dd transportLabel p r 0 (k, y) (mem_of_lookup _ _ _ hl)
          simp only at hy
          subst hy
          simp only [hl, Option.toList, numberPieces, List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
          exact ⟨v, r, hv, c, hc, rfl, rfl, rfl, rfl⟩
  | rotCup _ _ => simp [inputPieces] at h
  | rotCap _ _ => simp [inputPieces] at h
  | ribCap _ _ _ _ => simp [inputPieces] at h

end InputStretches

end CutGraph

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "FK[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

set_option quotPrecheck false in
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1

set_option quotPrecheck false in
local notation "IP[" p "]" =>
  inputPieces (R := routeRd X) (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel
    (respellState p)

/-- **The inputs of the route moved by the address map with the pieces**: at every key of the tracking elimination,
the pieces of the input of its origin moved to the compressed program. -/
abbrev routeMovedInputs (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (S : KeySLP) (off : ℕ) :
    List (KeyPiece (routeRd X)) :=
  ((((FK[p, hpos]).2.2.1.lookup off).map IP[p]).getD []).map (movePiece (phiOf PHI[p, S]))

/-- **The pieces of every input of the route move to nodes of the compressed program with their words and fit in
them** (Lemma 14.34): the stretch of an input is the whole source word of a transport, a recipe word, which the address
map with the pieces carries to a node of the compressed program with the same decorated word
(`routePhiOfW_origins`). -/
theorem routeInput_movedFits {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (o : KeyOrigin) :
    MovedFits ((routeDeco X p).prog (respellState p)) PCW[p, S] (phiOf PHI[p, S]) (IP[p] o) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  intro w b s e x h
  have hl := routePhiOfW_origins X hT hprobes typed hlabels hLC hS [(0, IP[p] o)]
    (fun off w' b' s' e' y hm => by
      obtain ⟨t, ht, hmt⟩ := mem_of_mem_lookup_getD hm
      rw [List.mem_singleton] at ht
      subst ht
      obtain ⟨_, _, _, c, _, rfl, -⟩ := inputPieces_stretch _ _ _ _ o hmt
      exact Or.inr ⟨c.2.1, rfl⟩) 0 w b s e x (by simpa [List.lookup] using h)
  obtain ⟨v, r, hvr, c, hc, rfl, rfl, rfl, rfl⟩ := inputPieces_stretch _ _ _ _ o h
  refine ⟨hl.1, hl.2, le_of_eq ?_⟩
  exact (length_decoWordAt_owner (routeEx X) (routeTableSide X).NT _ _ (routeStripL X) TLab CO (routeChartL TT) LO TS
    (routeRail X) (respellState p) hB (lt_of_vertexAt_inr hvr) hvr (recipeTriples_addresses r c hc).1).symm

/-- **The pieces at every input key of the route move to the compressed program with their words.** -/
theorem routeInputs_movedFits {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (off : ℕ) :
    MovedFits ((routeDeco X p).prog (respellState p)) PCW[p, S] (phiOf PHI[p, S])
      ((((FK[p, hpos]).2.2.1.lookup off).map IP[p]).getD []) := by
  cases ((FK[p, hpos]).2.2.1.lookup off) with
  | none =>
      intro w b s e x h
      simp at h
  | some o => exact routeInput_movedFits X hT hprobes typed hlabels hLC hS o

/-- **The moved inputs of the route are pure** over the compact program of any positions with sharing after the
compressed program (`routeMovedInputs_pure`). -/
theorem routeMovedInputs_pieces_pure {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∀ off, ∀ q ∈ routeMovedInputs X p hpos S off, PiecePure (compactProg Sh PCW[p, S]) (routeRail X) q := by
  intro off q hq
  rcases hl : (FK[p, hpos]).2.2.1.lookup off with _ | o
  · simp [routeMovedInputs, hl] at hq
  · simp only [routeMovedInputs, hl, Option.map_some, Option.getD_some] at hq
    exact routeMovedInputs_pure X hT hprobes typed hlabels hcaps hcups hpos Sh PCW[p, S] (phiOf PHI[p, S])
      (movePiece (phiOf PHI[p, S])) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (origs := [(0, IP[p] o)])
      (fun y hy => ⟨o, by rw [List.mem_singleton.mp hy]⟩)
      (fun y hy w b s e i hm => by
        rw [List.mem_singleton.mp hy] at hm
        have h := routeInput_movedFits X hT hprobes typed hlabels hLC hS o w b s e i hm
        exact ⟨h.1, h.2.1⟩) (0, (IP[p] o).map (movePiece (phiOf PHI[p, S]))) (List.mem_singleton_self _) q hq

/-- **The typing starts of the walk of the route are the starts of the compiled state of the decorated replay**: both
are the starts of the vertices at the variable offsets of the tracking elimination (`finalM_marks_finalKt`), which do
not read the data of the nodes. -/
theorem routeFamMarks_decoFinal (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    routeFamMarks X p = (routeDecoFinal X hpos p).2.1 := by
  have hturn : ∀ v ∈ (respellState p).1.2.2, (routeDecoNodeMarks X p (respellState p) v).2 = [] :=
    fun v _ => decoTypingNodeMarks_turns _ _ _ _ v
  exact (finalM_marks_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (routeDecoNodeMarks X p) (respellState p) hturn).trans
    (finalM_marks_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt TLab CO
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
      (nodeCarriedOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT)) (routeDecoNodeMarks X p) (respellState p) hturn).symm

/-- **The compiled state of the decorated replay of the route has the compiled expression of the respelled state**
(`closeNodesM_fst`, `eliminateM_map`, `decoNodesM_map`, `finalW_fst`). -/
theorem routeDecoFinal_expr (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (routeDecoFinal X hpos p).1.1 = routeDecoExpr X p := by
  unfold routeDecoFinal decoNodesFinal
  rw [closeNodesM_fst, eliminateM_map, decoNodesM_map (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos]
  exact finalW_fst (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
    (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf
    (routeDeco X p).entOf _ _ _ (respellState p)

/-- **The start readers of the walk of the route are those of the compiled state of the decorated replay**
(Lemmas 14.34 and 14.37): its typing starts are the starts of the compiled state (`routeFamMarks_decoFinal`),
and the offsets of its variables are those of the compiled respelled state, its ports moved to ports carrying the same
words (`routeStart_mapAddr`, `routeDecoFinal_expr`). -/
theorem routeFam_start (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (tab : List (ℕ × ℕ))
    {ws : WordProgram} (hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p) ws fun q => (phiOf tab q.1, q.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters) :
    routeStart TL (routeEx X) ws (routeExpr WF[p, hpos] tab) (routeFamMarks X p, []) a₀ =
      routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀ := by
  rw [routeExpr_decoFinalW X p hpos tab, routeStart_mapAddr TL (routeEx X) _ hc, ← routeDecoFinal_expr X p hpos]
  exact routeStart_marks_fst TL (routeEx X) _ (routeFamMarks_decoFinal X p hpos) a₀

/-- **The twists of the leaves of the walk of the route are those of the tracking elimination** at the twists of the
occurrences from the root lift Lemma 14.24: the expression of the walk is the compiled respelled state with its ports
moved to ports carrying the same words (`occLifts_outPC_mapAddr`), the final expression of the tracking elimination
(`finalExpr_route`). -/
theorem routeFam_leafTw {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (tab : List (ℕ × ℕ)) {ws : WordProgram}
    (hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p) ws fun q => (phiOf tab q.1, q.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (y : List (Fin d)) :
    (fun j => (liftLeaf TL code (EvenProg.outPC TL (routeEx X) ws) (routeExpr WF[p, hpos] tab) y j).2) =
      leafTwAt TL (routeEx X) (routeDecoWords X p) (FK[p, hpos]).1 1 := by
  funext j
  rw [liftLeaf_snd, liftLeafTwist_eq_leafTwAt]
  unfold leafTwAt
  rw [routeExpr_decoFinalW X p hpos tab, occLifts_outPC_mapAddr TL (routeEx X) 1 _ hc,
    ← finalExpr_route X hT hprobes typed hlabels hLC hpos, decoFinalW_fst_route X p hpos]

/-- **The input lifts of the walk of the route are those of the tracking elimination** (`CutGraph.inLiftsC_mapAddr`,
`finalExpr_route`). -/
theorem routeFam_inLifts {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (tab : List (ℕ × ℕ)) {ws : WordProgram}
    (hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p) ws fun q => (phiOf tab q.1, q.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H) :
    inLiftsC (inPC TL (routeEx X) ws) (outPC TL (routeEx X) ws) 1 (routeExpr WF[p, hpos] tab) =
      inLiftsC (inPC TL (routeEx X) (routeDecoWords X p)) (outPC TL (routeEx X) (routeDecoWords X p)) 1
        (FK[p, hpos]).1 := by
  rw [routeExpr_decoFinalW X p hpos tab, CutGraph.inLiftsC_mapAddr TL (routeEx X) 1 _ hc,
    ← finalExpr_route X hT hprobes typed hlabels hLC hpos, decoFinalW_fst_route X p hpos]

/-- **The stretches of the moved inputs of the route lie in the compressed program** (the hypothesis `hwI` of
`routeTypedMerged_build`, at every key). -/
theorem routeFam_hwI {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) :
    ∀ off w b s e x, (.inr (w, b, s, e, x) : KeyPiece (routeRd X)) ∈ routeMovedInputs X p hpos S off →
      w < PCW[p, S].length := by
  intro off w b s e x h
  obtain ⟨q', hq', hmv⟩ := List.mem_map.mp h
  rcases q' with s₀ | ⟨w', b', s', e', x'⟩
  · simp [movePiece] at hmv
  · simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hmv
    obtain ⟨rfl, -⟩ := hmv
    exact (routeInputs_movedFits X hT hprobes typed hlabels hLC hpos hS off w' b' s' e' x' hq').1

set_option quotPrecheck false in
local notation "DD[" p "]" => routeDeco X p

set_option quotPrecheck false in
local notation "RP[" p "]" => respellState p

/-- **The data of the merged inputs of the walk of the route off a set of letters containing the rails are typed**
(Lemma 14.37; the hypothesis `hputI` of `routeTypedMerged_build` at the route):
`mergedInputsTyped_moved` at the inputs moved by the address map with the pieces (`routeInputs_movedFits`,
`routeMovedInputs_pieces_pure`), every solution of the cut graph putting the read letters at the lifts the moved
merged inputs use (`inputPuts_terminal_moved`), the start readers, the leaf twists and the input lifts of the walk being
those of the elimination (`routeFam_start`, `routeFam_leafTw`, `routeFam_inLifts`). The hypotheses `hrailSt`, `hcoup`,
`hown` are those of `inputPuts_terminal` at the start readers of the compiled state of the decorated replay. -/
theorem routeFam_hputI {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p)
      (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])) fun q => (phiOf PHI[p, S] q.1, q.2))
    {RT : RecordDatum (routeLetters X).K} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
    {TL : LiftedLetters RT (routeRd X).letters H} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
    {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((routeEx X).letterOf x))
    (hmate : ∀ x, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin (routeRd X).letters) (u : H),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (q : Fin RT.letters → Bool)
    (hrs : ∀ (m : H) (x : Letter), routeRail X x = true → q (TL.lo m ((routeEx X).letterOf x)) = true)
    (hrailSort : ∀ (m u : H) (y : Letter), routeRail X y = true →
      RT.letterSort (TL.lo u ((routeEx X).letterOf y)) = RT.letterSort (TL.lo m ((routeEx X).letterOf y)) ∧
        RT.letterSort (TL.lo u ((routeEx X).letterOf (dualLetter y))) =
          RT.letterSort (TL.lo m ((routeEx X).letterOf y)))
    (hP : ((RP[p]).1.2.2.flatMap Prod.snd).Nodup)
    (empty : (routeDecoWords X p).word ((DD[p]).progOf (RP[p])).length = [])
    (hout : ∀ v < (RP[p]).1.2.2.length, OutOK (routeEx X) (routeDecoWords X p) ((DD[p]).addrOf (RP[p]))
      (vertexAt (RP[p]) v).2 (exprNodeW (routeRd X) (nodeExprReadsC (routeEx X) (routeTableSide X).NT TT
        (DD[p]).progOf (DD[p]).addrOf (DD[p]).raOf (decoCapOf (routeTableSide X).NT (DD[p])) (RP[p])
        (vertexAt (RP[p]) v))))
    (hsrc : ∀ v r, (vertexAt (RP[p]) v).1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = TLab →
      ∀ j < ((RP[p]).1.1.word c.2.1).length, routeRail X (Expr.letterOf (RP[p]).1.1 (c.2.1, j)) = false)
    (hShape : ∀ v < (RP[p]).1.2.2.length, ∀ r, (vertexAt (RP[p]) v).1 = .inr r →
      OwnerWalkShape TL (routeEx X) ((DD[p]).words (RP[p])) (routeTableSide X).NT ((DD[p]).raOf (RP[p]))
        ((DD[p]).cutsAt (RP[p])) ((DD[p]).prog (RP[p])) ((DD[p]).segsAt (RP[p])) ((DD[p]).addrOf (RP[p]))
        ((DD[p]).segsAt (RP[p])) (RP[p]).1.1 LO TS (routeRail X) r (vertexAt (RP[p]) v).2)
    (hok : ∀ v < (RP[p]).1.2.2.length, KtExprOK (routeRd X) TL (routeEx X) (routeDecoWords X p)
      ((DD[p]).addrOf (RP[p])) (vertexAt (RP[p]) v).2
        (vertexExpr (routeEx X) (routeTableSide X).NT TT (DD[p]) (RP[p]) v))
    (hlenW : ∀ v < (RP[p]).1.2.2.length, ∀ k < (vertexAt (RP[p]) v).2.length,
      (portWordAt (routeDecoWords X p) (portAt ((DD[p]).addrOf (RP[p])) (portOf (RP[p]) v k))).length =
        portLen (RP[p]) (portOf (RP[p]) v k))
    (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DD[p]).prog (RP[p])) j b, routeRail X u.1 = true →
      ∀ m w : H, RT.letterSort (TL.lo w (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
        (routeDecoFinal X hpos p).2 a₀ u.2.1).2) = RT.letterSort (TL.lo m ((routeEx X).letterOf u.1)))
    (hcoup : ∀ v < (RP[p]).1.2.2.length, (∃ l, (vertexAt (RP[p]) v).1 = .inl l) →
      ∀ k < (vertexAt (RP[p]) v).2.length, ∀ i < portLen (RP[p]) (portOf (RP[p]) v k),
        CutStart (routeTableSide X).NT (DD[p]) (routeRail X) LO TS (RP[p]) (.term v k i) →
        SegTyped TL (routeEx X).letterOf (routeStart TL (routeEx X) (routeDecoWords X p)
            (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw ((DD[p]).prog (RP[p]))
          (portSegsW ((DD[p]).segsOf (RP[p])) (portOf (RP[p]) v k))
          (vertexPortLift (routeEx X) (routeTableSide X).NT TT (DD[p]) hpos TLab CO (routeRail X) (RP[p]) TL
            (portOf (RP[p]) v k)) i 1)
    (hown : ∀ x b v r, ownerOf (RP[p]) x.1 = some (v, r) → x ∈ Expr.positions (RP[p]).1.1 r →
      routeRail X (endLetter (DD[p]) (RP[p]) (.own x b)).1 = false →
      CutStart (routeTableSide X).NT (DD[p]) (routeRail X) LO TS (RP[p]) (.own x b) →
        EndTyped TL (routeEx X) ((DD[p]).words (RP[p])) (routeTableSide X).NT ((DD[p]).raOf (RP[p]))
          ((DD[p]).cutsAt (RP[p])) (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
            (routeDecoFinal X hpos p).2 a₀) tw ((DD[p]).prog (RP[p])) ((DD[p]).segsAt (RP[p])) r
          (vertexLift (routeEx X) (routeTableSide X).NT TT (DD[p]) hpos TLab CO (routeRail X) (RP[p]) TL v) 1 (x, b))
    {d : ℕ} (code : RT.Perms ↪ Fin d) (y : List (Fin d)) :
    ∀ off, ∀ dt ∈ selDataM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
        (liftLeaf TL code (EvenProg.outPC TL (routeEx X)
          (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])))
          (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf tl
        (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
        (mergedOracle (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
          (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
            (liftLeaf TL code (EvenProg.outPC TL (routeEx X)
              (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])))
              (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeRail X)
          (compactInputs (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length) (routeMovedInputs X p hpos S) off)
        ((inLiftsC (inPC TL (routeEx X) (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])))
          (outPC TL (routeEx X) (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]))) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []),
      q (dt.letter loT) = false →
        DatumTyped TL (fun y => y.right) (routeStart TL (routeEx X)
          (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])) (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) a₀) loT dt := by
  rw [routeFam_start X p hpos PHI[p, S] hc TL a₀]
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hE := partnersClosed_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hmvI := routeInputs_movedFits X hT hprobes typed hlabels hLC hpos hS
  have hputs := inputPuts_terminal_moved (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) TL hB hC hE hSF.ports hSF.rails (portsOff_route X hT') hseg TP
    hss hrd hT' hP empty hout hsrc hsortR hlo hdual hsd hmate hrailSort hShape hok hlenW _ tw hrailSt hcoup hown
    (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 fun j =>
      (⟨(liftLeaf TL code (EvenProg.outPC TL (routeEx X)
          (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])))
          (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
        (liftLeaf TL code (EvenProg.outPC TL (routeEx X)
          (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])))
          (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H))
    (routeMovedInputs X p hpos S) (fun _ => rfl) hmvI
    (fun off => (inLiftsC (inPC TL (routeEx X) (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build
      PCW[p, S]))) (outPC TL (routeEx X) (eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])))
      1 (routeExpr WF[p, hpos] PHI[p, S])).getD off [])
    (fun off => by rw [routeFam_inLifts X hT hprobes typed hlabels hLC hpos PHI[p, S] hc TL]; rfl) q _
    (routeFam_leafTw X hT hprobes typed hlabels hLC hpos PHI[p, S] hc TL code y)
  exact mergedInputsTyped_moved (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL TT)
    LO TS (routeRail X) (respellState p) hτ hB hC hE hSF.ports hSF.rails (portsOff_route X hT') hseg
    (routeCut_endLetter_rail X hT hprobes) (routeCut_endLetter_off X hT hprobes) TP hss hrd
    (Pc := PCW[p, S]) (ψ := phiOf PHI[p, S]) (origI := routeMovedInputs X p hpos S) (fun _ => rfl) hmvI
    (routeMovedInputs_pieces_pure X hT hprobes typed hlabels hLC hcaps hcups hpos hS _) hlo hmate hdual q hrs _ _ _
    hputs

end Route

end SymPlGH.Record.Direct
