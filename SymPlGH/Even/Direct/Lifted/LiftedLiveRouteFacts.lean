module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveRouteVertices
public import SymPlGH.Even.Direct.TypingMarksRoute
public import SymPlGH.Even.Direct.OwnerLive
public import SymPlGH.Even.Direct.TrackRunsW

/-!
# The facts of the live vertices of the route that the route gives

See Lemma 14.34. At a derived decorated replay the letters of the runs of a port are those of
the word of its ribbon (`portLenW_derived`), the segments of every ribbon writing its decorated word. The rows of the
nodes of a state are distinct when the rows of the instrumented nodes are (`rows_nodup_of_stateNodesW`). The carried
positions of a coupon vertex are those of its reader layer, then those of its reads (`decoNodeCarried_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The letters of the runs of a port -/

section Derived

variable {R : RecordDatum L} (NT : NodeTables R.signature) (dd : MacroState → RecipeDatum)

/-- **At a derived decorated replay the runs of a port have the letters of the word of its ribbon** (Lemma 14.34): the
segments of every ribbon write its decorated word. -/
theorem portLenW_derived (p : MacroState) (q : ℕ × Bool) :
    portLenW ((derivedDeco NT dd).prog p) ((derivedDeco NT dd).segsOf p) q =
      (portWordAt ((derivedDeco NT dd).words p) (portAt ((derivedDeco NT dd).addrOf p) q)).length := by
  have hr : segDecoWord ((derivedDeco NT dd).prog p) (derivedSegs NT dd p (wrapperAddr p q.1)) =
      ((derivedDeco NT dd).prog p).word (wrapperAddr p q.1) := by
    rw [derivedSegs, recipeAt_wrapperAddr]
    exact segDecoWord_occSegs (plain_compressDeco (plain_derivedProg dd p)) _ _
  have hlen : ∀ l : List (ℕ × Bool × Bool × ℕ), (segDecoWord ((derivedDeco NT dd).prog p) l).length =
      (l.map fun s => ((derivedDeco NT dd).prog p).len s.1).sum := fun l => by
    simp [segDecoWord, List.length_flatten, List.map_map, Function.comp_def]
  have hw : (portWordAt ((derivedDeco NT dd).words p) (portAt ((derivedDeco NT dd).addrOf p) q)).length =
      (((derivedDeco NT dd).prog p).word (wrapperAddr p q.1)).length := by
    have e := word_eraseDecorated ((derivedDeco NT dd).prog p) (wrapperAddr p q.1)
    have e' : (((derivedDeco NT dd).words p).word (wrapperAddr p q.1)).length =
        (((derivedDeco NT dd).prog p).word (wrapperAddr p q.1)).length := by
      rw [show ((derivedDeco NT dd).words p).word (wrapperAddr p q.1) =
        (eraseDecorated ((derivedDeco NT dd).prog p)).word (wrapperAddr p q.1) from rfl, ← e, List.length_map]
    unfold portWordAt portAt
    split_ifs
    · rw [length_dualWord]; exact e'
    · exact e'
  rw [hw, ← hr, hlen]
  unfold portLenW portSegsW ReplayDeco.segsOf segPairs
  split_ifs <;> simp [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def] <;> rfl

/-- **At a derived decorated replay the word of every ribbon has a letter per segment.** -/
theorem length_words_derived (p : MacroState) (e : ℕ) :
    (((derivedDeco NT dd).words p).word ((derivedDeco NT dd).addrOf p e)).length =
      ((derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p e)).length := by
  have hr : segDecoWord ((derivedDeco NT dd).prog p) (derivedSegs NT dd p (wrapperAddr p e)) =
      ((derivedDeco NT dd).prog p).word (wrapperAddr p e) := by
    rw [derivedSegs, recipeAt_wrapperAddr]
    exact segDecoWord_occSegs (plain_compressDeco (plain_derivedProg dd p)) _ _
  have e1 := word_eraseDecorated ((derivedDeco NT dd).prog p) (wrapperAddr p e)
  rw [show ((derivedDeco NT dd).words p).word ((derivedDeco NT dd).addrOf p e) =
    (eraseDecorated ((derivedDeco NT dd).prog p)).word (wrapperAddr p e) from rfl, ← e1, List.length_map, ← hr]
  exact length_segDecoWord_of_single (fun s hs => CutGraph.len_portSegs_derived NT dd p (e, false) s hs)

end Derived

/-! ## The rows of the nodes -/

section Rows

variable {n : ℕ} {S : CouponSignature n} {R₀ : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- **The rows of the vertices of a state are distinct** when the ports of the instrumented nodes are. -/
theorem rows_nodup_of_stateNodesW (p : MacroState)
    (hnd : ((stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap
      Prod.fst).Nodup) : ∀ v ∈ p.1.2.2, v.2.Nodup := by
  have e : (stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst =
      p.1.2.2.flatMap Prod.snd := by
    have h := congrArg (fun l => l.flatMap Prod.fst)
      (nodesFrom_map X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 p.1.2.2)
    simp only [List.flatMap_map] at h
    exact h
  rw [e] at hnd
  exact fun v hv => (List.nodup_flatMap.mp hnd).1 v hv

end Rows

/-! ## The carried positions of a coupon -/

section Carried

variable {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (TR : ReplayTable K) (Dd : ReplayDeco)

/-- **The carried positions of a coupon vertex of a decorated replay** are those of the reader layer of its output,
then those of its reads. -/
theorem decoNodeCarried_coupon (p : MacroState) (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l) :
    decoNodeCarried X NT TR Dd p v = carriedAt (Dd.prog p) 1 (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)))
      (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (decoRd NT Dd) p v).flatten ++
      decoReadsCarried X NT TR Dd p v := by
  simp only [decoNodeCarried, nodeCarriedOf, decoReadsCarried, hl]

variable (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool)

/-- **A coupon vertex of list `0` carries positions only past its occurrence variable**: the reader layer of its output
starts at the variable `1`, and its reads come after the variables of its occurrence. -/
theorem couponCarried_pos (p : MacroState) (v : MacroVertex) (l : ℕ) (k : Fin R.signature.coupons)
    (hl : v.1 = .inl l) (hL1 : NT.listOne l = false)
    (hk : NT.occNode l (rowWord (Dd.words p) (Dd.addrOf p) v.2) = some k) :
    ∀ e ∈ (nodeW X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
      (decoNodeTurns NT Dd tabVOf rail) (decoNodeCarried X NT TR Dd) p v).2.2.2, 1 ≤ e.2.2 := by
  intro e he
  change e ∈ decoNodeCarried X NT TR Dd p v at he
  rw [decoNodeCarried_coupon X NT TR Dd p v l hl, List.mem_append] at he
  rcases he with he | he
  · exact (carriedAt_vars _ 1 _ _ e he).1
  · unfold decoReadsCarried at he
    have h1 := (readsCarried_nodup _ _ _ _ _ _ _ _ _ _ _).2 e he
    rw [nodeExprC_coupon NT TR Dd.progOf Dd.addrOf Dd.raOf p v l k hl hL1 hk, nVars_occExpr] at h1
    omega

/-- **The typing starts of a coupon vertex of list `0` hold the starts of its leaving letters** (Lemma 14.34): its own
starts, below the variables of its occurrence, are typing starts. -/
theorem couponMarks_typing (p : MacroState) (v : MacroVertex) (l : ℕ) (k : Fin R.signature.coupons)
    (hl : v.1 = .inl l) (hL1 : NT.listOne l = false)
    (hk : NT.occNode l (rowWord (Dd.words p) (Dd.addrOf p) v.2) = some k)
    (hout : R.signature.output k = (rowWord (Dd.words p) (Dd.addrOf p) v.2).map X.letterOf)
    (hrib : ∀ q ∈ v.2, segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.addrOf p q.1)) = (Dd.prog p).word (Dd.addrOf p q.1)) :
    ∀ m ∈ couponMarks (Dd.prog p) 1 (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))),
      m.2 ∈ (decoTypingNodeMarks NT TR Dd p v).1.map Prod.snd := by
  have hws : ∀ a, ((Dd.prog p).word a).map Prod.fst = (Dd.words p).word a := fun a => word_eraseDecorated _ a
  have hbase : nodeReadsBaseF NT TR Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v =
      nVars (occExpr (S := R.signature) k) := by
    have h := nodeExprC_coupon NT TR Dd.progOf Dd.addrOf Dd.raOf p v l k hl hL1 hk (decoCapOf NT Dd p)
    simp only [nodeExprC, hl] at h
    simp only [nodeReadsBaseF, hl]
    exact congrArg nVars h
  have hst : nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v =
      couponMarks (Dd.prog p) 1 (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))) := by
    simp only [nodeStartMarksF, hl, hL1, Bool.false_eq_true, ↓reduceIte]
  have hlen : (segDecoWord (Dd.prog p) (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)))).length =
      (R.signature.output k).length := by
    have := congrArg List.length (segDecoWord_ports X _ _ _ _ hws v.2 hrib)
    rw [List.length_map, List.length_map] at this
    rw [this, hout, List.length_map]
  have hown : ∀ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v,
      m.2 < nodeReadsBaseF NT TR Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v := fun m hm => by
    rw [hst] at hm
    have := (couponMarks_vars _ 1 _ m hm).2
    rw [hbase, nVars_occExpr]
    omega
  intro m hm
  unfold decoTypingNodeMarks
  rw [typingMarks_eq_own_reads NT TR Dd _ p v hown]
  exact List.mem_map.mpr ⟨m, List.mem_append_left _ (hst ▸ hm), rfl⟩

/-- **A carried position of an owner vertex below the variables of its recipe is a carried position of its recipe**:
the positions of its reads come after the variables of its recipe. -/
theorem mem_passCarried_of_lt (p : MacroState) (v : MacroVertex) (recipe : SymPlGH.Record.Direct.Expr)
    (hrec : v.1 = .inr recipe) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (he : e ∈ (nodeW X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
      (decoNodeTurns NT Dd tabVOf rail) (decoNodeCarried X NT TR Dd) p v).2.2.2)
    (hlt : e.2.2 < nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) recipe)) :
    e ∈ passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (Dd.prog p) recipe 0 0 [] := by
  change e ∈ decoNodeCarried X NT TR Dd p v at he
  rw [decoNodeCarried_owner X NT TR Dd p v recipe hrec, List.mem_append] at he
  rcases he with he | he
  · exact he
  · unfold decoReadsCarried at he
    have h1 := (readsCarried_nodup _ _ _ _ _ _ _ _ _ _ _).2 e he
    rw [nodeExprC_owner NT TR Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v recipe hrec] at h1
    exact absurd hlt (not_lt.mpr h1)

end Carried

/-! ## The entering flags of the letters of a row -/

section Tags

/-- **At one-letter segments the letters of a port carry the entering flags of its segments.** -/
theorem portTags_fst_one (P : DecoProgram) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
    (rr : ℕ × Bool → ℕ → ℕ) (q : ℕ × Bool) (hone : ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1) :
    (portTags P (fun e => segPairs (segsAt (addr e))) (fun q => (portSegsAt segsAt addr q).map fun s => !s.2.2.1)
      rr q).map Prod.fst = (portSegsAt segsAt addr q).map fun s => !s.2.2.1 := by
  unfold portTags
  rw [portSegsW_segPairs segsAt addr q]
  set l := portSegsAt segsAt addr q with hl
  have hz : List.zipWith (fun s i => List.replicate (P.len s.1)
      (((l.map fun s => !s.2.2.1).getD i false), rr q i)) (segPairs l) (List.range (segPairs l).length) =
      (List.range l.length).map fun i => [((l.map fun s => !s.2.2.1).getD i false, rr q i)] := by
    apply List.ext_getElem
    · simp [segPairs]
    · intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, segPairs]
      have hi : i < l.length := by simpa using h2
      rw [hone _ (List.getElem_mem hi)]
      rfl
  have hf : ∀ (L : List ℕ) (g : ℕ → Bool × ℕ), (L.map fun i => [g i]).flatten = L.map g := fun L g => by
    induction L <;> simp_all
  rw [hz, hf, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < l.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **At one-letter segments the letters of a row carry the entering flags of its segments.** -/
theorem rowTags_fst_one (P : DecoProgram) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
    (rr : ℕ × Bool → ℕ → ℕ) : ∀ (row : List (ℕ × Bool)),
    (∀ q ∈ row, ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1) →
    (rowTags P (fun e => segPairs (segsAt (addr e))) (fun q => (portSegsAt segsAt addr q).map fun s => !s.2.2.1)
      rr row).map Prod.fst = (row.flatMap (portSegsAt segsAt addr)).map fun s => !s.2.2.1
  | [], _ => rfl
  | q :: row, h => by
      rw [rowTags_cons, List.map_append, portTags_fst_one P segsAt addr rr q (h q List.mem_cons_self),
        rowTags_fst_one P segsAt addr rr row (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), List.flatMap_cons,
        List.map_append]

end Tags

end SymPlGH.Record.Direct
