module

public import SymPlGH.Even.Direct.Cut.CutOriginsRoute
public import SymPlGH.Even.Direct.Cut.CutRunData
public import SymPlGH.Even.Direct.LetterFitCompact

/-!
# The letters of the positions with sharing at the keys of the route

Lemmas 14.22 and 14.23.

* The oracle values of the instrumented elimination have no repeated reference (`noDupRef_decoFinalW`): the values of
  the nodes are references to segments, explicit words and their concatenations, and every step of the elimination
  maps the members or adds concatenations of references (`TurnsNoDup`).
* A run of a word off the rails reads the letters of the program (`wordRun_letters`, `letterSegs_letters`): the values
  of the cut graph at the coordinates of its ends are the letters of the program there. So at every entry of a word
  node of an owner, and at every origin, the segments read the letters of the pieces whose stretches carry no rail
  (`passReadSegs_letters`, `originSegs_letters`).
* The pieces fit in the words of the program (`originPieces_fits`), so they read the same letters over the program
  with the standalone nodes after it (`pieceLetters_compactProg`).
* At a key whose pieces carry a rail the pieces read the letters of the value of the elimination, rails included
  (`railKey_piecesLetters`); at a key whose pieces carry no rail the compact value of the positions with sharing reads
  the letters of the value of the elimination (`railFreeKey_compactLetters`); the origins sit only at keys of the
  elimination (`origins_mem_keys`).
* The solutions of the cut graph carry the labels of the program at the ends (`labels_pathSol`), so every letter read
  at the node of a run is a letter of a letter node of the program with its label, up to the dual
  (`runNode_letterNodes`).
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

/-! ## The oracle values have no repeated reference -/

section NoDup

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Mapping a selection does not change whether it has repeated references. -/
theorem noDupRef_map_iff {G G' : Type} (f : G → G') : ∀ σ : DecoSel R G, NoDupRef (σ.map f) ↔ NoDupRef σ
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => by simp only [DecoSel.map, NoDupRef, noDupRef_map_iff f x, noDupRef_map_iff f y]
  | .dupRef _ _ _ _ => Iff.rfl

/-- A concatenation of selections without repeated references has none. -/
theorem catSels_noDupRef {G : Type} : ∀ l : List (DecoSel R G), (∀ x ∈ l, NoDupRef x) → NoDupRef (catSels l)
  | [], _ => trivial
  | x :: l, h => ⟨h x List.mem_cons_self, catSels_noDupRef l fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A segment selection has no repeated reference. -/
theorem segSel_noDupRef {G : Type} (F : List (ℕ × Bool × Bool × ℕ)) (ms : List G) :
    NoDupRef (segSel (R := R) F ms) := by
  refine catSels_noDupRef _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zipWith]
  trivial

/-- A run selection has no repeated reference. -/
theorem runSel_noDupRef {G : Type} (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (ms : List G) :
    NoDupRef (runSel (R := R) segs q ms) := by
  refine catSels_noDupRef _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zipWith]
  trivial

/-- **The oracle values of an instrumented state have no repeated reference.** -/
def TurnsNoDup (x : NodeW R) : Prop := ∀ t ∈ x.2.2.1, NoDupRef t.2

/-- Shifting turns keeps them free of repeated references. -/
theorem shiftTurns_noDup {ts : List (ℕ × DecoSel R AccTerm)} (h : ∀ t ∈ ts, NoDupRef t.2) (k v : ℕ) :
    ∀ t ∈ shiftTurns k v ts, NoDupRef t.2 := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact (noDupRef_map_iff _ t'.2).mpr (h t' ht')

/-- The tensor of nodes with turns free of repeated references has such turns. -/
theorem turnsNoDup_tensorW {x y : NodeW R} (hx : TurnsNoDup x) (hy : TurnsNoDup y) : TurnsNoDup (tensorW x y) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht
  · exact shiftTurns_noDup hy _ _ t ht

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- Rotating a node keeps its turns free of repeated references. -/
theorem turnsNoDup_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeW R} (h : TurnsNoDup x) :
    TurnsNoDup (rotNodeW segs e0 addr p row x) := by
  intro t ht
  simp only [rotNodeW, List.mem_append, List.mem_singleton] at ht
  rcases ht with (rfl | ht) | rfl
  · exact ⟨runSel_noDupRef segs _ _, runSel_noDupRef segs _ _⟩
  · exact shiftTurns_noDup h _ _ t ht
  · exact ⟨runSel_noDupRef segs _ _, runSel_noDupRef segs _ _⟩

/-- Iterated rotation keeps the turns free of repeated references. -/
theorem turnsNoDup_rotKW : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeW R), TurnsNoDup x.2 →
    TurnsNoDup (rotKW segs e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, _), h => turnsNoDup_rotKW k _ (turnsNoDup_rotNodeW segs e0 addr p row h)

/-- Capping a node keeps its turns free of repeated references. -/
theorem turnsNoDup_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeW R} (h : TurnsNoDup x) :
    TurnsNoDup (capNodeW segs e0 addr ent p' row x) := by
  intro t ht
  simp only [capNodeW, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (noDupRef_map_iff _ t'.2).mpr (h t' ht')
  · exact (noDupRef_map_iff _ _).mpr ⟨runSel_noDupRef segs _ _, runSel_noDupRef segs _ _⟩

/-- Fusing two nodes keeps their turns free of repeated references. -/
theorem turnsNoDup_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hx : TurnsNoDup x.2)
    (hy : TurnsNoDup y.2) : TurnsNoDup (fuseNodesW segs e0 addr ent e b x y).2 := by
  simp only [fuseNodesW]
  exact turnsNoDup_capNodeW segs e0 addr ent _ _ (turnsNoDup_rotKW segs e0 addr _ _
    (turnsNoDup_tensorW (turnsNoDup_rotKW segs e0 addr _ _ hx) (turnsNoDup_rotKW segs e0 addr _ _ hy)))

/-- Capping a loop keeps the turns free of repeated references. -/
theorem turnsNoDup_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} (hx : TurnsNoDup x.2) :
    TurnsNoDup (capLoopW segs e0 addr ent e b x).2 := by
  simp only [capLoopW]
  exact turnsNoDup_capNodeW segs e0 addr ent _ _ (turnsNoDup_rotKW segs e0 addr _ _ hx)

/-- An elimination step keeps the turns free of repeated references. -/
theorem turnsNoDup_elimStepW {nodes : List (List (ℕ × Bool) × NodeW R)} (h : ∀ z ∈ nodes, TurnsNoDup z.2) :
    ∀ z ∈ elimStepW segs e0 addr ent nodes, TurnsNoDup z.2 := by
  unfold elimStepW
  cases hf : fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      have hperm := (fuseSplit_spec hf).1
      have hmem : ∀ z ∈ x :: y :: rest, TurnsNoDup z.2 := fun z hz => h z (hperm.symm.subset hz)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact turnsNoDup_fuseNodesW segs e0 addr ent _ _ (hmem x (by simp)) (hmem y (by simp))
      · exact hmem z (by simp [hz])
  | none =>
      dsimp only
      cases hc : capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          have hperm := (capSplit_spec hc).1
          have hmem : ∀ z ∈ x :: rest, TurnsNoDup z.2 := fun z hz => h z (hperm.symm.subset hz)
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact turnsNoDup_capLoopW segs e0 addr ent _ _ (hmem x (by simp))
          · exact hmem z (by simp [hz])
      | none => exact h

/-- Elimination keeps the turns free of repeated references. -/
theorem turnsNoDup_eliminateW : ∀ (k : ℕ) {nodes : List (List (ℕ × Bool) × NodeW R)},
    (∀ z ∈ nodes, TurnsNoDup z.2) → ∀ z ∈ eliminateW segs e0 addr ent k nodes, TurnsNoDup z.2
  | 0, _, h => h
  | k + 1, _, h => turnsNoDup_eliminateW k (turnsNoDup_elimStepW segs e0 addr ent h)

/-- Closing the nodes keeps the turns free of repeated references. -/
theorem turnsNoDup_closeNodesW : ∀ {nodes : List (List (ℕ × Bool) × NodeW R)}, (∀ z ∈ nodes, TurnsNoDup z.2) →
    TurnsNoDup (closeNodesW e0 nodes)
  | [], _ => fun _ ht => absurd ht List.not_mem_nil
  | x :: _, h => turnsNoDup_tensorW (h x List.mem_cons_self)
      (turnsNoDup_closeNodesW fun z hz => h z (List.mem_cons_of_mem _ hz))

end NoDup

/-! ## The values of the nodes have no repeated reference -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The turns of a pass have no repeated references, when the table values have none. -/
theorem passTurns_noDup (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
    (htab : ∀ l a b ms ms' V, tabV l a b ms ms' = some V → NoDupRef V) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      ∀ t ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms, NoDupRef t.2
  | .coupon l s t', offW, offV, ms => by
      intro t ht
      simp only [passTurns] at ht
      split_ifs at ht
      · cases hV : tabV l (ra s) (ra t') ms (cw (offW + inWords NT ws l (ra s) (ra t'))) with
        | none => simp [hV] at ht
        | some V =>
            simp only [hV, Option.map_some, Option.toList_some, List.mem_singleton] at ht
            subst ht
            exact htab _ _ _ _ _ V hV
      · exact absurd ht List.not_mem_nil
  | .identity _, _, _, _ => fun t ht => absurd ht List.not_mem_nil
  | .cup w, offW, _, _ => by
      intro t ht
      simp only [passTurns, List.mem_singleton] at ht
      subst ht
      exact segSel_noDupRef _ _
  | .cap w, offW, _, ms => by
      intro t ht
      simp only [passTurns] at ht
      split_ifs at ht
      · exact absurd ht List.not_mem_nil
      · simp only [List.mem_singleton] at ht
        subst ht
        exact segSel_noDupRef _ _
  | .comp f g, offW, offV, ms => by
      intro t ht
      simp only [passTurns, List.mem_append] at ht
      rcases ht with ht | ht
      · exact passTurns_noDup NT ws ra cutsAt segs cw cv tabV rail htab f _ _ _ t ht
      · exact passTurns_noDup NT ws ra cutsAt segs cw cv tabV rail htab g _ _ _ t ht
  | .tensor f g, offW, offV, ms => by
      intro t ht
      simp only [passTurns, List.mem_append] at ht
      rcases ht with ht | ht
      · exact passTurns_noDup NT ws ra cutsAt segs cw cv tabV rail htab f _ _ _ t ht
      · exact passTurns_noDup NT ws ra cutsAt segs cw cv tabV rail htab g _ _ _ t ht

/-- The route table values have no repeated references. -/
theorem routeTabVOf_noDup (hpos : ∀ a, 0 < R.readerCount a) (X : CompressedExpansion R.signature)
    (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
    (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (slV : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
    (hsl : ∀ p v l a b ms ms' V, slV p v l a b ms ms' = some V → NoDupRef V) (p : MacroState) (v : MacroVertex)
    (l a b : ℕ) (ms ms' : List AccTerm) (V : DecoSel R AccTerm)
    (h : routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf slV p v l a b ms ms' = some V) :
    NoDupRef V := by
  unfold routeTabVOf at h
  split_ifs at h
  · obtain rfl := Option.some.inj h
    exact segSel_noDupRef _ _
  · split at h
    · exact hsl _ _ _ _ _ _ _ V h
    · obtain rfl := Option.some.inj h
      exact segSel_noDupRef _ _
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial

/-- A strip letter value has no repeated references. -/
theorem stripLetterVal_noDup (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (p : MacroState)
    (v : MacroVertex) (l a b : ℕ) (ms ms' : List AccTerm) (V : DecoSel R AccTerm)
    (h : stripLetterVal segsAt p v l a b ms ms' = some V) : NoDupRef V := by
  unfold stripLetterVal at h
  obtain rfl := Option.some.inj h
  exact ⟨segSel_noDupRef _ _, segSel_noDupRef _ _⟩

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- **The oracle values of the instrumented elimination of the decorated replay have no repeated reference.** -/
theorem turnsNoDup_decoFinalW (p : MacroState) :
    TurnsNoDup (decoFinalW X NT T Dd hpos transportLabel coreOf rail p) := by
  have hturns : ∀ v, ∀ t ∈ nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail p v,
      NoDupRef t.2 := by
    intro v t ht
    unfold nodeTurnsOf at ht
    split at ht
    · exact absurd ht List.not_mem_nil
    · exact passTurns_noDup NT _ _ _ _ _ _ _ rail
        (fun l a b ms ms' V h => routeTabVOf_noDup hpos X _ _ _ transportLabel coreOf _
          (fun p v l a b ms ms' V h => stripLetterVal_noDup _ p v l a b ms ms' V h) p v l a b ms ms' V h) _ 0 0 [] t ht
  have hnodes : ∀ (base : ℕ) (vs : List MacroVertex), ∀ z ∈ nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf
      (decoCapOf NT Dd) (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT))
      (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
      (nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p base vs,
      TurnsNoDup z.2 := by
    intro base vs
    induction vs generalizing base with
    | nil => intro z hz; exact absurd hz List.not_mem_nil
    | cons v vs ih =>
        intro z hz
        simp only [nodesFrom, List.mem_cons] at hz
        rcases hz with rfl | hz
        · intro t ht
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact (noDupRef_map_iff _ t'.2).mpr (hturns v t' ht')
        · exact ih _ z hz
  unfold decoFinalW finalW
  exact turnsNoDup_closeNodesW _ (turnsNoDup_eliminateW _ _ _ _ _ (hnodes 0 _))

/-- **The oracle value of a key of the instrumented elimination has no repeated reference.** -/
theorem noDupRef_decoFinalW {p : MacroState} {off : ℕ} {σ : DecoSel R AccTerm}
    (h : (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some σ) : NoDupRef σ := by
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.mp h
  exact turnsNoDup_decoFinalW X NT T Dd hpos transportLabel coreOf rail p (off, σ) (by rw [e]; simp)

end Nodes

/-! ## The runs off the rails read the letters of the program -/

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {rail : Letter → Bool} {p : MacroState} {Dd : ReplayDeco}

/-- **A run of the first letters of a word of an owner, all off the rails, reads the letters of the program**: the
values at the coordinates of their ends carry the letters of the program, read dualized when flagged. -/
theorem wordRun_letters (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) (b d : Bool) :
    ∀ n ≤ (p.1.1.word w).length,
      (∀ j < n, rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 = false) →
      (segLetters D leaf vals (.run (wordStart rail p vi r w b)
          (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) false d .one)).map Sigma.fst =
        (List.range n).map fun j => D.lo (if d then
          dualLetter ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1
          else ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1) := by
  intro n
  induction n with
  | zero => intro _ _; simp [segLetters]
  | succ n ih =>
      intro hn hoff
      have hj : n < (p.1.1.word w).length := by omega
      have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le n)
      -- the end of the letter `n` is off the rails
      have hall : CEnd.own (w, n) b ∈ endsOf (fun _ => false) p := own_mem_endsOf_all hvi hr hw hj b
      have hin : CEnd.own (w, n) b ∈ endsOf rail p := by
        by_contra hne
        have h1 := hstart _ hall hne
        have h2 := hoff n (Nat.lt_succ_self n)
        simp only [endLetter] at h1
        rw [h1] at h2
        exact absurd h2 (by decide)
      have hrl : rail (Expr.letterOf p.1.1 (w, n)) = false := (own_mem_endsOf_iff hvi hr hw hj b).mp hin
      have hsucc := Expr.retBefore_succ (ws := p.1.1) (rail := rail) r hj hrl
      rw [hsucc, show Expr.retBefore p.1.1 rail r w n + 1 - Expr.retBefore p.1.1 rail r w 0 =
        (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) + 1 by omega,
        segLetters_run_append, List.map_append, ih (by omega) fun j hj' => hoff j (by omega),
        ← cutCoord_own_word hnd hvi hr hw hj hrl b, segLetters_run_one D leaf (hvals _ hin), List.range_succ,
        List.map_append]
      congr 1
      have hl := hlet _ hall
      simp only [endLetter] at hl
      cases d <;> simp [valSel_fst, dualV, hl]

/-- **A segment of one letter of a word of an owner, off the rails, reads the letter of the program.** -/
theorem letterSegs_letters (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p vi).1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) {j : ℕ} (hj : j < (p.1.1.word w).length) (b d : Bool)
    (hoff : rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 = false) :
    (letterSegs rail p (w, j) b d).flatMap (fun sg => (segLetters D leaf vals sg).map Sigma.fst) =
      [D.lo (if d then dualLetter ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1
        else ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1)] := by
  have hall : CEnd.own (w, j) b ∈ endsOf (fun _ => false) p := own_mem_endsOf_all hvi hr hw hj b
  have hin : CEnd.own (w, j) b ∈ endsOf rail p := by
    by_contra hne
    have h1 := hstart _ hall hne
    simp only [endLetter] at h1
    rw [h1] at hoff
    exact absurd hoff (by decide)
  have hrl : rail (Expr.letterOf p.1.1 (w, j)) = false := (own_mem_endsOf_iff hvi hr hw hj b).mp hin
  unfold letterSegs
  simp only [hrl, Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton, segLetters_run_one D leaf (hvals _ hin)]
  have hl := hlet _ hall
  simp only [endLetter] at hl
  cases d <;> simp [valSel_fst, dualV, hl]

end Runs

/-! ## The segments at the word nodes of an owner read the letters of its pieces off the rails -/

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState)

/-- **A raw piece carries a rail**: an explicit word, or a stretch with a letter on the rails. -/
def rawHasRail : RawPiece R → Bool
  | .inl _ => true
  | .inr (w, b, s, e, _) => railIn (Dd.prog p) rail w b s e

/-- Numbering pieces does not change whether they have rails. -/
theorem pieceHasRail_numberPieces : ∀ (i : ℕ) (ps : List (RawPiece R)),
    (numberPieces i ps).map (pieceHasRail (Dd.prog p) rail) = ps.map (rawHasRail Dd rail p)
  | _, [] => rfl
  | i, .inl s :: ps => by
      simp only [numberPieces, List.map_cons, pieceHasRail_numberPieces i ps]
      rfl
  | i, .inr (w, b, s, e, true) :: ps => by
      simp only [numberPieces, List.map_cons, pieceHasRail_numberPieces (i + 1) ps]
      rfl
  | i, .inr (w, b, s, e, false) :: ps => by
      simp only [numberPieces, List.map_cons, pieceHasRail_numberPieces i ps]
      rfl

variable {X NT Dd hpos transportLabel coreOf rail p}

/-- A word without rails in a range has every letter in that range off the rails. -/
theorem forall_lt_of_railIn_false {w : ℕ} {n : ℕ} (h : railIn (Dd.prog p) rail w true 0 n = false) :
    ∀ j < n, j < (decoWordAt (Dd.prog p) w true).length →
      rail ((decoWordAt (Dd.prog p) w true).getD j ((0, false), (0, 0), [])).1 = false := by
  intro j hj hjl
  unfold railIn at h
  rw [List.any_eq_false] at h
  have hlt : j < ((decoWordAt (Dd.prog p) w true).take n).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hj, hjl⟩
  have hmem : (decoWordAt (Dd.prog p) w true)[j] ∈ ((decoWordAt (Dd.prog p) w true).drop 0).take (n - 0) := by
    rw [List.drop_zero, Nat.sub_zero]
    have h' := List.getElem_mem hlt
    rwa [List.getElem_take] at h'
  have := h _ hmem
  rw [List.getD_eq_getElem _ _ hjl]
  simpa using this

/-- A word without rails in `[s, e)` has its letter at `j` off the rails. -/
theorem rail_of_railIn_false {w s e : ℕ} (h : railIn (Dd.prog p) rail w true s e = false) {j : ℕ} (hs : s ≤ j)
    (he : j < e) (hjl : j < (decoWordAt (Dd.prog p) w true).length) :
    rail ((decoWordAt (Dd.prog p) w true).getD j ((0, false), (0, 0), [])).1 = false := by
  unfold railIn at h
  rw [List.any_eq_false] at h
  have hlt : j - s < (((decoWordAt (Dd.prog p) w true).drop s).take (e - s)).length := by
    rw [List.length_take, List.length_drop]
    exact Nat.lt_min.mpr ⟨by omega, by omega⟩
  have hmem := List.getElem_mem hlt
  rw [List.getElem_take, List.getElem_drop] at hmem
  have := h _ hmem
  rw [List.getD_eq_getElem _ _ hjl]
  have e2 : s + (j - s) = j := by omega
  simp only [e2] at this
  simpa using this

end Pieces

section PassSegs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- A run of the first letters of a word of an owner off the rails, read as a stretch of the program. -/
theorem wordRun_letters_take (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R}
    {vals : List (CutVal R)} (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length) (b rev d : Bool) {n : ℕ}
    (hn : n ≤ (p.1.1.word w).length)
    (hoff : ∀ j < n, rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 = false) :
    (segLetters D leaf vals (wordRun rail p vi r w n b rev d)).map Sigma.fst =
      let M := ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).map fun x =>
        D.lo (if d then dualLetter x.1 else x.1)).take n
      if rev then M.reverse else M := by
  have h := wordRun_letters D leaf hvals hlet hstart hnd hvi hr hw b d n hn hoff
  rw [range_map_getD_eq_take _ ((0, false), (0, 0), []) (fun x => D.lo (if d then dualLetter x.1 else x.1))
    (by rw [hlw]; exact hn)] at h
  unfold wordRun
  cases rev
  · simpa using h
  · rw [segLetters_run_rev, List.map_reverse, h]
    rfl

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The segments at the word nodes of a subrecipe read the letters of its pieces at every key whose pieces carry
no rail** (Lemma 14.22): the runs of the words read the values at the coordinates of their ends, which carry the letters
of the program off the rails. -/
theorem passReadSegs_letters (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R}
    {vals : List (CutVal R)} (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hrd : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ}
    (hvi : vi < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses,
      (decoWordAt (Dd.prog p) (Dd.raOf p a) true).length = (Dd.segsAt p (Dd.raOf p a)).length)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (htr : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l = transportLabel →
      Dd.segsAt p (Dd.raOf p t) ≠ []) :
    ∀ (r' : Recipe) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) → (∀ c ∈ leavesOf r', c ∈ leavesOf r) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ((∀ q ∈ b.2, rawHasRail Dd rail p q = false) →
          a.2.flatMap (fun sg => (segLetters D leaf vals sg).map Sigma.fst) =
            b.2.flatMap (rawPieceLetters D.lo (Dd.prog p))))
        (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW)
        (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW)
  | .coupon l s t, offW, haddr, hleaves => by
      have htm : t ∈ r.addresses := haddr t (by simp [Expr.addresses])
      have ht := hlen t htm
      have hts := hseg t htm
      have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length = (p.1.1.word t).length := by rw [ht, hts]
      simp only [passReadSegs, passPieces]
      by_cases hl1 : NT.listOne l = true
      · rw [ite_eq_left hl1, ite_eq_left hl1]
        by_cases htl : l = transportLabel
        · rw [ite_eq_left htl, ite_eq_left htl]
          have hne := htr l s t (hleaves _ (by simp [leavesOf])) hl1 htl
          have h0 : 0 < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by
            rw [ht]
            exact List.length_pos_of_ne_nil hne
          have h0w : 0 < (p.1.1.word t).length := by rw [← hlw]; exact h0
          refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
          have hrf0 := hrf _ List.mem_cons_self
          have hoff : rail ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).getD 0 ((0, false), (0, 0), [])).1 =
              false := by
            simp only [letterPiece, Bool.false_eq_true, ↓reduceIte, rawHasRail] at hrf0
            exact forall_lt_of_railIn_false hrf0 0 (by omega) h0
          rw [letterSegs_letters D leaf hvals hlet hstart hvi hr htm h0w true false hoff, List.flatMap_singleton,
            letterPiece_letters D.lo false ht h0]
          simp [List.getElem?_eq_getElem h0]
        · rw [ite_eq_right htl, ite_eq_right htl]
          cases hco : coreOf l with
          | none =>
              cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
              | none => exact List.Forall₂.nil
              | some e =>
                  refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
                  exact absurd (hrf _ List.mem_cons_self) (by simp [rawHasRail])
          | some k =>
              cases k with
              | sl sg =>
                  refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
                  have hk : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                      (p.1.1.word t).length := by rw [← hts]; omega
                  have hrf0 := hrf _ List.mem_cons_self
                  simp only [rawHasRail] at hrf0
                  have hoff : ∀ j < ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2,
                      rail ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).getD j ((0, false), (0, 0), [])).1 = false :=
                    fun j hj => forall_lt_of_railIn_false hrf0 j hj (by rw [hlw]; omega)
                  have hM : ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).map
                      (D.lo ∘ fun x => dualLetter x.1)).length = (Dd.segsAt p (Dd.raOf p t)).length := by
                    rw [List.length_map, ht]
                  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr htm hlw true false false hk hoff,
                    wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr htm hlw true true true hk hoff,
                    rawPieceLetters, List.drop_zero, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte,
                    letters_decoWordAt_false, List.map_reverse, List.map_map]
                  rw [show (Dd.segsAt p (Dd.raOf p t)).length - ((Dd.segsAt p (Dd.raOf p t)).length -
                        ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) =
                      ((Dd.segsAt p (Dd.raOf p t)).length - 0) - ((Dd.segsAt p (Dd.raOf p t)).length -
                        ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) by omega,
                    mirror_stretch _ hM (s := 0)
                      (e := ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2)
                      (Nat.zero_le _) (by omega)]
                  simp only [List.drop_zero, Nat.sub_zero]
                  rfl
              | dl sg =>
                  refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
                  simp only [List.flatMap_assoc]
                  refine List.flatMap_congr fun j hj => ?_
                  have hjl : j < (Dd.segsAt p (Dd.raOf p t)).length := List.mem_range.mp hj
                  have hj' : j < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by rw [ht]; exact hjl
                  have hjw : j < (p.1.1.word t).length := by rw [← hlw]; exact hj'
                  have hrfj := hrf (letterPiece Dd rail p t j false)
                    (List.mem_flatMap.mpr ⟨j, hj, by simp⟩)
                  have hoff : rail ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).getD j ((0, false), (0, 0), [])).1 =
                      false := by
                    simp only [letterPiece, Bool.false_eq_true, ↓reduceIte, rawHasRail] at hrfj
                    exact rail_of_railIn_false hrfj (le_refl j) (Nat.lt_succ_self j) hj'
                  simp [List.flatMap_append, letterSegs_letters D leaf hvals hlet hstart hvi hr htm hjw true false hoff,
                    letterSegs_letters D leaf hvals hlet hstart hvi hr htm hjw true true hoff,
                    letterPiece_letters D.lo _ ht hj', List.getElem?_eq_getElem hj']
              | _ =>
                  cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                    (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
                  | none => exact List.Forall₂.nil
                  | some e =>
                      refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
                      exact absurd (hrf _ List.mem_cons_self) (by simp [rawHasRail])
      · rw [ite_eq_right hl1, ite_eq_right hl1]
        exact List.Forall₂.nil
  | .identity _, _, _, _ => List.Forall₂.nil
  | .cup w, offW, haddr, _ => by
      have hwm : w ∈ r.addresses := haddr w (by simp [Expr.addresses])
      have hw := hlen w hwm
      have hws := hseg w hwm
      have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length := by rw [hw, hws]
      refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
      have hrf0 := hrf _ List.mem_cons_self
      simp only [rawHasRail] at hrf0
      have hle : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := by rw [hws]
      have hoff : ∀ j < (Dd.segsAt p (Dd.raOf p w)).length,
          rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 = false :=
        fun j hj => forall_lt_of_railIn_false hrf0 j hj (by rw [hw]; exact hj)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr hwm hlw true false false hle hoff,
        wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr hwm hlw false true true hle hoff,
        rawPieceLetters, List.drop_zero, Nat.sub_zero, letters_decoWordAt_false, List.map_reverse, List.map_map,
        Bool.false_eq_true, ↓reduceIte]
      simp only [List.take_of_length_le, List.length_map, List.length_reverse, hw, le_refl]
      rfl
  | .cap w, offW, haddr, _ => by
      have hwm : w ∈ r.addresses := haddr w (by simp [Expr.addresses])
      have hw := hlen w hwm
      have hws := hseg w hwm
      have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length := by rw [hw, hws]
      simp only [passReadSegs, passPieces]
      split_ifs
      · exact List.Forall₂.nil
      · refine List.Forall₂.cons ⟨rfl, fun hrf => ?_⟩ List.Forall₂.nil
        have hrf1 := hrf _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [rawHasRail] at hrf1
        have hle : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := by rw [hws]
        have hoff : ∀ j < (Dd.segsAt p (Dd.raOf p w)).length,
            rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 = false :=
          fun j hj => forall_lt_of_railIn_false hrf1 j hj (by rw [hw]; exact hj)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr hwm hlw true true true hle hoff,
          wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr hwm hlw false false false hle hoff,
          rawPieceLetters, List.drop_zero, Nat.sub_zero, letters_decoWordAt_false, List.map_reverse, List.map_map,
          Bool.false_eq_true, ↓reduceIte]
        simp only [List.take_of_length_le, List.length_map, List.length_reverse, hw, le_refl]
        rfl
  | .comp f g, offW, haddr, hleaves => by
      simp only [passReadSegs, passPieces]
      exact List.rel_append
        (passReadSegs_letters D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr f offW
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
        (passReadSegs_letters D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr g _
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
  | .tensor f g, offW, haddr, hleaves => by
      simp only [passReadSegs, passPieces]
      exact List.rel_append
        (passReadSegs_letters D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr f offW
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
        (passReadSegs_letters D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr g _
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))

end PassSegs

/-! ## The segments at an origin read the letters of its pieces off the rails -/

section Origins

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **The segments at an origin of a key read the letters of its pieces when no piece carries a rail**
(Lemmas 14.22 and 14.23): at the word node of an owner the runs of its words, at the cup and the cap
of a rotation and at
the cap of a ribbon the runs of the exposed ends of its ports. -/
theorem originSegs_letters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (o : KeyOrigin)
    (hends : ∀ e d g, ReadItem.letter e d g ∈
      originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o →
        e ∈ endsOf (fun _ => false) p)
    (hrf : ∀ q ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail q = false) :
    (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).flatMap
        (fun sg => (segLetters D leaf vals sg).map Sigma.fst) =
      (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).flatMap
        (pieceLetters D.lo ((termDeco NT listOne tsrc rail p).prog p)) := by
  have hports : (∀ vi k, o ≠ .word vi k) →
      (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).flatMap
          (fun sg => (segLetters D leaf vals sg).map Sigma.fst) =
        (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).flatMap
          (pieceLetters D.lo ((termDeco NT listOne tsrc rail p).prog p)) := by
    intro ho
    have hos : originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o =
        portOriginSegs rail p o := by
      cases o with
      | word vi k => exact absurd rfl (ho vi k)
      | rotCup _ _ => rfl
      | rotCap _ _ => rfl
      | ribCap _ _ _ _ => rfl
    have hspec := portOriginSegs_spec (X := X) (NT := NT) (Dd := termDeco NT listOne tsrc rail p) (hpos := hpos)
      (transportLabel := transportLabel) (coreOf := coreOf) hF hRl hpr D leaf hvals ho
    rw [hos, ← originRead_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
      hB hRl hpr D.lo o, ← List.map_flatMap, ← hspec, List.map_flatMap]
    refine List.flatMap_congr fun it hit => ?_
    exact readItem_letters D leaf it fun e d g h => hlet e (hends e d g (h ▸ hit))
  cases o with
  | word vi k =>
      cases hvt : (vertexAt p vi).1 with
      | inl c => simp [originSegs, originPieces, hvt]
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          have h2 := passReadSegs_letters X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p D
            leaf hvals hlet hstart hRl.dual hF.addrs hvi hvt
            (fun a ha => length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc
              rail p hB hvi hvt ha) (hseg vi hvi r hvt)
            (fun l s t hc hl1 htl => transport_segs_ne_nil X NT carries tableSrc stripL transportLabel coreOf chartL
              listOne tsrc rail p hB hvi hvt hc hl1 htl) r 0 (fun a ha => ha) (fun c hc => hc)
          simp only [originSegs, originPieces, hvt] at hrf ⊢
          rw [flatMap_pieceLetters_numberPieces]
          rcases lookup_forall₂ (fun a b h => h.1) h2 k with ⟨h1, h1'⟩ | ⟨x, y, h1, h1', hxy⟩
          · rw [h1, h1']
            rfl
          · rw [h1'] at hrf
            rw [h1, h1']
            simp only [Option.getD_some] at hrf ⊢
            refine hxy.2 fun q hq => ?_
            have hmap := pieceHasRail_numberPieces (termDeco NT listOne tsrc rail p) rail p 0 y
            have hq' : rawHasRail (termDeco NT listOne tsrc rail p) rail p q ∈
                (numberPieces 0 y).map (pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail) := by
              rw [hmap]
              exact List.mem_map_of_mem hq
            obtain ⟨q', hq'm, he⟩ := List.mem_map.mp hq'
            rw [← he]
            exact hrf q' hq'm
  | rotCup q P => exact hports fun _ _ h => KeyOrigin.noConfusion h
  | rotCap q P => exact hports fun _ _ h => KeyOrigin.noConfusion h
  | ribCap q₀ P₀ q₁ P₁ => exact hports fun _ _ h => KeyOrigin.noConfusion h

end Origins

/-! ## The pieces fit in the words of the program -/

section Fits

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A piece fits in a decorated program**: its stretch ends within the word of its node in its orientation. -/
def PieceFits (P : DecoProgram) : KeyPiece R → Prop
  | .inl _ => True
  | .inr (w, b, _, e, _) => e ≤ (decoWordAt P w b).length

/-- **A raw piece fits in a decorated program.** -/
def RawFits (P : DecoProgram) : RawPiece R → Prop
  | .inl _ => True
  | .inr (w, b, _, e, _) => e ≤ (decoWordAt P w b).length

/-- Numbering fitting raw pieces gives fitting pieces. -/
theorem pieceFits_numberPieces (P : DecoProgram) : ∀ (i : ℕ) (ps : List (RawPiece R)), (∀ q ∈ ps, RawFits P q) →
    ∀ q ∈ numberPieces i ps, PieceFits P q
  | _, [], _ => fun _ h => absurd h List.not_mem_nil
  | i, .inl s :: ps, h => by
      intro q hq
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · trivial
      · exact pieceFits_numberPieces P i ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) q hq
  | i, .inr (w, b, s, e, true) :: ps, h => by
      intro q hq
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h _ List.mem_cons_self
      · exact pieceFits_numberPieces P (i + 1) ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) q hq
  | i, .inr (w, b, s, e, false) :: ps, h => by
      intro q hq
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h _ List.mem_cons_self
      · exact pieceFits_numberPieces P i ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) q hq

/-- A fitting stretch of the compact program is the stretch of the original program. -/
theorem decoWordAt_compactProg_of_fits (S : SharedPositions R) (P : DecoProgram) {w : ℕ} {b : Bool} {s e : ℕ}
    (he : e ≤ (decoWordAt P w b).length) :
    ((decoWordAt (compactProg S P) w b).drop s).take (e - s) = ((decoWordAt P w b).drop s).take (e - s) := by
  by_cases hse : e ≤ s
  · rw [show e - s = 0 by omega, List.take_zero, List.take_zero]
  · have hw : w < P.length := by
      by_contra hw
      have h0 : decoWordAt P w b = [] := by
        simp [decoWordAt, DecoProgram.word_of_length_le P (Nat.le_of_not_lt hw)]
      rw [h0] at he
      simp at he
      omega
    have hword : (compactProg S P).word w = P.word w := DecoProgram.word_append P _ hw
    simp only [decoWordAt, hword]

/-- **A piece fitting in the program reads the same letters over the program with the standalone nodes after it.** -/
theorem pieceLetters_compactProg (S : SharedPositions R) (P : DecoProgram) (lo : Letter → Fin R.letters)
    {q : KeyPiece R} (hq : PieceFits P q) : pieceLetters lo (compactProg S P) q = pieceLetters lo P q := by
  rcases q with s | ⟨w, b, s, e, x⟩
  · rfl
  · have h := decoWordAt_compactProg_of_fits S P (s := s) hq
    simp only [pieceLetters, ← List.map_drop, ← List.map_take, List.map_map]
    rw [h]

/-- **A piece fitting in the program carries a rail over the program with the standalone nodes after it exactly when
it carries one over the program.** -/
theorem pieceHasRail_compactProg (S : SharedPositions R) (P : DecoProgram) (rail : Letter → Bool)
    {q : KeyPiece R} (hq : PieceFits P q) : pieceHasRail (compactProg S P) rail q = pieceHasRail P rail q := by
  rcases q with s | ⟨w, b, s, e, x⟩
  · rfl
  · have h := decoWordAt_compactProg_of_fits S P (s := s) hq
    simp only [pieceHasRail, railIn]
    rw [h]

variable {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {p : MacroState}

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The pieces read at the word nodes of a subrecipe fit in the program**, when the words of its addresses have one
segment per letter and the targets of its transports are not empty. -/
theorem passPieces_fits {r : Recipe}
    (hlen : ∀ a ∈ r.addresses,
      (decoWordAt (Dd.prog p) (Dd.raOf p a) true).length = (Dd.segsAt p (Dd.raOf p a)).length)
    (htr : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l = transportLabel →
      Dd.segsAt p (Dd.raOf p t) ≠ []) :
    ∀ (r' : Recipe) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) → (∀ c ∈ leavesOf r', c ∈ leavesOf r) →
      ∀ x ∈ passPieces X NT Dd hpos transportLabel coreOf rail p r' offW, ∀ q ∈ x.2, RawFits (Dd.prog p) q := by
  have hlenb : ∀ a ∈ r.addresses, ∀ b : Bool,
      (decoWordAt (Dd.prog p) (Dd.raOf p a) b).length = (Dd.segsAt p (Dd.raOf p a)).length := by
    intro a ha b
    rw [← hlen a ha]
    cases b <;> simp [decoWordAt]
  intro r'
  induction r' with
  | coupon l s t =>
      intro offW haddr hleaves x hx q hq
      have htm : t ∈ r.addresses := haddr t (by simp [Expr.addresses])
      simp only [passPieces] at hx
      split_ifs at hx with hl1 htl
      · simp only [List.mem_singleton] at hx
        subst hx
        simp only [List.mem_singleton] at hq
        subst hq
        have hne := htr l s t (hleaves _ (by simp [leavesOf])) hl1 htl
        simp only [letterPiece, Bool.false_eq_true, ↓reduceIte, RawFits, hlenb t htm true]
        exact List.length_pos_of_ne_nil hne
      · split at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · simp only [RawFits, hlenb t htm true]
            omega
          · simp only [RawFits, hlenb t htm false, le_refl]
        · simp only [List.mem_singleton] at hx
          subst hx
          obtain ⟨j, hj, hqj⟩ := List.mem_flatMap.mp hq
          have hjl := List.mem_range.mp hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqj
          rcases hqj with rfl | rfl | rfl | rfl <;>
            simp only [letterPiece, Bool.false_eq_true, ↓reduceIte, RawFits, hlenb t htm true,
              hlenb t htm false] <;> omega
        · obtain ⟨e, -, rfl⟩ := Option.mem_toList.mp hx |> fun h => by
            simp only [Option.map_eq_some_iff] at h
            exact h
          simp only [List.mem_singleton] at hq
          subst hq
          trivial
      · exact absurd hx List.not_mem_nil
  | identity _ => intro _ _ _ x hx; exact absurd hx List.not_mem_nil
  | cup w =>
      intro offW haddr _ x hx q hq
      have hwm : w ∈ r.addresses := haddr w (by simp [Expr.addresses])
      simp only [passPieces, List.mem_singleton] at hx
      subst hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [RawFits, hlenb w hwm]
  | cap w =>
      intro offW haddr _ x hx q hq
      have hwm : w ∈ r.addresses := haddr w (by simp [Expr.addresses])
      simp only [passPieces] at hx
      split_ifs at hx
      · exact absurd hx List.not_mem_nil
      · simp only [List.mem_singleton] at hx
        subst hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [RawFits, hlenb w hwm]
  | comp f g ihf ihg =>
      intro offW haddr hleaves x hx
      simp only [passPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ihf offW (fun a ha => haddr a (by simp [Expr.addresses, ha]))
          (fun c hc => hleaves c (by simp [leavesOf, hc])) x hx
      · exact ihg _ (fun a ha => haddr a (by simp [Expr.addresses, ha]))
          (fun c hc => hleaves c (by simp [leavesOf, hc])) x hx
  | tensor f g ihf ihg =>
      intro offW haddr hleaves x hx
      simp only [passPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ihf offW (fun a ha => haddr a (by simp [Expr.addresses, ha]))
          (fun c hc => hleaves c (by simp [leavesOf, hc])) x hx
      · exact ihg _ (fun a ha => haddr a (by simp [Expr.addresses, ha]))
          (fun c hc => hleaves c (by simp [leavesOf, hc])) x hx

end Fits

section OriginFits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T hpos in
/-- The pieces of a port fit in the program, in both orientations of the port. -/
theorem portPieces_fits
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (q : ℕ × Bool) :
    (∀ x ∈ portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q,
        RawFits ((termDeco NT listOne tsrc rail p).prog p) x) ∧
      ∀ x ∈ portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q,
        RawFits ((termDeco NT listOne tsrc rail p).prog p) (mirrorPiece (portLen p q) x) := by
  have hF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  unfold portPieces
  cases hq : portVertex p q with
  | none => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | some vk =>
      obtain ⟨v, k⟩ := vk
      obtain ⟨hv, hk, hqe⟩ := portVertex_spec hq
      have hlen := length_portWord_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
        tsrc rail p hB hq
      have hsum : ((portRunsCut rail p v k).map fun a => a.2.1).sum = portLen p q := by
        rw [← length_runsList, portRunsCut, runsList_refineRuns, runsList_portRuns hF hRl hpr hv hk, hqe]
        simp
      have hlenb : ∀ b : Bool, (decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
          ((termDeco NT listOne tsrc rail p).addrOf p q.1) b).length = portLen p q := by
        intro b
        rw [← hlen]
        cases b <;> cases q.2 <;> simp [decoWordAt]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := mem_zip_runStarts_le 0 (portRunsCut rail p v k) y hy
        simp only [RawFits, hlenb]
        omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        simp only [mirrorPiece, RawFits, hlenb]
        omega

include T hpos in
/-- **The pieces at an origin of a key fit in the program.** -/
theorem originPieces_fits
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (o : KeyOrigin) :
    ∀ q ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      PieceFits ((termDeco NT listOne tsrc rail p).prog p) q := by
  have hpf := portPieces_fits X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hRl hpr
  cases o with
  | word vi k =>
      simp only [originPieces]
      cases hvt : (vertexAt p vi).1 with
      | inl c => exact fun _ h => absurd h List.not_mem_nil
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          refine pieceFits_numberPieces _ 0 _ fun q hq => ?_
          cases hl : (passPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p r 0).lookup k
            with
          | none => rw [hl] at hq; exact absurd hq List.not_mem_nil
          | some y =>
              rw [hl, Option.getD_some] at hq
              exact passPieces_fits X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
                (fun a ha => length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne
                  tsrc rail p hB hvi hvt ha)
                (fun l s t hc hl1 htl => transport_segs_ne_nil X NT carries tableSrc stripL transportLabel coreOf chartL
                  listOne tsrc rail p hB hvi hvt hc hl1 htl) r 0 (fun a ha => ha) (fun c hc => hc) (k, y)
                (mem_of_lookup _ k y hl) q hq
  | rotCup q P =>
      refine pieceFits_numberPieces _ 0 _ fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact (hpf q).2 y hy
      · exact (hpf q).1 x hx
  | rotCap q P =>
      refine pieceFits_numberPieces _ 0 _ fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact (hpf q).2 y hy
      · exact (hpf q).1 x hx
  | ribCap q₀ P₀ q₁ P₁ =>
      refine pieceFits_numberPieces _ 0 _ fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact (hpf q₀).1 x hx
      · exact (hpf q₁).1 x hx

end OriginFits

/-! ## The letters of the compact values at the keys -/

section KeyLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The letters of the selected word of a value without repeated reference are its letters.** -/
theorem map_fst_den_of_noDupRef (Q : DecoProgram) (D : DecoReading R) :
    ∀ σ : DecoSel R R.Perms, NoDupRef σ → (DecoSel.den Q D σ).map Sigma.fst = decoSelLetters D.lo Q σ
  | .lit _, _ => rfl
  | .ref j g b, _ => letters_den_ref Q D j g b
  | .cat x y, h => by
      rw [DecoSel.den_cat, List.map_append, map_fst_den_of_noDupRef Q D x h.1, map_fst_den_of_noDupRef Q D y h.2]
      rfl
  | .dupRef _ _ _ _, h => h.elim

/-- The letters of joined selections are the concatenated letters. -/
theorem decoSelLetters_joinSels {G : Type} (lo : Letter → Fin R.letters) (P : DecoProgram) :
    ∀ l : List (DecoSel R G), decoSelLetters lo P (joinSels l) = l.flatMap (decoSelLetters lo P)
  | [] => rfl
  | [x] => by simp [joinSels]
  | x :: y :: rest => by
      simp only [joinSels, decoSelLetters, decoSelLetters_joinSels lo P (y :: rest), List.flatMap_cons]

/-- A reading with a given letter map and given values of the decorations. -/
def readingWith (hpos : ∀ a, 0 < R.readerCount a) (lo : Letter → Fin R.letters) (dv : ℕ → R.Perms) :
    DecoReading R :=
  ⟨lo, fun _ a => ⟨0, hpos a⟩, dv⟩

/-- **The letters of the term of a segment** over the value word as decorated nodes are those of the selected letters
it reads off the values. -/
theorem decoSelLetters_segSel (hpos : ∀ a, 0 < R.readerCount a) (c : CutGraph.CutReads R) (hroot : c.root < c.wp.length)
    {sg : ReadSeg R} (hsg : sg ∈ c.segs) (lo : Letter → Fin R.letters) (leaf : ℕ → R.Perms) :
    decoSelLetters lo c.trans.1 (c.segSel sg) =
      (segLetters (readingWith hpos lo (groupWordValue c.members.1 leaf)) leaf (c.vals leaf) sg).map Sigma.fst := by
  have h := c.den_segSel hroot hsg leaf (readingWith hpos lo (groupWordValue c.members.1 leaf)) fun _ => rfl
  have hnd : NoDupRef ((c.segSel sg).map (groupWordValue c.members.1 leaf)) := by
    cases sg <;> trivial
  rw [← h, map_fst_den_of_noDupRef _ _ _ hnd, decoSelLetters_map]
  rfl

end KeyLetters

section BuildLookup

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The value of the positions with sharing at a key** read off the cut graph: the join of the readings of the
segments of the key. -/
theorem lookup_build_turns (c : CutReads R) (off : ℕ) :
    c.build.turns.lookup off = (c.keys.lookup off).map fun segs => joinSels (segs.map c.segSel) := by
  show (c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))).lookup off = _
  exact lookup_map_snd (fun segs => joinSels (segs.map c.segSel)) off c.keys

/-- **The value of the positions with sharing at an input** read off the cut graph: the reading of its segment. -/
theorem lookup_build_inputs (c : CutReads R) (off : ℕ) :
    c.build.inputs.lookup off = (c.inputs.lookup off).map c.segSel := by
  show (c.inputs.map fun t => (t.1, c.segSel t.2)).lookup off = _
  exact lookup_map_snd c.segSel off c.inputs

end BuildLookup

section KeyRoute

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **The pieces at a key read the letters of its value over the program with any standalone nodes after it**
(Lemma 14.34), rails included: the letters of the value of a key of the instrumented elimination are those of the pieces
at its origin, which fit in the program. -/
theorem piecesLetters_compactProg
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (S : SharedPositions R)
    (lo : Letter → Fin R.letters) {off : ℕ} {σ : DecoSel R AccTerm}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ) :
    ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
        (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).flatMap
        (pieceLetters lo (compactProg S ((termDeco NT listOne tsrc rail p).prog p))) =
      decoSelLetters lo ((termDeco NT listOne tsrc rail p).prog p) σ := by
  set D := readingWith hpos lo (fun _ => 1)
  have hkey := keyLetters_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hC hRl hpr hσ D (fun _ => 1)
  have hnd : NoDupRef (σ.map (AccTerm.eval (fun _ => (1 : R.Perms)) (fun _ => 1))) :=
    (noDupRef_map_iff _ σ).mpr (noDupRef_decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
      rail hσ)
  rw [map_fst_den_of_noDupRef _ _ _ hnd, decoSelLetters_map] at hkey
  have e : decoSelLetters lo ((termDeco NT listOne tsrc rail p).prog p) σ =
      ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
        (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).flatMap
        (pieceLetters lo ((termDeco NT listOne tsrc rail p).prog p)) := hkey
  rw [e]
  cases ho : ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
      off) with
  | none => rfl
  | some o =>
      simp only [Option.map_some, Option.getD_some]
      refine List.flatMap_congr fun q hq => ?_
      exact pieceLetters_compactProg S _ lo (originPieces_fits X NT T carries tableSrc stripL hpos transportLabel coreOf
        chartL listOne tsrc rail p hB hRl hpr o q hq)

include T in
/-- **The compact value of the positions with sharing at a key whose pieces carry no rail reads the letters of the
value of the elimination** (Lemmas 14.22 and 14.23), over the program with the standalone nodes after it. -/
theorem compactLetters_railFree
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (c : CutReads R)
    (hck : c.keys = (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
      fun t => (t.1, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2))
    (hroot : c.root < c.wp.length)
    (hsol : ∃ v, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
      (fun _ => (1 : R.Perms)) v ∧
        ∀ e ∈ endsOf rail p, (c.vals (fun _ => (1 : R.Perms)))[cutCoord rail p e false]? = some (v e))
    (lo : Letter → Fin R.letters) {off : ℕ} {σ : DecoSel R AccTerm}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hrf : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).any
        (pieceHasRail (compactProg c.build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false) :
    decoSelLetters lo (compactProg c.build ((termDeco NT listOne tsrc rail p).prog p))
        (((compactTurns c.build ((termDeco NT listOne tsrc rail p).prog p).length).lookup off).getD (.lit [])) =
      decoSelLetters lo ((termDeco NT listOne tsrc rail p).prog p) σ := by
  obtain ⟨o, ho⟩ := exists_lookup_of_keys _ _ hkeys.symm off σ hσ
  obtain ⟨v, hv, hvals⟩ := hsol
  have hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1 :=
    letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      (fun e he => by
        obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
        exact ⟨s, hs, hst, hl⟩) hv
  have hturn : (c.build.turns).lookup off =
      some (joinSels ((originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).map
        c.segSel)) := by
    show (c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))).lookup off = _
    have e1 : (c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))).lookup off =
        (c.keys.lookup off).map (fun s => joinSels (s.map c.segSel)) :=
      lookup_map_snd (fun s => joinSels (s.map c.segSel)) off c.keys
    have e2 : c.keys.lookup off =
        some (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o) := by
      rw [hck]
      exact (lookup_map_snd (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) off
        _).trans (by rw [ho]; rfl)
    rw [e1, e2]
    rfl
  have hkr : keyRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off =
      originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o := by
    simp only [keyRead, ho, Option.map_some, Option.getD_some]
  have hmemk : (off, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o) ∈
      c.keys := by
    rw [hck]
    exact List.mem_map.mpr ⟨(off, o), mem_of_lookup _ off o ho, rfl⟩
  have hsegs : ∀ sg ∈ originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      sg ∈ c.segs := fun sg hsg =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hmemk, hsg⟩)
  have hfits := originPieces_fits X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hRl hpr o
  rw [ho, Option.map_some, Option.getD_some, List.any_eq_false] at hrf
  have hrf' : ∀ q ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail q = false := fun q hq => by
    rw [← pieceHasRail_compactProg c.build _ rail (hfits q hq)]
    simpa using hrf q hq
  have hpieces := piecesLetters_compactProg X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
    tsrc rail p hB hC hRl hpr c.build lo hσ
  rw [ho, Option.map_some, Option.getD_some] at hpieces
  rw [lookup_compactTurns, hturn, Option.map_some, Option.getD_some, compactProg, decoSelLetters_placed,
    ← hpieces]
  show decoSelLetters lo c.trans.1 _ = _
  rw [decoSelLetters_joinSels, List.flatMap_map]
  have hseg' := List.flatMap_congr (l := originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
    rail p o) fun sg hsg => decoSelLetters_segSel hpos c hroot (hsegs sg hsg) lo (fun _ => 1)
  rw [hseg', originSegs_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hF hRl hpr hseg _ (fun _ => 1) hvals hlet hstart o
    (fun e d g he => hC.reads.1 off e d g (by rw [hkr]; exact List.mem_append_left _ he)) hrf']
  refine List.flatMap_congr fun q hq => ?_
  exact (pieceLetters_compactProg c.build _ lo (hfits q hq)).symm

end KeyRoute

/-! ## At the reads of the cut graph -/

section CutReadsOf

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (TP : TablePieces listOne tsrc)

/-- **The values of the reads of the cut graph are those of a solution at the coordinates of its ends off the
rails.** -/
theorem vals_cutReadsOf
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT Dd rail listOne tsrc p ss) (hrd : ReadsList NT Dd p rd)
    (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail
        p)
    (hpr : PortsOff rail p) (leaf : ℕ → R.Perms) :
    ∃ v, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v ∧
      ∀ e ∈ endsOf rail p, ((cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).vals
        leaf)[cutCoord rail p e false]? = some (v e) := by
  obtain ⟨v, hv, hvals, -⟩ := vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hF hRl hpr leaf (hC.sol leaf)
  exact ⟨v, hv, hvals⟩

/-- The root of the cut reads lies inside their program. -/
theorem root_cutReadsOf {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)} :
    (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).root <
      (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).wp.length :=
  valueWordF_root _

end CutReadsOf

section Exact

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- Looking up the origins gives the origin pieces of the key. -/
theorem lookup_origs {origs : List (ℕ × List (KeyPiece R))}
    (horigs : origs = (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
      fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2))
    (off : ℕ) :
    (origs.lookup off).getD [] =
      (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
        (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD [] := by
  rw [horigs, lookup_map_snd]

include T in
/-- **At a key whose pieces carry a rail the pieces read the letters of the value of the elimination with its rails**,
over the program with any standalone nodes after it. -/
theorem railKey_piecesLetters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (S : SharedPositions R)
    {origs : List (ℕ × List (KeyPiece R))}
    (horigs : origs = (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
      fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2))
    (lo : Letter → Fin R.letters) :
    ∀ off σ, (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
        some σ →
      ((origs.lookup off).getD []).any (pieceHasRail (compactProg S ((termDeco NT listOne tsrc rail p).prog p)) rail) =
        true →
      ((origs.lookup off).getD []).flatMap
          (pieceLetters lo (compactProg S ((termDeco NT listOne tsrc rail p).prog p))) =
        decoSelLetters lo ((termDeco NT listOne tsrc rail p).prog p) σ := by
  intro off σ hσ _
  rw [lookup_origs X NT T hpos transportLabel coreOf listOne tsrc rail p horigs off]
  exact piecesLetters_compactProg X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hC hRl hpr S lo hσ

include T in
/-- **At a key whose pieces carry no rail the compact value of the positions with sharing reads the letters of the
value of the elimination**, the reads of the cut graph from a starts list and read lists. -/
theorem railFreeKey_compactLetters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origs : List (ℕ × List (KeyPiece R))}
    (horigs : origs = (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
      fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2))
    (lo : Letter → Fin R.letters) :
    ∀ off σ, (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
        some σ →
      ((origs.lookup off).getD []).any (pieceHasRail (compactProg
        (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
          rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false →
      decoSelLetters lo (compactProg
          (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
            rd).build ((termDeco NT listOne tsrc rail p).prog p))
          (((compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length).lookup off).getD (.lit [])) =
        decoSelLetters lo ((termDeco NT listOne tsrc rail p).prog p) σ := by
  intro off σ hσ hrf
  rw [lookup_origs X NT T hpos transportLabel coreOf listOne tsrc rail p horigs off] at hrf
  exact compactLetters_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hC hF hRl hpr hseg hstart hkeys _ rfl
    (root_cutReadsOf X NT T _ hpos transportLabel coreOf rail listOne tsrc p TP)
    (vals_cutReadsOf X NT T _ hpos transportLabel coreOf rail listOne tsrc p TP hseg hss hrd hC hE hF hRl hpr
      (fun _ => 1)) lo hσ hrf

end Exact

/-! ## The solutions of the cut graph carry the labels of the program -/

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)


include T hpos in
/-- **The program's labels at the two ends of a ribbon letter are equal** (the label part of `cross_final`, at the
values read off the starting nodes). -/
theorem endLetter_cross_label
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    {e' : CEnd} (hc : crossPartner NT (termDeco NT listOne tsrc rail p) p v k i = some e') :
    (endLetter (termDeco NT listOne tsrc rail p) p e').2.1 =
      (endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p v k i)).2.1 := by
  have hPL := portLetters_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) hB
  set w := wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) with hw
  unfold crossPartner at hc
  split_ifs at hc with hrd
  obtain ⟨⟨u, k'⟩, hq', he'⟩ := Option.map_eq_some_iff.mp hc
  subst he'
  set q := portOf p v k with hqdef
  have hqv : portVertex p q = some (v, k) := portVertex_eq hB.ports hv hk
  have hpos' : ribbonPos p (q.1, !q.2) (ribbonPos p q i) = portLen p q - 1 - i := ribbonPos_dual q i
  simp only [hpos']
  have he : portEnd p q i = exposedEnd p v k i := by simp [portEnd, hqv]
  have he' : portEnd p (q.1, !q.2) (portLen p q - 1 - i) = exposedEnd p u k' (portLen p q - 1 - i) := by
    simp [portEnd, hq']
  obtain ⟨hlen, hlet⟩ := hPL q (v, k) hqv
  obtain ⟨-, hlet'⟩ := hPL (q.1, !q.2) (u, k') hq'
  have hn : portLen p (q.1, !q.2) = portLen p q := portLen_dual p q
  have hi' : portLen p q - 1 - i < portLen p (q.1, !q.2) := by rw [hn]; omega
  have h1 := hlet i hi
  have h2 := hlet' (portLen p q - 1 - i) hi'
  have hg : ((termDeco NT listOne tsrc rail p).portSegs p (q.1, !q.2)).getD (portLen p q - 1 - i)
      (0, false, false, 0) =
        dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)) := by
    rw [portSegs_flip, ← hlen]
    exact getD_dualSegs _ (by rw [hlen]; exact hi)
  rw [hg, he'] at h2
  rw [he] at h1
  obtain ⟨l, hl⟩ : ∃ l, ((termDeco NT listOne tsrc rail p).prog p).node
      (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).1 = .letter l := by
    have hjs : i < ((termDeco NT listOne tsrc rail p).portSegs p q).length := by rw [hlen]; exact hi
    obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal (List.getElem_mem hjs)
    obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
    refine ⟨l, ?_⟩
    rw [List.getD_eq_getElem _ _ hjs, hsx]
    exact hl
  rw [decoWordAt_of_letter hl] at h1
  have h2' : decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).1
      (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).2.1 =
      [orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
        (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))].reverse.map
        DecoLetter.dual := by
    have e1 : (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).1 =
        (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).1 := rfl
    have e2 : (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).2.1 =
        !(((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).2.1 := rfl
    rw [e1, e2, decoWordAt_not, decoWordAt_of_letter hl]
  rw [h2'] at h2
  have h2s : [DecoLetter.dual (orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
      (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)))] =
      [(if endBit (exposedEnd p u k' (portLen p q - 1 - i)) then (w (exposedEnd p u k' (portLen p q - 1 - i))).1
        else dualLetter (w (exposedEnd p u k' (portLen p q - 1 - i))).1,
        (w (exposedEnd p u k' (portLen p q - 1 - i))).2.1, [])] := by
    simpa using h2
  obtain ⟨-, hL2⟩ := letter_cross h1 h2s (by simp)
  exact hL2

include T hpos in
/-- **Across a join the program's label is unchanged**: at a join of an owner, and across the ribbon at a target end of
an owner or at an end of a coupon node. -/
theorem endLetter_bPartner_label
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {e e' : CEnd} (he : e ∈ endsOf (fun _ => false) p)
    (hb : bPartner NT (termDeco NT listOne tsrc rail p) listOne tsrc p e = some e') :
    (endLetter (termDeco NT listOne tsrc rail p) p e').2.1 = (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 := by
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  cases e with
  | own x b =>
      rcases hown : ownerOf p x.1 with _ | ⟨i, r⟩
      · simp [bPartner, hown] at hb
      · rcases hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) with _ | e''
        · simp only [bPartner, hown, hj] at hb
          rcases hrp : recPort p x b with _ | ⟨v, k, i'⟩
          · simp [hrp] at hb
          · simp only [hrp, Option.bind_some] at hb
            obtain ⟨r', hown', hk, hi', hget⟩ := recPort_spec hrp
            rw [hown] at hown'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
            obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
            obtain ⟨hlt, hex⟩ := exposedEnd_owner hPF hi hr hk hi'
            have hxb : (Expr.tgtEnds p.1.1 r)[portOffset p i k + i'] = (x, b) := by
              rw [List.getElem?_eq_getElem hlt] at hget
              exact Option.some.inj hget
            have hc := endLetter_cross_label X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
              listOne tsrc rail p hB hi hk hi' hb
            rw [hex, hxb] at hc
            exact hc
        · simp only [bPartner, hown, hj] at hb
          obtain rfl := Option.some.inj hb
          obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
          exact (endLetter_join X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB
            (vertexAt_mem p hi) hr hj).2
  | term v k i =>
      obtain ⟨hv, ⟨l, hl⟩, hk, hi, -⟩ := mem_endsOf_term.mp he
      have hc := endLetter_cross_label X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc
        rail p hB hv hk hi hb
      rw [exposedEnd_inl hl] at hc
      exact hc

/-- **Linked ends agree on carrying the program's labels.** -/
theorem labels_linked
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {leaf : ℕ → R.Perms} {v : CEnd → CutVal R}
    (hv : PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v)
    {e s : CEnd} (h : Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s) :
    ((v e).2.1 = (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 ↔
      (v s).2.1 = (endLetter (termDeco NT listOne tsrc rail p) p s).2.1) := by
  unfold Linked at h
  induction h with
  | rel x y hxy =>
      obtain ⟨hx, ha | hb⟩ := hxy
      · rw [hv.letter x hx y ha, endLetter_aPartner listOne tsrc rail p ha]
      · rw [hv.join x hx y hb, endLetter_bPartner_label X NT T carries tableSrc stripL hpos transportLabel coreOf
          chartL listOne tsrc rail p hB hx hb]
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every solution of the cut graph carries the program's labels at the ends** (Lemma 14.34): every end is linked to
a starting end, whose value carries its label of the program. -/
theorem labels_pathSol
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p s ∧
        Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s)
    {leaf : ℕ → R.Perms} {v : CEnd → CutVal R}
    (hv : PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    ∀ e ∈ endsOf (fun _ => false) p, (v e).2.1 = (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 := by
  intro e he
  obtain ⟨s, hs, hst, hl⟩ := hstarts e he
  refine (labels_linked X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hv
    hl).mpr ?_
  rw [hv.start s hs hst]
  rfl


end Labels

/-! ## The letters read at the nodes of the runs are letters of the program -/

section RunNodeLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T hpos in
/-- **The letter of the program at an end is a letter of the program read at a node.** -/
theorem endLetter_mem_decoWordAt
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    {e : CEnd} (he : e ∈ endsOf rail p) :
    ∃ (j : ℕ) (b : Bool), endLetter (termDeco NT listOne tsrc rail p) p e ∈
      decoWordAt ((termDeco NT listOne tsrc rail p).prog p) j b := by
  cases e with
  | own x b =>
      obtain ⟨vi, r, hvi, hr, hx, -⟩ := (mem_endsOf_own (rail := rail) (p := p)).mp he
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
      obtain ⟨hxa1, hxa2⟩ := (Expr.mem_posWord p.1.1).mp hxa
      have hlen := length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p
        hB hvi hr ha
      have hl : x.2 < (decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
          ((termDeco NT listOne tsrc rail p).raOf p x.1) true).length := by
        rw [hxa1, hlen, hseg vi hvi r hr a ha]
        exact hxa2
      refine ⟨(termDeco NT listOne tsrc rail p).raOf p x.1, true, ?_⟩
      simp only [endLetter, List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
  | term v k i =>
      obtain ⟨hv, -, hk, hi, -⟩ := (mem_endsOf_term (rail := rail) (p := p)).mp he
      have hq := portVertex_eq hB.ports hv hk
      have hlen := length_portWord_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
        tsrc rail p hB hq
      have hl : i < (decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
          ((termDeco NT listOne tsrc rail p).addrOf p (portOf p v k).1) (!(portOf p v k).2)).length := by
        rw [hlen]
        exact hi
      refine ⟨(termDeco NT listOne tsrc rail p).addrOf p (portOf p v k).1, !(portOf p v k).2, ?_⟩
      simp only [endLetter, List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl

include T in
/-- **Every letter read at the node of a run of the positions with sharing is a letter of the program read at a
node, with its label, up to the dual** (Lemma 14.34): the letters of the values are the letters of the program at the
ends, and their labels the labels of the program there. -/
theorem runNode_letters_read
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) :
    ∀ (s n : ℕ) (rev dual : Bool) (g : AccTerm), ReadSeg.run s n rev dual g ∈
        (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
          rd).segs →
      ∀ u ∈ decoWordAt (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).trans.1
        (runNode ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
            TP ss rd).runEntry (s, n)).1
          ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
            rd).runEntry (s, n)).2.1 rev dual) (!rev),
        ∃ (j : ℕ) (b : Bool) (t : DecoLetter), t ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p) j b ∧
          t.2.1 = u.2.1 ∧ (u.1 = t.1 ∨ u.1 = dualLetter t.1) := by
  intro s n rev dual g hg u hu
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  set S := cutSystemOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hS
  have hroot := root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    TP (ss := ss) (rd := rd)
  have hR := realizes_cutSystemOf (TP := TP) hseg hss hrd hC hE hF hRl hpr
  rw [c.decoWordAt_runNode hroot (c.mem_runKeys_of_run hg) rev dual] at hu
  -- `u` is a letter of the decorated word of the node of the values, possibly dualized
  obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ∈ c.trans.1.word c.rootNode, u = (if dual then dualLetter t₀.1 else t₀.1, t₀.2) := by
    simp only [CutReads.runDecoWord, List.mem_map] at hu
    obtain ⟨t₀, ht₀, rfl⟩ := hu
    refine ⟨t₀, ?_, rfl⟩
    split_ifs at ht₀
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp ht₀))
    · exact List.mem_of_mem_drop (List.mem_of_mem_take ht₀)
  -- its value is the value of an end
  obtain ⟨v, hv⟩ := hC.sol (fun _ => (1 : R.Perms))
  have hw : opVals S (fun _ => (1 : R.Perms)) = doubled rail S p (cutCoord rail p) v :=
    valueWord_eq_of_solves hR.wf (CutCode.eval (fun _ => (1 : R.Perms))) (fun _ => ((0, false), (0, 0), 1))
      (constMet_of_realizes hC hE hR (fun _ => (1 : R.Perms))) (length_doubled v) (solves_doubled hE hR hv)
  have hvalsEq : c.vals (fun _ => (1 : R.Perms)) = opVals S (fun _ => (1 : R.Perms)) :=
    valueWordF_word hR.wf (CutCode.eval (fun _ => (1 : R.Perms))) unitVal
  have hmem : evalDeco (groupWordValue c.members.1 (fun _ => (1 : R.Perms))) t₀ ∈ c.vals (fun _ => (1 : R.Perms)) := by
    rw [← c.word_rootNode hroot (fun _ => (1 : R.Perms))]
    exact List.mem_map_of_mem ht₀
  rw [hvalsEq, hw] at hmem
  simp only [doubled, List.mem_ofFn] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hex : ∃ e ∈ endsOf rail p, ∃ u, cutCoord rail p e u = (x : ℕ) := hR.onto x x.2
  have he : endAt rail p (cutCoord rail p) x ∈ endsOf rail p := by
    unfold endAt
    rw [dite_eq_left hex]
    exact hex.choose_spec.1
  set e := endAt rail p (cutCoord rail p) x
  have hall : e ∈ endsOf (fun _ => false) p := mem_endsOf_all he
  have hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p s ∧
        Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s := fun e he => by
    obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
    exact ⟨s, hs, hst, hl⟩
  have hl1 := letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hstarts hv e hall
  have hl2 := labels_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hstarts hv e hall
  have h1 : t₀.1 = (v e).1 := by rw [hx]; rfl
  have h2 : t₀.2.1 = (v e).2.1 := by rw [hx]; rfl
  obtain ⟨j, b, hjb⟩ := endLetter_mem_decoWordAt X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hseg he
  refine ⟨j, b, endLetter (termDeco NT listOne tsrc rail p) p e, hjb, ?_, ?_⟩
  · show _ = t₀.2.1
    rw [h2, hl2]
  · rw [h1, hl1]
    cases dual
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Being a letter or its dual is transitive. -/
theorem eq_or_dualLetter_trans {x y z : Letter} (h1 : x = y ∨ x = dualLetter y) (h2 : y = z ∨ y = dualLetter z) :
    x = z ∨ x = dualLetter z := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (by simp [dualLetter])

/-- A letter read at a node of a program is a letter of the word of the node, up to the dual, with its label. -/
theorem exists_mem_word_of_mem_decoWordAt {P : DecoProgram} {j : ℕ} {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt P j b) : ∃ t ∈ P.word j, (u.1 = t.1 ∨ u.1 = dualLetter t.1) ∧ u.2.1 = t.2.1 := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact ⟨t, ht, Or.inr rfl, rfl⟩
  · simp only [decoWordAt, ↓reduceIte] at hu
    exact ⟨u, hu, Or.inl rfl, rfl⟩

include T in
/-- **The letters read at the nodes of the runs are letters of letter nodes** (Lemma 14.34): every letter read at the
node of a slice of a run of the positions with sharing, in either orientation, is the letter of a letter node of the
program, with its label, up to the dual. -/
theorem runNode_letterNodes
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) :
    ∀ (j : ℕ) (b : Bool), (∃ (s n : ℕ) (rev dual : Bool) (g : AccTerm), ReadSeg.run s n rev dual g ∈
        (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
          rd).segs ∧
        j = runNode ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
            p TP ss rd).runEntry (s, n)).1
          ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
            rd).runEntry (s, n)).2.1 rev dual) →
      ∀ u ∈ decoWordAt (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).build.extra j b,
        ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ (termDeco NT listOne tsrc rail p).prog p ∧
          (u.1 = q.1 ∨ u.1 = dualLetter q.1) ∧ u.2.1 = q.2 := by
  rintro j b ⟨s, n, rev, dual, g, hg, rfl⟩ u hu
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  -- the letter read in the orientation of the run
  have hor : ∃ u' ∈ decoWordAt c.trans.1 (runNode (c.runEntry (s, n)).1 (c.runEntry (s, n)).2.1 rev dual) (!rev),
      u.2.1 = u'.2.1 ∧ (u.1 = u'.1 ∨ u.1 = dualLetter u'.1) := by
    by_cases hb : b = !rev
    · subst hb
      exact ⟨u, hu, rfl, Or.inl rfl⟩
    · have hb' : b = !(!rev) := by cases b <;> cases rev <;> simp_all
      have hu2 : u ∈ decoWordAt c.trans.1 (runNode (c.runEntry (s, n)).1 (c.runEntry (s, n)).2.1 rev dual)
          (!(!rev)) := hb' ▸ hu
      rw [decoWordAt_not] at hu2
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu2
      exact ⟨u', List.mem_reverse.mp hu', rfl, Or.inr rfl⟩
  obtain ⟨u', hu', hl', hd'⟩ := hor
  obtain ⟨j', b', t, ht, htl, htd⟩ := runNode_letters_read X NT T carries tableSrc stripL hpos transportLabel coreOf
    chartL listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd s n rev dual g hg u' hu'
  obtain ⟨t', ht', ht'd, ht'l⟩ := exists_mem_word_of_mem_decoWordAt ht
  obtain ⟨q, hq, hqd, hql⟩ := exists_letterNode_of_mem_word _ j' t' ht'
  exact ⟨q, hq, eq_or_dualLetter_trans hd' (eq_or_dualLetter_trans htd (eq_or_dualLetter_trans ht'd hqd)),
    hl'.trans (htl.symm.trans (ht'l.trans hql))⟩

end RunNodeLetters

end CutGraph

end SymPlGH.Record.Direct
