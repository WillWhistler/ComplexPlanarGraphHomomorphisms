module

public import SymPlGH.Even.Direct.RecipeTableJoins
public import SymPlGH.Even.Direct.Replay.ReplayTransportStart
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFlows
public import SymPlGH.Even.Direct.IslandConn
public import SymPlGH.Even.Direct.OwnerCircleLinks

/-!
# The tables of the route realize their joins

Lemma 14.23 (a strand is a path of one letter through the continuations), Lemma 14.34 (the position of a strand is
unchanged through the continuations; the bounded ends of a transport) and Lemma 14.37 (the transports, the strips and
the leaves of the island cores).

The readers of the fresh outputs of a table are a layer of identities and of readers of one letter
(`FreshLayerOne`): an identity keeps the positions of its inputs, a reader starts its letter at its variable
(`outOrigins_freshLayerOne`). The readers of the read inputs of a transport read its old current, the last piece of its
source, and keep the travelling letters (`outOrigins_inRead_init`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Fresh

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)

/-- **A layer of fresh readers of one letter each**: identities, readers of a port of one letter, side by side. -/
inductive FreshLayerOne : CExpr R.signature → Prop
  | id (q : ℕ × Bool) : FreshLayerOne (.identity q)
  | read (q : ℕ × Bool) (a : Fin R.letters) (h : (portWordAt ws q).length = 1) :
      FreshLayerOne (.comp (.identity q) (.read a))
  | tensor {f g : CExpr R.signature} : FreshLayerOne f → FreshLayerOne g → FreshLayerOne (.tensor f g)

variable {X ws letterCup tabOrig}

/-- A layer of fresh readers of one letter has as many outputs as inputs. -/
theorem length_outOrigins_freshLayerOne {r : CExpr R.signature} (h : FreshLayerOne ws r) (vb tb : ℕ) :
    (outOrigins X ws letterCup tabOrig r vb tb).length = inLen ws r := by
  induction h generalizing vb tb with
  | id q => simp [outOrigins, inLen]
  | read q a hq => simp [outOrigins, inLen, hq]
  | tensor _ _ ihf ihg => simp [outOrigins, inLen, ihf, ihg]

/-- **Identities side by side keep their inputs.** -/
theorem outOrigins_tensorList_ids : ∀ (cs : List ℕ) (r : CExpr R.signature),
    tensorList (cs.map fun c => (CExpr.identity (c, false) : CExpr R.signature)) = some r → ∀ vb tb q,
      q < inLen ws r → (outOrigins X ws letterCup tabOrig r vb tb).getD q .occOut = .inp q
  | [], _, h, _, _, _, _ => by simp [tensorList] at h
  | [c], r, h, vb, tb, q, hq => by
      simp only [List.map_cons, List.map_nil, tensorList, Option.some.injEq] at h
      subst h
      simp only [inLen] at hq
      simp only [outOrigins]
      rw [List.getD_eq_getElem _ _ (by simpa using hq)]
      simp
  | c :: c' :: cs, r, h, vb, tb, q, hq => by
      simp only [List.map_cons, tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      have ih := outOrigins_tensorList_ids (c' :: cs) r' (by simpa using hr')
      simp only [inLen] at hq
      simp only [outOrigins]
      by_cases hc : q < (portWordAt ws (c, false)).length
      · rw [List.getD_append _ _ _ _ (by simpa using hc), List.getD_eq_getElem _ _ (by simpa using hc)]
        simp
      · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map, List.length_range]; omega),
          List.length_map, List.length_range]
        have hlt : q - (portWordAt ws (c, false)).length < inLen ws r' := by omega
        have h1 := ih (vb + nVars (CExpr.identity (c, false) : CExpr R.signature))
          (tb + nTurns X ws letterCup (CExpr.identity (c, false))) _ hlt
        have hl' : q - (portWordAt ws (c, false)).length < (outOrigins X ws letterCup tabOrig r'
            (vb + nVars (CExpr.identity (c, false) : CExpr R.signature))
            (tb + nTurns X ws letterCup (CExpr.identity (c, false)))).length := by
          by_contra hn
          rw [List.getD_eq_default _ _ (by omega)] at h1
          cases h1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hl'), List.getElem_map]
        rw [List.getD_eq_getElem _ _ hl'] at h1
        rw [h1]
        simp only [PosSrc.shiftInp, inLen]
        congr 1
        omega

/-- The pieces of a target none of which is fresh are identities. -/
theorem zipWith_freshPiece_false (rl : Letter → Fin R.letters) : ∀ cs : List ℕ,
    List.zipWith (freshPiece (S := R.signature) rl ws) (List.replicate cs.length false) cs =
      cs.map fun c => (CExpr.identity (c, false) : CExpr R.signature)
  | [] => rfl
  | d :: ds => by
      simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons,
        zipWith_freshPiece_false rl ds]
      simp [freshPiece]

end Fresh

section FreshRead

variable (X : CompressedExpansion R.signature) {ws : WordProgram}
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)

/-- **The readers of the fresh outputs of a table of the route keep every output but the first** (Lemma 14.34): only the
first piece of the target of a table may be fresh, and it is one letter when it is. -/
theorem outOrigins_freshRead_tail {NT : NodeTables R.signature} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {l s t : ℕ}
    (hhead : headFresh transportLabel coreOf chartL l = true →
      ∃ c cs, spinePieces ws t = c :: cs ∧ (ws.word c).length = 1)
    {r : CExpr R.signature} (h : freshReadOf NT ws l s t = some r) (vb tb q : ℕ) (hq : 0 < q)
    (hqlt : q < inLen ws r) : (outOrigins X ws letterCup tabOrig r vb tb).getD q .occOut = .inp q := by
  unfold freshReadOf pieceFlags at h
  rw [hNT, routeFreshFlags_eq] at h
  split_ifs at h with hany
  obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, id_eq] at hbt
  obtain ⟨c, cs, hsp, hc1⟩ := hhead hbt.2
  rw [hsp] at h
  have hflags : ((List.range (c :: cs).length).map fun j => decide (j = 0) &&
      headFresh transportLabel coreOf chartL l) = true :: List.replicate cs.length false := by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [hbt.2]
    simp [Function.comp_def, List.map_const']
  rw [hflags] at h
  simp only [List.zipWith_cons_cons] at h
  rw [zipWith_freshPiece_false NT.readLetter cs] at h
  have hc : (portWordAt ws (c, false)).length = 1 := by simpa [portWordAt] using hc1
  cases cs with
  | nil =>
      simp only [List.map_nil, tensorList, Option.some.injEq, freshPiece, ↓reduceIte] at h
      subst h
      simp only [inLen, hc] at hqlt
      omega
  | cons d ds =>
      simp only [List.map_cons, tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      simp only [freshPiece, ↓reduceIte] at hr' ⊢
      have hr'' : tensorList ((d :: ds).map fun c => (CExpr.identity (c, false) : CExpr R.signature)) = some r' := by
        simpa using hr'
      have key : ∀ vb' tb', ∀ q' < inLen ws r', (List.map (PosSrc.shiftInp 1)
          (outOrigins X ws letterCup tabOrig r' vb' tb')).getD q' .occOut = .inp (q' + 1) := by
        intro vb' tb' q' hq'
        have h1 := outOrigins_tensorList_ids (X := X) (ws := ws) (letterCup := letterCup) (tabOrig := tabOrig)
          (d :: ds) r' hr'' vb' tb' q' hq'
        have hl' : q' < (outOrigins X ws letterCup tabOrig r' vb' tb').length := by
          by_contra hn
          rw [List.getD_eq_default _ _ (by omega)] at h1
          cases h1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hl'), List.getElem_map]
        rw [List.getD_eq_getElem _ _ hl'] at h1
        rw [h1]
        rfl
      simp only [inLen, freshPiece, ↓reduceIte, hc] at hqlt
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [outOrigins, PosSrc.through, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.getD_cons_succ, inLen, hc]
      exact key _ _ q' (by omega)

/-- **Identities side by side, followed by one more expression, keep the inputs of the identities.** -/
theorem outOrigins_tensorList_idsLast (a : CExpr R.signature) : ∀ (cs : List ℕ) (r : CExpr R.signature),
    tensorList ((cs.map fun c => (CExpr.identity (c, false) : CExpr R.signature)) ++ [a]) = some r → ∀ vb tb q,
      q < (cs.flatMap ws.word).length → (outOrigins X ws letterCup tabOrig r vb tb).getD q .occOut = .inp q
  | [], _, _, _, _, q, hq => by simp at hq
  | c :: cs, r, h, vb, tb, q, hq => by
      have hne : (cs.map fun c => (CExpr.identity (c, false) : CExpr R.signature)) ++ [a] ≠ [] := by simp
      obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hne
      rw [List.map_cons, List.cons_append, hyr] at h
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      rw [← hyr] at hr'
      have hwc : (portWordAt ws (c, false)).length = (ws.word c).length := by simp [portWordAt]
      rw [List.flatMap_cons, List.length_append] at hq
      simp only [outOrigins]
      by_cases hc : q < (portWordAt ws (c, false)).length
      · rw [List.getD_append _ _ _ _ (by simpa using hc), List.getD_eq_getElem _ _ (by simpa using hc)]
        simp
      · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map, List.length_range]; omega),
          List.length_map, List.length_range]
        have h1 := outOrigins_tensorList_idsLast a cs r' hr'
          (vb + nVars (CExpr.identity (c, false) : CExpr R.signature))
          (tb + nTurns X ws letterCup (CExpr.identity (c, false))) (q - (portWordAt ws (c, false)).length)
          (by omega)
        have hl' : q - (portWordAt ws (c, false)).length < (outOrigins X ws letterCup tabOrig r'
            (vb + nVars (CExpr.identity (c, false) : CExpr R.signature))
            (tb + nTurns X ws letterCup (CExpr.identity (c, false)))).length := by
          by_contra hn
          rw [List.getD_eq_default _ _ (by omega)] at h1
          cases h1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hl'), List.getElem_map]
        rw [List.getD_eq_getElem _ _ hl'] at h1
        rw [h1]
        simp only [PosSrc.shiftInp, inLen]
        congr 1
        omega

/-- **The readers of the read inputs of a transport of the route keep every input but the last** (Lemma 14.34): only the
last piece of the source of a transport is read, and it is one letter. -/
theorem outOrigins_inRead_init {NT : NodeTables R.signature} {transportLabel : ℕ}
    (hIn : NT.inFlags = routeInFlags transportLabel) {l s t : ℕ}
    (hlast : ∃ init c, spinePieces ws s = init ++ [c] ∧ (ws.word c).length = 1)
    {ri : CExpr R.signature} (h : inReadOf NT ws l s t = some ri) (vb tb q : ℕ) (hq : q + 1 < (ws.word s).length) :
    (outOrigins X ws letterCup tabOrig ri vb tb).getD q .occOut = .inp q := by
  obtain ⟨init, c, hsp, hc1⟩ := hlast
  have hri := (inReadOf_some h).2.2
  by_cases hl : l = transportLabel
  · have hflags : pieceInFlags NT ws l s t = List.replicate init.length false ++ [true] := by
      have hlen : (pieceInFlags NT ws l s t).length = init.length + 1 := by simp [pieceInFlags, hsp]
      apply List.ext_getElem (by simp [hlen])
      intro j h1 _
      have hj : j < (spinePieces ws s).length := by
        rw [hsp, List.length_append, List.length_singleton]
        omega
      have e1 : (pieceInFlags NT ws l s t)[j] = decide (j + 1 = init.length + 1) := by
        simp only [pieceInFlags, List.getElem_map, List.getElem_range, hIn]
        rw [getD_routeInFlags _ _ _ _ _ hl hj, hsp, List.length_append, List.length_singleton]
      rw [e1]
      by_cases hji : j < init.length
      · rw [List.getElem_append_left (by simpa using hji), List.getElem_replicate]
        simp only [decide_eq_false_iff_not]
        omega
      · have hje : j = init.length := by omega
        subst hje
        rw [List.getElem_append_right (by simp)]
        simp
    rw [hflags, hsp, List.zipWith_append (by simp), zipWith_freshPiece_false NT.readLetter init] at hri
    refine outOrigins_tensorList_idsLast X letterCup tabOrig (freshPiece NT.readLetter ws true c) init ri
      (by simpa using hri) vb tb q ?_
    have hw : (ws.word s).length = (init.flatMap ws.word).length + 1 := by
      rw [← flatMap_spinePieces, hsp, List.flatMap_append, List.length_append, List.flatMap_singleton, hc1]
    omega
  · have hnone : inReadOf NT ws l s t = none :=
      inReadOf_eq_none fun ns nt b hb => by simp [hIn, routeInFlags, hl] at hb
    rw [hnone] at h
    cases h

omit X letterCup tabOrig in
/-- Expressions side by side read the inputs of all of them. -/
theorem inLen_tensorList : ∀ (cs : List (CExpr R.signature)) (r : CExpr R.signature), tensorList cs = some r →
    inLen ws r = (cs.map (inLen ws)).sum
  | [], _, h => by simp [tensorList] at h
  | [c], r, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      simp
  | c :: c' :: cs, r, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      have ih := inLen_tensorList (c' :: cs) r' (by simpa [tensorList] using hr')
      simp only [inLen, ih, List.map_cons, List.sum_cons]

omit X letterCup tabOrig in
/-- **The readers of the fresh outputs of a table read its whole target.** -/
theorem inLen_freshReadOf {NT : NodeTables R.signature} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {l s t : ℕ}
    {r : CExpr R.signature} (h : freshReadOf NT ws l s t = some r) : inLen ws r = (ws.word t).length := by
  unfold freshReadOf at h
  split_ifs at h
  rw [inLen_tensorList _ r h, ← flatMap_spinePieces ws t, List.length_flatMap]
  have hlen : (pieceFlags NT ws l s t).length = (spinePieces ws t).length := by
    simp [pieceFlags, hNT]
  generalize pieceFlags NT ws l s t = fl at hlen
  generalize spinePieces ws t = ps at hlen
  induction ps generalizing fl with
  | nil => cases fl <;> simp_all
  | cons c ps ih =>
      cases fl with
      | nil => simp at hlen
      | cons b fl =>
          simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, inLen_freshPiece]
          rw [ih fl (by simpa using hlen)]

end FreshRead

/-! ## The origins of the tables of the route -/

/-- **The origins of the tables of the route** (Lemmas 14.34 and 14.37), read off the label and the
ports: at a transport the new current at its turn slot and the travelling letters at their inputs; at a strip of an
island core the read gate of its far word; at a leaf of an island core the slots of its read cups; elsewhere no
origin. -/
def routeTabOrig (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) :
    List PosSrc :=
  if l = transportLabel then .turn 0 :: (List.range ((portWordAt ws s).length - 1)).map .inp
  else match coreOf l with
    | some (.sl _) => slOrig (portWordAt ws s) (portWordAt ws t)
    | some (.dl _) => dlOrig (portWordAt ws t).length
    | _ => List.replicate (portWordAt ws t).length .occOut

/-- **The links of the tables of the route**: none at a transport, the bends of the far letters at a strip of an island
core, the passages of the letters at a leaf of an island core, none elsewhere. -/
def routeTabSteps (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (ws : WordProgram) (l : ℕ) (_s t : ℕ × Bool) :
    List (PosSrc × PosSrc) :=
  if l = transportLabel then []
  else match coreOf l with
    | some (.sl _) => slSteps (portWordAt ws t)
    | some (.dl _) => dlSteps (portWordAt ws t).length
    | _ => []

/-- The origins of the transport table are the turn `0` followed by the inputs at the indices below
    the length of the source port word minus one. -/
theorem routeTabOrig_transport {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {ws : WordProgram} {l : ℕ}
    (hl : l = transportLabel) (s t : ℕ × Bool) :
    routeTabOrig transportLabel coreOf ws l s t = .turn 0 :: (List.range ((portWordAt ws s).length - 1)).map .inp := by
  simp [routeTabOrig, hl]

/-- The transport table has no strand steps. -/
theorem routeTabSteps_transport {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {ws : WordProgram} {l : ℕ}
    (hl : l = transportLabel) (s t : ℕ × Bool) : routeTabSteps transportLabel coreOf ws l s t = [] := by
  simp [routeTabSteps, hl]

section Letters

variable (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- A letter whose segment reads one compiled letter has a run of one letter. -/
theorem letLen_eq_one {x : ℕ × ℕ} (h : ∀ σ ∈ segs (ra x.1), segWidth ws σ = 1)
    (hx : x.2 < (segs (ra x.1)).length) : letLen ws ra segs x = 1 := by
  unfold letLen
  rw [List.getD_eq_getElem _ _ hx]
  exact h _ (List.getElem_mem hx)

/-- On segments of one compiled letter each, the letter `i` starts at the compiled place `i`. -/
theorem letPos_eq_index {a i : ℕ} (h : ∀ σ ∈ segs (ra a), segWidth ws σ = 1) (hi : i ≤ (segs (ra a)).length) :
    letPos ws ra segs (a, i) = i := by
  unfold letPos
  have hmap : ((segs (ra a)).take i).map (segWidth ws) = List.replicate i 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [Nat.min_eq_left hi], fun b hb => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hb
    exact h σ (List.mem_of_mem_take hσ)
  dsimp only
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]

end Letters

/-! ## The transports of the route -/

section TransportRoute

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool) (free : List ℕ) (ws0 : WordProgram) (listOne : ℕ → Bool)
  {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}

/-- **A transport of the route realizes its joins, and its continued outputs keep their origins in every context**
(Section 14 and Lemmas 14.34 and 14.37): its source is the travelling word followed by one segment of the current and
its
target one segment of the new current followed by the same travelling word, each segment one compiled letter; only the
first piece of its target and the last piece of its source may be read, and they are one letter. -/
theorem transport_route {l s t : ℕ} (hst : s ≠ t) (hl : l = transportLabel) (hL : NT.listOne l = true)
    (hl1 : listOne l = true) (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hhead : headFresh transportLabel coreOf chartL l = true →
      ∃ c cs, spinePieces ws (ra t) = c :: cs ∧ (ws.word c).length = 1)
    (hlast : ∃ init c, spinePieces ws (ra s) = init ++ [c] ∧ (ws.word c).length = 1)
    {Xs : List (ℕ × Bool × Bool × ℕ)} {μ ν : ℕ × Bool × Bool × ℕ}
    (hsa : segs (ra s) = Xs ++ [μ]) (hsb : segs (ra t) = ν :: Xs)
    (hone : ∀ σ ∈ segs (ra s) ++ segs (ra t), segWidth ws σ = 1)
    (hsw : (ws.word (ra s)).length = (segs (ra s)).length) (htw : (ws.word (ra t)).length = (segs (ra t)).length)
    (hlenS : (segs (ra s)).length = (ws0.word s).length) (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (S : ℕ × ℕ → Prop) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries (routeTabOrig transportLabel coreOf ws)
        (routeTabSteps transportLabel coreOf ws) free ws0 listOne (letterSrcAt transportLabel coreOf) S (l, s, t) ∧
      ∀ j, 0 < j → j < (ws0.word t).length → ∀ k < letLen ws ra segs (t, j), ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup (routeTabOrig transportLabel coreOf ws) ws0 listOne
          (letterSrcAt transportLabel coreOf) (l, s, t) (t, j) k vb tb := by
  have hoS : ∀ σ ∈ segs (ra s), segWidth ws σ = 1 := fun σ h => hone σ (List.mem_append_left _ h)
  have hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1 := fun σ h => hone σ (List.mem_append_right _ h)
  have hXs : (segs (ra s)).length = Xs.length + 1 := by rw [hsa]; simp
  have hXt : (segs (ra t)).length = Xs.length + 1 := by rw [hsb]; simp
  have hsrc : ∀ j, letterSrcAt transportLabel coreOf l (ws0.word s).length (ws0.word t).length j =
      if j = 0 then none else some (j - 1) := fun j => by simp [letterSrcAt, tableSrcAt, hl]
  have hlen : (ws0.word s).length = (ws0.word t).length := by omega
  have hw : ∀ j, 0 < j → j < (ws0.word t).length → letLen ws ra segs (s, j - 1) = letLen ws ra segs (t, j) :=
    fun j hj0 hj => by
      rw [letLen_eq_one ws ra segs (x := (s, j - 1)) hoS (by simp only; omega),
        letLen_eq_one ws ra segs (x := (t, j)) hoT (by simp only; omega)]
  have horig := routeTabOrig_transport (coreOf := coreOf) (ws := ws) hl (ra s, false) (ra t, false)
  -- the table and the readers of its fresh outputs keep the travelling letters
  have hceT : ∀ vb tb q, q < (portWordAt ws (ra s, false)).length - 1 →
      (outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws) (tableExpr NT ws l (ra s) (ra t)) vb
        tb).getD (q + 1) .occOut = .inp q := by
    refine transport_tableOut ws X letterCup _ horig ?_
    cases hf : freshReadOf NT ws l (ra s) (ra t) with
    | none => exact Or.inl (tableExpr_of_none hf)
    | some r =>
        refine Or.inr ⟨r, tableExpr_of_some hf, fun vb tb q hq hqn => ?_⟩
        refine outOrigins_freshRead_tail X letterCup _ hNT hhead hf vb tb q hq ?_
        rw [inLen_freshReadOf hNT hf]
        simp only [portWordAt, Bool.false_eq_true, ↓reduceIte] at hqn
        omega
  -- the readers of the read inputs keep every input but the old current (Lemma 14.34)
  have hce : ∀ vb tb q, q < (portWordAt ws (ra s, false)).length - 1 →
      (outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws) (couponExpr NT ws l (ra s) (ra t)) vb
        tb).getD (q + 1) .occOut = .inp q := by
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none =>
        rw [couponExpr_of_noIn hL hi]
        exact hceT
    | some ri =>
        rw [couponExpr_of_in hL hi]
        intro vb tb q hq
        simp only [outOrigins]
        rw [getD_map_occOut _ rfl, hceT _ _ q hq]
        simp only [PosSrc.through]
        refine outOrigins_inRead_init X letterCup _ hIn hlast hi vb tb q ?_
        simp only [portWordAt, Bool.false_eq_true, ↓reduceIte] at hq
        omega
  have hpos : ∀ j, 0 < j → j < (ws0.word t).length → ∀ κ < letLen ws ra segs (t, j),
      letPos ws ra segs (t, j) + κ = letPos ws ra segs (s, j - 1) + κ + 1 ∧
        letPos ws ra segs (s, j - 1) + κ < (portWordAt ws (ra s, false)).length - 1 := by
    intro j hj0 hj κ hκ
    rw [letLen_eq_one ws ra segs (x := (t, j)) hoT (by simp only; omega)] at hκ
    rw [letPos_eq_index ws ra segs hoT (by omega), letPos_eq_index ws ra segs hoS (by omega)]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    omega
  refine ⟨tableJoinAt_transport NT ws ra cutsAt segs X letterCup carries _ _ free ws0 listOne _ hst hsrc hlen hw
    (transport_out NT ws ra segs X letterCup _ ws0 hce hpos) S, fun j hj0 hj k hk vb tb => ?_⟩
  exact couponOutOK_transport NT ws ra segs X letterCup _ ws0 listOne _ hl1 hsrc hlen hw hce hpos hj0 hj hk vb tb

end TransportRoute

/-! ## The coupons of a recipe -/

section Triples

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **The two addresses of a coupon of a recipe with distinct addresses are distinct.** -/
theorem ne_of_mem_recipeTriples : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, c.2.1 ≠ c.2.2
  | .coupon _ _ _, hnd, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      simpa [Expr.addresses] using hnd
  | .identity _, _, c, hc => by simp [recipeTriples] at hc
  | .cup _, _, c, hc => by simp [recipeTriples] at hc
  | .cap _, _, c, hc => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact ne_of_mem_recipeTriples f (List.nodup_append.mp hnd).1 c hc'
      · exact ne_of_mem_recipeTriples g (List.nodup_append.mp hnd).2.1 c hc'
  | .tensor f g, hnd, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact ne_of_mem_recipeTriples f (List.nodup_append.mp hnd).1 c hc'
      · exact ne_of_mem_recipeTriples g (List.nodup_append.mp hnd).2.1 c hc'

variable {NT : NodeTables R.signature} {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {P : DecoProgram} {X : CompressedExpansion R.signature}
  {carries : Fin R.signature.coupons → Bool}

/-- **The coupons of a recipe typed by segments are typed by segments.** -/
theorem wordsOK_of_mem_triples : ∀ (r : Recipe), WordsOK NT ws ra cutsAt segs P X carries r →
    ∀ c ∈ recipeTriples r, WordsOK NT ws ra cutsAt segs P X carries (.coupon c.1 c.2.1 c.2.2)
  | .coupon _ _ _, h, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, c, hc => by simp [recipeTriples] at hc
  | .cup _, _, c, hc => by simp [recipeTriples] at hc
  | .cap _, _, c, hc => by simp [recipeTriples] at hc
  | .comp f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact wordsOK_of_mem_triples f h.1 c hc'
      · exact wordsOK_of_mem_triples g h.2.1 c hc'
  | .tensor f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact wordsOK_of_mem_triples f h.1 c hc'
      · exact wordsOK_of_mem_triples g h.2 c hc'

variable (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The coupons of a recipe whose tables continue their letters continue their letters.** -/
theorem tablesContinue_of_mem_triples : ∀ (r : Recipe), Expr.TablesContinue ws0 listOne tsrc r →
    ∀ c ∈ recipeTriples r, Expr.TablesContinue ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2)
  | .coupon _ _ _, h, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, c, hc => by simp [recipeTriples] at hc
  | .cup _, _, c, hc => by simp [recipeTriples] at hc
  | .cap _, _, c, hc => by simp [recipeTriples] at hc
  | .comp f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact tablesContinue_of_mem_triples f h.1 c hc'
      · exact tablesContinue_of_mem_triples g h.2 c hc'
  | .tensor f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact tablesContinue_of_mem_triples f h.1 c hc'
      · exact tablesContinue_of_mem_triples g h.2 c hc'

/-- **An end with a partner through a coupon** is a letter of its target, or a letter of its source continued into a
letter of its target; the coupon is of list `1`. -/
theorem joinPartner_coupon_cases {l s t : ℕ} {e e' : (ℕ × ℕ) × Bool}
    (h : Expr.joinPartner ws0 listOne tsrc (.coupon l s t) e = some e') :
    listOne l = true ∧ ((e.1.1 = t ∧ e.1.2 < (ws0.word t).length) ∨
      (e.1.1 = s ∧ e.1.2 < (ws0.word s).length ∧ ∃ j < (ws0.word t).length,
        tsrc l (ws0.word s).length (ws0.word t).length j = some e.1.2)) := by
  simp only [Expr.joinPartner] at h
  split_ifs at h with hl h1 h2
  · exact ⟨hl, Or.inl ⟨h1.1, h1.2.2⟩⟩
  · obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hl, Or.inr ⟨h2.1, h2.2.2, j, List.mem_range.mp (List.mem_of_find?_eq_some hj),
      by simpa using List.find?_some hj⟩⟩

variable {ws0 listOne tsrc}

/-- **A letter of the target of a table continuing a letter of its source is that letter.** -/
theorem letterOf_tablesContinue {l s t : ℕ} (hTC : Expr.TablesContinue ws0 listOne tsrc (.coupon l s t))
    (hl : listOne l = true) {j i : ℕ} (hj : j < (ws0.word t).length) (hi : i < (ws0.word s).length)
    (hsrc : tsrc l (ws0.word s).length (ws0.word t).length j = some i) :
    Expr.letterOf ws0 (t, j) = Expr.letterOf ws0 (s, i) := by
  have h := hTC hl j hj i (by omega) hsrc
  rwa [ite_eq_left hi] at h

end Triples

/-! ## The origins of the tables of the island cores -/

section CoreOrigins

/-- **The first output of a strip of an island core is no strand start read by a variable of the text.** -/
theorem headFresh_of_sl {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} (chartL : ℕ → Bool) {l : ℕ}
    (hl : l ≠ transportLabel) {b : Bool} (hk : coreOf l = some (.sl b)) :
    headFresh transportLabel coreOf chartL l = false := by
  simp [headFresh, tableSrcAt, hl, hk, slLetterSrc]

/-- **The first output of a leaf of an island core is no strand start read by a variable of the text.** -/
theorem headFresh_of_dl {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} (chartL : ℕ → Bool) {l : ℕ}
    (hl : l ≠ transportLabel) {b : Bool} (hk : coreOf l = some (.dl b)) :
    headFresh transportLabel coreOf chartL l = false := by
  simp [headFresh, tableSrcAt, hl, hk]

/-- **A table of the route whose first output is no fresh start has no reader of fresh outputs.** -/
theorem freshReadOf_route_none {NT : NodeTables R.signature} {ws : WordProgram} {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {l : ℕ}
    (hh : headFresh transportLabel coreOf chartL l = false) (s t : ℕ) : freshReadOf NT ws l s t = none := by
  refine freshReadOf_eq_none fun ns nt b hb => ?_
  rw [hNT, routeFreshFlags_eq, hh] at hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp

/-- **The far and the dual letters of a read gate have turn slots as origins.** -/
theorem readFoldOrig_isTV {m k i : ℕ} (h : i < m ∨ (m + k ≤ i ∧ i < m + k + m)) :
    ((readFoldOrig m k).getD i .occOut).IsTV := by
  unfold readFoldOrig
  rcases h with hi | ⟨hi1, hi2⟩
  · rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [PosSrc.IsTV]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp [PosSrc.IsTV]

/-- Segments of one compiled letter each have as many compiled letters as segments. -/
theorem sum_segWidth_eq_length {ws : WordProgram} {l : List (ℕ × Bool × Bool × ℕ)}
    (h : ∀ σ ∈ l, segWidth ws σ = 1) : (l.map (segWidth ws)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons σ l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [h σ List.mem_cons_self, ih fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)]
      omega

end CoreOrigins

section FreshHead

variable (X : CompressedExpansion R.signature) {ws : WordProgram}
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)

/-- **The first output of the readers of the fresh outputs of a table of the route is a text variable**
(Lemma 14.34): the first piece of the target is read, as one letter. -/
theorem outOrigins_freshRead_head {NT : NodeTables R.signature} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {l s t : ℕ}
    (hhead : headFresh transportLabel coreOf chartL l = true →
      ∃ c cs, spinePieces ws t = c :: cs ∧ (ws.word c).length = 1)
    {r : CExpr R.signature} (h : freshReadOf NT ws l s t = some r) (vb tb : ℕ) :
    ((outOrigins X ws letterCup tabOrig r vb tb).getD 0 .occOut).IsTV := by
  unfold freshReadOf pieceFlags at h
  rw [hNT, routeFreshFlags_eq] at h
  split_ifs at h with hany
  obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, id_eq] at hbt
  obtain ⟨c, cs, hsp, -⟩ := hhead hbt.2
  rw [hsp] at h
  have hflags : ((List.range (c :: cs).length).map fun j => decide (j = 0) &&
      headFresh transportLabel coreOf chartL l) = true :: List.replicate cs.length false := by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [hbt.2]
    simp [Function.comp_def, List.map_const']
  rw [hflags] at h
  simp only [List.zipWith_cons_cons] at h
  rw [zipWith_freshPiece_false NT.readLetter cs] at h
  cases cs with
  | nil =>
      simp only [List.map_nil, tensorList, Option.some.injEq, freshPiece, ↓reduceIte] at h
      subst h
      simp [outOrigins, PosSrc.through, PosSrc.IsTV]
  | cons d ds =>
      simp only [List.map_cons, tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', -, rfl⟩ := h
      simp [outOrigins, freshPiece, PosSrc.through, PosSrc.IsTV]

end FreshHead

/-! ## The coupons of the route -/

section RouteCoupons

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool) (free : List ℕ) (ws0 : WordProgram) (listOne : ℕ → Bool)
  (rail : Letter → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}

/-- **The new current of a transport of the route keeps its origin in every context** (Lemma 14.34): it is a turn slot
of the table or, when read, a text variable. -/
theorem couponOutOK_transport_head {l s t : ℕ} (hl : l = transportLabel) (hL : NT.listOne l = true)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hhead : headFresh transportLabel coreOf chartL l = true →
      ∃ c cs, spinePieces ws (ra t) = c :: cs ∧ (ws.word c).length = 1)
    (hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1) (ht0 : 0 < (segs (ra t)).length) {k : ℕ}
    (hk : k < letLen ws ra segs (t, 0)) (vb tb : ℕ) :
    CouponOutOK NT ws ra segs X letterCup (routeTabOrig transportLabel coreOf ws) ws0 listOne
      (letterSrcAt transportLabel coreOf) (l, s, t) (t, 0) k vb tb := by
  left
  rw [letLen_eq_one ws ra segs (x := (t, 0)) hoT ht0] at hk
  obtain rfl : k = 0 := by omega
  have hp : letPos ws ra segs (t, 0) = 0 := by simp [letPos]
  rw [hp, Nat.add_zero]
  have htab : ∀ vb' tb', ((outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws)
      (.table l (ra s, false) (ra t, false)) vb' tb').getD 0 .occOut).IsTV := by
    intro vb' tb'
    simp [outOrigins, routeTabOrig_transport hl, PosSrc.shiftTurn, PosSrc.IsTV]
  -- the table and the readers of its fresh outputs
  have hT : ∀ vb' tb', ((outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws)
      (tableExpr NT ws l (ra s) (ra t)) vb' tb').getD 0 .occOut).IsTV := by
    intro vb' tb'
    cases hf : freshReadOf NT ws l (ra s) (ra t) with
    | none =>
        rw [tableExpr_of_none hf]
        exact htab vb' tb'
    | some r =>
        rw [tableExpr_of_some hf]
        have hr := outOrigins_freshRead_head X letterCup (routeTabOrig transportLabel coreOf ws) hNT hhead hf
        simp only [outOrigins]
        rw [getD_map_occOut _ rfl, PosSrc.through_of_isTV (hr _ _)]
        exact hr _ _
  show ((outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws) (couponExpr NT ws l (ra s) (ra t))
    vb tb).getD 0 .occOut).IsTV
  -- the readers of the read inputs pass the new current through
  cases hi : inReadOf NT ws l (ra s) (ra t) with
  | none =>
      rw [couponExpr_of_noIn hL hi]
      exact hT vb tb
  | some ri =>
      rw [couponExpr_of_in hL hi]
      simp only [outOrigins]
      rw [getD_map_occOut _ rfl, PosSrc.through_of_isTV (hT _ _)]
      exact hT _ _

/-- **A strip of an island core of the route realizes its joins of the letters off the rails, and its output letters
off the rails have turn slots as origins** (Lemma 14.37): its source is the leg, three rail letters, and its
target segments the far segments, those of the source and the duals of the far segments, each one compiled letter. -/
theorem strip_route {l s t : ℕ} (hst : s ≠ t) (htl : l ≠ transportLabel) {b : Bool} (hk : coreOf l = some (.sl b))
    (hL : NT.listOne l = true) (hl1 : listOne l = true)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    {σs : List (ℕ × Bool × Bool × ℕ)} (hsegs : segs (ra t) = σs ++ (segs (ra s) ++ dualSegs σs))
    (hone : ∀ σ ∈ segs (ra s) ++ segs (ra t), segWidth ws σ = 1)
    (hsw : (ws.word (ra s)).length = (segs (ra s)).length) (htw : (ws.word (ra t)).length = (segs (ra t)).length)
    (hlenS : (segs (ra s)).length = (ws0.word s).length) (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hn : (ws0.word s).length = 3)
    (hrailS : ∀ i < (ws0.word s).length, rail (Expr.letterOf ws0 (s, i)) = true)
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) (.coupon l s t)) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries (routeTabOrig transportLabel coreOf ws)
        (routeTabSteps transportLabel coreOf ws) free ws0 listOne (letterSrcAt transportLabel coreOf)
        (fun y => rail (Expr.letterOf ws0 y) = false) (l, s, t) ∧
      ∀ j < (ws0.word t).length, rail (Expr.letterOf ws0 (t, j)) = false → ∀ k < letLen ws ra segs (t, j), ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup (routeTabOrig transportLabel coreOf ws) ws0 listOne
          (letterSrcAt transportLabel coreOf) (l, s, t) (t, j) k vb tb := by
  have hoS : ∀ σ ∈ segs (ra s), segWidth ws σ = 1 := fun σ h => hone σ (List.mem_append_left _ h)
  have hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1 := fun σ h => hone σ (List.mem_append_right _ h)
  have hS3 : (segs (ra s)).length = 3 := by omega
  have hT : (segs (ra t)).length = 2 * σs.length + 3 := by
    rw [hsegs]
    simp only [List.length_append, dualSegs, List.length_reverse, List.length_map, hS3]
    omega
  have hm : (ws0.word t).length = 2 * σs.length + 3 := by omega
  have hsumY : (σs.map (segWidth ws)).sum = σs.length :=
    sum_segWidth_eq_length fun σ h => hoT σ (by rw [hsegs]; exact List.mem_append_left _ h)
  have hce : couponExpr NT ws l (ra s) (ra t) = .table l (ra s, false) (ra t, false) :=
    couponExpr_of_none hL (freshReadOf_route_none hNT (headFresh_of_sl chartL htl hk) _ _)
  have hfar : (RouteCoupons.farWordOf (ws.word (ra t))).length = σs.length := by
    simp only [RouteCoupons.farWordOf, List.length_take]
    rw [htw, hT]
    omega
  have horig : routeTabOrig transportLabel coreOf ws l (ra s, false) (ra t, false) =
      readFoldOrig (σs.map (segWidth ws)).sum ((segs (ra s)).map (segWidth ws)).sum := by
    rw [hsumY, sum_segWidth_eq_length hoS]
    simp only [routeTabOrig, htl, ↓reduceIte, hk, slOrig, portWordAt, Bool.false_eq_true]
    rw [hfar, hsw]
  have hsteps : routeTabSteps transportLabel coreOf ws l (ra s, false) (ra t, false) =
      readFoldSteps (σs.map (segWidth ws)).sum := by
    rw [hsumY]
    simp only [routeTabSteps, htl, ↓reduceIte, hk, slSteps, portWordAt, Bool.false_eq_true]
    rw [hfar]
  have hsrc : ∀ j, letterSrcAt transportLabel coreOf l (ws0.word s).length (ws0.word t).length j =
      slLetterSrc (ws0.word s).length (ws0.word t).length j := fun j => letterSrcAt_sl htl hk _ _ j
  -- the letters of the leg in the target are rail letters
  have hleg : ∀ j, σs.length ≤ j → j < σs.length + 3 → rail (Expr.letterOf ws0 (t, j)) = true := by
    intro j h1 h2
    have hsj : letterSrcAt transportLabel coreOf l (ws0.word s).length (ws0.word t).length j =
        some (j - σs.length) := by
      rw [hsrc, hn, hm]
      unfold slLetterSrc
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
    rw [letterOf_tablesContinue hTC hl1 (by omega) (by omega) hsj]
    exact hrailS _ (by omega)
  have hJ := tableJoinAt_strip NT ws ra cutsAt segs X letterCup carries (routeTabOrig transportLabel coreOf ws)
    (routeTabSteps transportLabel coreOf ws) free ws0 listOne (letterSrcAt transportLabel coreOf) hst hce horig
    hsteps hsrc hn hm hsegs hS3 (fun y => y.1 = t ∧ (y.2 < σs.length ∨ σs.length + 3 ≤ y.2)) fun _ h => h
  refine ⟨fun vb tb e e' he hSe => hJ vb tb e e' he ?_, fun j hj hnr k hk vb tb => ?_⟩
  · obtain ⟨-, ht | ⟨hs, hi, -⟩⟩ := joinPartner_coupon_cases (l := l) (s := s) (t := t) ws0 listOne _ he
    · refine ⟨ht.1, ?_⟩
      by_contra hc
      rw [show e.1 = (t, e.1.2) from Prod.ext ht.1 rfl, hleg _ (by omega) (by omega)] at hSe
      exact absurd hSe (by decide)
    · rw [show e.1 = (s, e.1.2) from Prod.ext hs rfl, hrailS _ hi] at hSe
      exact absurd hSe (by decide)
  · left
    have hoff : j < σs.length ∨ σs.length + 3 ≤ j := by
      by_contra hc
      rw [hleg j (by omega) (by omega)] at hnr
      exact absurd hnr (by decide)
    rw [letLen_eq_one ws ra segs (x := (t, j)) hoT (by simp only; omega)] at hk
    obtain rfl : k = 0 := by omega
    rw [letPos_eq_index ws ra segs hoT (by omega), Nat.add_zero, hce]
    simp only [outOrigins]
    rw [getD_map_occOut _ rfl, horig, hsumY, sum_segWidth_eq_length hoS, hS3]
    exact isTV_shiftTurn tb (readFoldOrig_isTV (by omega))

/-- **A leaf of an island core of the route realizes its joins, and its output letters have turn slots as origins**
(Lemma 14.37): its source segments are those of its target between one segment before them and one after them, the one
before one compiled letter. -/
theorem leaf_route {l s t : ℕ} (hst : s ≠ t) (htl : l ≠ transportLabel) {b : Bool} (hk : coreOf l = some (.dl b))
    (hL : NT.listOne l = true) (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    {ρ ρ' : ℕ × Bool × Bool × ℕ} (hsegs : segs (ra s) = ρ :: (segs (ra t) ++ [ρ'])) (hρ : segWidth ws ρ = 1)
    (hlenS : (segs (ra s)).length = (ws0.word s).length) (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hNt : ((segs (ra t)).map (segWidth ws)).sum = (ws.word (ra t)).length) (S : ℕ × ℕ → Prop) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries (routeTabOrig transportLabel coreOf ws)
        (routeTabSteps transportLabel coreOf ws) free ws0 listOne (letterSrcAt transportLabel coreOf) S (l, s, t) ∧
      ∀ j < (ws0.word t).length, ∀ k < letLen ws ra segs (t, j), ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup (routeTabOrig transportLabel coreOf ws) ws0 listOne
          (letterSrcAt transportLabel coreOf) (l, s, t) (t, j) k vb tb := by
  have hce : couponExpr NT ws l (ra s) (ra t) = .table l (ra s, false) (ra t, false) :=
    couponExpr_of_none hL (freshReadOf_route_none hNT (headFresh_of_dl chartL htl hk) _ _)
  have horig : routeTabOrig transportLabel coreOf ws l (ra s, false) (ra t, false) =
      dlOrig (ws.word (ra t)).length := by
    simp [routeTabOrig, htl, hk, portWordAt]
  have hsteps : routeTabSteps transportLabel coreOf ws l (ra s, false) (ra t, false) =
      dlSteps (ws.word (ra t)).length := by
    simp [routeTabSteps, htl, hk, portWordAt]
  have hsrc : ∀ j < (ws0.word t).length,
      letterSrcAt transportLabel coreOf l (ws0.word s).length (ws0.word t).length j = some (j + 1) := by
    intro j _
    rw [letterSrcAt_of_ne_sl fun b' h => by simp [hk] at h]
    simp [tableSrcAt, htl, hk]
  have hn : (ws0.word s).length = (ws0.word t).length + 2 := by
    rw [← hlenS, ← hlenT, hsegs]
    simp
  refine ⟨tableJoinAt_leaf NT ws ra cutsAt segs X letterCup carries _ _ free ws0 listOne _ hst hce horig hsteps hsrc
    hn hsegs hρ hlenT hNt S, fun j hj k hk vb tb => ?_⟩
  left
  have hle := letPos_add_letLen_le ws ra segs (t, j) (by simp only; omega)
  simp only at hle
  have hp : letPos ws ra segs (t, j) + k < (ws.word (ra t)).length := by omega
  rw [hce]
  simp only [outOrigins]
  rw [getD_map_occOut _ rfl, horig, List.getD_eq_getElem _ _ (by simpa [dlOrig] using hp)]
  simp [dlOrig, PosSrc.shiftTurn, PosSrc.IsTV]

variable {ws0 listOne rail} in
/-- **A table whose target lies on the rails realizes its joins of the letters off the rails**: its joins continue
letters, so they meet only rail letters. -/
theorem tableJoinAt_railTarget (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
    (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {l s t : ℕ}
    (hTC : Expr.TablesContinue ws0 listOne tsrc (.coupon l s t))
    (hrail : ∀ j < (ws0.word t).length, rail (Expr.letterOf ws0 (t, j)) = true) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc
      (fun y => rail (Expr.letterOf ws0 y) = false) (l, s, t) := by
  intro vb tb e e' he hSe
  exfalso
  obtain ⟨hl, ht | ⟨hs, hi, j, hj, hsrc⟩⟩ := joinPartner_coupon_cases (l := l) (s := s) (t := t) ws0 listOne tsrc he
  · rw [show e.1 = (t, e.1.2) from Prod.ext ht.1 rfl, hrail _ ht.2] at hSe
    exact absurd hSe (by decide)
  · rw [show e.1 = (s, e.1.2) from Prod.ext hs rfl, ← letterOf_tablesContinue hTC hl hj hi hsrc, hrail _ hj] at hSe
    exact absurd hSe (by decide)

end RouteCoupons

section Occurrences

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool) (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The output letters of an occurrence keep their origins in every context** (Lemma 14.34): they are the reader
variables of its outputs, but the leg of a decoder, a rail letter. -/
theorem couponOutOK_occ {l s t : ℕ} (hL : NT.listOne l = false)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t)) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hdec : NT.decoder l = true → rail (Expr.letterOf ws0 (t, (ws0.word t).length - 1)) = true)
    {j : ℕ} (hj : j < (ws0.word t).length) (hnr : rail (Expr.letterOf ws0 (t, j)) = false)
    {k : ℕ} (hk : k < letLen ws ra segs (t, j)) (vb tb : ℕ) :
    CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc (l, s, t) (t, j) k vb tb := by
  left
  obtain ⟨-, htw, hocc, -⟩ := hW
  obtain ⟨kk, hkk, -, hout, -, hdl⟩ := hocc hL
  have htot := sum_segWidth_of_word ws P hws htw
  have hle := letPos_add_letLen_le ws ra segs (t, j) (by simp only; omega)
  simp only at hle
  have hN : (R.signature.output kk).length = (ws.word (ra t)).length := by rw [hout, List.length_map]
  show ((outOrigins X ws letterCup tabOrig (couponExpr NT ws l (ra s) (ra t)) vb tb).getD
    (letPos ws ra segs (t, j) + k) .occOut).IsTV
  cases hd : decoderLeg NT ws l (ra t) kk with
  | none =>
      have hce : couponExpr NT ws l (ra s) (ra t) = occExpr kk := by simp [couponExpr, hL, hkk, hd]
      rw [hce, outOrigins_occExpr ws X letterCup tabOrig kk vb tb _ (by omega)]
      trivial
  | some r =>
      obtain ⟨hdec', -⟩ := decoderLeg_spec hd
      obtain ⟨sz, sl, hsz, hsl⟩ := hdl r hd
      have hce : couponExpr NT ws l (ra s) (ra t) = decoderExpr kk r := by simp [couponExpr, hL, hkk, hd]
      have hlast : (ws0.word t).length = sz.length + 1 := by rw [← hlenT, hsz]; simp
      have hjl : j < sz.length := by
        by_contra hc
        rw [show j = (ws0.word t).length - 1 by omega, hdec hdec'] at hnr
        exact absurd hnr (by decide)
      have hw1 : segWidth ws sl = 1 := by
        have := length_segDecoWord_segWidth ws P hws [sl]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at this
        omega
      have hpos : letPos ws ra segs (t, j) + letLen ws ra segs (t, j) + 1 ≤ (ws.word (ra t)).length := by
        rw [← letPos_succ ws ra segs (t, j) (by simp only; omega)]
        simp only [letPos, hsz, List.take_append_of_le_length (show j + 1 ≤ sz.length by omega)]
        rw [hsz, List.map_append, List.sum_append] at htot
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw1] at htot
        have := List.sum_take_add_sum_drop (sz.map (segWidth ws)) (j + 1)
        rw [List.map_take]
        omega
      rw [hce, outOrigins_decoderExpr ws X letterCup tabOrig kk r vb tb _ (by rw [List.length_dropLast]; omega)]
      trivial

end Occurrences

section FreshLayer

variable {ws : WordProgram}

/-- **Identities side by side are a layer of fresh readers of one letter.** -/
theorem freshLayerOne_tensorList_ids : ∀ (cs : List ℕ) (r : CExpr R.signature),
    tensorList (cs.map fun c => (CExpr.identity (c, false) : CExpr R.signature)) = some r → FreshLayerOne ws r
  | [], _, h => by simp [tensorList] at h
  | [c], r, h => by
      simp only [List.map_cons, List.map_nil, tensorList, Option.some.injEq] at h
      subst h
      exact .id _
  | c :: c' :: cs, r, h => by
      simp only [List.map_cons, tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact .tensor (.id _) (freshLayerOne_tensorList_ids (c' :: cs) r' (by simpa using hr'))

/-- **The readers of the fresh outputs of a table of the route are a layer of fresh readers of one letter**
(Lemma 14.34): only the first piece of the target may be read, and it is one letter. -/
theorem freshLayerOne_freshReadOf {NT : NodeTables R.signature} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {l s t : ℕ}
    (hhead : headFresh transportLabel coreOf chartL l = true →
      ∃ c cs, spinePieces ws t = c :: cs ∧ (ws.word c).length = 1)
    {r : CExpr R.signature} (h : freshReadOf NT ws l s t = some r) : FreshLayerOne ws r := by
  unfold freshReadOf pieceFlags at h
  rw [hNT, routeFreshFlags_eq] at h
  split_ifs at h with hany
  obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, id_eq] at hbt
  obtain ⟨c, cs, hsp, hc1⟩ := hhead hbt.2
  rw [hsp] at h
  have hflags : ((List.range (c :: cs).length).map fun j => decide (j = 0) &&
      headFresh transportLabel coreOf chartL l) = true :: List.replicate cs.length false := by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [hbt.2]
    simp [Function.comp_def, List.map_const']
  rw [hflags] at h
  simp only [List.zipWith_cons_cons] at h
  rw [zipWith_freshPiece_false NT.readLetter cs] at h
  have hc : (portWordAt ws (c, false)).length = 1 := by simpa [portWordAt] using hc1
  cases cs with
  | nil =>
      simp only [List.map_nil, tensorList, Option.some.injEq, freshPiece, ↓reduceIte] at h
      subst h
      exact .read _ _ hc
  | cons d ds =>
      simp only [List.map_cons, tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      simp only [freshPiece, ↓reduceIte]
      exact .tensor (.read _ _ hc) (freshLayerOne_tensorList_ids (d :: ds) r' (by simpa using hr'))

end FreshLayer

/-! ## The tables of a route recipe -/

section Dispatch

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool) (free : List ℕ) (ws0 : WordProgram) (listOne : ℕ → Bool)
  (rail : Letter → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)

/-- **The shape of a table of a route recipe** (for Lemma 14.24): every segment of
its source and its target is one compiled letter, and when its first output starts a strand read by a variable of the
text the first piece of its target is one letter; a transport reads its old current on a last piece of its source of
one letter, and takes the travelling word followed by one segment of the current to one segment of the new current
followed by the same travelling word; a strip of an island core surrounds its source, the leg of three rail letters, by
the far segments and their duals; a leaf of an island core keeps the segments of its target between one segment before
them and one after them; every other table has its target on the rails. -/
structure RouteTableShape (c : ℕ × ℕ × ℕ) : Prop where
  segOne : ∀ σ ∈ segs (ra c.2.1) ++ segs (ra c.2.2), segWidth ws σ = 1
  head : headFresh transportLabel coreOf chartL c.1 = true →
    ∃ d ds, spinePieces ws (ra c.2.2) = d :: ds ∧ (ws.word d).length = 1
  last : c.1 = transportLabel → ∃ init d, spinePieces ws (ra c.2.1) = init ++ [d] ∧ (ws.word d).length = 1
  transport : c.1 = transportLabel → ∃ (Xs : List (ℕ × Bool × Bool × ℕ)) (μ ν : ℕ × Bool × Bool × ℕ),
    segs (ra c.2.1) = Xs ++ [μ] ∧ segs (ra c.2.2) = ν :: Xs
  strip : c.1 ≠ transportLabel → ∀ b, coreOf c.1 = some (.sl b) →
    (∃ σs, segs (ra c.2.2) = σs ++ (segs (ra c.2.1) ++ dualSegs σs)) ∧ (ws0.word c.2.1).length = 3 ∧
      ∀ i < (ws0.word c.2.1).length, rail (Expr.letterOf ws0 (c.2.1, i)) = true
  leaf : c.1 ≠ transportLabel → ∀ b, coreOf c.1 = some (.dl b) →
    ∃ ρ ρ' : ℕ × Bool × Bool × ℕ, segs (ra c.2.1) = ρ :: (segs (ra c.2.2) ++ [ρ'])
  railTarget : c.1 ≠ transportLabel → (∀ b, coreOf c.1 ≠ some (.sl b)) → (∀ b, coreOf c.1 ≠ some (.dl b)) →
    ∀ j < (ws0.word c.2.2).length, rail (Expr.letterOf ws0 (c.2.2, j)) = true

/-- **The tables of a route recipe realize their joins of the letters off the rails**
(Lemmas 14.23, 14.34 and 14.37), at
the origins and links `routeTabOrig`, `routeTabSteps`: the hypothesis `htabJ` of `cutLinks_owner`,
from the shapes of the tables of the recipe. -/
theorem routeTablesJoin {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r)
    (hsh : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL c) :
    TablesJoin NT ws ra cutsAt segs X letterCup carries (routeTabOrig transportLabel coreOf ws)
      (routeTabSteps transportLabel coreOf ws) free ws0 listOne (letterSrcAt transportLabel coreOf)
      (fun y => rail (Expr.letterOf ws0 y) = false) r := by
  intro c hc
  obtain ⟨l, s, t⟩ := c
  have hst : s ≠ t := ne_of_mem_recipeTriples r hnd _ hc
  obtain ⟨hsr, htr⟩ := recipeTriples_addresses r _ hc
  have hTCc := tablesContinue_of_mem_triples ws0 listOne _ r hTC _ hc
  have hWc := wordsOK_of_mem_triples r hW _ hc
  cases hLc : NT.listOne l with
  | false =>
      intro vb tb e e' he _
      have h1 := (joinPartner_coupon_cases (l := l) (s := s) (t := t) ws0 listOne _ he).1
      rw [hLL _ hc, hLc] at h1
      exact absurd h1 (by decide)
  | true =>
      have H := hsh _ hc hLc
      have hl1 : listOne l = true := (hLL _ hc).trans hLc
      have hoS : ∀ σ ∈ segs (ra s), segWidth ws σ = 1 := fun σ h => H.segOne σ (List.mem_append_left _ h)
      have hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1 := fun σ h => H.segOne σ (List.mem_append_right _ h)
      have hsT := sum_segWidth_of_word ws P hws hWc.2.1
      have hsw : (ws.word (ra s)).length = (segs (ra s)).length := by
        rw [← sum_segWidth_of_word ws P hws hWc.1, sum_segWidth_eq_length hoS]
      have htw : (ws.word (ra t)).length = (segs (ra t)).length := by rw [← hsT, sum_segWidth_eq_length hoT]
      by_cases htl : l = transportLabel
      · obtain ⟨Xs, μ, ν, hsa, hsb⟩ := H.transport htl
        exact (transport_route NT ws ra cutsAt segs X letterCup carries free ws0 listOne hst htl hLc hl1 hNT hIn H.head
          (H.last htl)
          hsa hsb H.segOne hsw htw (hlen s hsr) (hlen t htr) _).1
      by_cases hsl : ∃ b, coreOf l = some (.sl b)
      · obtain ⟨b, hk⟩ := hsl
        obtain ⟨⟨σs, hsegs⟩, hn, hrailS⟩ := H.strip htl b hk
        exact (strip_route NT ws ra cutsAt segs X letterCup carries free ws0 listOne rail hst htl hk hLc hl1 hNT hsegs
          H.segOne hsw htw (hlen s hsr) (hlen t htr) hn hrailS hTCc).1
      by_cases hdl : ∃ b, coreOf l = some (.dl b)
      · obtain ⟨b, hk⟩ := hdl
        obtain ⟨ρ, ρ', hsegs⟩ := H.leaf htl b hk
        exact (leaf_route NT ws ra cutsAt segs X letterCup carries free ws0 listOne hst htl hk hLc hNT hsegs
          (hoS ρ (by rw [hsegs]; exact List.mem_cons_self)) (hlen s hsr) (hlen t htr) hsT _).1
      exact tableJoinAt_railTarget NT ws ra cutsAt segs X letterCup carries free _ _ hTCc
        (H.railTarget htl (fun b h => hsl ⟨b, h⟩) fun b h => hdl ⟨b, h⟩)

/-- **The output letters off the rails of the coupons of a route recipe keep their origins in every context**
(Lemma 14.34), at the origins `routeTabOrig`: the hypothesis `hout` of `cutLinks_owner`, from the
shapes of the tables of
the recipe and the legs of its decoders on the rails. -/
theorem routeCouponsOut {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r)
    (hsh : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL c)
    (hdec : ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → NT.decoder c.1 = true →
      rail (Expr.letterOf ws0 (c.2.2, (ws0.word c.2.2).length - 1)) = true) :
    ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → x.2 < (ws0.word x.1).length →
      rail (Expr.letterOf ws0 x) = false → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup (routeTabOrig transportLabel coreOf ws) ws0 listOne
          (letterSrcAt transportLabel coreOf) c x k vb tb := by
  intro c hc x hx hxr hnr k hk vb tb
  obtain ⟨l, s, t⟩ := c
  simp only at hx
  rw [hx] at hxr
  rw [show x = (t, x.2) from Prod.ext hx rfl] at hnr hk ⊢
  have hst : s ≠ t := ne_of_mem_recipeTriples r hnd _ hc
  obtain ⟨hsr, htr⟩ := recipeTriples_addresses r _ hc
  have hTCc := tablesContinue_of_mem_triples ws0 listOne _ r hTC _ hc
  have hWc := wordsOK_of_mem_triples r hW _ hc
  cases hLc : NT.listOne l with
  | false =>
      exact couponOutOK_occ NT ws ra cutsAt segs P X letterCup carries _ ws0 listOne _ rail hLc hWc hws
        (hlen t htr) (hdec _ hc hLc) hxr hnr hk vb tb
  | true =>
      have H := hsh _ hc hLc
      have hl1 : listOne l = true := (hLL _ hc).trans hLc
      have hoS : ∀ σ ∈ segs (ra s), segWidth ws σ = 1 := fun σ h => H.segOne σ (List.mem_append_left _ h)
      have hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1 := fun σ h => H.segOne σ (List.mem_append_right _ h)
      have hsT := sum_segWidth_of_word ws P hws hWc.2.1
      have hsw : (ws.word (ra s)).length = (segs (ra s)).length := by
        rw [← sum_segWidth_of_word ws P hws hWc.1, sum_segWidth_eq_length hoS]
      have htw : (ws.word (ra t)).length = (segs (ra t)).length := by rw [← hsT, sum_segWidth_eq_length hoT]
      by_cases htl : l = transportLabel
      · obtain ⟨Xs, μ, ν, hsa, hsb⟩ := H.transport htl
        rcases Nat.eq_zero_or_pos x.2 with h0 | h0
        · rw [h0] at hk ⊢
          exact couponOutOK_transport_head NT ws ra segs X letterCup ws0 listOne htl hLc hNT H.head hoT
            (by rw [hsb]; simp) hk vb tb
        · exact (transport_route NT ws ra cutsAt segs X letterCup carries [] ws0 listOne hst htl hLc hl1 hNT hIn
            H.head (H.last htl)
            hsa hsb H.segOne hsw htw (hlen s hsr) (hlen t htr) (fun _ => True)).2 x.2 h0 hxr k hk vb tb
      by_cases hsl : ∃ b, coreOf l = some (.sl b)
      · obtain ⟨b, hk'⟩ := hsl
        obtain ⟨⟨σs, hsegs⟩, hn, hrailS⟩ := H.strip htl b hk'
        exact (strip_route NT ws ra cutsAt segs X letterCup carries [] ws0 listOne rail hst htl hk' hLc hl1 hNT hsegs
          H.segOne hsw htw (hlen s hsr) (hlen t htr) hn hrailS hTCc).2 x.2 hxr hnr k hk vb tb
      by_cases hdl : ∃ b, coreOf l = some (.dl b)
      · obtain ⟨b, hk'⟩ := hdl
        obtain ⟨ρ, ρ', hsegs⟩ := H.leaf htl b hk'
        exact (leaf_route NT ws ra cutsAt segs X letterCup carries [] ws0 listOne hst htl hk' hLc hNT hsegs
          (hoS ρ (by rw [hsegs]; exact List.mem_cons_self)) (hlen s hsr) (hlen t htr) hsT (fun _ => True)).2 x.2 hxr
          k hk vb tb
      rw [H.railTarget htl (fun b h => hsl ⟨b, h⟩) (fun b h => hdl ⟨b, h⟩) x.2 hxr] at hnr
      exact absurd hnr (by decide)

/-- **The compiled coupons of a route recipe have as many output origins as output letters**, at the origins
`routeTabOrig`: the hypothesis `hcl` of `cutLinks_owner`, from the shapes of the tables of the recipe. -/
theorem route_out_length {r : Recipe} (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hsh : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL c) :
    ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws)
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length := by
  intro c hc vb tb
  obtain ⟨l, s, t⟩ := c
  obtain ⟨hsr, -⟩ := recipeTriples_addresses r _ hc
  have hWc := wordsOK_of_mem_triples r hW _ hc
  show (outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws) (couponExpr NT ws l (ra s) (ra t)) vb
    tb).length = (ws.word (ra t)).length
  cases hLc : NT.listOne l with
  | false =>
      obtain ⟨-, -, hocc, -⟩ := hWc
      obtain ⟨kk, hkk, -, hout, -, -⟩ := hocc hLc
      cases hd : decoderLeg NT ws l (ra t) kk with
      | none =>
          have hce : couponExpr NT ws l (ra s) (ra t) = occExpr kk := by simp [couponExpr, hLc, hkk, hd]
          rw [hce, length_outOrigins_occExpr]
          simp [occExpr, outLettersC, hout]
      | some r' =>
          have hce : couponExpr NT ws l (ra s) (ra t) = decoderExpr kk r' := by simp [couponExpr, hLc, hkk, hd]
          rw [hce, length_outOrigins_decoderExpr]
          have := congrArg List.length (dropLast_append_decoderLeg hd X.letterOf hout)
          simp only [decoderExpr, outLettersC]
          rw [List.length_append] at this ⊢
          rw [this, hout, List.length_map]
  | true =>
      have H := hsh _ hc hLc
      have hoS : ∀ σ ∈ segs (ra s), segWidth ws σ = 1 := fun σ h => H.segOne σ (List.mem_append_left _ h)
      have hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1 := fun σ h => H.segOne σ (List.mem_append_right _ h)
      have hsw : (ws.word (ra s)).length = (segs (ra s)).length := by
        rw [← sum_segWidth_of_word ws P hws hWc.1, sum_segWidth_eq_length hoS]
      have htw : (ws.word (ra t)).length = (segs (ra t)).length := by
        rw [← sum_segWidth_of_word ws P hws hWc.2.1, sum_segWidth_eq_length hoT]
      -- the table and the readers of its fresh outputs
      have hTE : ∀ vb' tb', (outOrigins X ws letterCup (routeTabOrig transportLabel coreOf ws)
          (tableExpr NT ws l (ra s) (ra t)) vb' tb').length = (ws.word (ra t)).length := by
        intro vb' tb'
        cases hf : freshReadOf NT ws l (ra s) (ra t) with
        | some r' =>
            rw [tableExpr_of_some hf]
            simp only [outOrigins, List.length_map]
            rw [length_outOrigins_freshLayerOne (freshLayerOne_freshReadOf hNT H.head hf), inLen_freshReadOf hNT hf]
        | none =>
            rw [tableExpr_of_none hf]
            simp only [outOrigins, List.length_map]
            by_cases htl : l = transportLabel
            · obtain ⟨Xs, μ, ν, hsa, hsb⟩ := H.transport htl
              rw [routeTabOrig_transport htl]
              have h1 : (segs (ra s)).length = Xs.length + 1 := by rw [hsa]; simp
              have h2 : (segs (ra t)).length = Xs.length + 1 := by rw [hsb]; simp
              simp only [List.length_cons, List.length_map, List.length_range, portWordAt, Bool.false_eq_true,
                ↓reduceIte]
              omega
            by_cases hsl : ∃ b, coreOf l = some (.sl b)
            · obtain ⟨b, hk⟩ := hsl
              obtain ⟨⟨σs, hsegs⟩, hn, -⟩ := H.strip htl b hk
              have hS3 := hlen s hsr
              have hT : (segs (ra t)).length = σs.length + (segs (ra s)).length + σs.length := by
                rw [hsegs]
                simp only [List.length_append, dualSegs, List.length_reverse, List.length_map]
                omega
              have hn' : (ws0.word s).length = 3 := hn
              simp only [routeTabOrig, htl, ↓reduceIte, hk, slOrig, length_readFoldOrig, RouteCoupons.farWordOf,
                List.length_take, portWordAt, Bool.false_eq_true]
              omega
            by_cases hdl : ∃ b, coreOf l = some (.dl b)
            · obtain ⟨b, hk⟩ := hdl
              simp [routeTabOrig, htl, hk, dlOrig, portWordAt]
            · have hns : ∀ b, coreOf l ≠ some (.sl b) := fun b h => hsl ⟨b, h⟩
              have hnd : ∀ b, coreOf l ≠ some (.dl b) := fun b h => hdl ⟨b, h⟩
              rw [routeTabOrig, ite_eq_right htl]
              split
              · rename_i b hb
                exact absurd hb (hns b)
              · rename_i b hb
                exact absurd hb (hnd b)
              · simp [portWordAt]
      -- the readers of the read inputs keep the number of outputs
      cases hi : inReadOf NT ws l (ra s) (ra t) with
      | none =>
          rw [couponExpr_of_noIn hLc hi]
          exact hTE vb tb
      | some ri =>
          rw [couponExpr_of_in hLc hi]
          simp only [outOrigins, List.length_map]
          exact hTE _ _

end Dispatch

/-! ## The returns of the circles of a route recipe -/

section Returns

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool) (ws0 : WordProgram) (listOne : ℕ → Bool)
  (rail : Letter → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)

/-- **Off the pairs of the cuts, the variable of every cut of a route recipe is linked to the slot of the return of its
circle** (Section 12), at the origins and links of the tables of the route: `cutLinks_owner`, the joins of
the tables (`routeTablesJoin`), the origins of the outputs (`routeCouponsOut`) and their number (`route_out_length`)
read off the shapes of the tables and the legs of the decoders on the rails. -/
theorem cutLinks_route {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hTO : r.TablesOnce ws0 listOne (letterSrcAt transportLabel coreOf))
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r)
    (hsh : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL c)
    (hdec : ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → NT.decoder c.1 = true →
      rail (Expr.letterOf ws0 (c.2.2, (ws0.word c.2.2).length - 1)) = true)
    (hcut : ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w,
      (w, c.1) ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r)
    (hcnd : ∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup)
    (hrail : ∀ x ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r, ∀ y,
      Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r x y → rail (Expr.letterOf ws0 y) = false)
    (hcapT : ∀ x ∈ Expr.capLetters ws0 rail r,
      nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length) :
    ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 [],
      Relation.EqvGen (StrandLinkF X ws letterCup carries (routeTabOrig transportLabel coreOf ws)
        (routeTabSteps transportLabel coreOf ws) ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map
          Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inl (.var q.1.2.2)) (.inl (.turn q.2)) :=
  cutLinks_owner NT ws ra cutsAt segs cw cv X letterCup carries _ _ ws0 P listOne _ rail hws hnd hlen hW
    (route_out_length NT ws ra cutsAt segs P X letterCup carries ws0 rail transportLabel coreOf chartL hlen hW hws hNT
      hsh)
    hTO hTC
    (fun free => routeTablesJoin NT ws ra cutsAt segs P X letterCup carries free ws0 listOne rail transportLabel coreOf
      chartL hnd hlen hW hws hLL hNT hIn hTC hsh)
    (routeCouponsOut NT ws ra cutsAt segs P X letterCup carries ws0 listOne rail transportLabel coreOf chartL hnd hlen
      hW hws hLL hNT hIn hTC hsh hdec)
    hcut hcnd hrail hcapT

end Returns

end SymPlGH.Record.Direct
