module

public import SymPlGH.Even.Direct.LabelCarrySteps
public import SymPlGH.Even.Direct.White.WhitePetalUnglue
public import SymPlGH.Even.Direct.PassStepStarts

/-!
# The label invariants through the ungluing of the last factor of an owner

Lemmas 14.20, 14.23 and 14.34. The
ungluing of the last factor of an owner (`unglueWriteLast`) replaces the owner by the owner with its last factor, a
vacuum, replaced by the genuine cup of its current and the dual leg out through the current cup onto the born wire, and
puts the vacuum on the born wire. It is a step in region form without events (`unglueWriteLast_regionStep`). Its
strands are those of the owner (`Expr.conn_unglueLast`): a strand of the owner that ended at the vacuum ends at the
current cup, and the new port starts a strand that ends there too, both coupons without table source.

The born wire starts its own strands (Section 14): its letters carry the labels of their own places, and no other ribbon
carries them (`OwnLabels`). So the step carries the label invariants of a state (`unglueWriteLast_routeStep`): the
labelled letters of the born wire are new labels joined only to themselves, the other letters are their own origins,
the old passages through the owner are passages through the unglued owner, its starts at the old ports are the starts
of the owner, and the unglued owner is typed by the labels of its ports, the current cup carrying any labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The ungluing keeps the strands of the owner** (Section 14): two places joined in an owner whose last factor is a
coupon without table source are joined in the owner with that factor unglued, the words of its other factors kept. -/
theorem Expr.conn_unglueLast {ws ws' : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {vb J : Expr} {κ ω x y w z : ℕ} (hvb : ∀ a ∈ vb.addresses, ws.word a = ws'.word a)
    (hJ : ∀ a ∈ J.addresses, ws.word a = ws'.word a)
    (hω : listOne ω = true → ∀ n k j, tsrc ω n k j = none) {a b : Bool × ℕ}
    (h : Expr.Conn ws listOne tsrc (.comp (.tensor vb (.coupon ω x y)) J) a b) :
    Expr.Conn ws' listOne tsrc (unglueLast κ x w vb J y z) a b := by
  unfold unglueLast
  simp only [Expr.Conn] at h ⊢
  refine Relation.EqvGen.mono (fun p q hpq => ?_) _ _ h
  rcases hpq with ⟨c, d, hcd, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩
  · rcases hcd with hcd | ⟨c', d', hc', -, -⟩
    · exact Or.inl ⟨c, d, Or.inl ((Expr.conn_congr vb hvb c d).mp hcd), rfl, rfl⟩
    · exfalso
      obtain ⟨h1, hj | hj⟩ := hc'
      · obtain ⟨-, -, i, -, hs, -⟩ := hj
        rw [hω h1] at hs
        cases hs
      · obtain ⟨-, -, i, -, hs, -⟩ := hj
        rw [hω h1] at hs
        cases hs
  · exact Or.inr ⟨c, d, Or.inl ((Expr.conn_congr J hJ c d).mp hcd), rfl, rfl⟩

/-- **The unglued owner is typed by the labels of its ports** (Lemmas 14.20 and 14.34): from a typing of the owner by
the
labels `P` of its ports, the unglued owner is typed by `P` followed by any labels `Lr` of the born wire, of the length
of the current: the genuine cup carries the labels the vacuum wrote and their duals, and the current cup, a coupon
without table source, carries any labels. -/
theorem ownerTyped_unglueLast_ext {ws ws' : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {vb J : Expr} {κ ω x y w z : ℕ} {P Lr : List LabelSeg}
    (hκ : listOne κ = true → ∀ n k j, tsrc κ n k j = none)
    (hvb : ∀ a ∈ vb.addresses, ws.word a = ws'.word a) (hJ : ∀ a ∈ J.addresses, ws.word a = ws'.word a)
    (hx : ws'.word x = []) (hy : ws'.word y = ws.word y)
    (hw : ws'.word w = WordNode.dualWord (ws.word y) ++ ws.word y) (hz : ws'.word z = WordNode.dualWord (ws.word y))
    (hLr : Lr.length = (ws.word y).length)
    (h : OwnerTyped ws listOne tsrc (.comp (.tensor vb (.coupon ω x y)) J) P) :
    OwnerTyped ws' listOne tsrc (unglueLast κ x w vb J y z) (P ++ Lr) := by
  obtain ⟨lab, hT, hsrc, htgt⟩ := h
  simp only [Expr.LabelTypedOcc, Expr.lblSrcOcc, Expr.lblTgtOcc] at hT hsrc htgt
  obtain ⟨⟨tvb, ⟨-, ly, -⟩⟩, tJ, mid⟩ := hT
  set Ly := lab [false, true, true] with hLy
  have hsrc' : Expr.lblSrcOcc (fun π => lab (false :: false :: π)) vb = [] := (List.append_eq_nil_iff.mp hsrc).1
  let lab' : List Bool → List LabelSeg := fun π => match π with
    | false :: false :: π => lab (false :: false :: π)
    | false :: true :: _ => Ly
    | true :: false :: π => lab (true :: π)
    | true :: true :: false :: false :: false :: _ => []
    | true :: true :: false :: false :: true :: _ => Lr ++ Ly
    | true :: true :: false :: true :: _ => dualLabels Ly
    | true :: true :: true :: false :: _ => Lr
    | true :: true :: true :: true :: _ => dualLabels Ly
    | _ => []
  refine ⟨lab', ?_, ?_, ?_⟩
  · simp only [unglueLast, cupSnake, Expr.LabelTypedOcc, Expr.lblSrcOcc, Expr.lblTgtOcc, lab']
    refine ⟨⟨(Expr.labelTypedOcc_congr vb _ hvb).mp tvb, ?_⟩, ⟨(Expr.labelTypedOcc_congr J _ hJ).mp tJ, ?_⟩, ?_⟩
    · rw [hy]; exact ly
    · refine ⟨⟨⟨by rw [hx]; rfl, ?_, fun h1 => ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hw, List.length_append, List.length_append, length_dualWord, hLr, ly]
      · intro j _ i hi
        rw [hκ h1] at hi
        cases hi
      · rw [hz, length_dualLabels, length_dualWord, ly]
      · rw [hz, length_dualWord, hLr]
      · rw [hz, length_dualLabels, length_dualWord, ly]
      · simp only [List.nil_append, List.append_assoc, dualLabels_dualLabels]
    · simp only [List.nil_append, List.append_nil]
      rw [← List.append_assoc, mid]
  · simp only [unglueLast, Expr.lblSrcOcc, lab', List.append_nil]
    exact hsrc'
  · simp only [unglueLast, cupSnake, Expr.lblTgtOcc, lab', List.append_nil]
    rw [htgt]

/-- The new nodes of an ungluing: the unglued owner reading the born wire flagged, and the vacuum on it. -/
def unglueNodes (m : Macro) (v : MacroVertex) (vb J : Expr) (κ ω x y r : ℕ) : List MacroVertex :=
  [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length), v.2 ++ [(r,true)]), (.inl ω,[(r,false)])]

/-- **The ungluing is a step in region form** (Section 14): without events, the owner replaced by the unglued
owner and the vacuum, the born wire new at the letter node of the current, the words of the ungluing appended. -/
theorem unglueWriteLast_regionStep (st : MacroState) (v : MacroVertex) (vb J : Expr) (κ ω x y r : ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (wf' : (unglueWriteLast st.1 v vb J κ ω x y r).WellFormed) (hvS : v ∈ st.1.2.2)
    (rNew : r ∉ st.1.ribbonNames) :
    RegionStep st (st.afterMove (unglueWriteLast st.1 v vb J κ ω x y r) []) [] (unglueWords st.1 y) [v]
      (unglueNodes st.1 v vb J κ ω x y r) [] [(r, st.1.1.length + 2)] where
  drawing := rfl
  strands := rfl
  wiring := rfl
  record := by rw [List.append_nil]; exact rec
  once := by simp [WritesOnce]
  wf := wf
  wf' := wf'
  nodes := fun u hu => by rw [List.mem_singleton.mp hu]; exact hvS
  outside := fun _ _ _ _ _ hq => absurd hq List.not_mem_nil
  outputs := fun _ hev => absurd hev List.not_mem_nil
  inputs := fun _ hev => absurd hev List.not_mem_nil
  ports := fun u hu q hq _ => by
    rw [List.mem_singleton.mp hu] at hq
    exact ⟨_, List.mem_cons_self, List.mem_append_left _ hq⟩
  new := fun r' hr => by
    rw [List.mem_singleton.mp hr]
    exact Or.inl rNew

section Starts

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A letter of a ribbon of old letters is a start at one node only** (Section 14): the ribbon has
a port of each flag,
and a node starting a strand at the letter reads it with the flag of the letter, so two such nodes at two places of the
drawing would be three ports. -/
theorem nodeStartsAt_two {p : MacroState} (wf : p.1.WellFormed) (opp : OldOpposite T.oldLetters p.1)
    (hlen_owners : ∀ u ∈ p.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2,
      (portPlaces p q).length = (portLabels p q).length)
    {v u : MacroVertex} (sub : [v, u].Subperm p.1.2.2) {x : ℕ × ℕ}
    (old : ∀ a ∈ macroWord p.1 x.1, a.1 ∈ T.oldLetters)
    (lens : (replayRecord (startsLabelled p.strands) p.wiring x.1).length = (macroWord p.1 x.1).length)
    (hxv : x ∈ nodeStartsAt T listOne tsrc p v) (hxu : x ∈ nodeStartsAt T listOne tsrc p u) : False := by
  have hlenAt : ∀ q : ℕ × Bool, q.1 = x.1 → (portPlaces p q).length = (portLabels p q).length := fun q hq => by
    rw [length_portPlaces, portLabels_eq_labelsAt, length_labelsAt, hq, lens]
  have vS : v ∈ p.1.2.2 := sub.subset List.mem_cons_self
  have uS : u ∈ p.1.2.2 := sub.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨q₀, hq₀, i₀, z₀, hx₀, hz₀, hl₀⟩ :=
    ReplayTable.mem_nodeStartsAt_leaving_of_owners T listOne tsrc (hlen_owners v vS) hxv
  obtain ⟨e₀, t₀, ht₀, hb₀⟩ := leaving_flag (hlenAt q₀ (mem_portPlaces (List.mem_of_getElem? hx₀)).1.symm) hx₀ hz₀ hl₀
  obtain ⟨q, hq, i, z, hx, hz, hl⟩ :=
    ReplayTable.mem_nodeStartsAt_leaving_of_owners T listOne tsrc (hlen_owners u uS) hxu
  obtain ⟨e₁, t, ht, hb⟩ := leaving_flag (hlenAt q (mem_portPlaces (List.mem_of_getElem? hx)).1.symm) hx hz hl
  have htt : t = t₀ := Option.some.inj (ht.symm.trans ht₀)
  subst htt
  have hqq : q = q₀ := by
    obtain ⟨a₁, b₁⟩ := q
    obtain ⟨a₀, b₀⟩ := q₀
    simp only at e₀ e₁ hb hb₀
    rw [← e₀, ← e₁, ← hb, ← hb₀]
  subst hqq
  have named : q.1 ∈ p.1.ribbonNames := wf.ports v vS q hq₀
  obtain ⟨hf, ht'⟩ := opp q.1 named (by rw [← e₀]; exact old)
  obtain ⟨a, b⟩ := q
  cases b
  · exact flag_count wf sub hq₀ hq ht'
  · exact flag_count wf sub hq₀ hq hf

/-- **The ungluing carries the label invariants of a state** (Lemmas 14.20, 14.23 and 14.34), with the same
labelled letters: the born wire carries the labels of its own places, read by no other ribbon, and the labelled letters
`L` read its word; the old labels, the vacuum and the current cup among them, have no table source; the ribbons of old
letters have ports of both flags. -/
theorem unglueWriteLast_routeStep
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (st : MacroState) (v : MacroVertex) (vb J : Expr) (κ ω x y r : ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (wf' : (unglueWriteLast st.1 v vb J κ ω x y r).WellFormed) (hvS : v ∈ st.1.2.2) (rNew : r ∉ st.1.ribbonNames)
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hωold : ω ∈ T.oldLabels) (hκold : κ ∈ T.oldLabels)
    (hx : st.1.1.word x = []) (y_old : ∀ a ∈ st.1.1.word y, a.1 ∈ T.oldLetters) (hone : (st.1.1.word y).length = 1)
    (opp : OldOpposite T.oldLetters st.1) (own : OwnLabels (· = r) st)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (hLr : (L r).map Prod.fst = st.1.1.word y) :
    RouteStep T listOne tsrc st (st.afterMove (unglueWriteLast st.1 v vb J κ ω x y r) []) L := by
  set m := st.1 with hm
  set st' := st.afterMove (unglueWriteLast m v vb J κ ω x y r) [] with hst'
  have h := unglueWriteLast_regionStep st v vb J κ ω x y r rec wf wf' hvS rNew
  obtain ⟨⟨wvb, hxLt, hyLt⟩, wJ⟩ := wf.recipes v hvS _ hv
  have wordOld : ∀ a < m.1.length, st'.1.1.word a = m.1.word a := fun a ha =>
    WordProgram.word_append (m.1) (unglueWords m y) ha
  obtain ⟨-, -, hzW, hwW, -⟩ := unglueWords_spec m hyLt
  -- the replay, the port labels and the words
  have rep : ∀ e, replayRecord (startsLabelled st'.strands) st'.wiring e =
      replayRecord (startsLabelled st.strands) st.wiring e := fun e => by
    rw [MacroState.afterMove_strands, MacroState.wiring_afterMove, List.append_nil]
  have hP : ∀ q, portLabels st' q = portLabels st q :=
    portLabels_congr (p := st) (p' := st') rfl (List.append_nil _)
  have namesSt : ∀ e ∈ m.ribbonNames, e ∈ st'.1.ribbonNames := fun e he =>
    (mem_names_replaceRegion _ _ _ _ _ _).mpr (Or.inl ⟨he, List.not_mem_nil⟩)
  have wordKept : ∀ e ∈ m.ribbonNames, macroWord st'.1 e = macroWord m e := fun e he =>
    (h.both_ribbon (namesSt e he) he).1
  have wordR : macroWord st'.1 r = m.1.word y := by
    rw [h.fresh_word (e := r) (a := m.1.length + 2) (List.mem_singleton_self _) rNew]
    exact word_unglueLetter m hyLt hone
  have portsV : ∀ q ∈ v.2, q.1 ∈ m.ribbonNames := fun q hq => wf.ports v hvS q hq
  have portsNe : ∀ q ∈ v.2, q.1 ≠ r := fun q hq e => rNew (e ▸ portsV q hq)
  have flatPlaces : v.2.flatMap (portPlaces st') = v.2.flatMap (portPlaces st) :=
    List.flatMap_congr fun q hq => portPlaces_congr (wordKept q.1 (portsV q hq))
  have flatLabels : v.2.flatMap (portLabels st') = v.2.flatMap (portLabels st) :=
    List.flatMap_congr fun q _ => hP q
  have ownerOld : ∀ q ∈ v.2, ∀ a ∈ macroWord m q.1, a.1 ∈ T.oldLetters := lr.owners v hvS _ hv
  have hlenV : ∀ q ∈ v.2, (portPlaces st q).length = (portLabels st q).length :=
    lr.hlen_owners wf v hvS _ hv
  have lenFlat : (v.2.flatMap (portLabels st)).length = (v.2.flatMap (portPlaces st)).length := by
    simp only [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun q hq => (hlenV q hq).symm)
  have oldPlace_iff : ∀ c : ℕ × ℕ, c.1 ∈ m.ribbonNames → (OldPlace T st' c ↔ OldPlace T st c) := fun c hc => by
    unfold OldPlace
    rw [wordKept c.1 hc]
  have hvb : ∀ a ∈ vb.addresses, m.1.word a = st'.1.1.word a := fun a ha =>
    (wordOld a (Expr.addresses_lt vb wvb a ha)).symm
  have hJ : ∀ a ∈ J.addresses, m.1.word a = st'.1.1.word a := fun a ha =>
    (wordOld a (Expr.addresses_lt J wJ a ha)).symm
  have hωno : listOne ω = true → ∀ n k j, tsrc ω n k j = none := fun h1 => hold ω hωold h1
  -- the labels of the born wire
  have lenR : (replayRecord (startsLabelled st.strands) st.wiring r).length = (m.1.word y).length := by
    rw [lr.lengths r, ← hLr, List.length_map]
  have labR : ∀ (i : ℕ) t, (replayRecord (startsLabelled st'.strands) st'.wiring r)[i]? = some t → t.2 = (r, i) :=
    fun i t ht => by
      rw [rep] at ht
      unfold OwnLabels at own
      exact (own r rfl).1 i t ht
  have labOff : ∀ e, e ≠ r → ∀ t ∈ replayRecord (startsLabelled st'.strands) st'.wiring e, t.2.1 ≠ r :=
    fun e he t ht => by
      rw [rep] at ht
      unfold OwnLabels at own
      exact (own r rfl).2 e he t ht
  have onR : ∀ (z : ℕ × ℕ) (j : ℕ), positionLabel st' z = some (r, j) → z = (r, j) := by
    intro z j hz
    obtain ⟨t, ht, htl⟩ := Option.map_eq_some_iff.mp hz
    by_cases hz1 : z.1 = r
    · have h₁ := labR z.2 t (by rw [← hz1]; exact ht)
      rw [htl] at h₁
      exact Prod.ext hz1 (congrArg Prod.snd h₁).symm
    · exact absurd (htl ▸ labOff z.1 hz1 t (List.mem_of_getElem? ht)) (by simp)
  have labelR : ∀ z : ℕ × ℕ, z.1 = r → z.2 < (m.1.word y).length → positionLabel st' z = some (r, z.2) := by
    intro z hz1 hz2
    have hlt : z.2 < (replayRecord (startsLabelled st'.strands) st'.wiring z.1).length := by
      rw [rep, hz1, lenR]; exact hz2
    obtain ⟨t, ht⟩ : ∃ t, (replayRecord (startsLabelled st'.strands) st'.wiring z.1)[z.2]? = some t :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have h₁ := labR z.2 t (by rw [← hz1]; exact ht)
    show ((replayRecord (startsLabelled st'.strands) st'.wiring z.1)[z.2]?).map Prod.snd = some (r, z.2)
    rw [ht, Option.map_some, h₁]
  -- the replay facts after the step
  have replays : ReplaysOn T.oldLetters st'.1 (replayRecord L []) := by
    intro e he hold'
    show (L e).map Prod.fst = macroWord st'.1 e
    rcases h.names_sub he with he₀ | he₀
    · rw [wordKept e he₀] at hold' ⊢
      exact lr.replays e he₀ hold'
    · have her : e = r := by simpa using he₀
      rw [her, wordR]
      exact hLr
  have newOwners : ∀ u ∈ unglueNodes m v vb J κ ω x y r, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2,
      ∀ a ∈ macroWord st'.1 q.1, a.1 ∈ T.oldLetters := by
    intro u hu recipe hr q hq a ha
    simp only [unglueNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rcases List.mem_append.mp hq with hq | hq
      · rw [wordKept q.1 (portsV q hq)] at ha
        exact ownerOld q hq a ha
      · rw [List.mem_singleton.mp hq] at ha
        rw [show ((r, true) : ℕ × Bool).1 = r from rfl, wordR] at ha
        exact y_old a ha
    · cases hr
  have newStripYs : ∀ u ∈ unglueNodes m v vb J κ ω x y r, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      u = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord st'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord st'.1 yOut, a.1 ∈ T.oldLetters := by
    intro u hu sh legIn yIn yOut legOut hst
    simp only [unglueNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact absurd (congrArg Prod.fst hst) (by simp [stripNode])
    · exact absurd (congrArg (fun w => w.2.length) hst) (by simp [stripNode])
  have lr' := lr.step h replays newOwners newStripYs
  -- the new nodes are no nodes of the state
  have newNotOld : ∀ u ∈ unglueNodes m v vb J κ ω x y r, u ∉ m.2.2 := by
    intro u hu huS
    simp only [unglueNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact rNew (wf.ports _ huS (r, true) (List.mem_append_right _ (List.mem_singleton_self _)))
    · exact rNew (wf.ports _ huS (r, false) (List.mem_singleton_self _))
  -- a place of a port of the owner lies on a ribbon of the state other than the born wire
  have placeV : ∀ c ∈ v.2.flatMap (portPlaces st), c.1 ∈ m.ribbonNames ∧ c.1 ≠ r := fun c hc => by
    obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.mp hc
    rw [(mem_portPlaces hcq).1]
    exact ⟨portsV q hq, portsNe q hq⟩
  -- the starts of the unglued owner at the old ports are starts of the owner
  have startsOld : ∀ z ∈ nodeStartsAt T listOne tsrc st'
      (.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length), v.2 ++ [(r,true)]), z.1 ≠ r →
      z ∈ nodeStartsAt T listOne tsrc st v := by
    intro z hz hzr
    simp only [nodeStartsAt] at hz
    obtain ⟨j, hjf, hjz⟩ := List.mem_filterMap.mp hz
    obtain ⟨-, hcond⟩ := List.mem_filter.mp hjf
    simp only [decide_eq_true_eq] at hcond
    obtain ⟨hlab, hconn⟩ := hcond
    rw [List.flatMap_append, flatPlaces] at hjz hconn
    rw [List.flatMap_append, flatLabels] at hlab
    have hjlt : j < (v.2.flatMap (portPlaces st)).length := by
      by_contra hge
      push Not at hge
      rw [List.getElem?_append_right hge, List.flatMap_singleton] at hjz
      exact hzr (mem_portPlaces (List.mem_of_getElem? hjz)).1
    rw [List.getElem?_append_left hjlt] at hjz
    rw [List.getElem?_append_left (by rw [lenFlat]; exact hjlt)] at hlab
    obtain ⟨v₁, ports⟩ := v
    simp only at hv
    subst hv
    simp only [nodeStartsAt]
    refine List.mem_filterMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, hjz⟩
    simp only [decide_eq_true_eq]
    refine ⟨hlab, fun j' hj' hne hc => hconn j'
      (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hj' (Nat.le_add_right _ _)) hne ?_⟩
    exact Expr.conn_unglueLast hvb hJ hωno hc
  refine ⟨fun ⟨ow, lc, sl⟩ => ⟨?_, ?_, ?_⟩, lr'⟩
  · -- the owner labels
    refine h.ownerLabels ow fun u hu recipe hr => ?_
    simp only [unglueNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · obtain rfl := Sum.inr.inj hr
      have hlenR : (portLabels st' (r, true)).length = (m.1.word y).length := by
        rw [portLabels_eq_labelsAt, length_labelsAt, show ((r, true) : ℕ × Bool).1 = r from rfl, rep, lenR]
      have typed := ownerTyped_unglueLast_ext (Lr := portLabels st' (r, true)) (fun h1 => hold κ hκold h1) hvb hJ
        (by rw [wordOld x hxLt]; exact hx) (wordOld y hyLt) hwW hzW hlenR (ow v hvS _ hv)
      show OwnerTyped st'.1.1 listOne tsrc _ ((v.2 ++ [(r,true)]).flatMap (portLabels st'))
      rw [List.flatMap_append, flatLabels, List.flatMap_singleton]
      exact typed
    · cases hr
  · -- the label components
    set N : List StrandStart := (List.range (m.1.word y).length).map fun j => (r, j) with hN
    have horig : OriginsInDrawingNew T st st' [] N := by
      intro z hz oz lz
      by_cases hz1 : z.1 = r
      · left
        obtain ⟨t, ht⟩ : ∃ t, (replayRecord (startsLabelled st'.strands) st'.wiring z.1)[z.2]? = some t := by
          cases hc : (replayRecord (startsLabelled st'.strands) st'.wiring z.1)[z.2]? with
          | none =>
            exfalso
            apply lz
            show ((replayRecord (startsLabelled st'.strands) st'.wiring z.1)[z.2]?).map Prod.snd = none
            rw [hc]
            rfl
          | some t => exact ⟨t, rfl⟩
        have hlt : z.2 < (m.1.word y).length := by
          have := (List.getElem?_eq_some_iff.mp ht).1
          rw [rep, hz1, lenR] at this
          exact this
        exact ⟨(r, z.2), List.mem_map.mpr ⟨z.2, List.mem_range.mpr hlt, rfl⟩, labelR z hz1 hlt⟩
      · right
        have hs : z.1 ∈ m.ribbonNames := by
          rcases h.names_sub (ribbon_of_mem_drawingPositions hz) with h₁ | h₁
          · exact h₁
          · exact absurd (by simpa using h₁) hz1
        obtain ⟨hzs, hold'', hlab, -⟩ := h.position_kept T hz hs
        exact ⟨z, Or.inl ⟨fun _ hev => absurd hev List.not_mem_nil, rfl⟩, hzs, hold''.mp oz, hlab⟩
    have hnew : NewLabelJoins T listOne tsrc st' N := by
      intro a _ c _ _ _ l hl la lc'
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
      rw [onR a j la, onR c j lc']
      exact Relation.EqvGen.refl _
    have hloc : LocalJoins T listOne tsrc st st' [] [v] (unglueNodes m v vb J κ ω x y r)
        [(r, m.1.length + 2)] := by
      intro a c _ _ za zc ha hc hac
      obtain rfl := moveOrigin_nil ha
      obtain rfl := moveOrigin_nil hc
      refine Relation.EqvGen.mono (fun p q ⟨op, oq, u, hu, hp⟩ => ?_) _ _ hac
      rw [List.mem_singleton.mp hu] at hp
      rcases hp with ⟨recipe, hrec, j, j', hj, hj', hcn⟩ | ⟨yIn, yOut, k, hvk, -, -, -⟩
      · rw [hv] at hrec
        obtain rfl := Sum.inr.inj hrec
        have pp := placeV p (List.mem_of_getElem? hj)
        have pq := placeV q (List.mem_of_getElem? hj')
        have hjl := (List.getElem?_eq_some_iff.mp hj).1
        have hjl' := (List.getElem?_eq_some_iff.mp hj').1
        refine ⟨(oldPlace_iff p pp.1).mpr op, (oldPlace_iff q pq.1).mpr oq, _, List.mem_cons_self, Or.inl
          ⟨_, rfl, j, j', ?_, ?_, Expr.conn_unglueLast hvb hJ hωno hcn⟩⟩
        · rw [List.flatMap_append, flatPlaces, List.getElem?_append_left hjl]
          exact hj
        · rw [List.flatMap_append, flatPlaces, List.getElem?_append_left hjl']
          exact hj'
      · exfalso
        rcases hvk with ⟨s₁, legIn, legOut, hst⟩ | ⟨g, -, -, hg⟩
        · rw [hst] at hv
          simp [stripNode] at hv
        · rw [hg] at hv
          simp [hostPassNode] at hv
    have hstarts : NewNodeStarts T listOne tsrc st st' := by
      refine h.newNodeStarts T listOne tsrc (fun z => if z.1 = r then none else some z) ?_ ?_ ?_
      · intro u hu _ z hz oz y' hy
        by_cases hzr : z.1 = r
        · simp [hzr] at hy
        · simp only [hzr, ↓reduceIte, Option.some.injEq] at hy
          subst hy
          simp only [unglueNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · have hzv := startsOld z hz hzr
            obtain ⟨q₀, hq₀, hzq₀⟩ := mem_nodeStartsAt T listOne tsrc hzv
            have hz1 : z.1 = q₀.1 := (mem_portPlaces hzq₀).1
            have zs : z.1 ∈ m.ribbonNames := hz1 ▸ portsV q₀ hq₀
            have zold : ∀ a ∈ macroWord m z.1, a.1 ∈ T.oldLetters := hz1 ▸ ownerOld q₀ hq₀
            refine ⟨List.mem_filter.mpr ⟨?_, by simpa using (oldPlace_iff z zs).mp oz⟩, ?_, ?_⟩
            · rw [nodeStartPlaces_eq]
              exact List.mem_flatMap.mpr ⟨v, hvS, hzv⟩
            · unfold positionLabel
              rw [rep]
            · intro u' hu' hus hzu
              have sub : [v, u'].Subperm m.2.2 := by
                by_cases hud : u' = v
                · subst hud
                  rw [h.nodes_eq, List.mem_append] at hu'
                  rcases hu' with hu' | hu'
                  · exact pair_subperm_of_eraseAll _ _ hu' (List.mem_singleton_self _)
                  · exact absurd hus (newNotOld _ hu')
                · exact (List.nodup_cons.mpr ⟨by simpa using Ne.symm hud, List.nodup_singleton _⟩).subperm
                    fun w hw => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                      rcases hw with rfl | rfl
                      · exact hvS
                      · exact hus
              exact nodeStartsAt_two T listOne tsrc wf opp (lr.hlen_owners wf) sub zold (lr.lens zs zold) hzv hzu
          · exfalso
            obtain ⟨q₀, hq₀, hzq₀⟩ := mem_nodeStartsAt T listOne tsrc hz
            rw [List.mem_singleton.mp hq₀] at hzq₀
            exact hzr (mem_portPlaces hzq₀).1
      · intro _ _ _ z _ _ _ _ z' _ _ _ y' hy hy'
        by_cases hzr : z.1 = r
        · simp [hzr] at hy
        · by_cases hzr' : z'.1 = r
          · simp [hzr'] at hy'
          · simp only [hzr, hzr', ↓reduceIte, Option.some.injEq] at hy hy'
            exact hy.trans hy'.symm
      · intro u hu _ z hz _ hnone z' _ hne heq
        have hzr : z.1 = r := by
          by_contra hzr
          simp [hzr] at hnone
        obtain ⟨q₀, hq₀, hzq₀⟩ := mem_nodeStartsAt T listOne tsrc hz
        obtain ⟨hq₀z, hlt⟩ := mem_portPlaces hzq₀
        have hlt' : z.2 < (m.1.word y).length := by
          rw [← hq₀z, hzr, wordR] at hlt
          exact hlt
        have lz := labelR z hzr hlt'
        rw [lz] at heq
        exact hne ((onR z' z.2 heq).trans (Prod.ext hzr.symm rfl))
    exact labelComponentsAfterNew T listOne tsrc lc horig hnew (h.originJoins T listOne tsrc hloc) hstarts
  · -- the strip labels
    refine h.stripLabels sl fun u hu _ sh legIn yIn yOut legOut hst => ?_
    simp only [unglueNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact absurd (congrArg Prod.fst hst) (by simp [stripNode])
    · exact absurd (congrArg (fun w => w.2.length) hst) (by simp [stripNode])

end Starts

end SymPlGH.Record.Direct
