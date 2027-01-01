module

public import SymPlGH.Even.Direct.TerminalEnds
public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.Replay.ReplayLabelPassages
public import SymPlGH.Even.Direct.Replay.ReplayDecoSorts
public import SymPlGH.Even.Direct.Replay.ReplayLengths

/-!
# The node starts of the owner recipes at a terminal state

Lemmas 14.23 and 14.34 (every strand has one start: a strand
is a path through the nodes with one start; it ends at a leg of a bounded coupon that is not a continuation).

At a state whose owners read their own addresses, the letters at which an owner recipe starts strands
(`recipeStarts`: the leaving output letters of its occurrences, and those of its tables continuing no letter) lie one
on each strand (`Expr.freeStart_unique`). A start on a strand meeting a port carries the label of the first port the
strand meets, a place at which the owner starts a strand (`nodeStartsAt`); a start on a strand meeting no port carries
the fresh label of the copy of the first letter of its strand (`terminalFresh`). So the start labels of every owner are
among the labels of its starting places and its fresh labels, each counted once (`terminal_own`), and the fresh labels
of all owners are distinct (`terminal_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-! ## The start letters of a recipe -/

/-- **The start letters of a coupon of a recipe** (Lemma 14.34): its leaving output letters, at a table of
list `1` those continuing no letter. -/
def couponStarts (ws : WordProgram) (lab : ℕ → List LabelSeg) (c : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range (ws.word c.2.2).length).filter fun j =>
    (!listOne c.1 || (tsrc c.1 (ws.word c.2.1).length (ws.word c.2.2).length j).isNone) &&
      (Expr.labOf lab (c.2.2, j)).2.2).map fun j => (c.2.2, j)

/-- The start letters of the coupons of a recipe. -/
def recipeStarts (ws : WordProgram) (lab : ℕ → List LabelSeg) (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) :=
  (recipeTriples r).flatMap (couponStarts listOne tsrc ws lab)

/-- **The label of the strand of a letter of an owner recipe** under the terminal segments: the label of the node its
segment references. -/
def startLabel (p : MacroState) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : StrandStart :=
  nodeLabel p (letterKey listOne tsrc p v r x).1

/-- **The fresh labels an owner starts** (Lemma 14.34): the labels of its start letters on strands meeting no port. -/
def terminalFresh (p : MacroState) (v : MacroVertex) : List StrandStart :=
  match v.1 with
  | .inl _ => []
  | .inr r => ((recipeStarts listOne tsrc p.1.1 (ownerLab listOne tsrc p v) r).filter fun x =>
      (portIndex listOne tsrc p.1.1 r x).isNone).map (startLabel listOne tsrc p v r)

/-- The datum giving every letter of a recipe word a node of its own above the ribbons, by its address and place. -/
def chainProbe (p : MacroState) : RecipeDatum :=
  ⟨fun w => (List.range (p.1.1.word w).length).map fun i => ((ribbonProgram p).length + Nat.pair w i, false, false, 0),
    fun _ _ => .one, []⟩

open Classical in
/-- **The indices of the places at which an owner starts strands** (Section 14): the leaving places of its ports
joined by no strand of its recipe to another place. -/
def ownerStartIdx (p : MacroState) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr) : List ℕ :=
  (List.range (v.2.flatMap (portPlaces p)).length).filter fun j =>
    ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true ∧
      ∀ j' < (v.2.flatMap (portPlaces p)).length, j' ≠ j → ¬ r.Conn p.1.1 listOne tsrc (true, j) (true, j')

variable {listOne tsrc}

/-- The node starts of an owner are its start indices read off its port places. -/
theorem nodeStartsAt_owner {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (p : MacroState) {v : MacroVertex}
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) :
    nodeStartsAt T listOne tsrc p v =
      (ownerStartIdx listOne tsrc p v r).filterMap fun j => (v.2.flatMap (portPlaces p))[j]? := by
  unfold nodeStartsAt ownerStartIdx
  rw [hr]

section Generic

variable {ws : WordProgram} {lab : ℕ → List LabelSeg}

/-- A coupon start is a position of the target word of the triple. -/
theorem mem_couponStarts {c : ℕ × ℕ × ℕ} {x : ℕ × ℕ} (h : x ∈ couponStarts listOne tsrc ws lab c) :
    x.1 = c.2.2 ∧ x.2 < (ws.word c.2.2).length ∧
      (!listOne c.1 || (tsrc c.1 (ws.word c.2.1).length (ws.word c.2.2).length x.2).isNone) = true ∧
      (Expr.labOf lab x).2.2 = true := by
  unfold couponStarts at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  obtain ⟨hjr, hjp⟩ := List.mem_filter.mp hj
  simp only [Bool.and_eq_true] at hjp
  exact ⟨rfl, List.mem_range.mp hjr, hjp.1, hjp.2⟩

/-- **The start letters of a recipe start strands at its coupons.** -/
theorem freeStart_of_mem_recipeStarts {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ}
    (h : x ∈ recipeStarts listOne tsrc ws lab r) : Expr.FreeStart ws listOne tsrc lab r x := by
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨h1, h2, h3, h4⟩ := mem_couponStarts hx
  refine ⟨c, hc, h1, h2, h4, ?_⟩
  cases hl : listOne c.1
  · simp [Expr.joinPartner, hl]
  · simp only [hl, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at h3
    simp [Expr.joinPartner, hl, h1, h2, h3]

/-- The targets of the triples of a recipe form a sublist of its addresses. -/
theorem targets_sublist : ∀ r : SymPlGH.Record.Direct.Expr,
    ((recipeTriples r).map fun c => c.2.2).Sublist r.addresses
  | .coupon l s t => by simp [recipeTriples, Expr.addresses]
  | .identity _ => by simp [recipeTriples]
  | .cup _ => by simp [recipeTriples]
  | .cap _ => by simp [recipeTriples]
  | .comp f g => by
      simp only [recipeTriples, List.map_append, Expr.addresses]
      exact (targets_sublist f).append (targets_sublist g)
  | .tensor f g => by
      simp only [recipeTriples, List.map_append, Expr.addresses]
      exact (targets_sublist f).append (targets_sublist g)

/-- **The start letters of a recipe reading each address once are distinct.** -/
theorem recipeStarts_nodup {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) :
    (recipeStarts listOne tsrc ws lab r).Nodup := by
  have ht : ((recipeTriples r).map fun c => c.2.2).Nodup := (targets_sublist r).nodup hnd
  unfold recipeStarts
  refine List.nodup_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
  · unfold couponStarts
    exact ((List.nodup_range).filter _).map fun i j h => by simpa using h
  · refine (List.pairwise_map.mp ht).imp fun {c c'} hcc' => ?_
    intro x hx hx'
    exact hcc' ((mem_couponStarts hx).1.symm.trans (mem_couponStarts hx').1)

/-- In a list without repetition whose images under a partial map have none, two elements with one image are
equal. -/
theorem eq_of_filterMap_nodup {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup → ∀ {a b : α} {c : β}, a ∈ l → b ∈ l → f a = some c →
      f b = some c → a = b
  | [], _, _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | d :: l, hl, hf, a, b, c, ha, hb, hfa, hfb => by
      obtain ⟨hdl, hl'⟩ := List.nodup_cons.mp hl
      have hrest : (l.filterMap f).Nodup := by
        rw [List.filterMap_cons] at hf
        split at hf
        · exact hf
        · exact (List.nodup_cons.mp hf).2
      have hc : ∀ e ∈ l, f e = some c → f d = some c → False := by
        intro e he hfe hfd
        rw [List.filterMap_cons, hfd] at hf
        exact (List.nodup_cons.mp hf).1 (List.mem_filterMap.mpr ⟨e, he, hfe⟩)
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hc b hb' hfb hfa).elim
      · exact (hc a ha' hfa hfb).elim
      · exact eq_of_filterMap_nodup hl' hrest ha' hb' hfa hfb

/-- The labels of a flat map of singletons are the mapped labels. -/
theorem map_flatMap_label {α β γ : Type} {J : List α} {g : α → List β} {lbl : β → γ} {h : α → γ}
    (hg : ∀ j ∈ J, (g j).map lbl = [h j]) : (J.flatMap g).map lbl = J.map h := by
  induction J with
  | nil => rfl
  | cons j J ih =>
      rw [List.flatMap_cons, List.map_append, hg j List.mem_cons_self,
        ih fun j' hj' => hg j' (List.mem_cons_of_mem _ hj'), List.map_cons]
      rfl

/-- The labels of a filtered flat map of singletons are the mapped filtered labels. -/
theorem filter_flatMap_label {α β γ δ : Type} {X : List α} {key : α → β} {pred : β → Bool} {D : β → List γ}
    {lbl : γ → δ} {h : α → δ} (hD : ∀ x ∈ X, (D (key x)).map lbl = [h x]) :
    (((X.map key).filter pred).flatMap D).map lbl = (X.filter (pred ∘ key)).map h := by
  rw [List.filter_map, List.flatMap_map]
  exact map_flatMap_label fun x hx => hD x (List.mem_filter.mp hx).1

end Generic

/-! ## The copies of the recipe letters -/

/-- The node label of a probe address, in closed form. -/
theorem nodeLabel_probe (p : MacroState) (w i : ℕ) :
    nodeLabel p ((ribbonProgram p).length + Nat.pair w i) =
      (freshRibbon p, (ribbonProgram p).length + Nat.pair w i) := by
  have h : ¬ ((ribbonProgram p).length + Nat.pair w i < (ribbonProgram p).length) := by omega
  simp only [nodeLabel, h, ↓reduceIte]

/-- **Every copy of a letter of a recipe word is a letter node** of the copied recipe words, with the label the probe
datum gives its address and place. -/
theorem chainOccs_letter (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) {i : ℕ}
    (hi : i < (p.1.1.word w).length) :
    ∃ a, (derivedChains p (chainProbe p)).1.node ((chainOccs p w).getD i (0, false)).1 =
      .letter (a, nodeLabel p ((ribbonProgram p).length + Nat.pair w i)) := by
  have hlen : ∀ w' ∈ recipeAddrs p,
      ((recipeLabelled p ((chainProbe p).segs w') w').map Prod.snd).length = (p.1.1.word w').length :=
    fun w' _ => length_recipeLabels p ((chainProbe p).segs w') w'
  have hF := occs_copyChains p.1.1 (ribbonProgram p)
    (fun w' => (recipeLabelled p ((chainProbe p).segs w') w').map Prod.snd) (recipeAddrs p) hlen w hw
  have hocc : (derivedChains p (chainProbe p)).1.occs ((derivedChains p (chainProbe p)).2 w) = chainOccs p w := by
    rw [occs_derivedChains, derivedChains_snd]
    rfl
  change List.Forall₂ _ ((derivedChains p (chainProbe p)).1.occs ((derivedChains p (chainProbe p)).2 w)) _ at hF
  rw [hocc] at hF
  have hlo : i < (chainOccs p w).length := by
    rw [hF.length_eq]
    simp [length_occs_liftWords, hlen w hw, hi]
  have e := hF.get hlo (by rw [← hF.length_eq]; exact hlo)
  simp only [List.get_eq_getElem, List.getElem_zip] at e
  rw [List.getD_eq_getElem _ _ hlo]
  refine ⟨leafLetter p.1.1 (((liftWords p.1.1).occs w)[i]'(by rw [length_occs_liftWords]; exact hi)).1,
    e.2.trans ?_⟩
  congr 2
  simp [recipeLabelled, chainProbe, hi]

/-- **The copies of the recipe letters lie above the ribbons.** -/
theorem chainOccs_ge (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) {i : ℕ} (hi : i < (p.1.1.word w).length) :
    (ribbonProgram p).length ≤ ((chainOccs p w).getD i (0, false)).1 := by
  obtain ⟨a, ha⟩ := chainOccs_letter p hw hi
  by_contra hlt
  push Not at hlt
  obtain ⟨extra, he⟩ := (chainsInv_derived p (chainProbe p)).ext
  rw [he, DecoProgram.node_append _ _ hlt] at ha
  have hmem : DecoNode.letter (a, nodeLabel p ((ribbonProgram p).length + Nat.pair w i)) ∈ ribbonProgram p := by
    rw [← ha]
    unfold DecoProgram.node
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have h2 := lt_freshRibbon (letterNodes_ribbonProgram p _ hmem).2
  rw [nodeLabel_probe] at h2
  exact lt_irrefl _ h2

/-- **Distinct recipe letters have distinct copies.** -/
theorem chainOccs_inj (p : MacroState) {w w' : ℕ} (hw : w ∈ recipeAddrs p) (hw' : w' ∈ recipeAddrs p) {i i' : ℕ}
    (hi : i < (p.1.1.word w).length) (hi' : i' < (p.1.1.word w').length)
    (h : ((chainOccs p w).getD i (0, false)).1 = ((chainOccs p w').getD i' (0, false)).1) : w = w' ∧ i = i' := by
  obtain ⟨a, ha⟩ := chainOccs_letter p hw hi
  obtain ⟨a', ha'⟩ := chainOccs_letter p hw' hi'
  rw [h, ha'] at ha
  simp only [DecoNode.letter.injEq, Prod.mk.injEq] at ha
  rw [nodeLabel_probe, nodeLabel_probe, Prod.mk.injEq] at ha
  have hp : Nat.pair w i = Nat.pair w' i' := by
    have := (Prod.mk.inj ha.2).2
    omega
  exact Nat.pair_eq_pair.mp hp

/-! ## The terminal state -/

section Terminal

variable {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- An owner recipe has distinct addresses. -/
theorem owner_nodup {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) :
    r.addresses.Nodup := by
  have h := (List.nodup_flatMap.mp hF.nodup).1 v hv
  simpa [ownerAddrs, hr] using h

omit hF in
/-- The direction of the letter key is the direction of the owner label. -/
theorem letterKey_dir (p : MacroState) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) :
    (letterKey listOne tsrc p v r x).2.2 = (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 := by
  unfold letterKey
  split <;> rfl

/-- **The labels of a port are as many as its places** when the replay of the starts reproduces the ribbons. -/
theorem portLabels_length_eq {q : ℕ × Bool} (hq : q.1 ∈ p.1.ribbonNames) :
    (portLabels p q).length = (portPlaces p q).length := by
  obtain ⟨W, hW, hist⟩ := hF.history
  have h1 : (portLabels p q).length = (replayRecord (startsLabelled p.strands) p.wiring q.1).length := by
    unfold portLabels
    split_ifs <;> simp [dualLabels]
  have h2 := congrArg List.length (hist q.1 hq)
  rw [List.length_map] at h2
  have h3 : (portPlaces p q).length = (macroWord p.1 q.1).length := by
    unfold portPlaces
    split_ifs <;> simp
  rw [h1, hW.replay_length, h2, h3]

/-- The position labels of the port places are the port labels. -/
theorem positionLabel_portPlaces {v : MacroVertex} (hv : v ∈ p.1.2.2) :
    (v.2.flatMap (portPlaces p)).map (positionLabel p) = (v.2.flatMap (portLabels p)).map fun z => z.1 := by
  rw [List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr fun q hq =>
    map_positionLabel_portPlaces p q (portLabels_length_eq hF (hF.wf.ports v hv q hq))

/-- **A free end on a strand meeting a port carries the label of a place at which its owner starts a strand**
(Lemmas 14.23 and 14.34): the first port its strand meets is a leaving place of the owner joined by no other strand. -/
theorem freeEnd_portPlace {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)
    (hOnce : r.TablesOnce p.1.1 listOne tsrc) {e₀ : (ℕ × ℕ) × Bool}
    (he : Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r e₀) {k : ℕ}
    (hk : portIndex listOne tsrc p.1.1 r e₀.1 = some k) :
    k ∈ ownerStartIdx listOne tsrc p v r ∧ ∃ π, (v.2.flatMap (portPlaces p))[k]? = some π ∧
      positionLabel p π = some (startLabel listOne tsrc p v r e₀.1) := by
  obtain ⟨hLT, -, hTgtL⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  have hC := hF.tables v hv r hr
  have hnd := owner_nodup hF hv hr
  obtain ⟨y, b, hy, hxy⟩ := portIndex_some hk
  obtain ⟨hout, huniq⟩ := Expr.FreeEnd.port p.1.1 listOne tsrc _ hnd hOnce hLT hTy hC he hy hxy
  have hlk : (v.2.flatMap (portLabels p))[k]? =
      some (LabelSeg.flip b (Expr.labOf (ownerLab listOne tsrc p v) y)) := by
    rw [← hTgtL, Expr.lblTgt_eq p.1.1 listOne tsrc _ r hLT, List.getElem?_map, hy]
    rfl
  have hk1 : k < (v.2.flatMap (portLabels p)).length := (List.getElem?_eq_some_iff.mp hlk).1
  have hlenP : (v.2.flatMap (portPlaces p)).length = (v.2.flatMap (portLabels p)).length := by
    simpa using congrArg List.length (positionLabel_portPlaces hF hv)
  have hk2 : k < (v.2.flatMap (portPlaces p)).length := hlenP ▸ hk1
  refine ⟨?_, (v.2.flatMap (portPlaces p))[k], List.getElem?_eq_getElem hk2, ?_⟩
  · have hdir : ((Expr.labOf (ownerLab listOne tsrc p v) y).2.2 != b) = true := by
      revert hout
      unfold Expr.endOut
      cases (Expr.labOf (ownerLab listOne tsrc p v) y).2.2 <;> cases b <;> simp
    unfold ownerStartIdx
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hk2, ?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨by simp [hlk, Expr.labelFlip_dir, hdir], fun k' _ hne hconn => ?_⟩
    rcases Expr.linked_of_conn p.1.1 listOne tsrc r hTy hconn with h | ⟨y0, y1, h0, h1, h01⟩
    · exact hne (Prod.mk.inj h).2.symm
    · simp only [Expr.placeLetter, ↓reduceIte] at h0 h1
      rw [hy] at h0
      obtain rfl := Option.some.inj h0
      obtain ⟨⟨y1', b1⟩, hy1, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact hne (huniq k' y1' b1 hy1 (Relation.EqvGen.trans _ _ _ hxy h01))
  · have e1 := congrArg (fun L => L[k]?) (positionLabel_portPlaces hF hv)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk2, Option.map_some] at e1
    rw [portLabels_eq_portSegsZero hF.wf hv, List.getElem?_map] at e1
    have hk3 : k < (portSegsZero p v).length := by
      have := hk1
      rw [portLabels_eq_portSegsZero hF.wf hv, List.length_map] at this
      exact this
    rw [List.getElem?_eq_getElem hk3] at e1
    simp only [Option.map_some, Option.some.injEq] at e1
    rw [e1]
    simp only [startLabel, letterKey, hk, List.getD_eq_getElem _ _ hk3]

/-- **A start on a strand meeting a port carries the label of a place at which its owner starts a strand**
(Lemmas 14.23 and 14.34): the first port the strand meets is a leaving place of the owner joined by no other strand. -/
theorem start_port {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)
    (hOnce : r.TablesOnce p.1.1 listOne tsrc) {x : ℕ × ℕ}
    (hx : x ∈ recipeStarts listOne tsrc p.1.1 (ownerLab listOne tsrc p v) r) {k : ℕ}
    (hk : portIndex listOne tsrc p.1.1 r x = some k) :
    k ∈ ownerStartIdx listOne tsrc p v r ∧ ∃ π, (v.2.flatMap (portPlaces p))[k]? = some π ∧
      positionLabel p π = some (startLabel listOne tsrc p v r x) :=
  freeEnd_portPlace hF hv hr hOnce
    (Expr.freeEnd_of_freeStart p.1.1 listOne tsrc _ (owner_nodup hF hv hr) (freeStart_of_mem_recipeStarts hx)) hk

omit hF in
/-- **A start on a strand meeting no port carries the fresh label of the copy of the first letter of its strand.** -/
theorem start_fresh {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)
    {x : ℕ × ℕ} (hx : x ∈ r.addresses.flatMap (Expr.posWord p.1.1)) (hk : portIndex listOne tsrc p.1.1 r x = none) :
    strandRep listOne tsrc p.1.1 r x ∈ r.addresses.flatMap (Expr.posWord p.1.1) ∧
      startLabel listOne tsrc p v r x = (freshRibbon p, ((chainOccs p (strandRep listOne tsrc p.1.1 r x).1).getD
        (strandRep listOne tsrc p.1.1 r x).2 (0, false)).1) := by
  obtain ⟨hyR, -⟩ := strandRep_spec (listOne := listOne) (tsrc := tsrc) hx
  refine ⟨hyR, ?_⟩
  obtain ⟨a', ha', hy'⟩ := List.mem_flatMap.mp hyR
  obtain ⟨hy1, hy2⟩ := (Expr.mem_posWord p.1.1).mp hy'
  subst hy1
  have hge := chainOccs_ge p (recipeAddrs_of_owner hv hr ha') hy2
  have hlt : ¬ (((chainOccs p (strandRep listOne tsrc p.1.1 r x).1).getD (strandRep listOne tsrc p.1.1 r x).2
      (0, false)).1 < (ribbonProgram p).length) := by omega
  simp only [startLabel, letterKey, hk, nodeLabel, hlt, ↓reduceIte]

/-- The fresh labels of an owner are labels of copies of letters of its recipe, of strands meeting no port. -/
theorem mem_terminalFresh {v : MacroVertex} (hv : v ∈ p.1.2.2) {l : StrandStart}
    (hl : l ∈ terminalFresh listOne tsrc p v) :
    ∃ r, v.1 = .inr r ∧ ∃ y ∈ r.addresses.flatMap (Expr.posWord p.1.1),
      l = (freshRibbon p, ((chainOccs p y.1).getD y.2 (0, false)).1) := by
  rcases hr : v.1 with l' | r
  · simp [terminalFresh, hr] at hl
  · refine ⟨r, rfl, ?_⟩
    simp only [terminalFresh, hr] at hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hxS, hxk⟩ := List.mem_filter.mp hx
    have hpos := (Expr.freeStart_props p.1.1 listOne tsrc _ (owner_nodup hF hv hr)
      (freeStart_of_mem_recipeStarts hxS)).2.2.1
    obtain ⟨h1, h2⟩ := start_fresh hv hr hpos (Option.isNone_iff_eq_none.mp hxk)
    exact ⟨_, h1, h2⟩

/-- **The fresh labels are fresh** (`hfreshR` of `nodeStartLabelsDistinct_of_components`). -/
theorem terminal_freshRibbon : ∀ v ∈ p.1.2.2, ∀ l ∈ terminalFresh listOne tsrc p v, l.1 = freshRibbon p := by
  intro v hv l hl
  obtain ⟨r, -, y, -, rfl⟩ := mem_terminalFresh hF hv hl
  rfl

omit hF in
/-- **A coupon node has no fresh labels.** -/
theorem terminal_fresh0 : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → terminalFresh listOne tsrc p v = [] := by
  intro v _ l hl
  simp [terminalFresh, hl]

/-- **The fresh labels of the owners are distinct** (Lemma 14.34: every strand has one start). -/
theorem terminal_fresh (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    (p.1.2.2.flatMap (terminalFresh listOne tsrc p)).Nodup := by
  have hpw : p.1.2.2.Pairwise fun v u => (ownerAddrs v).Disjoint (ownerAddrs u) :=
    (List.nodup_flatMap.mp hF.nodup).2
  refine List.nodup_flatMap.mpr ⟨fun v hv => ?_, hpw.imp_of_mem fun {v u} hv hu hvu => ?_⟩
  · rcases hr : v.1 with l | r
    · simp [terminalFresh, hr]
    · simp only [terminalFresh, hr]
      have hnd := owner_nodup hF hv hr
      obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
      have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
      refine List.Nodup.map_on (fun x hx x' hx' hxx' => ?_) ((recipeStarts_nodup hnd).filter _)
      obtain ⟨hxS, hxk⟩ := List.mem_filter.mp hx
      obtain ⟨hxS', hxk'⟩ := List.mem_filter.mp hx'
      have hfs := freeStart_of_mem_recipeStarts hxS
      have hfs' := freeStart_of_mem_recipeStarts hxS'
      have hpos := (Expr.freeStart_props p.1.1 listOne tsrc _ hnd hfs).2.2.1
      have hpos' := (Expr.freeStart_props p.1.1 listOne tsrc _ hnd hfs').2.2.1
      obtain ⟨hy, e⟩ := start_fresh hv hr hpos (Option.isNone_iff_eq_none.mp hxk)
      obtain ⟨hy', e'⟩ := start_fresh hv hr hpos' (Option.isNone_iff_eq_none.mp hxk')
      rw [e, e', Prod.mk.injEq] at hxx'
      obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hy
      obtain ⟨a', ha', hya'⟩ := List.mem_flatMap.mp hy'
      obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hya
      obtain ⟨h1', h2'⟩ := (Expr.mem_posWord p.1.1).mp hya'
      subst h1 h1'
      obtain ⟨ew, ei⟩ := chainOccs_inj p (recipeAddrs_of_owner hv hr ha) (recipeAddrs_of_owner hv hr ha') h2 h2'
        hxx'.2
      have hrep : strandRep listOne tsrc p.1.1 r x = strandRep listOne tsrc p.1.1 r x' := Prod.ext ew ei
      have hl := (strandRep_spec (listOne := listOne) (tsrc := tsrc) hpos).2
      have hl' := (strandRep_spec (listOne := listOne) (tsrc := tsrc) hpos').2
      rw [hrep] at hl
      exact Expr.freeStart_unique p.1.1 listOne tsrc _ hnd (hOnce v hv r hr) hLT hTy (hF.tables v hv r hr) hfs hfs'
        (Relation.EqvGen.trans _ _ _ hl (Relation.EqvGen.symm _ _ hl'))
  · intro l hl hl'
    obtain ⟨r, hr, y, hy, rfl⟩ := mem_terminalFresh hF hv hl
    obtain ⟨r', hr', y', hy', e⟩ := mem_terminalFresh hF hu hl'
    rw [Prod.mk.injEq] at e
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hy
    obtain ⟨a', ha', hya'⟩ := List.mem_flatMap.mp hy'
    obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hya
    obtain ⟨h1', h2'⟩ := (Expr.mem_posWord p.1.1).mp hya'
    subst h1 h1'
    obtain ⟨ew, -⟩ := chainOccs_inj p (recipeAddrs_of_owner hv hr ha) (recipeAddrs_of_owner hu hr' ha') h2 h2' e.2
    rw [ew] at ha
    exact hvu (by simpa [ownerAddrs, hr] using ha) (by simpa [ownerAddrs, hr'] using ha')

/-- **The start labels of an owner in the decorated replay of the terminal segments are those of its start letters**,
when the tables of the route read their sources on the letters. -/
theorem nodeStartLetters_terminal {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (NT : NodeTables R.signature) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (rk : ℕ → ℕ → ℕ) (m : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
    (cuts : List (ℕ × ℕ)) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) :
    ((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).nodeStartLetters NT tableSrc p v).map
        (fun t => t.2.1) =
      (recipeStarts listOne tsrc p.1.1 (ownerLab listOne tsrc p v) r).map (startLabel listOne tsrc p v r) := by
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  unfold ReplayDeco.nodeStartLetters recipeStarts
  rw [hr]
  simp only [List.map_flatMap]
  refine List.flatMap_congr fun c hc => ?_
  have ht := (recipeTriples_addresses r c hc).2
  have hseg : (derivedDeco NT fun _ => d).segsAt p ((derivedDeco NT fun _ => d).raOf p c.2.2) =
      (Expr.posWord p.1.1 c.2.2).map fun x => ((letterKey listOne tsrc p v r x).1,
        (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) :=
    derivedSegs_terminal hF rk m cuts NT hv hr ht
  have hra : ∀ a, (derivedDeco NT fun _ => d).raOf p a = (chainSkeleton p).2 a := fun a => by
    show (derivedChains p d).2 a = _
    rw [derivedChains_snd]
  -- the letter of the segment of every letter of the output word
  have hword : ∀ j < (p.1.1.word c.2.2).length,
      ((decoWordAt ((derivedDeco NT fun _ => d).prog p) (letterKey listOne tsrc p v r (c.2.2, j)).1
        (letterKey listOne tsrc p v r (c.2.2, j)).2.1).map fun t => t.2.1) =
        [startLabel listOne tsrc p v r (c.2.2, j)] := by
    intro j hj
    have hF2 := segLetter_terminalSegs hF rk m cuts hv hr ht
    have hsegs : terminalSegs listOne tsrc rk p c.2.2 = (Expr.posWord p.1.1 c.2.2).map fun x =>
        ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
          (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) := by
      simp only [terminalSegs, addrOwner_eq hF.nodup hv hr ht, hr]
    rw [hsegs] at hF2
    have hj1 : j < ((Expr.posWord p.1.1 c.2.2).map fun x => ((letterKey listOne tsrc p v r x).1,
        (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2)).length := by
      simpa [Expr.length_posWord] using hj
    have e := hF2.get hj1 (by rw [← hF2.length_eq]; exact hj1)
    simp only [List.get_eq_getElem, List.getElem_map, Expr.posWord, List.getElem_range] at e
    show ((decoWordAt (compressDeco (derivedProg fun _ => d) wrapperAddr p) _ _).map fun t => t.2.1) = _
    rw [e]
    rfl
  have hlen : ((derivedDeco NT fun _ => d).segsAt p ((derivedDeco NT fun _ => d).raOf p c.2.2)).length =
      (p.1.1.word c.2.2).length := by
    rw [hseg, List.length_map, Expr.length_posWord]
  have hout : ∀ j < (p.1.1.word c.2.2).length, (derivedDeco NT fun _ => d).outSeg p c j =
      ((letterKey listOne tsrc p v r (c.2.2, j)).1, (letterKey listOne tsrc p v r (c.2.2, j)).2.1,
        (letterKey listOne tsrc p v r (c.2.2, j)).2.2, rk c.2.2 j) := by
    intro j hj
    unfold ReplayDeco.outSeg
    rw [hseg, List.getD_eq_getElem _ _ (by simpa [Expr.length_posWord] using hj)]
    simp [Expr.posWord]
  unfold ReplayDeco.recipeCouponStarts couponStarts
  rw [hNT, List.map_map]
  cases hl : listOne c.1
  · -- an occurrence: its leaving output letters
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.true_and]
    unfold ReplayDeco.occStarts
    rw [hseg]
    unfold Expr.posWord
    rw [List.map_map, filter_flatMap_label (h := fun j => startLabel listOne tsrc p v r (c.2.2, j))
      fun j hj => hword j (List.mem_range.mp hj)]
    congr 1
    exact List.filter_congr fun j _ => by simp [letterKey_dir]
  · -- a table: its leaving output letters continuing no letter
    simp only [↓reduceIte, Bool.not_true, Bool.false_or]
    unfold ReplayDeco.tableStarts
    rw [map_flatMap_label (h := fun j => startLabel listOne tsrc p v r (c.2.2, j))]
    · rw [hlen]
      congr 1
      exact List.filter_congr fun j hj => by
        have hj' := List.mem_range.mp hj
        rw [hra, hra, htab v hv r hr c hc hl j hj', hout j hj', letterKey_dir]
    · intro j hj
      have hj' : j < (p.1.1.word c.2.2).length := hlen ▸ List.mem_range.mp (List.mem_filter.mp hj).1
      rw [hout j hj']
      exact hword j hj'

section Own

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The start labels of every owner are among the labels of its starting places and its fresh labels, each counted
once** (`hown` of `nodeStartLabelsDistinct_of_components`; Lemma 14.34). -/
theorem terminal_own (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hLC : LabelComponents T listOne tsrc p) (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (hold : ∀ x ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x)
    {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (NT : NodeTables R.signature) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (rk : ℕ → ℕ → ℕ) (m : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
    (cuts : List (ℕ × ℕ)) :
    ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
      (((derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).nodeStartLetters NT tableSrc p v).map
        fun t => t.2.1).Subperm ((nodeStartsAt T listOne tsrc p v).filterMap (positionLabel p) ++
          terminalFresh listOne tsrc p v) := by
  intro v hv r hr
  rw [nodeStartLetters_terminal hF NT tableSrc hNT htab rk m cuts hv hr]
  have hnd := owner_nodup hF hv hr
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  have hC := hF.tables v hv r hr
  set S := recipeStarts listOne tsrc p.1.1 (ownerLab listOne tsrc p v) r with hS
  set f := startLabel listOne tsrc p v r with hf
  have hperm := (List.filter_append_perm (fun x => (portIndex listOne tsrc p.1.1 r x).isSome) S).map f
  refine (hperm.subperm_right).mp ?_
  have hfresh : (S.filter fun x => !(portIndex listOne tsrc p.1.1 r x).isSome).map f =
      terminalFresh listOne tsrc p v := by
    simp only [terminalFresh, hr, hS, hf, Option.not_isSome]
  rw [List.map_append, hfresh]
  refine List.Subperm.append ?_ (List.Subperm.refl _)
  -- the starts on strands meeting a port
  have hsub : List.Sublist (nodeStartsAt T listOne tsrc p v) (nodeStartPlaces T listOne tsrc p) := by
    rw [nodeStartPlaces_eq, List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hnodupv : (nodeStartsAt T listOne tsrc p v).Nodup := hsub.nodup hnodup
  rw [nodeStartsAt_owner T p hr] at hnodupv
  have hidx : (ownerStartIdx listOne tsrc p v r).Nodup := (List.nodup_range).filter _
  have hport : ∀ x ∈ S.filter fun x => (portIndex listOne tsrc p.1.1 r x).isSome, ∃ k π,
      portIndex listOne tsrc p.1.1 r x = some k ∧ k ∈ ownerStartIdx listOne tsrc p v r ∧
        (v.2.flatMap (portPlaces p))[k]? = some π ∧ π ∈ nodeStartPlaces T listOne tsrc p ∧
          positionLabel p π = some (f x) := by
    intro x hx
    obtain ⟨hxS, hxk⟩ := List.mem_filter.mp hx
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hxk
    obtain ⟨hki, π, hπ, hπl⟩ := start_port hF hv hr (hOnce v hv r hr) hxS hk
    refine ⟨k, π, hk, hki, hπ, hsub.subset ?_, hπl⟩
    rw [nodeStartsAt_owner T p hr]
    exact List.mem_filterMap.mpr ⟨k, hki, hπ⟩
  refine List.Nodup.subperm (List.Nodup.map_on (fun x hx x' hx' hxx' => ?_) ((recipeStarts_nodup hnd).filter _))
    fun l hl => ?_
  · obtain ⟨k, π, hk, hki, hπ, hπs, hπl⟩ := hport x hx
    obtain ⟨k', π', hk', hki', hπ', hπs', hπl'⟩ := hport x' hx'
    have hpp : π = π' :=
      hLC.2 π hπs π' hπs' (hold π hπs) (hold π' hπs') (by rw [hπl, hπl', hxx'])
    subst hpp
    -- one place, one index of the starting places
    have hkk : k = k' := eq_of_filterMap_nodup hidx hnodupv hki hki' hπ hπ'
    subst hkk
    obtain ⟨y, b, hy, hxy⟩ := portIndex_some hk
    obtain ⟨y', b', hy', hxy'⟩ := portIndex_some hk'
    rw [hy] at hy'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hy')
    exact Expr.freeStart_unique p.1.1 listOne tsrc _ hnd (hOnce v hv r hr) hLT hTy hC
      (freeStart_of_mem_recipeStarts (List.mem_filter.mp hx).1)
      (freeStart_of_mem_recipeStarts (List.mem_filter.mp hx').1)
      (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ hxy'))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, π, -, hki, hπ, -, hπl⟩ := hport x hx
    refine List.mem_filterMap.mpr ⟨π, ?_, hπl⟩
    rw [nodeStartsAt_owner T p hr]
    exact List.mem_filterMap.mpr ⟨k, hki, hπ⟩

/-- **Distinct node starts carry distinct labels at the terminal segments** (`RecipeLaws.nodeStarts`; Lemma 14.34:
every strand has one start; Lemma 14.34), when the coupon nodes are no strips and no host passages. -/
theorem terminal_nodeStarts (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hLC : LabelComponents T listOne tsrc p) (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (hold : ∀ x ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x)
    (hkinds : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true))
    {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (NT : NodeTables R.signature) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (rk : ℕ → ℕ → ℕ) (m : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
    (cuts : List (ℕ × ℕ)) :
    (derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).NodeStartLabelsDistinct NT tableSrc p :=
  nodeStartLabelsDistinct_of_components T listOne tsrc NT _ tableSrc hLC hnodup hold
    (fun v hv l hl => ⟨hkinds v hv l hl, fun q hq => ⟨hF.wf.ports v hv q hq,
      portLabels_length_eq hF (hF.wf.ports v hv q hq)⟩⟩)
    (terminalFresh listOne tsrc p) terminal_fresh0
    (terminal_own hF T hOnce hLC hnodup hold NT tableSrc hNT htab rk m cuts)
    (terminal_fresh hF hOnce) (terminal_freshRibbon hF)

end Own

end Terminal

end SymPlGH.Record.Direct
