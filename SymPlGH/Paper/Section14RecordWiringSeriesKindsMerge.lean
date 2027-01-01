module

public import SymPlGH.Paper.Section14RecordWiringSeriesBelow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeRuns

/-!
# Two faces merged into one act on the runs in series (Lemma 14.39 (d))

Two faces merged into one by a juxtaposition and a row of rotations and closings (`Record.MergeRun`,
`Record.MergeRunOccs`, `Record.FaceMerge`) act on the runs in series below every bound `N` of the old nodes
(`Record.MergeRun.runSeriesBelow`): a letter of the merged record is placed at every letter of the old record on the
run of its image (`Record.mergeBackW`). Two letters lie on one run exactly when their images do, every run keeps its
two ends, and an occurrence of an old node lies on the run of an old occurrence of the same letter of the node
(`Record.MergeRun.occ_below`, `Record.MergeRun.wOcc_below`): an occurrence of one of the two contents moved by the
row, or at the bend of a closing, which goes back across the crossing to its far side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **An occurrence at a side is a letter of the diagram**, when the crossings have one node per key, no key is
both a crossing and a readout leaf, and the nodes of the items are nodes of the program. -/
theorem wLetter_of_wOcc_side_merge {r : Record}
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p')
    (hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems r → (κ, p', d) ∈ Record.readoutItems r → False)
    (hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p < r.program.length)
    (hrd : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → p < r.program.length)
    {q p κ c k : ℕ} (hq : q < r.program.length) (h : Record.WOcc Cat K r q p (.side κ c k)) :
    Record.WLetter Cat K r (.side κ c k) := by
  obtain ⟨hp, hkc, p', hp', kd, hkd, hk⟩ := h
  have hp'l : p' < r.program.length := by
    rcases hp' with h1 | ⟨d, h1⟩
    · exact hcl _ _ h1
    · exact hrd _ _ _ h1
  have hle := occ_le Cat r.program hkd
  have hqq : Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r q := (itemLen_eq_qLen hq).symm
  rw [plen_flatAddr_itemLen hp'l, hqq] at hle
  have hkb : k < Record.itemLen Cat r p' := by
    rw [hk]; split <;> omega
  rcases hkc with ⟨p₂, hp₂, hc⟩ | ⟨p₂, d, hp₂, hc⟩
  · rcases hp' with h1 | ⟨d', h1⟩
    · exact .inl ⟨p', h1, hc, hkb⟩
    · exact (hdisj _ _ _ _ hp₂ h1).elim
  · rcases hp' with h1 | ⟨d', h1⟩
    · exact (hdisj _ _ _ _ h1 hp₂).elim
    · exact .inr ⟨p', d', h1, hc, hkb⟩

/-- **Every occurrence of an old node in the merged content lies on the run of an old occurrence.** -/
theorem Record.MergeRun.occ_below {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep}
    {WB WD : List (ℕ × Bool)} {φ : ℕ → ℕ} {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
    (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
    (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgRunGone ss)
      (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss) δ Rel G)
    (hc : Record.WRibbonsChain Cat K R) {q : ℕ} (hq0 : q < n₀) (p : ℕ) (u : ℕ × ℕ)
    (hu : OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
      (Cat.flatAddr r.program q) p u) :
    ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y
      (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss u) := by
  have hql : q < r.program.length := lt_of_lt_of_le hq0 ho.n₀_le
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hu
  rw [Cat.word_flatAddr _ _ hql] at hp
  have hp' : p < Record.itemLen Cat r q := hp
  have hn : 0 < Record.itemLen Cat r q := by omega
  obtain ⟨B₀, hB₀, hch⟩ := h.mergedBack ho φ hq0 hn hB
  have hqR : q < R.program.length := by rw [h.prog]; exact hql
  have hpR : p < Record.itemLen Cat R q := by rw [hf.itemLen_eq]; exact hp'
  have l1 := link_of_wChain Cat K hqR hpR hch
  have l2 := hf.linked_back l1
  have e : Record.mergeBackW mF φ (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss) (Record.wLetter Cat R q (.content mF B) p) =
      sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss
        (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p) := by
    simp only [Record.wLetter, h.prog]; exact hf.back_mF _
  rw [e] at l2
  refine ⟨_, wOcc_of_wBlockAt Cat K hql hB₀ hp', ?_⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.fwdB_letter_back ho hf hql hn hB₀ hp'))
    (Relation.EqvGen.symm _ _ l2)

/-- **Every occurrence of an old node in the merged record lies on the run of an old occurrence of the image.** -/
theorem Record.MergeRun.wOcc_below {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep}
    {WB WD : List (ℕ × Bool)} {φ : ℕ → ℕ} {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
    (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
    (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgRunGone ss)
      (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss) δ Rel G)
    (hc : Record.WRibbonsChain Cat K R) {q : ℕ} (hq0 : q < n₀) {p : ℕ} {x : WPos}
    (hx : Record.WOcc Cat K R q p x) :
    ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (Record.mergeBackW mF φ
      (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss) x) := by
  cases x with
  | content f u =>
    obtain ⟨hf', hu⟩ := hx
    by_cases hm : f = mF
    · subst hm
      rw [hf.back_mF]
      refine h.occ_below ho hf hc hq0 p u ?_
      rw [← hf.prog]; exact hu
    · rw [hf.back_other hm]
      refine ⟨.content (φ f) u, ⟨hf.face_lt f hf', ?_⟩, Relation.EqvGen.refl _⟩
      rw [← hf.tag f hf' hm, ← hf.prog]; exact hu
  | side κ c k =>
    rcases hf.occ_letter hx with hl | ⟨κ', c', k', he, hg⟩
    · exact ⟨_, ((hf.kept κ (hf.not_gone_side hl)).occ q p c k).mp hx, Relation.EqvGen.refl _⟩
    · cases he
      exact ⟨_, ((hf.kept κ hg).occ q p c k).mp hx, Relation.EqvGen.refl _⟩

/-- **Two faces merged into one act on the runs in series** below every bound `N` of the old nodes up to `n₀`
(Lemma 14.39 (d)): the letters of the merged record are placed at the letters of the old record on the runs of their
images. -/
theorem Record.MergeRun.runSeriesBelow {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep}
    {WB WD : List (ℕ × Bool)} {φ : ℕ → ℕ} {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
    (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
    (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgRunGone ss)
      (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss) δ Rel G)
    (hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B')
    (hr : PlusRunInvW Cat K r)
    (hrd : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → p < r.program.length)
    {N : ℕ} (hN : N ≤ n₀) : Record.RunSeriesBelow Cat K N r R := by
  set β := sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
    (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss with hβ
  set back := Record.mergeBackW mF φ β with hback
  set fwd := Record.mergeFwdE Cat K R mF β (Record.mergeFwdG R fB fD mF φ (mgRunGone ss) δ G) with hfwd
  have hR : PlusRunInvW Cat K R := h.plusRunInvW ho hf hnew hr
  have hlen : R.program.length = r.program.length := by rw [h.prog]
  -- the letters that the transfer handles
  let Lt : WPos → Prop := fun x => Record.WLetter Cat K R x ∨ ∃ κ c k, x = .side κ c k ∧ ¬ mgRunGone ss κ
  have hsymm : ∀ {s : Record} {a b : WPos}, Record.WLinked Cat K s a b → Record.WLinked Cat K s b a :=
    fun hab => Relation.EqvGen.symm _ _ hab
  have htrans : ∀ {s : Record} {a b c : WPos}, Record.WLinked Cat K s a b → Record.WLinked Cat K s b c →
      Record.WLinked Cat K s a c := fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc
  -- a letter of `R` lies on the run of the image of every end on the run of its image
  have toEnd : ∀ {x : WPos} {a : WPos}, Lt x → Record.WEnd Cat K r a → Record.WLinked Cat K r (back x) a →
      Record.WLinked Cat K R x (fwd a) := by
    intro x a hx ha hl
    exact hf.link_end hx (hf.wend_fwd ha) (by rw [hf.back_fwd_end ha]; exact hl)
  -- the runs of the images have two ends, so do the runs of the letters
  have two : ∀ {x y : WPos}, Lt x → Record.WLinked Cat K r y (back x) → Record.TwoEnds Cat K r y →
      Record.TwoEnds Cat K R x := by
    intro x y hx hyx h2
    obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := twoEnds_of_linked Cat K (hsymm hyx) h2
    refine ⟨fwd a, fwd b, fun he => hab ((hf.back_fwd_end ha).symm.trans ((congrArg back he).trans
      (hf.back_fwd_end hb))),
      hf.wend_fwd ha, hf.wend_fwd hb, toEnd hx ha hla, toEnd hx hb hlb, fun c hc hlc => ?_⟩
    rcases honly (back c) (hf.wend_back hc) (hf.linked_back hlc) with he | he
    · exact .inl ((hf.fwd_back_end hc).symm.trans (congrArg fwd he))
    · exact .inr ((hf.fwd_back_end hc).symm.trans (congrArg fwd he))
  -- an old occurrence is a letter
  have occLetter : ∀ {q p : ℕ} {y : WPos}, q < r.program.length → Record.WOcc Cat K r q p y →
      Record.WLetter Cat K r y := by
    intro q p y hq hy
    cases y with
    | content f u =>
      obtain ⟨hf', hu⟩ := hy
      exact ⟨hf', runLetter_of_occ _ _ _ _ _ hu⟩
    | side κ c k => exact wLetter_of_wOcc_side_merge ho.hcu ho.hdisj ho.hcl hrd hq hy
  refine Record.RunSeriesBelow.of_plusRunInvW hR
    ⟨fun x y => Lt x ∧ Record.WLetter Cat K r y ∧ Record.WLinked Cat K r y (back x),
      fun x y hxy => hxy.2.1, fun x x' y y' hxy hxy' => ?_, fun x hx => ?_, fun x y hxy h2 => ?_, ?_⟩ ?_ ?_ ?_
  · -- two letters lie on one run exactly when their images do
    obtain ⟨hx, hy, hyx⟩ := hxy
    obtain ⟨hx', hy', hyx'⟩ := hxy'
    constructor
    · intro hl
      exact htrans hyx (htrans (hf.linked_back hl) (hsymm hyx'))
    · intro hl
      obtain ⟨a, -, -, ha, -, hla, -, -⟩ := hr.arcs y hy
      have h1 : Record.WLinked Cat K R x (fwd a) := toEnd hx ha (htrans (hsymm hyx) hla)
      have h2 : Record.WLinked Cat K R x' (fwd a) := toEnd hx' ha (htrans (hsymm hyx') (htrans (hsymm hl) hla))
      exact htrans h1 (hsymm h2)
  · -- every letter is placed at its image
    exact .inl ⟨x, back x, ⟨.inl hx, hf.letter_back hx, Relation.EqvGen.refl _⟩, Relation.EqvGen.refl _⟩
  · exact two hxy.1 hxy.2.2 h2
  · -- an occurrence of an old node is placed at an old occurrence
    intro q hq p x hx
    obtain ⟨y, hy, hyx⟩ := h.wOcc_below ho hf hR.chains (lt_of_lt_of_le hq hN) hx
    exact ⟨x, y, y, Relation.EqvGen.refl _, ⟨hf.occ_letter hx, occLetter (lt_of_lt_of_le (lt_of_lt_of_le hq hN)
      ho.n₀_le) hy, hyx⟩, Relation.EqvGen.refl _, hy⟩
  · -- the chains of an old node: every occurrence of the merged record is chained to every other
    intro q hq hs hex
    have hqn : q < r.program.length := lt_of_lt_of_le (lt_of_lt_of_le hq hN) ho.n₀_le
    have hqR : q < R.program.length := by rw [hlen]; exact hqn
    obtain ⟨p, x, hx⟩ := hex
    obtain ⟨-, B₁, hB₁, -⟩ := block_of_wOcc Cat K hqR hx
    obtain ⟨y, hy, -⟩ := h.wOcc_below ho hf hR.chains (lt_of_lt_of_le hq hN) hx
    obtain ⟨-, B₀, hB₀, -⟩ := block_of_wOcc Cat K hqn hy
    refine ⟨fun _ => B₀, fun _ => B₁, fun _ _ => hB₀, fun _ _ _ _ _ => Relation.EqvGen.refl _,
      fun B hB => hR.chains q hqR hs ⟨p, x, hx⟩ B B₁ hB hB₁⟩
  · intro q _
    rw [h.prog]
  · -- a leaf shared before the merge is used by no wire after it
    intro q hq hs p x hx
    have hqn : q < r.program.length := lt_of_lt_of_le (lt_of_lt_of_le hq hN) ho.n₀_le
    obtain ⟨y, hy, -⟩ := h.wOcc_below ho hf hR.chains (lt_of_lt_of_le hq hN) hx
    exact hr.sharedNoOcc q hqn hs p y hy

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The old occurrences of two faces merged into one go back** (`Record.OldOccs N r R`, written out): every
occurrence of a node below `N ≤ n₀` in the merged record has an occurrence of the same letter in the old one. -/
theorem Record.MergeRun.oldOccs {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep}
    {WB WD : List (ℕ × Bool)} {φ : ℕ → ℕ} {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
    (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
    (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgRunGone ss)
      (sbmBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) ss) δ Rel G)
    (hc : Record.WRibbonsChain Cat K R) {N : ℕ} (hN : N ≤ n₀) :
    ∀ q < N, ∀ p x, Record.WOcc Cat K R q p x → ∃ y, Record.WOcc Cat K r q p y := by
  intro q hq p x hx
  obtain ⟨y, hy, -⟩ := h.wOcc_below ho hf hc (lt_of_lt_of_le hq hN) hx
  exact ⟨y, hy⟩

end SymPlGH.Paper.Section14Record
