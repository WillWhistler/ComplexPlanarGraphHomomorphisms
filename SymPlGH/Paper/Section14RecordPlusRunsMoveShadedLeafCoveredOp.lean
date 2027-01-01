module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBounds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafHubFacts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline

/-!
# The shaded doubled leaf keeps the record covered (Lemma 14.22, proof of Lemma 14.23)

The operation of the shaded doubled leaf starts from the content of the face `W` with its stored form on the program
of the normal forms (`sl_covOK_start`), rotates it by the items of `W` after `L d` and of the stretch on the edge of
`L d`, retires the closed tree of the leaf (and in the final digon that of the hub), and outside the final digon
rotates it by the white corner of the hub and closes the removed crossings of the hub; every step keeps the pipeline
covered. The boxes of the closed trees are covered when their trees are ready for their boxes
(`sl_detached_ok`). So the record after the move is covered by the catalogue (`shadedLeafOpAt_covered`,
`slCoveredPlus_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ}

/-- **The box of a closed tree ready for its box is covered** on every extension of its program, unless its normal
form is empty: the wire `N` that the test returns lies in the bank of the side. -/
theorem sl_detached_ok (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hBC : Cat.BoxCovered K Kt decs)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale) (g : DartCode) (s : Bool) (t : RTree) {ws : WordProgram} {nm : Naming}
    (hok : SLTreeOK Kt letters decs s t ws nm) (hB : Backward ws) (hw : ∀ p < ws.length, ws.word p ≠ [])
    (hR : t.ReadoutsSplit ws) {N : ℕ} (hN : test (s, t, ws) = some N) {ws' : WordProgram}
    (hws : ∃ more, ws' = ws ++ more) :
    t.isEmptyEquality = false → K.bank s (K.wire N) ∧ t.NodesBelow ws'.length ∧
      Cat.NodeCovered ws' K (.detached t N) := by
  intro he
  have hn : t.Normal := by
    rcases hok.normal with h | h
    · exact h
    · subst h; simp [RTree.isEmptyEquality] at he
  obtain ⟨hbank, hcov⟩ := sl_box_covered hBC hBF g s t nm hB hw hn hok.below hok.fit
    hok.keys hR hok.words hok.leaves hok.wf hok.decs hN
  obtain ⟨more, rfl⟩ := hws
  refine ⟨hbank, RTree.nodesBelow_le (by simp) t hok.below, ?_⟩
  exact PlusCatalogue.nodeCovered_ext Cat ⟨hCat ws more hB, ⟨more, rfl⟩, hB⟩ K hK _ hok.below hcov

/-- **The start of the pipeline is covered**: the content of a face with its stored form, on the program of the normal
forms, when the record with that program is covered. -/
theorem sl_covOK_start {r : Record} (hI : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (d : ℕ)
    (hcov : Record.Covered Cat K (r.slGrow d)) (n : ℕ) :
    SLCovOK Cat K letters (({ r with program := r.slProgram d } : Record), r.slFormOf n) := by
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d
  have hbank : OptBank (fun s b => K.bank s (K.wire b)) true (r.slFormOf n).right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false (r.slFormOf n).left := by
    unfold Record.slFormOf
    cases hf : r.forms.find? (fun f => decide (f.node = n)) with
    | none => exact ⟨fun b hb => (by simp at hb), fun b hb => (by simp at hb)⟩
    | some g =>
      have hg := List.mem_of_find?_eq_some hf
      exact ⟨fun b hb => (hI.formsInBanks g hg).1 b hb, fun b hb => (hI.formsInBanks g hg).2 b hb⟩
  refine ⟨(Record.sl_norm_y hI d shadedKit₀ false).backward, fun e he => ?_,
    Record.sl_progOn hI d (wordClosed_onWord letters) hon, Record.sl_progOn hI d wordClosed_ne hI.wordsNonempty,
    hcov, hbank.1, hbank.2⟩
  show e.NodesBelow (r.slProgram d).length
  rw [hmore]
  exact ENode.nodesBelow_mono (by simp) e (hI.exprsBelow e he)

/-- The nodes of a list of items flagged by the record lie on a program extending its program. -/
theorem sl_flags_lt {r : Record} {l : List RItem} (h : ∀ it ∈ l, it.node < r.program.length) {b : ℕ}
    (hb : r.program.length ≤ b) : ∀ x ∈ l.map r.slItemFlag, x.1 < b := by
  intro x hx
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have e : (r.slItemFlag it).1 = it.node := by unfold Record.slItemFlag; split <;> rfl
  rw [e]
  exact lt_of_lt_of_le (h it hit) hb

/-! ## The operation -/

variable (Cat K) in
/-- **A closed tree whose box is covered** on every extension of the program: for every wire that the test returns,
unless the normal form is empty, the wire lies in the bank of the side, the tree below the program, and the
catalogue covers its box. -/
def SLBoxReady (test : Bool × RTree × WordProgram → Option ℕ) (s : Bool) (t : RTree) (ws : WordProgram) : Prop :=
  ∀ N, test (s, t, ws) = some N → ∀ ws' : WordProgram, (∃ more, ws' = ws ++ more) →
    t.isEmptyEquality = false → K.bank s (K.wire N) ∧ t.NodesBelow ws'.length ∧ Cat.NodeCovered ws' K (.detached t N)

/-- **The record after the shaded doubled leaf in the final digon**, in terms of the pipeline: its program and its
expressions are those of the retirement of the closed tree of the hub into the content after the leaf's. -/
theorem shadedLeafOpAt_final {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true) :
    ∃ N N', test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N ∧
      test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' ∧
      r'.program = (slRetire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
        (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)).1.program ∧
      r'.exprs = (slRetire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
        (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)).1.exprs := by
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i N hN
    rw [if_pos hf] at h
    split at h
    · cases h
    · rename_i N' hN'
      cases h
      exact ⟨N, N', hN, hN', rfl, rfl⟩

section Op

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
include hCat hK hrc hFC hbl

/-- **The shaded doubled leaf read at `d` keeps the record covered** (Lemma 14.22, proof of Lemma 14.23), when the
record with the program of the normal forms is covered and the boxes of the closed trees are covered. -/
theorem shadedLeafOpAt_covered {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ} {r : Record}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (d : ℕ)
    (hcov : Record.Covered Cat K (r.slGrow d))
    (htu : SLBoxReady Cat K test (r.graph.slSide d) (r.slLeafTree d) (r.slProgram d))
    (hth : r.graph.slFinal d = true → SLBoxReady Cat K test (!r.graph.slSide d) (r.slHubTree d) (r.slProgram d))
    (hcf : ∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length)
    {r' : Record} (hop : shadedLeafOpAt ops test scale r d = some r') : Record.Covered Cat K r' := by
  have hlen := Record.sl_program_le hI d
  have hit := Record.sl_items_lt hI d
  have hY : ∀ it ∈ r.slY₀ d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have hA : ∀ it ∈ r.slA d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have hR : ∀ it ∈ r.slSegR d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have h0 := sl_covOK_start (Cat := Cat) (letters := letters) hI hon d hcov
    ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2)
  have p0 : ProgOK (r.slProgram d) ({ r with program := r.slProgram d } : Record) := ⟨[], by simp⟩
  have h1 := slCovOK_slRotItems ops hCat hK hrc ((r.slY₀ d).map r.slItemFlag) h0 (sl_flags_lt hY hlen)
  have p1 := progOK_slRotItems ops ((r.slY₀ d).map r.slItemFlag)
    (rf := (_, r.slFormOf ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2))) p0
  have h2 := slCovOK_slRotItems ops hCat hK hrc ((r.slA d).map r.slItemFlag) h1
    (sl_flags_lt hA (hlen.trans p1.length_le))
  have p2 := progOK_slRotItems ops ((r.slA d).map r.slItemFlag) p1
  have hst : ∀ c ∈ r.slStubs d, c.2.1 < (slRotItems ops ((r.slA d).map r.slItemFlag)
      (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (({ r with program := r.slProgram d } : Record),
        r.slFormOf ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2)))).1.program.length :=
    fun c hc => lt_of_lt_of_le (Record.sl_stubs_lt hI d c hc) p2.length_le
  have hcu : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (slRotItems ops ((r.slA d).map r.slItemFlag)
      (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (({ r with program := r.slProgram d } : Record),
        r.slFormOf ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2)))).1.program.length :=
    fun x hx => lt_of_lt_of_le (Record.sl_tu₀_clear_contour_lt hI d x hx) p2.length_le
  have h2' : SLCovOK Cat K letters (r.slRf₂ ops d) := h2
  have p2' : ProgOK (r.slProgram d) (r.slRf₂ ops d).1 := p2
  have hVb : ∀ x ∈ r.slV d, x.1 < (r.slRf₂ ops d).1.program.length := fun x hx =>
    lt_of_lt_of_le (Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx)) p2'.length_le
  have h3 : ∀ N, test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      SLCovOK Cat K letters (r.slRf₃ ops scale d N) ∧ ProgOK (r.slProgram d) (r.slRf₃ ops scale d N).1 :=
    fun N hN => ⟨slCovOK_slRetire ops hCat hK hrc hFC hbl scale
      (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d))
      h2' (htu N hN _ p2') hst hcu hVb (fun C hC x hx => by
        cases hC
        exact lt_of_lt_of_le (hcf x hx) p2'.length_le), progOK_slRetire ops scale _ _ _ N _ _ _ _ p2'⟩
  cases hf : r.graph.slFinal d
  · obtain ⟨N, hN, hp, he, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
    obtain ⟨h3c, p3⟩ := h3 N hN
    have h4 := slCovOK_slRotItems ops hCat hK hrc ((r.slSegR d).map r.slItemFlag) h3c
      (sl_flags_lt hR (hlen.trans p3.length_le))
    have p4 := progOK_slRotItems ops ((r.slSegR d).map r.slItemFlag) p3
    have h5 := slCovOK_slStubCloses hCat hK (r.slStubsH d) (r.slReading₀ d) h4
      (fun c hc => lt_of_lt_of_le (Record.sl_stubs_lt hI d c (List.mem_filter.mp hc).1) p4.length_le)
    intro e he'
    rw [he] at he'
    rw [hp]
    exact h5.cov e he'
  · obtain ⟨N, N', hN, hN', hp, he⟩ := shadedLeafOpAt_final ops test scale hop hf
    obtain ⟨h3c, p3⟩ := h3 N hN
    have h5 := slCovOK_slRetire ops hCat hK hrc hFC hbl scale _ (r.slHubTree d) (r.slTh₀ d) N'
      (r.slStubs d) (r.slTh₀ d).contour 0 none h3c (hth hf N' hN' _ p3)
      (fun c hc => lt_of_lt_of_le (Record.sl_stubs_lt hI d c hc) p3.length_le)
      (fun x hx => lt_of_lt_of_le (Record.sl_th₀_clear_contour_lt hI d hf x hx) p3.length_le)
      (fun x hx => lt_of_lt_of_le (Record.sl_th₀_contour_lt hI d hf x hx) p3.length_le) (fun C hC => by cases hC)
    intro e he'
    rw [he] at he'
    rw [hp]
    exact h5.cov e he'

end Op

/-! ## At a record of the run -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The shaded doubled leaf keeps the record covered** (Lemma 14.22, proof of Lemma 14.23): for a kit whose open
laws hold, with the box test of Lemma 14.22 and boxes that are base-vector forms of the kit, and a catalogue that
covers the transports of the rotations, the base vectors, gathering maps and the number `1`, and the boxes of the
closed trees. -/
theorem slCoveredPlus_of (laws : KitLaws Kt letters decs) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hBC : Cat.BoxCovered K Kt decs)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hcf : ∀ (r : Record) (d : ℕ), RunInv K r → ∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length) :
    SLCoveredPlus D Cat K Kt letters decs PM ops test scale := by
  intro x r d hH hA hP hRS r' hop
  have hI := hH.1
  have hH' := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH'
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', -, -, hside'⟩ := sl_applies_slDart hde hu hA
  set d' := r.graph.slDart d with hd'
  have hB : Backward (r.slProgram d') := (Record.sl_norm_y hI d' shadedKit₀ false).backward
  have hw : ∀ p < (r.slProgram d').length, (r.slProgram d').word p ≠ [] :=
    Record.sl_progOn hI d' wordClosed_ne hI.wordsNonempty
  have htu : SLBoxReady Cat K test (r.graph.slSide d') (r.slLeafTree d') (r.slProgram d') := by
    have hcase : r.graph.slFinal d' = false ∨ r.graph.slSide d' = true := by
      cases hf : r.graph.slFinal d'
      · exact .inl rfl
      · exact .inr (hside' hf)
    obtain ⟨nm', hok⟩ := sl_leaf_ok_of_holds laws hH ha' hcase
    intro N hN ws' hws
    exact sl_detached_ok hCat hK hBC hBF r.graph _ _ hok hB hw
      (Record.slLeafTree_readoutsSplit hI hRS d' ⟨[], by simp⟩) hN hws
  have hth : r.graph.slFinal d' = true →
      SLBoxReady Cat K test (!r.graph.slSide d') (r.slHubTree d') (r.slProgram d') := by
    intro hfin
    have hs := hside' hfin
    obtain ⟨nm', hok⟩ := sl_hub_ok_of_holds laws hH ha' hs hfin
    intro N hN ws' hws
    rw [hs] at hN ⊢
    exact sl_detached_ok hCat hK hBC hBF r.graph _ _ hok hB hw
      (Record.slHubTree_readoutsSplit hI hRS d' ⟨[], by simp⟩) hN hws
  exact shadedLeafOpAt_covered ops hCat hK hrc hFC hbl hI hon d' hP.covered htu hth (hcf r d' hI) hop

end Run

end SymPlGH.Paper.Section14Record
