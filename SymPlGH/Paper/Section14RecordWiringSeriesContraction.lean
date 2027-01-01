module

public import SymPlGH.Paper.Section14RecordWiringSeriesKindsRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBareRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPiecesRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Cover

/-!
# The contraction acts on the runs in series (Lemma 14.39 (b), (d) for Lemma 14.8)

The contraction on records (`m2Op`) is taken through the records of its operations: the program grown by the node for
the dual of the items read first and the content of the white face rotated (`Record.m2RotView`), the subdivision by
the cups and the crossing `K₀` (`m2Subdiv`), the steps of the normal form (`m2Core`) and, over a leg that ends nowhere,
the closing (`m2CloseStage`). Along each of them an occurrence of a node of the program of the first record goes back
to an occurrence of the same letter of the node, and the shared leaves stay shared (`Record.OldOccBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The rotation -/

section Rot

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotation of the white face keeps the occurrences of the old nodes**: the growth of the program and the
content rotated in its face. -/
theorem m2RotView_oldOccBack (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming} {d : ℕ}
    (facts : M2Facts Kt K letters decs PM r nm d st) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hcv : FaceCover Cat K r) (hP : PlusInv Cat K r) :
    Record.OldOccBack Cat K r.program.length r (r.m2RotView ops d) := by
  have hI : RunInv K r := facts.2.2.2.1
  by_cases hw : r.m2Wrap d = true
  · have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
    obtain ⟨⟨more, hm⟩, -⟩ := m2RotDual_grow hI.backward hw hl
    have hgrow : Record.ProgGrow r (r.m2RotGrow d) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
    have E : Record.ExtOK Cat K r (r.m2RotGrow d) := ⟨hCat, hNew, hK, hI.growInv, hP.covered, hgrow⟩
    have hP' := plusInv_extend Cat K hCat hNew hK hI.growInv hgrow hP
    obtain ⟨T₁, T₂, h, -⟩ := m2Rot_rotContent Cat ops hrot hI facts.2.2.2.2.1 hK hdim PL MC hbank
      facts.2.2.2.2.2.1 hw hCat hNew hWL hOW hcv hP.covered hP'.covered
    have hlen : r.program.length ≤ (r.m2RotGrow d).program.length := by
      show r.program.length ≤ (r.m2RotDual d).2.length
      rw [hm, List.length_append]; omega
    exact (E.oldOccBack (N := r.program.length) le_rfl).trans (h.oldOccBack hlen)
  · have e : r.m2RotView ops d = r := by unfold Record.m2RotView; simp [hw]
    rw [e]; exact Record.OldOccBack.refl _ _

end Rot

/-! ## The subdivision -/

section Subdiv

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **When the interval has no piece, the subdivision of the view keeps the occurrences of the old nodes**: the
growth of the program, the re-rooting, and a record with the same diagram in which the shared leaves stay shared. -/
theorem m2RotView_oldOccBack_bare {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hCI : (r.m2RotView ops d).ContentItems K) (hP : PlusInv Cat K (r.m2RotView ops d)) {rs : Record}
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = [])
    {N : ℕ} (hNv : N ≤ (r.m2RotView ops d).program.length) :
    Record.OldOccBack Cat K N (r.m2RotView ops d) rs := by
  obtain ⟨fa, fW, A₀, B₀, F, -, -⟩ := m2RotView_slotFacts_cut ops hM hC hK
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have hpn : v.m2Pn d = [] := by unfold Record.m2Pn; rw [hps]; rfl
  have hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n :=
    fun n hn => m2Subdiv_itemLen Cat hs hn
  have hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length :=
    fun g hg i it hit => itemNode_lt_core hIv (mem_allItems (List.getElem_mem hg)
      (mem_dart_of_faceItems (F.nodupLen g hg).2 hit) (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit)
  -- the re-rooting with the grown program
  set vG := Record.m2SubProg v rs with hvG
  have hGI : Record.GrowInv K v :=
    ⟨hIv.backward, hIv.typed, hIv.exprsBelow, hIv.exprBackward, hIv.treesBelow, hIv.itemsOfTrees, hCI⟩
  have hPG := plusInv_extend Cat K hCat hNew hK hGI (m2SubProg_grow hs) hP
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have FG : M2RelabFacts vG d := (m2SubProg_sameShape hs).m2RelabFacts Fv
  have hPR := plusInv_m2Relab Cat K FG hPG
  have hrel : vG.m2Relab d = { v.m2Relab d with program := rs.program } := rfl
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  have hexprs0 : rs.exprs = v.exprs := by rw [m2Subdiv_exprs hs, hpn]; simp [cupChain]
  have hlen : rs.faces.length = v.faces.length := m2Subdiv_faces_length hs
  have hlenR : (v.m2Relab d).faces.length = v.faces.length := m2Relab_faces_length
  -- the contents
  have hcont : ∀ f, Record.faceContent rs f = Record.faceContent (vG.m2Relab d) f := by
    intro f
    rw [hrel]
    show Record.faceContent rs f = Record.faceContent (v.m2Relab d) f
    rw [m2Relab_faceContent]
    by_cases hf : f < v.faces.length
    · rw [m2Subdiv_faceContent hs hf, faceContent_getElem hf, hpn]; split_ifs <;> rfl
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have htagEq : Record.nodeTagged Cat K rs = Record.nodeTagged Cat K (vG.m2Relab d) :=
    nodeTagged_congr (r := vG.m2Relab d) rfl (by rw [hexprs0]; rfl)
  -- the readings
  have hread : ∀ g, Record.faceReading (rs.faces.getD g ([], [], 0)) =
      Record.faceReading ((v.m2Relab d).faces.getD g ([], [], 0)) := by
    intro g
    by_cases hg : g < v.faces.length
    · exact F.reading_bare hs hps hg
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hslots : ∀ g, Record.readingSlots Cat rs g = Record.readingSlots Cat (vG.m2Relab d) g := by
    intro g
    by_cases hg : g < v.faces.length
    · rw [F.slots_bare hs hps hIL hN hg, hrel]
      symm
      refine readingSlots_extend Cat (r := v.m2Relab d) (r' := { v.m2Relab d with program := rs.program }) (f := g) (f' := g)
        ⟨more, hm⟩ rfl fun it hit => ?_
      rw [m2Relab_faceReading_map hg] at hit
      obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
      obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 h₀
      rw [relabel_node]; exact hN g hg i it₀ hi
    · unfold Record.readingSlots
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [hrel]; simp only; omega)]
      rfl
  -- the trees
  have hperm := R.m2Subdiv_view_crossings hu hI hS hs
  rw [if_pos hps, List.nil_append] at hperm
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔ (κ, p) ∈ Record.crossingItems (vG.m2Relab d) :=
    fun κ p => hperm.mem_iff
  have hrd : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems rs ↔ (κ, p, e) ∈ Record.readoutItems (vG.m2Relab d) :=
    fun κ p e => (R.m2Subdiv_view_readouts hu hI hS hs).mem_iff
  have hpi := R.m2Subdiv_view_crossingsKI hu hI hS hs
  rw [if_pos hps, List.nil_append] at hpi
  have hnd' := Fv.invs_keys_nodup
  have hnd : ((Record.crossingInvs rs).map Prod.fst).Nodup := by
    unfold Record.crossingInvs at hnd' ⊢
    exact (hpi.map Prod.fst).nodup_iff.mpr hnd'
  have hsd : Record.sideDual rs = Record.sideDual (vG.m2Relab d) := by
    funext κ c
    have hl : (Record.crossingInvs rs).lookup κ = (Record.crossingInvs (v.m2Relab d)).lookup κ :=
      lookup_eq_of_mem_iff hnd hnd' fun b => by unfold Record.crossingInvs; exact hpi.mem_iff
    unfold Record.sideDual
    rw [hl]
    rfl
  -- the legs at the markers
  obtain ⟨ml₁, rs₁, ma₁⟩ := markers_noLegs (Cat := Cat) (K := K) (s := rs) (es := []) hK hIv.backward hIv.exprsBelow hm
    (by rw [hexprs0, List.append_nil]) (fun e he => absurd he List.not_mem_nil)
  obtain ⟨ml₂, rs₂, ma₂⟩ := markers_noLegs (Cat := Cat) (K := K) (s := vG.m2Relab d) (es := []) hK hIv.backward
    hIv.exprsBelow hm (by rw [List.append_nil]; rfl) (fun e he => absurd he List.not_mem_nil)
  -- the shared leaves
  have hitems : ∀ p, p ∈ Record.itemNodes (vG.m2Relab d) → p ∈ Record.itemNodes rs := by
    intro p hp
    unfold Record.itemNodes at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · refine List.mem_append_left _ (List.mem_append_left _ ?_)
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
        refine List.mem_map.mpr ⟨it, ?_, rfl⟩
        obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading _ it).mp hit
        refine (mem_allItems_reading rs it).mpr ⟨g, by rw [hlen, ← hlenR]; rw [hrel] at hg; exact hg, ?_⟩
        rw [hread g]
        rw [hrel] at hg'
        exact hg'
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨c, (hcr c.1 c.2).mpr hc, rfl⟩
    · refine List.mem_append_right _ ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨c, (hrd c.1 c.2.1 c.2.2).mpr hc, rfl⟩
  have hshared : ∀ q, Record.SharedLeaf K rs q → Record.SharedLeaf K (vG.m2Relab d) q := by
    rintro q ⟨⟨c, o, h1, h2, h3⟩, h4⟩
    refine ⟨⟨c, o, h1, h2, fun p hp => ?_⟩, fun p hp => h4 p (hitems p hp)⟩
    have : p ∈ rs.exprs.flatMap ENode.portRoots := by rw [hexprs0]; exact hp
    exact h3 p this
  have SD : Record.SameDiagramM Cat K (vG.m2Relab d) rs :=
    { program := rfl
      len := by rw [hlen, hrel]; simp only; exact hlenR.symm
      tag := fun f => by rw [htagEq, hcont]
      slots := hslots
      crossings := hcr
      readouts := hrd
      sideDualEq := hsd
      leaf := fun f _ e _ => by rw [ml₁, ml₂]
      starts := fun f _ e _ => by rw [rs₁, rs₂]
      aux := fun f _ e _ => by rw [ma₁, ma₂]
      shared := hshared }
  have hitems' : ∀ p, p ∈ Record.itemNodes rs → p ∈ Record.itemNodes (vG.m2Relab d) := by
    intro p hp
    unfold Record.itemNodes at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · refine List.mem_append_left _ (List.mem_append_left _ ?_)
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
        refine List.mem_map.mpr ⟨it, ?_, rfl⟩
        obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading rs it).mp hit
        refine (mem_allItems_reading _ it).mpr ⟨g, by rw [hrel]; rw [hlen, ← hlenR] at hg; exact hg, ?_⟩
        rw [hread g] at hg'
        rw [hrel]
        exact hg'
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨c, (hcr c.1 c.2).mp hc, rfl⟩
    · refine List.mem_append_right _ ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨c, (hrd c.1 c.2.1 c.2.2).mp hc, rfl⟩
  have hshared' : ∀ q, Record.SharedLeaf K (vG.m2Relab d) q → Record.SharedLeaf K rs q := by
    rintro q ⟨⟨c, o, h1, h2, h3⟩, h4⟩
    refine ⟨⟨c, o, h1, h2, fun p hp => ?_⟩, fun p hp => h4 p (hitems' p hp)⟩
    have : p ∈ (vG.m2Relab d).exprs.flatMap ENode.portRoots := by rw [hexprs0] at hp; exact hp
    exact h3 p this
  have E : Record.ExtOK Cat K v vG := ⟨hCat, hNew, hK, hGI, hP.covered, m2SubProg_grow hs⟩
  have hNG : N ≤ vG.program.length := by
    show N ≤ rs.program.length
    rw [hm, List.length_append]; omega
  exact (E.oldOccBack hNv).trans ((m2Relab_rerootItems FG).oldOccBack.trans
    ⟨fun q _ _ p x hx => ⟨x, by rw [SD.wOccM] at hx; exact hx⟩, fun q _ hs => hshared' q hs⟩)


/-- **When the interval has a piece, the subdivision of the view keeps the occurrences of the old nodes**: the
re-rooting and the subdivision by the cups and the crossing `K₀`. -/
theorem m2RotView_oldOccBack_pieces {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record}
    {nm : Naming} {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hl : Cat.WordsListed (r.m2RotView ops d).program) (hold : Cat.OldWords (r.m2RotView ops d).program)
    {r₁ rs : Record} (hcore : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁)
    (hcov : Record.Covered Cat K (r.m2RotView ops d)) (hCI : (r.m2RotView ops d).ContentItems K)
    (hCW : ∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord)
    (hfc : FaceCover Cat K (r.m2RotView ops d))
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ [])
    {N : ℕ} (hN : N ≤ (r.m2RotView ops d).program.length) :
    Record.OldOccBack Cat K N (r.m2RotView ops d) rs := by
  have hM₀ := hM
  obtain ⟨fa, fW, u, hfa, tgt, s, -, -, -, H, C, O, -⟩ :=
    m2RotView_cupChain ops hM hC hK hF hCat hNew hl hold hcore hC₁ hcov hCI hCW hfc hs hps
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM₀
  have hS := m2RotView_sameShape ops r d
  have Fv : M2RelabFacts (r.m2RotView ops d) d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hNR : N ≤ ((r.m2RotView ops d).m2Relab d).program.length := hN
  refine (m2Relab_rerootItems Fv).oldOccBack.trans ⟨fun q hq _ p x hx => ?_, fun q hq hsh => ?_⟩
  · obtain ⟨y, hy, -⟩ := O.leafOcc H q (by omega) (by omega) p x hx
    exact ⟨y, hy⟩
  · exact (C.shared q (by omega)).mpr hsh

end Subdiv

/-! ## The steps of the normal form -/

theorem mergeNodes_merged_ge (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    ws.length ≤ (mergeNodes ws p₁ inv₁ p₂ inv₂).1 := by
  unfold mergeNodes; split_ifs <;> simp

theorem mergeNodes_program_ge (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    ws.length ≤ (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length := by
  unfold mergeNodes; split_ifs <;> simp

section Norm

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {V rs r₁ : Record} {d : ℕ}

/-- **The merging of `K₀` with the crossing at the root of the re-rooted tree of `x` keeps the occurrences of the
old nodes**: the record with the crossings of the state, the merging, and the record with the items of the
contraction. -/
theorem m2_merge_oldOccBack (hF : Cat.FlatCat) (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree}
    (htx : V.m2Tx d = .crossing k₂ p₂ inv₂ c₂) (hvx : (V.m2Tx d).VertexNormal) (hvx' : (V.m2Tx' d).VertexNormal)
    (hI : Record.StepInv Cat K rs (Record.m2NormState V rs d) rs.faces)
    (hseg : ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, MergeSegs (2 * V.keyBound) k₂ (V.m2Wy d).2 p₂ its)
    {N : ℕ} (hNw : N ≤ (V.m2Wy d).1.length) : Record.OldOccBack Cat K N rs r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  set ws := (V.m2Wy d).1 with hws
  rw [htx] at hvx
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) =
      m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) (V.m2Tx' d)).norm (ws, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc₁, pr₁, pw, pc₀, pr₀⟩ := m2Raw_merge_parts K₀ Y hvx hvx' (ws, 2 * V.keyBound + 1)
  set x := TStep.merge (2 * V.keyBound + 1) K₀ k₂ Y false p₂ inv₂ ws with hx
  have hsteps : V.m2St d = [x.step] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y hvx hvx' _).2]
    rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  set σ := Record.m2NormState V rs d with hσ
  have hcross : σ.cross = (K₀, Y, false) :: (k₂, p₂, inv₂) :: (c₂.crossT ++ (V.m2Tx' d).crossT ++
      X.flatMap RTree.crossT) := by
    show rs.trees.flatMap RTree.crossT = _
    rw [hX, List.flatMap_cons, pc₀]; simp
  have hnd := hI.crossNd
  rw [hcross] at hnd
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hne, hK₀rest⟩, hk₂rest, -⟩ := hnd
  have hp' : x.Pre σ := ⟨rfl, rfl, hne, by rw [hcross]; exact List.mem_cons_self,
    by rw [hcross]; exact List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], rfl, by simp⟩⟩
  have hpre : ∃ more, rs.program = (mergeNodes ws Y false p₂ inv₂).2.2 ++ more :=
    ⟨[], by rw [m2Subdiv_program hs, hnf, pw, List.append_nil]⟩
  have M := mergeItems_of_step hF hI hp' hpre hseg
  have hlw : (rs.withState σ rs.faces).program.length = (mergeNodes ws Y false p₂ inv₂).2.2.length := by
    show rs.program.length = _
    rw [m2Subdiv_program hs, hnf, pw]
  have hwl := mergeNodes_program_ge ws Y false p₂ inv₂
  refine ((runIso_sameItems (sameItems_withState rs σ rfl rfl)).oldOccBack fun _ _ => trivial).trans
    ((M.oldOccBack (by rw [hlw]; omega) (le_trans hNw (mergeNodes_merged_ge _ _ _ _ _)) (by omega)).trans
      ((runIso_sameItems (sameItems_of_state rs r₁ _ _ hp he ?_ hfm ?_ ?_)).oldOccBack fun _ _ => trivial))
  · rw [hf₁, hfs]
    unfold stepFaces
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    simp only [Function.comp, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  · show (_ :: σ.cross.filter _) = _
    rw [hX₁, List.flatMap_cons, pc₁, hcross]
    simp only [List.filter_cons]
    have key : ∀ c ∈ c₂.crossT ++ (V.m2Tx' d).crossT ++ X.flatMap RTree.crossT, c.1 ≠ K₀ ∧ c.1 ≠ k₂ :=
      fun c hc => ⟨fun e => hK₀rest (e ▸ List.mem_map_of_mem hc), fun e => hk₂rest (e ▸ List.mem_map_of_mem hc)⟩
    simp [hne]
    rw [List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2]),
      List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2]),
      List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2])]
  · show σ.reads = _
    show rs.trees.flatMap RTree.readoutsKND = _
    rw [hX, hX₁, List.flatMap_cons, List.flatMap_cons, pr₀, pr₁]

/-! ## The absorption -/


/-- **The absorption of `K₀` into the readout leaf at the root of the re-rooted tree of `x` keeps the occurrences
of the old nodes.** -/
theorem m2_absorb_oldOccBack (hF : Cat.FlatCat) (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) {kr k z dd : ℕ}
    (htx : V.m2Tx d = .readout kr k z dd) (hvx' : (V.m2Tx' d).VertexNormal)
    (hI : Record.StepInv Cat K rs (Record.m2NormState V rs d) rs.faces)
    (hseg : ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, AbsorbSegs (2 * V.keyBound) kr (V.m2Wy d).2 z its)
    {N : ℕ} (hNw : N ≤ (V.m2Wy d).1.length) : Record.OldOccBack Cat K N rs r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  set ws := (V.m2Wy d).1 with hws
  have hvx : (RTree.readout kr k z dd).VertexNormal := Or.inl trivial
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) =
      m2Raw K₀ Y (.readout kr k z dd) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.readout kr k z dd) (V.m2Tx' d)).norm (ws, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc₁, pr₁, pw, pc₀, pr₀⟩ := m2Raw_absorb_parts K₀ Y (k := k) (kr := kr) (z := z) (dd := dd) hvx'
    (ws, 2 * V.keyBound + 1)
  set x := TStep.absorb (2 * V.keyBound + 1) K₀ kr Y false z dd ws with hx
  have hsteps : V.m2St d = [x.step] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y hvx hvx' _).2]
    rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  set σ := Record.m2NormState V rs d with hσ
  have hcross : σ.cross = (K₀, Y, false) :: ((V.m2Tx' d).crossT ++ X.flatMap RTree.crossT) := by
    show rs.trees.flatMap RTree.crossT = _
    rw [hX, List.flatMap_cons, pc₀]; simp
  have hreads : σ.reads = (kr, z, dd) :: ((V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND) := by
    show rs.trees.flatMap RTree.readoutsKND = _
    rw [hX, List.flatMap_cons, pr₀]; simp
  have hK₀c : K₀ ∉ ((V.m2Tx' d).crossT ++ X.flatMap RTree.crossT).map Prod.fst := by
    have h := hI.crossNd
    rw [hcross, List.map_cons, List.nodup_cons] at h
    exact h.1
  have hkr : kr ∉ ((V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND).map Prod.fst := by
    have h := hI.readNd
    rw [hreads, List.map_cons, List.nodup_cons] at h
    exact h.1
  have hp' : x.Pre σ := ⟨rfl, rfl, by rw [hcross]; exact List.mem_cons_self,
    by rw [hreads]; exact List.mem_cons_self, ⟨[], rfl, by simp⟩⟩
  have hpre : ∃ more, rs.program = (ws ++ absorbNodes ws Y z false) ++ more :=
    ⟨[], by rw [m2Subdiv_program hs, hnf, pw, List.append_nil]⟩
  have M := absorbItems_of_step hF hI hp' hpre hseg
  have hlw : (rs.withState σ rs.faces).program.length = (ws ++ absorbNodes ws Y z false).length := by
    show rs.program.length = _
    rw [m2Subdiv_program hs, hnf, pw]
  have hwl : ws.length ≤ (ws ++ absorbNodes ws Y z false).length := by simp
  refine ((runIso_sameItems (sameItems_withState rs σ rfl rfl)).oldOccBack fun _ _ => trivial).trans
    ((M.oldOccBack (by rw [hlw]; omega) (by omega) (by omega) (by omega)).trans
      ((runIso_sameItems (sameItems_of_state rs r₁ _ _ hp he ?_ hfm ?_ ?_)).oldOccBack fun _ _ => trivial))
  · rw [hf₁, hfs]
    unfold stepFaces
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    simp only [Function.comp, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  · show σ.cross.filter _ = _
    rw [hX₁, List.flatMap_cons, pc₁, hcross]
    have key : ∀ c ∈ (V.m2Tx' d).crossT ++ X.flatMap RTree.crossT, c.1 ≠ K₀ :=
      fun c hc e => hK₀c (e ▸ List.mem_map_of_mem hc)
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.mpr (fun c hc => by simp [key c hc])
  · show (_ :: σ.reads.filter _) = _
    rw [hX₁, List.flatMap_cons, pr₁, hreads]
    have key : ∀ c ∈ (V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND, c.1 ≠ kr :=
      fun c hc e => hkr (e ▸ List.mem_map_of_mem hc)
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
    rw [List.filter_eq_self.mpr (fun c hc => by simp [key c hc])]


end Norm


section NormStage

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The steps of the normal form keep the occurrences of the old nodes**, when the tree of `x` is not a leg that
ends nowhere: no step, a merging, an absorption, or `K₀` kept. -/
theorem m2Norm_oldOccBack {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (facts : M2Facts Kt K letters decs PM r nm d st) (hF : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {rs r₁ : Record} (hs : m2Subdiv (r.m2RotView ops d) d = some rs)
    (h₁ : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁) (hP : PlusInv Cat K rs) {N : ℕ}
    (hN : N ≤ (r.m2RotView ops d).program.length) (hdead : (m2RotStage ops r d).m2Dead d = false) :
    Record.OldOccBack Cat K N rs r₁ := by
  have facts' := facts
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  obtain ⟨-, -, -, -, -, -, -, hkb, hwy, hdd, hct, hca⟩ := m2RotView_data ops facts
  obtain ⟨-, -, hfz, htxv, htx'v, -⟩ := m2RotView_parts ops facts
  obtain ⟨hold, hmoved, -, hk₂⟩ := m2RotView_fresh ops facts
  have hna := m2RotView_na ops facts
  set V := r.m2RotView ops d with hV
  have hvx : (V.m2Tx d).VertexNormal := by rw [htxv]; exact R.m2Tx_vnormal hu hI.toCore
  have hvx' : (V.m2Tx' d).VertexNormal := by rw [htx'v]; exact R.m2Tx'_vnormal hu hI.toCore
  have hNw : N ≤ (V.m2Wy d).1.length := by
    obtain ⟨more, hm⟩ := m2Write_grow V.program (intervalPieces (V.m2Fz d))
    show N ≤ (m2Write V.program (intervalPieces (V.m2Fz d))).1.length
    rw [hm, List.length_append]; omega
  rw [← hdd] at hdead
  have hSI : ∀ {a b : Record}, Record.SameItems a b → Record.OldOccBack Cat K N a b :=
    fun h => (runIso_sameItems h).oldOccBack fun _ _ => trivial
  by_cases hps : intervalPieces (V.m2Fz d) = []
  · exact hSI (m2_nil_sameItems hs h₁ hps hvx hvx' hold hmoved hna)
  · have hps' : intervalPieces (r.m2Fz d) ≠ [] := by rw [← hfz]; exact hps
    match htx : r.m2Tx d with
    | .equality .nil =>
      have htx₁ : V.m2Tx d = .equality .nil := htxv.trans htx
      exfalso
      have : V.m2Dead d = true := by
        unfold Record.m2Dead
        rw [htx₁]
        simp only [RTree.isEmptyEquality, Bool.true_and, decide_eq_true_eq]
        exact pieceNodes_ne_nil _ hps
      rw [this] at hdead; exact Bool.noConfusion hdead
    | .crossing k₂ p₂ inv₂ c₂ =>
      have htx₁ : V.m2Tx d = .crossing k₂ p₂ inv₂ c₂ := htxv.trans htx
      exact m2_merge_oldOccBack Cat K hF hs h₁ hps htx₁ hvx hvx'
        (m2Norm_stepInv ops facts hF hCat hNew hK hs h₁ hP hC₁) (m2_mergeSegs ops facts hs hps htx) hNw
    | .readout kr k z dd =>
      have htx₁ : V.m2Tx d = .readout kr k z dd := htxv.trans htx
      exact m2_absorb_oldOccBack Cat K hF hs h₁ hps htx₁ hvx'
        (m2Norm_stepInv ops facts hF hCat hNew hK hs h₁ hP hC₁) (m2_absorbSegs ops facts hs hps htx) hNw
    | .equality (.cons t rest) =>
      have htx₁ : V.m2Tx d = .equality (.cons t rest) := htxv.trans htx
      exact hSI (m2_keep_sameItems hs h₁ hps hvx hvx' (by rw [htx₁]; rfl))
    | .corner c =>
      have htx₁ : V.m2Tx d = .corner c := htxv.trans htx
      exact hSI (m2_keep_sameItems hs h₁ hps hvx hvx' (by rw [htx₁]; rfl))


end NormStage


section CloseStage

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The removal of the crossing `K₀` with the closing keeps the occurrences of the old nodes.** -/
theorem m2CloseStage_oldOccBack {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (d : ℕ) (facts : M2Facts Kt K letters decs PM r nm d st) (hF : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdead : (m2RotStage ops r d).m2Dead d = true)
    (r₁ r₀ : Record) (hcore : m2Core (r.m2RotView ops d) d = some r₁)
    (hst : Record.StubAt r₀ r₁ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2)
    (hsd : Record.StubSides r₀ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
      ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)) (hP₀ : PlusInv Cat K r₀)
    (hC : RunInvCore K r₁)
    (hclose : ∀ T, r₁.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) → ∃ c e,
      splitItems r₁.program ((m2RotStage ops r d).m2CloseAt d) T = some c ∧
      splitItems r₁.program (2 * (r₁.program.word ((m2RotStage ops r d).m2Wy d).2).length) c.2 = some e ∧
      itemsWord r₁.program e.1 = WordNode.dualWord (r₁.program.word ((m2RotStage ops r d).m2Wy d).2) ++
        r₁.program.word ((m2RotStage ops r d).m2Wy d).2)
    (hRI : RunInv K (m2CloseStage true ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)
      ((m2RotStage ops r d).m2Wy d).2 r₁))
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) {N : ℕ} (hN : N ≤ r₀.program.length) :
    Record.OldOccBack Cat K N r₀ (m2CloseStage true ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)
      ((m2RotStage ops r d).m2Wy d).2 r₁) := by
  set v := r.m2RotView ops d with hv
  obtain ⟨-, -, -, -, -, hprogv, -, -, hwyv, hdeadv, htopv, hcav⟩ := m2RotView_data ops facts
  have hcov₁ := covered_of_stub hst hP₀.covered
  have hy : ((m2RotStage ops r d).m2Wy d).2 < r₁.program.length := dual_lt_of_backward hRI.backward
  have H : Record.CloseHyp Cat K r₀ r₁ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
      ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d) :=
    ⟨hst, hsd, hC, hCat, hK, hcov₁, hy⟩
  obtain ⟨f₀, I₁, I₂, C⟩ := hsd.closeAt
  -- the cut of the closing
  have hf₁ : f₀ < r₁.faces.length := H.lt₁ C
  obtain ⟨T, hT⟩ := hC.contentLegs (r₁.faces.getD f₀ ([], [], 0))
    (by rw [List.getD_eq_getElem _ _ hf₁]; exact List.getElem_mem hf₁)
  have hT' : r₁.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) := by
    have e : (r₁.faces.getD f₀ ([], [], 0)).2.2 = (m2RotStage ops r d).m2CupTop d := by
      have := H.stub.content f₀; rw [C.isTop] at this; exact this
    rw [e] at hT; exact hT
  obtain ⟨cc, ee, h1, h2, h3⟩ := hclose T hT'
  have hsome := Record.plusFrom_some (hWL r₁.program) (hOW r₁.program) hC.typed hcov₁ hT'
  have U : Record.CloseCut K r₁ ((m2RotStage ops r d).m2Wy d).2 ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) T cc ee := ⟨hT', h1, h2, h3⟩
  -- the pieces
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := facts
  have hCr := hI.toCore
  have hS : M2SameShape r v := m2RotView_sameShape ops r d
  have hpnv : v.m2Pn d ≠ [] := by
    rw [← hdeadv] at hdead
    simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hdead
    exact hdead.2
  have hps : intervalPieces (v.m2Fz d) ≠ [] := by
    intro e; apply hpnv; simp [Record.m2Pn, e, pieceNodes]
  have hBv : Backward v.program := m2RotView_backward ops (d := d) hI
  obtain ⟨more, hmore⟩ := hS.program
  have hltv : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < v.program.length := fun x hx => by
    rw [hS.m2Fz d] at hx
    have := m2Pieces_below (d := d) hCr x hx
    rw [hmore, List.length_append]; omega
  have hYn : nodesLetters r₁.program (v.m2Pn d) = (r₁.program.word ((m2RotStage ops r d).m2Wy d).2).length := by
    have h1 := m2Pn_word_of hBv hltv hcore
    have h2 := m2Nf_word_pieces' hBv hps hltv
    have h1' : (v.m2Pn d).flatMap r₁.program.word = r₁.program.word (v.m2Wy d).2 := by
      rw [h1, m2Core_program_eq hcore, h2]
    rw [← hwyv, ← h1']
    simp [nodesLetters, List.length_flatMap]
  obtain ⟨x', A', M, q, hq, ⟨a, n, hpc⟩, hX, hA, hM⟩ :=
    H.shape_of_core_node U hsome hcore hpnv htopv.symm hcav.symm (by rw [hwyv]) hYn
  have hSh : H.Shape cc ee := ⟨x', A', M, _, hX, hA, hM⟩
  refine ⟨fun q hq _ p x hx => ?_, fun q _ hs => (H.shared_iff q).mpr hs⟩
  obtain ⟨z, hz, -⟩ := H.leafOcc C U hsome hRI hSh hF (q := q) (by omega) p x hx
  exact ⟨z, hz⟩

end CloseStage


/-! ## The contraction -/

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the occurrences of the old nodes** (Lemma 14.39 (b) for Lemma 14.8) at a record of a clean
state where it applies: every occurrence of a node of its program in the contracted record goes back to an occurrence
of the same letter of the node, and its shared leaves stay shared. -/
theorem m2Op_oldOccBack_of_state
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops) (hSub : M2SubdivPlus Cat Kt K letters decs PM ops)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hrun : RunInv K r) (hden : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hfs : r.FormsSound K Kt)
    (hA : Applies r .contraction d) (hP : PlusInv Cat K r) (hcv : FaceCover Cat K r) (hT : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (r' : Record) (hop : m2Op ops r d = some r') :
    Record.OldOccBack Cat K r.program.length r r' := by
  have R := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have facts : M2Facts Kt K letters decs PM r nm d st := ⟨hden, hu, hcl, hrun, hfs, hon, R⟩
  have hP₁ := hRot hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hcv₁ := hRotC hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP
  have hC₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hFS₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).2
  have hCF : ∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2 := by
    unfold Record.m2RotView
    split_ifs with hw
    · intro f hf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      have hn' : n < (m2RotStage ops r d).faces.length := by simpa [Record.rotDarts] using hn
      have e : ((((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
          ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).faces)[n]).2.2 =
          ((m2RotStage ops r d).faces[n]).2.2 := by
        simp only [Record.rotDarts, List.getElem_modify]
        split <;> rfl
      rw [e]
      exact hFS₀.2 _ (List.getElem_mem hn')
    · exact hfs.2
  obtain ⟨r₁, hcore⟩ := m2Core_isSome (r.m2RotView ops d) d
  obtain ⟨rs, hs⟩ := m2Subdiv_isSome (r.m2RotView ops d) d
  obtain ⟨R₀⟩ := R
  obtain ⟨hC₂, -, hcut, hrc', -⟩ := m2_stage_facts_of_faces ops hrot laws hK hdim PL MC hbank
      (fun hu hD hI hK R => R.m2FaceItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupCut hu hD hI hK)
      (fun hu hD hI hK R => R.m2DeadItems hu hD hI hK)
      hden hu hcl hrun hfs hon R₀ (by rw [hView st r nm d facts]; exact hcore)
  have hVc : (r.m2RotView ops d).ContentItems K ∧ ∀ f ∈ (r.m2RotView ops d).faces,
      (nodeValue K (r.m2RotView ops d) f.2.2).tgt = (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord := by
    unfold Record.m2RotView
    split_ifs with hw
    · exact m2RotStage_rotDarts_content ops hrot hrun hfs hK hdim PL MC hbank
        (m2RotStage_progOn (d := d) ops hrun hon) hw
    · exact ⟨hrun.contentItems, hrun.contentWord⟩
  have hPs := hSub st r nm d facts hF hCat hNew hK hWL hOW hcv₁ r₁ hcore hC₂ hC₀ hVc.1 hCF hVc.2 hP₁ rs hs
  have hop' : m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁ = r' := by
    unfold m2Op at hop
    dsimp only at hop
    rw [hView st r nm d facts, hcore] at hop
    simpa using hop
  -- the rotation and the subdivision
  have hNV : r.program.length ≤ (r.m2RotView ops d).program.length := by
    obtain ⟨-, -, -, -, ⟨more, hm⟩, -⟩ := m2RotView_data ops facts
    rw [hm, List.length_append]; omega
  have hNs : r.program.length ≤ rs.program.length := by
    obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
    rw [hm, List.length_append]; omega
  have hA₁ := m2RotView_oldOccBack Cat Kt K letters decs PM ops hrot hdim PL MC hbank facts hCat hNew hK hWL hOW hcv hP
  have hB : Record.OldOccBack Cat K r.program.length (r.m2RotView ops d) rs := by
    by_cases hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = []
    · exact m2RotView_oldOccBack_bare ops facts hC₀ hK hCat hNew hVc.1 hP₁ hs hps hNV
    · exact m2RotView_oldOccBack_pieces ops facts hC₀ hK hF hCat hNew (hWL _) (hOW _) hcore hC₂ hP₁.covered hVc.1
        hVc.2 hcv₁ hs hps hNV
  refine hA₁.trans (hB.trans ?_)
  rw [← hop']
  cases hdead : (m2RotStage ops r d).m2Dead d
  · simp only [m2CloseStage, Bool.false_eq_true, ↓reduceIte]
    exact m2Norm_oldOccBack Cat Kt K letters decs PM ops facts hF hCat hNew hK hs hcore hC₂ hPs hNV hdead
  · obtain ⟨hst, hsd⟩ := m2_dead_stub Kt K letters decs PM ops st r nm d facts rs r₁ hs hcore hdead
    rw [hdead] at hrc'
    exact m2CloseStage_oldOccBack Cat Kt K letters decs PM ops st r nm d facts hF hCat hNew hK hdead r₁ rs hcore hst
      hsd hPs hC₂ (hcut hdead) hrc' hWL hOW hNs

/-- **The contraction keeps the occurrences of the old nodes** (Lemma 14.39 (b) for Lemma 14.8) at a record of the run
where it applies. -/
theorem m2Op_oldOccBack_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops) (hSub : M2SubdivPlus Cat Kt K letters decs PM ops) :
    ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .contraction d →
      PlusInv Cat K r ∧ FaceCover Cat K r → ExprsTgtShape r.exprs → r.RotSides → ∀ r', m2Op ops r d = some r' →
        Record.OldOccBack Cat K r.program.length r r' := by
  intro x r d hH hA ⟨hP, hcv⟩ hT hrs r' hop
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  exact m2Op_oldOccBack_of_state Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL hOW
    hView hRot hRotC hSub st r nm d hrun hden hu hcl hon hfs hA hP hcv hT hrs r' hop

end Move

end SymPlGH.Paper.Section14Record
