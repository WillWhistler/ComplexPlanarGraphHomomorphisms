module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverAssembly
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPrePieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreStubs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreMerged
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart
public import SymPlGH.Paper.Section14RecordMoveShadedLeafAt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsMerged
public import SymPlGH.Paper.Section14RecordMoveShadedLeafSize

/-!
# The shaded doubled leaf keeps the cover of the faces (Lemma 14.23)

At a record of the run where the shaded doubled leaf applies, away from the final digon, the merged face in the bare
case is covered: when the content of `W` is rotated its two factors read their ports by identity leaves
(`shadedLeafOpAt_bare_rotated`); otherwise the stretches on the edges of the leaf are empty, so the graft at the hub
and the output list of the box are empty, the reading of `W` is its rest, and `W` with its old content goes through
the normal forms (`shadedLeafOpAt_bare_unrotated`). With the faces other than `W` and the merged face outside the bare
case, the record after the move keeps the cover of the faces (`slCoverPlus_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## The block of `W` -/

namespace SlAt

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The block `S_u B` of `W` merges to the entries `V` of the closed tree of the leaf**, away from the final
digon. -/
theorem block_coarse (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) : r.SLBlockCoarse d := by
  have hs := h.stageInv
  obtain ⟨-, -, -, -, -⟩ := h.final_inl laws hcp hf
  have hf' : r.graph.slFinal (e y).val = false := by rw [h.dart]; exact hf
  have hdeg := sl_deg_of_final h.den hf'
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  rw [← h.dart]
  have ha : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact h.applies
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lxo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | ly pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lyo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lyd pl he fresh move₁ dat =>
    have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
    exact (hE.false a.root).elim

end SlAt

namespace Record

variable {r : Record} {d : ℕ}

theorem sl_segU_bs_nil (hc : r.SLBlockCoarse d) (hV : r.slV d = []) : r.slSegU d ++ r.slBs d = [] := by
  obtain ⟨B, h₁, h₂⟩ := hc
  rw [hV, List.map_nil] at h₂
  have hB : B = [] := List.map_eq_nil_iff.mp h₂
  rw [hB, List.flatten_nil] at h₁
  exact List.map_eq_nil_iff.mp h₁.symm

/-- **A re-keyed item of the record lies below the first fresh key.** -/
theorem slRR_key_lt (h : SLShape r d) {it : RItem} (hit : it ∈ r.allItems) : (r.slRR d it).key < (r.sbS₀ d).2 := by
  have hk := item_lt_sbKeyBound hit
  have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
    intro x hx
    have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
    have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
    exact r.keys_lt_sbKeyBound _ hmem x hxX
  have key1 : ∀ (b : ℕ) (ks : List ℕ) (it : RItem), (it.reroot b ks).key = it.key ∨
      ((it.reroot b ks).key = b + it.key ∧ it.key ∈ ks) := by
    intro b ks it
    unfold RItem.reroot
    rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs with hh <;> simp [hh]
  show (r.slRR d it).key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length
  unfold slRR
  rcases key1 r.sbKeyBound (r.slParts d).vy.2 it with e₁ | ⟨e₁, -⟩ <;>
    rcases key1 r.sbKeyBound (r.slParts d).vx.2 (it.reroot r.sbKeyBound (r.slParts d).vy.2) with e₂ | ⟨e₂, hm⟩
  · rw [e₂, e₁]; omega
  · rw [e₂, e₁]; have := hbx _ (e₁ ▸ hm); omega
  · rw [e₂, e₁]; omega
  · rw [e₁] at hm; have := hbx _ hm; omega

/-- **The items of the merged entries are re-keyed items of `W`**, when the graft at the hub carries no items. -/
theorem slMents₀_items (hFS : SLFaceShape r d) (hgh : (r.slGh d).ritems = []) (hseg : r.slSegR d = []) :
    ∀ its ∈ r.slMents₀ d, ∀ it ∈ its, ∃ x ∈ r.allItems, it = r.slRR d x := by
  have hW : ∀ e ∈ r.slEn d, ∀ x ∈ e, x ∈ r.allItems := by
    intro e he x hx
    refine List.mem_flatMap.mpr ⟨r.slW d, hFS.W_mem, ?_⟩
    unfold Record.slEn endAt at he
    exact List.mem_flatten.mpr ⟨e, List.mem_rotate.mp he, hx⟩
  intro its hits it hit
  unfold Record.slMents₀ at hits
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hits
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
  refine ⟨x, ?_, rfl⟩
  rcases List.mem_cons.mp he with rfl | he
  · unfold Record.slE₁ at hx
    rw [hgh, hseg, List.append_nil, List.append_nil] at hx
    cases hen : r.slEn d with
    | nil => rw [hen] at hx; simp at hx
    | cons a l => rw [hen] at hx; exact hW a (by rw [hen]; exact List.mem_cons_self) x hx
  · exact hW e (List.mem_of_mem_drop (List.mem_of_mem_dropLast (List.mem_of_mem_dropLast he))) x hx

theorem itemsString_nil_sl {ws : WordProgram} {l : List (ℕ × Bool)} (h : itemsString ws l = [])
    (hne : ∀ z ∈ l, ws.word z.1 ≠ []) : l = [] := by
  cases l with
  | nil => rfl
  | cons z l =>
    exfalso
    unfold itemsString at h
    have h₁ := (List.flatMap_eq_nil_iff.mp h) z List.mem_cons_self
    apply hne z List.mem_cons_self
    unfold crossWord at h₁
    split at h₁
    · have hl := congrArg List.length h₁; rw [length_dualWord'] at hl; exact List.eq_nil_of_length_eq_zero hl
    · exact h₁

theorem itemsWord_nil_sl {ws : WordProgram} {l : List Item} (h : itemsWord ws l = [])
    (hne : ∀ z ∈ l, z.word ws ≠ []) : l = [] := by
  cases l with
  | nil => rfl
  | cons z l =>
    exfalso
    unfold itemsWord at h
    exact hne z List.mem_cons_self ((List.flatMap_eq_nil_iff.mp h) z List.mem_cons_self)

end Record

/-! ## The bare case and the move -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The merged face after the shaded doubled leaf in the bare case is covered** (proof of Lemma 14.23). -/
theorem sl_bareCover (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) {x : Input D} {r r' : Record} {d : ℕ}
    (hH : Holds D K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d) (hPG : PlusInv Cat K (r.slGrow d))
    (hFCG : FaceCover Cat K (r.slGrow d)) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hP' : PlusInv Cat K r') (hf : r.graph.slFinal d = false)
    (hb : SLBare r d) (hlt : faceOf r (r.graph.L d) < r.faces.length) :
    FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d)) := by
  obtain ⟨hst, hseg, hV⟩ := hb
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, hAt, -⟩ := slAt_of_holds D hH ha (Or.inl hf)
  have hI := hAt.run
  have hS := hAt.slShape
  have hcnt := sl_hub_counts hAt.den hAt.uinv ha
  have hFS := slFaceShape_of_denotes hAt.den hAt.uinv hI ha hf
  have hI' := hH'.1
  obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', -, -, -, hon', -, -⟩ := hH'
  have hS' : StageInv K letters r' := hI'.stageInv hon'
  obtain ⟨⟨mws, hmws, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hcov : r.Covered Cat K :=
    Record.covered_shrink (r' := r.slGrow d) hCat hK hI.backward hI.exprsBelow ⟨m₀, hm₀⟩ rfl hPG.covered
  have hGG := Record.slGrow_growInv hK hI hAt.on d
  have hFC : FaceCover Cat K ({ r with program := r'.program } : Record) :=
    faceCover_extend hCat hNew hK hGG ⟨⟨mws, hmws⟩, rfl, rfl, rfl, rfl, rfl⟩ hPG hFCG
  by_cases hYA : r.slY₀ d = [] ∧ r.slA d = []
  · obtain ⟨hY, hA⟩ := hYA
    have hSB := Record.sl_segU_bs_nil (hAt.block_coarse laws hcp hf) hV
    have hBs : r.slBs d = [] := (List.append_eq_nil_iff.mp hSB).2
    obtain ⟨T, hT₁, hT₂⟩ := hAt.W_split laws hcp hf
    have hWr : Record.faceReading (r.slW d) = r.slRho d := by
      rw [hY, List.nil_append] at hT₁
      rw [hY, List.append_nil, hA, hSB, hseg] at hT₂
      simp only [List.nil_append, List.append_nil] at hT₂
      rw [hT₁, hT₂]
    obtain ⟨hRR, hF'⟩ := sb_RR_of_denotes (K := K) hAt.den
    have hdc : d < r.graph.count := ha.1
    have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hF' d hdc)).2]
    have hFF : r.graph.F (r.graph.F d) = d := by
      have := sl_FF hAt.den hAt.move; rwa [hAt.dart] at this
    have hstr := Record.sl_stretches_nil hRL hFF hA hBs
    have hgh := Record.sl_gh_nil hstr
    have hpc : PiecesOK (treesState (r.slPreTrees d) (r.sbS₀ d)).cits (r.slPreX d) := by
      intro g hg its hits
      rcases List.mem_append.mp hg with hg | hg
      · exact Record.sl_preFaces_pieces hH ha hf g hg its hits
      · rw [List.mem_singleton] at hg; subst hg; exact Record.sl_ments₀_pieces hH ha hf its hits
    have hfree : ∀ g ∈ r.slPreX d, ∀ its ∈ g.2.1, ∀ it ∈ its,
        it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst := by
      intro g hg its hits it hit hk
      rcases List.mem_append.mp hg with hg | hg
      · exact Record.sl_preFaces_stubFree hH ha hf g hg its hits it hit hk
      · rw [List.mem_singleton] at hg; subst hg
        have := Record.sl_ments₀_stubs hH ha hf its hits it hit hk
        rw [hst] at this; simp at this
    have hitems : ∀ g ∈ r.slPreX d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key < (r.sbS₀ d).2 := by
      intro g hg its hits it hit
      rcases List.mem_append.mp hg with hg | hg
      · exact (Record.slW₀_stepInv (Cat := Cat) hI d hS hcnt ⟨mws, hmws⟩ hCat hNew hK hF hcov
          hI'.backward).itemsLt g hg its hits it hit
      · rw [List.mem_singleton] at hg; subst hg
        obtain ⟨z, hz, rfl⟩ := Record.slMents₀_items hFS hgh hseg its hits it hit
        exact Record.slRR_key_lt hS hz
    exact shadedLeafOpAt_bare_unrotated ops test scale hop hf hI hS hFS hcnt hCat hNew hK hF hWL hOW hcov hFC hst
      hseg hV hY hA hWr hgh hpc hfree hitems hI' hon' hP'
  · have hYA' : r.slY₀ d ≠ [] ∨ r.slA d ≠ [] := by
      by_cases hY : r.slY₀ d = []
      · exact .inr fun hA => hYA ⟨hY, hA⟩
      · exact .inl hY
    refine shadedLeafOpAt_bare_rotated ops test scale hop hf hS' (hWL _) (hOW _) hP'.covered hst hseg hV hYA' ?_ hlt
    by_cases hC : r.slCfine d = []
    · right
      obtain ⟨N, hN, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
      obtain ⟨-, hc₀, -, -, -⟩ := hAt.tu₀_facts
      have hne := sl_prog_ne_on hI d hAt.on
      have hCf := Record.sl_cfineString hI d
      have h0 := hCf.2
      rw [hC] at h0
      have hl := congrArg List.length h0
      rw [length_dualWord'] at hl
      have hs : itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hl]; rfl)
      have hdrop : (r.slTu₀ d).contour.drop (r.slCntU d) = [] :=
        Record.itemsString_nil_sl hs fun z hz => (hne z.1 (hc₀ z (List.mem_of_mem_drop hz))).1
      have hcont : (r.slTu₀ d).contour = [] := by
        rw [← List.take_append_drop (r.slCntU d) (r.slTu₀ d).contour, hdrop, List.append_nil]; exact hV
      have hcs : (r.slTu₀ d).clearStubs.contour = [] := by
        have := Record.RTree.clearStubs_contour_le_sl (r.slTu₀ d)
        rw [hcont] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      refine ⟨hC, RTree.keys_nil_of_contour _ hcont, hcs, fun l hl => ?_⟩
      obtain ⟨-, -, -, -, -, hitems', -, hlw, hstr', -⟩ := hAt.leaf_box laws hBF hN
      rw [hitems'] at hl
      cases hl
      rw [hcs] at hstr'
      have hw0 : itemsWord (r.slProgram d) (dualItems ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2)) = [] := by
        rw [hstr']; rfl
      exact Record.itemsWord_nil_sl hw0 fun z hz => (hlw z hz).2
    · exact .inl hC

/-- **The cover of the faces goes over to the record after the shaded doubled leaf** (Lemma 14.23), for a move of
the run, a kit whose open laws hold, closed trees that are plane, boxes that are base-vector forms of the kit, and a
catalogue with flat renamings and listed old words. -/
theorem slCoverPlus_of (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    SLCoverPlus D Cat K Kt letters decs PM ops test scale :=
  slCoverPlus_of_parts D Kt letters decs PM ops test scale hM hCat hNew hK hF hWL hOW
    (fun _ d hI hon => Record.slGrow_growInv hK hI hon d)
    (fun _ _ _ hH ha hf => Record.sl_preFaces_pieces hH ha hf)
    (fun _ _ _ hH ha hf => Record.sl_preFaces_stubFree hH ha hf)
    (fun _ _ _ _ hH ha hPG hFCG hop hH' hP' hf hb hlt =>
      sl_bareCover D ops test scale laws hcp hBF hCat hNew hK hF hWL hOW hH ha hPG hFCG hop hH' hP' hf hb hlt)

end Run

end SymPlGH.Paper.Section14Record
