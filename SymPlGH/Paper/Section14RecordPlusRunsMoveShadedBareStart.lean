module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStart

/-!
# The record before the normal forms with the merged face (proof of Lemma 14.23)

The record before the normal forms of the shaded bigon with the merged face added (`Record.sbWX`): the program and the
expressions of the move, the crossings and readout leaves of the trees before the normal forms, the faces away from the
bigon and the merged face before the normal forms (`Record.sbMPre`), its entries re-keyed and its content the merged
content of the move. The items of the merged entries lie below the first fresh key (`Record.sbMPreE_keys`); so the
record keeps the invariants of the steps (`Record.sbWX_stepInv`) once the nodes of the normal forms occur nowhere,
which holds when the leaves of the merged content read only renamed ports of the program before the move
(`Record.sbWX_absentAbove`). The faces away from the bigon are covered there (`Record.sbWX_preCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable (r : Record) (d : ℕ) {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The entries of the merged face before the normal forms. -/
def sbMPreE : List (List RItem) :=
  (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast)

/-- **The merged face before the normal forms**: its entries re-keyed, its content the merged content. -/
def sbMPre : List ℕ × List (List RItem) × ℕ :=
  (r.sbMdarts d, (r.sbMPreE d).map (List.map (r.sbRR d)), (r.sbPipe d ops).contentOf 0)

/-- The faces before the normal forms: those away from the bigon, then the merged face. -/
def sbL₀ : List (List ℕ × List (List RItem) × ℕ) := r.sbPreFaces d ++ [r.sbMPre d ops]

/-- The record before the move with the program and the expressions of the move. -/
def sbRX : Record := { r.sbR d ops with exprs := (r.sbF d ops).exprs }

/-- **The record before the normal forms with the merged face.** -/
def sbWX : Record := (r.sbRX d ops).withState (treesState (r.sbPreTrees d) (r.sbS₀ d)) (r.sbL₀ d ops)

theorem sbMPre_reading : Record.faceReading (r.sbMPre d ops) = r.sbReading₀ d := rfl

theorem sbL₀_length : (r.sbL₀ d ops).length = (r.sbOtherIdx d).length + 1 := by
  simp [sbL₀, sbPreFaces_length]

theorem sbL₀_getD_pre {j : ℕ} (hj : j < (r.sbOtherIdx d).length) :
    (r.sbL₀ d ops).getD j ([], [], 0) = (r.sbPreFaces d).getD j ([], [], 0) := by
  unfold sbL₀
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [sbPreFaces_length]; exact hj),
    ← List.getD_eq_getElem?_getD]

theorem sbL₀_getD_m : (r.sbL₀ d ops).getD (r.sbOtherIdx d).length ([], [], 0) = r.sbMPre d ops := by
  unfold sbL₀
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [sbPreFaces_length]), sbPreFaces_length]
  simp

theorem sbWX_program : (r.sbWX d ops).program = (r.sbF d ops).program := rfl
theorem sbWX_exprs : (r.sbWX d ops).exprs = (r.sbF d ops).exprs := rfl
theorem sbRX_program : (r.sbRX d ops).program = (r.sbF d ops).program := rfl
theorem sbR_program_eq : (r.sbR d ops).program = (r.sbF d ops).program := rfl
theorem sbW₀_program_eq : (r.sbW₀ d ops).program = (r.sbF d ops).program := rfl

theorem nodeTagged_sbWX : Record.nodeTagged Cat K (r.sbWX d ops) = Record.nodeTagged Cat K (r.sbF d ops) := by
  funext i; unfold Record.nodeTagged Record.exprLegs; rfl

theorem exprLegs_sbWX : (r.sbWX d ops).exprLegs K = (r.sbF d ops).exprLegs K := by
  funext i; unfold Record.exprLegs; rfl

theorem nodeTagged_sbRX : Record.nodeTagged Cat K (r.sbRX d ops) = Record.nodeTagged Cat K (r.sbF d ops) := by
  funext i; unfold Record.nodeTagged Record.exprLegs; rfl

theorem itemLen_sbWX : Record.itemLen Cat (r.sbWX d ops) = Record.itemLen Cat (r.sbR d ops) := by
  funext q; unfold Record.itemLen; rfl

end Record

/-- **A side of a record with the crossings and readout leaves of a state** is a side of every record with the same
program and the same state. -/
theorem sideOcc_withState {R R' : Record} {σ : NState} {L L' : List (List ℕ × List (List RItem) × ℕ)}
    (hp : R'.program = R.program) {q κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat (R.withState σ L) q κ c sd) :
    Record.SideOcc Cat (R'.withState σ L') q κ c sd := by
  have hp' : (R'.withState σ L').program = (R.withState σ L).program := hp
  have hsd : Record.sideDual (R'.withState σ L') κ c = Record.sideDual (R.withState σ L) κ c := by
    unfold Record.sideDual; rw [Record.withState_invs, Record.withState_invs]
  obtain ⟨h1, p', h2, h3⟩ := hs
  rw [Record.withState_cross, Record.withState_reads] at h1 h2
  refine ⟨by rw [Record.withState_cross, Record.withState_reads]; exact h1, p',
    by rw [Record.withState_cross, Record.withState_reads]; exact h2, ?_⟩
  rw [hp', hsd]; exact h3

/-! ## The keys of the merged entries -/

section Keys

variable {r : Record} {d : ℕ}

theorem rotate_entry_mem {E : List (List RItem)} {k : ℕ} {x : RItem} (h : ∃ e ∈ E.rotate k, x ∈ e) :
    x ∈ E.flatten := by
  obtain ⟨e, he, hx⟩ := h
  exact List.mem_flatten.mpr ⟨e, (List.mem_rotate).mp he, hx⟩

/-- The items of the merged entries are old items or items of the two grafts. -/
theorem Record.sbMPreE_items (hFS : SBFaceShape r d) :
    ∀ l ∈ r.sbMPreE d, ∀ it ∈ l, it ∈ r.allItems ∨ it ∈ (r.sbParts d).xg.ritems ∨ it ∈ (r.sbParts d).yg.ritems := by
  have h₁ : r.sbF₁ d ∈ r.faces := sbF₁_mem hFS
  have h₂ : r.sbF₂ d ∈ r.faces := sbF₂_mem hFS
  have g₁ : ∀ x, (∃ e ∈ (r.sbG₁ d).2.1, x ∈ e) → x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, h₁, rotate_entry_mem hx⟩
  have g₂ : ∀ x, (∃ e ∈ (r.sbG₂ d).2.1, x ∈ e) → x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, h₂, rotate_entry_mem hx⟩
  have mid : ∀ (G : List (List RItem)) x, (∃ e ∈ (G.drop 1).dropLast, x ∈ e) → ∃ e ∈ G, x ∈ e := by
    rintro G x ⟨e, he, hx⟩
    exact ⟨e, List.mem_of_mem_drop (List.mem_of_mem_dropLast he), hx⟩
  intro l hl it hit
  unfold Record.sbMPreE at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_cons.mp hl with rfl | hl
    · unfold Record.sbE₁' at hit
      rcases List.mem_append.mp hit with hit | hit
      · rcases List.mem_append.mp hit with hit | hit
        · exact .inl (g₁ _ (headD_mem_sub hit))
        · exact .inr (.inl hit)
      · exact .inl (g₂ _ (getLastD_mem_sub (List.mem_of_mem_drop hit)))
    · exact .inl (g₁ _ (mid _ _ ⟨l, hl, hit⟩))
  · rcases List.mem_cons.mp hl with rfl | hl
    · unfold Record.sbE₂' at hit
      rcases List.mem_append.mp hit with hit | hit
      · rcases List.mem_append.mp hit with hit | hit
        · exact .inl (g₂ _ (headD_mem_sub hit))
        · exact .inr (.inr hit)
      · exact .inl (g₁ _ (getLastD_mem_sub (List.mem_of_mem_drop hit)))
    · exact .inl (g₂ _ (mid _ _ ⟨l, hl, hit⟩))

theorem RItem.reroot_key_mem (b : ℕ) (keys : List ℕ) (it : RItem) :
    (it.reroot b keys).key = it.key ∨ ((it.reroot b keys).key = b + it.key ∧ it.key ∈ keys) := by
  unfold RItem.reroot
  split
  · next h => split <;> simp [h]
  · simp

/-- **The items of the merged entries, re-keyed, lie below the first fresh key.** -/
theorem Record.sbMPreE_keys (hI : RunInv K r) (hFS : SBFaceShape r d) :
    ∀ l ∈ r.sbMPreE d, ∀ it ∈ l, (r.sbRR d it).key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := by
  obtain ⟨hx, hy⟩ := sb_pathKeys_lt hI d
  have htree : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ κ ∈ f.2.keys, κ < r.sbKeyBound := by
    intro f hf κ hκ
    have hs : f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
      rcases List.mem_append.mp hf with hf | hf
      · exact Record.mem_stretchTrees_of_lookup' hI _ f hf
      · exact Record.mem_stretchTrees_of_lookup' hI _ f hf
    exact r.keys_lt_sbKeyBound f.2 (List.mem_append_right _ hs) κ hκ
  have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
    rw [List.length_map, List.length_range, sbParts_sL, (leftNodes_length _ _).2]
  intro l hl it hit
  rcases Record.sbMPreE_items hFS l hl it hit with hit | hit | hit
  · have hk := Record.item_lt_sbKeyBound hit
    rcases RItem.reroot_key_mem r.sbKeyBound (r.sbParts d).vy.2 it with e₁ | ⟨e₁, -⟩ <;>
      rcases RItem.reroot_key_mem r.sbKeyBound (r.sbParts d).vx.2 (it.reroot r.sbKeyBound (r.sbParts d).vy.2) with
        e₂ | ⟨e₂, hm⟩
    · show (Record.sbRR r d it).key < _; unfold Record.sbRR; rw [e₂, e₁]; omega
    · show (Record.sbRR r d it).key < _; unfold Record.sbRR; rw [e₂, e₁]; have := hx _ (e₁ ▸ hm); omega
    · show (Record.sbRR r d it).key < _; unfold Record.sbRR; rw [e₂, e₁]; omega
    · rw [e₁] at hm; have := hx _ hm; omega
  · rcases xgR_key _ _ _ it (by rw [← sbParts_xg]; exact hit) with h | ⟨f, hf, hkf⟩
    · rw [Record.sbRR_ghost hI d (.inl (by omega))]; omega
    · rw [Record.sbRR_ghost hI d (.inr ⟨f, hf, hkf⟩)]; have := htree f hf _ hkf; omega
  · rcases ygR_key _ _ _ hlen it (by rw [← sbParts_yg]; exact hit) with h | ⟨f, hf, hkf⟩
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      rw [Record.sbRR_ghost hI d (.inl (by omega))]; omega
    · rw [Record.sbRR_ghost hI d (.inr ⟨f, hf, hkf⟩)]; have := htree f hf _ hkf; omega

end Keys

/-! ## The invariants of the steps -/

section Inv

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.sb_le_sLL (hI : RunInv K r) :
    r.program.length ≤ (treesState (r.sbPreTrees d) (r.sbS₀ d)).ws.length := by
  obtain ⟨⟨more, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  show r.program.length ≤ (r.sbParts d).sLL.2.length
  rw [hm, List.length_append]; omega

/-- **The record before the normal forms with the merged face keeps the invariants of the steps**, once the nodes of
the normal forms occur nowhere. -/
theorem Record.sbWX_stepInv (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hcov : r.Covered Cat K)
    (hRB : Backward (r.sbF d ops).program)
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbL₀ d ops) r.program.length
      (r.sbRX d ops).program.length) :
    Record.StepInvB Cat K (r.sbRX d ops) (treesState (r.sbPreTrees d) (r.sbS₀ d)) (r.sbL₀ d ops)
      (r.sbRX d ops).program.length := by
  have W := Record.sbW₀_stepInv hI d ops h hCat hNew hK hF hcov hRB
  exact
    { pre := W.pre
      backward := W.backward
      keysNd := W.keysNd
      crossLt := W.crossLt
      readLt := W.readLt
      itemsLt := by
        intro f hf its hits it hit
        rcases List.mem_append.mp hf with hf | hf
        · exact W.itemsLt f hf its hits it hit
        · rw [List.mem_singleton] at hf
          subst hf
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
          obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
          exact Record.sbMPreE_keys hI hFS l hl it₀ hit₀
      absentNew := hab _ (fun c hc => (W.crossLt c hc).2) (fun c hc => (W.readLt c hc).2) (Record.sb_le_sLL hI) }

/-- **The nodes of the normal forms occur nowhere in the record with the merged face**, when the leaves of the merged
content read only renamed ports of the program before the move. -/
theorem Record.sbWX_absentAbove (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hcov : r.Covered Cat K)
    (hRB : Backward (r.sbF d ops).program) {a₁ a₂ : CExpr P.R.signature}
    (hz : Record.nodeTagged Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) = .tensor a₂ a₁)
    (h₁ : LeavesIn (Cat.plusProgram (r.sbF d ops).program) (extRen Cat r (r.sbR d ops)) a₁)
    (h₂ : LeavesIn (Cat.plusProgram (r.sbF d ops).program) (extRen Cat r (r.sbR d ops)) a₂) :
    Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbL₀ d ops) r.program.length
      (r.sbRX d ops).program.length := by
  have hext : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hgrow : Record.ProgGrow r (r.sbR d ops) := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hextX : r.Extends (r.sbRX d ops) := ⟨hext.program, hext.exprs⟩
  refine Record.absentAbove_of_leaves E ((Record.sbRX_program r d ops).trans (Record.sbR_program_eq r d ops).symm) hF
    hRB _ ?_
  intro f hf e he bp hbp
  rcases List.mem_append.mp hf with hf | hf
  · unfold Record.sbPreFaces at hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hilt : i < r.faces.length := List.mem_range.mp (List.mem_filter.mp hi).1
    have hmem : r.faces.getD i ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem hilt
    obtain ⟨its, hits, -⟩ := hI.contentItems _ hmem
    have hc := Record.exprLegs_lt hits
    have ht := nodeTagged_extend hCat hK hI hcov hextX hc
    simp only at he
    rw [ht] at he
    exact leavesIn_renameP E.ren _ 0 e he bp hbp
  · rw [List.mem_singleton] at hf
    subst hf
    have he' : e ∈ leavesFrom (Record.nodeTagged Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)) 0 := by
      rw [← Record.nodeTagged_sbRX]; exact he
    rw [hz] at he'
    exact (h₂.tensor h₁) 0 e he' bp hbp

end Inv

/-! ## The faces away from the bigon -/

section Pre

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The faces away from the bigon are covered in the record with the merged face.** -/
theorem Record.sbWX_preCover (hI : RunInv K r) (h : SBShape r d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) :
    ∀ j < (r.sbOtherIdx d).length, FaceCoverAt (Cat := Cat) (K := K) (r.sbWX d ops) j := by
  have hext : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hgrow : Record.ProgGrow r (r.sbR d ops) := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have hR : FaceCover Cat K (r.sbR d ops) := faceCover_extend hCat hNew hK hI.growInv hgrow hP hFC
  have hW₀ : FaceCover Cat K (r.sbW₀ d ops) := (faceCover_iff_at _).mpr (sbW₀_cover ops hI h hR)
  have hextX : r.Extends (r.sbRX d ops) := ⟨hext.program, hext.exprs⟩
  have hon := itemsOn_of_wellTyped hI.typed
  intro j hj
  have hget : (r.sbWX d ops).faces.getD j ([], [], 0) = (r.sbW₀ d ops).faces.getD j ([], [], 0) :=
    Record.sbL₀_getD_pre r d ops hj
  have hcont : Record.faceContent (r.sbWX d ops) j = Record.faceContent (r.sbW₀ d ops) j := by
    unfold Record.faceContent; rw [hget]
  have hcW : Record.faceContent (r.sbW₀ d ops) j = (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.2 := by
    unfold Record.faceContent
    show ((r.sbPreFaces d).getD j ([], [], 0)).2.2 = _
    rw [Record.sbPreFaces_getD r d hj]
  have hclt : (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.2 < r.exprs.length := by
    have hi := Record.sbOtherIdx_lt r d hj
    have hmem : r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨its, hits, -⟩ := hI.contentItems _ hmem
    exact Record.exprLegs_lt hits
  have hextR : r.Extends (r.sbR d ops) := hgrow.extends
  have eT₀ : Record.nodeTagged Cat K (r.sbW₀ d ops) = Record.nodeTagged Cat K (r.sbR d ops) := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rfl
  have eL₀ : (r.sbW₀ d ops).exprLegs K = (r.sbR d ops).exprLegs K := by
    funext i; unfold Record.exprLegs; rfl
  have eTX : Record.nodeTagged Cat K (r.sbWX d ops) = Record.nodeTagged Cat K (r.sbRX d ops) := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rfl
  have eLX : (r.sbWX d ops).exprLegs K = (r.sbRX d ops).exprLegs K := by
    funext i; unfold Record.exprLegs; rfl
  refine faceCoverAt_ofFace (r := r.sbW₀ d ops) (r' := r.sbWX d ops)
    ((Record.sbWX_program r d ops).trans (Record.sbW₀_program_eq r d ops).symm)
    (by show j < (r.sbL₀ d ops).length; rw [Record.sbL₀_length]; omega)
    (by show j < (r.sbPreFaces d).length; rw [Record.sbPreFaces_length]; exact hj)
    (by rw [hget]) ?_ ?_
    (fun q κ c sd hs _ => sideOcc_withState ((Record.sbRX_program r d ops).trans (Record.sbR_program_eq r d ops).symm) hs) hW₀
  · rw [hcont, hcW, eTX, eT₀, nodeTagged_extend hCat hK hI hP.covered hextX hclt,
      nodeTagged_extend hCat hK hI hP.covered hextR hclt]
    rfl
  · rw [hcont, hcW, eLX, eL₀, exprLegs_extend hK hextX hI.backward hI.exprsBelow hon _ hclt,
      exprLegs_extend hK hextR hI.backward hI.exprsBelow hon _ hclt]

end Pre

end SymPlGH.Paper.Section14Record
