module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxFacts

/-!
# The string of the closed tree of the leaf after its normal form (Lemma 14.22, proof of Lemma 14.23)

The normal form of the closed tree of the leaf agrees with the tree with its crossings on legs that end nowhere
removed (`norm_agrees_ext`), so, when the readout leaves of the trees of the two ends read the strings of their nodes,
its contour reads, on the program of the normal forms, the string of the contour of the closed tree with those
crossings removed (`Record.sl_leaf_string`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r : Record}

/-- **The string of the closed tree of the leaf after its normal form** is the string of the closed tree before it
with its crossings on legs that end nowhere removed. -/
theorem Record.sl_leaf_string (Kt : OpenKit) (hrun : RunInv K r) (d : ℕ) (nm : Naming)
    (hx : r.graph.slSide d = false → ∀ o ∈ (r.slTx d).readoutLeaves, o.2.2.1 < r.program.length ∧
      ReadoutOk (Kt.strand false) r.program o)
    (hy : r.graph.slSide d = true → ∀ o ∈ (r.slTy d).readoutLeaves, o.2.2.1 < r.program.length ∧
      ReadoutOk (Kt.strand true) r.program o) :
    itemsString (r.slProgram d) (r.slLeafTree d).contour =
      itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour := by
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  cases hside : r.graph.slSide d
  · have hro := hx hside
    have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hside]; rfl
    have htu : r.slTu₀ d = r.slTx d := Record.slTu₀_side_false r d hside
    set σ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hσ
    have hlt : r.slLeafTree d = ((r.slTx d).norm σ).1 := by
      unfold Record.slLeafTree; rw [hside]; rfl
    have hlt' : r.slLeafTree d = (r.slParts d).nx.1 := by unfold Record.slLeafTree; rw [hside]; rfl
    have hpre := Record.sl_pre_x hrun d
    have hBσ := (Record.sb_sLL_spec hrun d).2.1
    have hy' := Record.sl_norm_y hrun d Kt false
    obtain ⟨m, hm⟩ := hy'.grow
    have hws : r.slProgram d = ((r.slTx d).norm σ).2.1.1 ++ m := by
      unfold Record.slProgram; rw [hm]; rfl
    set nm' := normNaming ((r.slTx d).norm σ).2.2 nm with hnm'
    obtain ⟨hag, -, -, -⟩ := norm_agrees_ext Kt false hBσ hpre.1 hpre.2.1 hpre.2.2 nm m nm' fun κ _ => rfl
    have hrwu : (r.slLeafTree d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
      rw [hlt']
      exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_x hrun d (Kt.strand false) hro)
    have hrw₀ : (r.slTx d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
      rw [hmr]; exact readoutWords_ext hrun.backward nm' hro
    rw [htu, ← RTree.word_toCTree _ _ nm' _ hrwu,
      ← RTree.word_toCTree _ _ nm' _ (RTree.readoutWords_clearStubs _ hrw₀), hlt, hws]
    exact hag.2.1
  · have hro := hy hside
    have hc : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; rw [hside]; rfl
    have htu : r.slTu₀ d = r.slTy d := Record.slTu₀_side_true r d hside
    have hlt : r.slLeafTree d = ((r.slTy d).norm (r.slParts d).nx.2.1).1 := by
      unfold Record.slLeafTree; rw [hside]; rfl
    have hlt' : r.slLeafTree d = (r.slParts d).ny.1 := by unfold Record.slLeafTree; rw [hside]; rfl
    have hpre := Record.sl_pre_y hrun d
    have hBσ := (Record.sl_norm_x hrun d Kt false).backward
    have hws : r.slProgram d = ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 ++ [] := by
      rw [List.append_nil]; rfl
    set nm' := normNaming ((r.slTy d).norm (r.slParts d).nx.2.1).2.2 nm with hnm'
    obtain ⟨hag, -, -, -⟩ := norm_agrees_ext Kt true hBσ hpre.1 hpre.2.1 hpre.2.2 nm [] nm' fun κ _ => rfl
    have hrwu : (r.slLeafTree d).ReadoutWords (Kt.strand true) (r.slProgram d) nm' := by
      rw [hlt']
      exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_y hrun d (Kt.strand true) hro)
    have hrw₀ : (r.slTy d).ReadoutWords (Kt.strand true) (r.slProgram d) nm' := by
      rw [hmr]; exact readoutWords_ext hrun.backward nm' hro
    rw [htu, ← RTree.word_toCTree _ _ nm' _ hrwu,
      ← RTree.word_toCTree _ _ nm' _ (RTree.readoutWords_clearStubs _ hrw₀), hlt, hws]
    exact hag.2.1

/-! ## The facts of the box of the closed tree of the leaf -/

theorem itemsString_eq_nil_sl {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) :
    ∀ {c : List (ℕ × Bool)}, (∀ x ∈ c, x.1 < ws.length) → itemsString ws c = [] → c = []
  | [], _, _ => rfl
  | x :: c, hc, h => by
    simp only [itemsString, List.flatMap_cons, List.append_eq_nil_iff] at h
    exfalso
    have := hne x.1 (hc x List.mem_cons_self)
    unfold crossWord at h
    split at h
    · exact this (by have := congrArg List.length h.1; rw [length_dualWord'] at this
                     exact List.eq_nil_of_length_eq_zero this)
    · exact this h.1

/-- **The facts of the box of a closed tree that is ready for it**, on a program with nonempty words: the wire of the
box test is in the bank of its side, the map `φ_ψ` goes from its letter to the dual items of the contour, scaled it is
natural and generated, these items are on the program with nonempty strings, and they spell the dual of the string
of the tree before its normal form when the two contours read the same string; an empty equality tensor has an empty
contour. -/
theorem sl_box_chain_facts {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale) (g : DartCode) (s : Bool) {t t₀ : RTree}
    {ws : WordProgram} {nm : Naming} (hB : Backward ws) (hne : ∀ p < ws.length, ws.word p ≠ [])
    (hok : SLTreeOK Kt letters decs s t ws nm) {N : ℕ} (hN : test (s, t, ws) = some N)
    (hstr : itemsString ws t.contour = itemsString ws t₀.clearStubs.contour)
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < ws.length) :
    K.bank s (K.wire N) ∧ (K.detached t ws N).src = [K.wire N] ∧
      NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t ws N)) ∧
      K.gen (NVal.smul (K.const (scale N)) (K.detached t ws N)).src
        (NVal.smul (K.const (scale N)) (K.detached t ws N)).tgt (NVal.smul (K.const (scale N)) (K.detached t ws N)).f ∧
      t.items = some (t.contour.map fun x => Item.node x.1 x.2) ∧
      (K.detached t ws N).tgt = itemsWord ws (dualItems (t.contour.map fun x => Item.node x.1 x.2)) ∧
      (∀ x ∈ dualItems (t.contour.map fun x => Item.node x.1 x.2), x.InProgram ws ∧ x.word ws ≠ []) ∧
      itemsWord ws (dualItems (t.contour.map fun x => Item.node x.1 x.2)) =
        WordNode.dualWord (itemsString ws t₀.clearStubs.contour) ∧
      (t.isEmptyEquality = true → t₀.clearStubs.contour = []) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := sl_box_form hBF g s t nm hB hne hok.normal hok.below hok.fit hok.keys hok.leaves
    hok.wf hok.decs hN
  have hcl := RTree.contour_lt t hok.below
  refine ⟨h₁, h₂, h₄, h₅, RTree.items_of_leaves ws nm t hok.leaves, ?_, ?_, ?_, ?_⟩
  · rw [h₃ hok.words, itemsWord_dual_contour]
  · intro x hx
    simp only [dualItems, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
    have hz' := hcl z hz
    refine ⟨hz', ?_⟩
    cases hb : z.2 <;> simp [Item.dual, Item.word, hb, WordNode.dualWord, hne z.1 hz']
  · rw [itemsWord_dual_contour, hstr]
  · intro hu
    have hct : t.contour = [] := by
      cases t with
      | equality cs => cases cs with
        | nil => rfl
        | cons _ _ => simp [RTree.isEmptyEquality] at hu
      | _ => simp [RTree.isEmptyEquality] at hu
    rw [hct] at hstr
    exact itemsString_eq_nil_sl hne hc₀' (by rw [← hstr]; rfl)

end SymPlGH.Paper.Section14Record
