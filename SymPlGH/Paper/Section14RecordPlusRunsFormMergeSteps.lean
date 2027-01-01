module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeNodes
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# The records of the five steps of the merged content, with their forms

Each step of `Record.mgContent` written out as a record (`Record.rotBy_eq`, `Record.mgJuxt_eq`, `Record.mgClose_unfold`):
its program and expressions extended, the content of the face replaced and the forms of the step, the form of the
content replaced by the form of the step and, at the juxtaposition, the form of the disk dropped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation step written out** (`Record.rotBy`), for a nonempty list of items. -/
theorem rotBy_eq (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    {l : List (ℕ × Bool)} (hl : l ≠ []) :
    ∃ p ws, pushAll s.program (Record.dualPairs l) = (some p, ws) ∧ s.rotBy ops fi l =
      ({ s with
        program := ws
        exprs := s.exprs ++ rotateNodes ops { s with program := ws } fm p (itemsString s.program l).length
        faces := s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4))
        forms := s.forms.map (fun h => if h.node = fm.node then rotateForm ops { s with program := ws } fm p else h) } :
          Record) := by
  obtain ⟨x, xs, hx⟩ : ∃ x xs, Record.dualPairs l = x :: xs := by
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact List.exists_cons_of_ne_nil (by simp [Record.dualPairs])
  obtain ⟨p, ws, hpa⟩ : ∃ p ws, pushAll s.program (Record.dualPairs l) = (some p, ws) :=
    ⟨_, _, by rw [hx]; rfl⟩
  refine ⟨p, ws, hpa, ?_⟩
  set s₀ : Record := { s with program := ws } with hs₀
  have hfo₀ : s₀.formOfNode (s₀.contentOf fi) = some fm := hfo
  have e : s.rotBy ops fi l = ((s₀.pushExprs (rotateNodes ops s₀ fm p (itemsString s.program l).length)).setContent
      fi (s.exprs.length + 4)).setForm fm.node (rotateForm ops s₀ fm p) := by
    unfold Record.rotBy; rw [hpa]; simp only
    unfold Record.rotFace; rw [hfo₀]
  rw [e]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := pushExprs_fields_m2r s₀ (rotateNodes ops s₀ fm p (itemsString s.program l).length)
  simp only [Record.setForm, Record.setContent, Record.pushExprs_exprs, h₄]
  cases s; rfl

/-- **The juxtaposition step written out** (`Record.mgJuxt`), when the two contents have forms. -/
theorem mgJuxt_eq (s : Record) {fB fD : ℕ} {f₁ f₂ : BVForm} (h₁ : s.formOfNode (s.contentOf fB) = some f₁)
    (h₂ : s.formOfNode (s.contentOf fD) = some f₂) :
    s.mgJuxt ops fB fD =
      ({ s with
        program := s.program ++ mgWireNodes K (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left) ++ (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left))
        exprs := s.exprs ++ ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
          ((List.range (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))
          ((List.range (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left).length).map
            (s.program.length + (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
              (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·))] ++
          juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))
        faces := s.faces.modify fB fun f => (f.1, f.2.1, s.exprs.length + 4)
        forms := (s.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
          if h.node = f₁.node then ⟨s.exprs.length + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
            ops.gatherL f₁.right f₁.left f₂.right f₂.left, s.exprs.length + 3⟩ else h } : Record) := by
  unfold Record.mgJuxt
  rw [h₁, h₂]
  simp only
  set s₁ : Record := { s with program := s.program ++ mgWireNodes K (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left) ++ (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left)) }
  generalize hes : ([ENode.fixedMap _ _ _] ++ juxtNodes _ f₁ f₂ _ _) = es
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := pushExprs_fields_m2r s₁ es
  have hex : (s₁.pushExprs es).exprs = s.exprs ++ es := Record.pushExprs_exprs s₁ es
  have hfo : (s₁.pushExprs es).forms = s.forms := pushExprs_forms_mg s₁ es
  rw [hex, hfo, h₄']
  generalize s₁.pushExprs es = t at h₁' h₂' h₃' h₅' h₆' hex hfo
  cases t; cases s
  simp_all [s₁]

/-- **The closing step written out** (`Record.mgClose`), when the content has a form. -/
theorem mgClose_unfold (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (pos p : ℕ) (inv : Bool) :
    s.mgClose fi pos p inv =
      ({ s with
        program := s.program ++ (if inv then [.dual p] else [])
        exprs := s.exprs ++ [.close fm.map pos (if inv then s.program.length else p),
          .close fm.node pos (if inv then s.program.length else p)]
        faces := s.faces.modify fi fun f => (f.1, f.2.1, s.exprs.length + 1)
        forms := s.forms.map fun h => if h.node = fm.node then ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
          else h } : Record) := by
  set more : WordProgram := if inv then [.dual p] else [] with hmore
  set p₀ := if inv then s.program.length else p with hp₀
  set s₀ : Record := { s with program := s.program ++ more } with hs₀
  have hr₀ : (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) = s₀ := by
    cases inv <;> simp [hs₀, hmore]
  have hfo₀ : s₀.formOfNode (s₀.contentOf fi) = some fm := hfo
  have e : s.mgClose fi pos p inv = ((s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
    unfold Record.mgClose
    simp only
    rw [hr₀, hfo₀]
  rw [e]
  have hex : (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).exprs =
      s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := Record.pushExprs_exprs s₀ _
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := pushExprs_fields_m2r s₀ [.close fm.map pos p₀, .close fm.node pos p₀]
  have hfo' : (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).forms = s.forms :=
    pushExprs_forms_mg s₀ _
  simp only [Record.setForm, Record.setContent]
  rw [hex, hfo', h₄]
  generalize s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀] = t at h₁ h₂ h₃ h₅ h₆ hex hfo'
  cases t; cases s
  simp_all

end Record

/-! ## The runs of the forms on the expansions of a later record -/

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The runs of a stored form on the expansions of a record** (without the codes). -/
def Record.FormX (R : Record) (fm : BVForm) : Prop :=
  ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R (Record.nodeTagged Cat K R fm.map)
    (Record.nodeTagged Cat K R fm.node) back fwd bBack bFwd NewM NewC

variable {Cat K} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The juxtaposition step on the expansions of a later record** `R`: the runs of the two forms give the runs of
the form of the juxtaposition, given those of `G ; (m₁ ⊗ m₂)` against `c₁ ⊗ c₂` (`formRunsX_juxt`). -/
theorem Record.formX_mgJuxt (s : Record) {fB fD : ℕ} {f₁ f₂ : BVForm}
    (h₁ : s.formOfNode (s.contentOf fB) = some f₁) (h₂ : s.formOfNode (s.contentOf fD) = some f₂) {R : Record}
    (hR : (s.mgJuxt ops fB fD).Extends R)
    (hlt₁ : f₁.map < s.exprs.length ∧ f₁.node < s.exprs.length) (hlt₂ : f₂.map < s.exprs.length ∧ f₂.node < s.exprs.length)
    (hsome : ∀ j < s.exprs.length, Record.plusAt Cat (Cat.legTag R.program) K R j = some (Record.nodeTagged Cat K R j))
    {k : Fin P.R.signature.coupons}
    (hk : Cat.fixed (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      (legWord R.program ((List.range (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·)))
      (legWord R.program ((List.range (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left).length).map
            (s.program.length + (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
              (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·))) = some k)
    (hjuxt : ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R
        (.comp (Cat.wrapOcc R.program (Cat.legTag R.program s.exprs.length 0) k
          (Cat.flatW (legWord R.program ((List.range (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))))
          (Cat.flatW (legWord R.program ((List.range (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left).length).map
            (s.program.length + (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
              (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·)))))
          (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map)))
        (.tensor (Record.nodeTagged Cat K R f₁.node) (Record.nodeTagged Cat K R f₂.node)) back fwd bBack bFwd NewM NewC) :
    Record.FormX Cat K R ⟨s.exprs.length + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
      ops.gatherL f₁.right f₁.left f₂.right f₂.left, s.exprs.length + 3⟩ := by
  rw [Record.mgJuxt_eq ops s h₁ h₂] at hR
  have hget : ∀ i (e : ENode), (ENode.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
        ((List.range (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))
        ((List.range (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left).length).map
          (s.program.length + (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·)) ::
        juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))[i]? =
        some e → R.exprs[s.exprs.length + i]? = some e := by
    intro i e h
    refine Record.Extends.getElem?_mg hR ?_
    show (s.exprs ++ _)[s.exprs.length + i]? = some e
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
  exact formRunsX_juxt_at (hget 0 _ rfl) (hget 1 _ rfl) (hget 2 _ rfl) (hget 3 _ rfl) (hget 4 _ rfl)
    hlt₁.1 hlt₂.1 hlt₁.2 hlt₂.2 hsome hk hjuxt

/-- **The closing step on the expansions of a later record** `R`: the map and the node of the form close against
the same node at the same letter of their common target items. -/
theorem Record.formX_mgClose (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (pos p : ℕ) (inv : Bool) {R : Record} (hR : (s.mgClose fi pos p inv).Extends R)
    (hlt : fm.map < s.exprs.length ∧ fm.node < s.exprs.length) {sa sc ta : List Item}
    (hlm : R.exprLegs K fm.map = some (sa, ta)) (hlc : R.exprLegs K fm.node = some (sc, ta))
    {c₁ c₂ d₁ d₂ : List Item} (hs₁ : splitItems R.program pos ta = some (c₁, c₂))
    (hs₂ : splitItems R.program (2 * (R.program.word (if inv then s.program.length else p)).length) c₂ = some (d₁, d₂))
    (hxm : Record.plusAt Cat (Cat.legTag R.program) K R fm.map = some (Record.nodeTagged Cat K R fm.map))
    (hxc : Record.plusAt Cat (Cat.legTag R.program) K R fm.node = some (Record.nodeTagged Cat K R fm.node))
    (hQsh : ∀ q, Record.SharedLeaf K R q → ∀ p' x, ¬ OccLetter (Cat.plusProgram R.program)
      (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program (if inv then s.program.length else p), true)
        (Cat.ports R.program d₂)) (Cat.flatAddr R.program q) p' x)
    (hX : Record.FormX Cat K R fm) :
    Record.FormX Cat K R ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
  rw [Record.mgClose_unfold s hfo pos p inv] at hR
  have hget : ∀ i (e : ENode), [ENode.close fm.map pos (if inv then s.program.length else p),
      ENode.close fm.node pos (if inv then s.program.length else p)][i]? = some e →
      R.exprs[s.exprs.length + i]? = some e := by
    intro i e h
    refine Record.Extends.getElem?_mg hR ?_
    show (s.exprs ++ _)[s.exprs.length + i]? = some e
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
  obtain ⟨b, f, bb, bf, nm, nc, X⟩ := hX
  exact formRunsX_close_at (hget 0 _ rfl) (hget 1 _ rfl) (show fm.map < s.exprs.length + 0 by omega)
    (show fm.node < s.exprs.length + 1 by omega) hlm hlc hs₁ hs₂ hxm hxc X hQsh

omit ops in
/-- **The expansion of a fixed map is a gathering map**: its coupon has the legs of its two words. -/
theorem gatherShape_fixed (ws : WordProgram) (i t : ℕ) (A B : List ℕ) {k : Fin P.R.signature.coupons}
    (hk : Cat.fixed t (legWord ws A) (legWord ws B) = some k) :
    GatherShape (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k (Cat.flatW (legWord ws A))
      (Cat.flatW (legWord ws B))) (Cat.flatW (legWord ws A)).length (Cat.flatW (legWord ws B)).length
      (fun j => (Cat.flatW (legWord ws A)).length + 2 + j) (fun j => legCode i 0 ((Cat.flatW (legWord ws A)).length + j)) := by
  obtain ⟨hin, hout⟩ := Cat.fixed_words t _ _ k hk
  have hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
    simp [portWordAt, Cat.word_emptyAddr ws]
  have hw : ∀ w : Word, ∀ a ∈ Cat.flatW w, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
    intro w a ha
    have hal : a ∈ Cat.letters := by
      simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
      obtain ⟨b, -, hb⟩ := ha
      exact Cat.wl_listed b a hb
    simp [portWordAt, Cat.word_leafAddr ws a hal, WordNode.dualWord]
  have hin' : (P.R.signature.input k).length = (Cat.flatW (legWord ws A)).length := by
    simp [hin, PlusCatalogue.flatW]
  have hout' : (P.R.signature.output k).length = (Cat.flatW (legWord ws B)).length := by
    simp [hout, PlusCatalogue.flatW]
  exact gatherShape_wrapOcc i hE (hw _) (hw _) k hin' hout'

omit ops in
/-- **The expansion of a fixed map has no occurrence of a node of the program** with a nonempty word. -/
theorem fixedMap_noOcc (ws : WordProgram) (i : ℕ) {k : Fin P.R.signature.coupons} (A B : List ℕ) {q : ℕ}
    (hq : q < ws.length) (hpos : 0 < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length) (β : OccBlock) :
    ¬ OccAt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k (Cat.flatW (legWord ws A))
      (Cat.flatW (legWord ws B))) (Cat.flatAddr ws q) β := by
  have hl : ∀ w : Word, ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
    intro w a ha
    simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
    obtain ⟨b, -, hb⟩ := ha
    exact Cat.wl_listed b a hb
  exact wrapOcc_noOcc hpos (Cat.flatAddr_lt ws q hq) i 0 k _ _ (hl _) (hl _) β

omit ops in
theorem fixedMap_noOccLetter (ws : WordProgram) (i : ℕ) {k : Fin P.R.signature.coupons} (A B : List ℕ) {q : ℕ}
    (hq : q < ws.length) (hpos : 0 < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length) (p : ℕ) (x : ℕ × ℕ) :
    ¬ OccLetter (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k (Cat.flatW (legWord ws A))
      (Cat.flatW (legWord ws B))) (Cat.flatAddr ws q) p x := by
  intro h
  obtain ⟨-, β, hβ, -⟩ := (occLetter_iff _ _ _ p x).mp h
  exact fixedMap_noOcc ws i A B hq hpos β hβ

end SymPlGH.Paper.Section14Record
