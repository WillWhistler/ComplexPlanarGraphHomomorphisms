module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeAt

/-!
# The runs of the form of the merged content (Theorem 14.10, `The diagram`; proof of Lemma 14.23, the stored forms)

The merged content is written in five steps (`Record.mgContent`): the content of the face beyond rotated, the content
of the disk rotated, the two juxtaposed, the far side of `P` closed, the result rotated. Each step is a stage on the
forms (`Record.rotStage`, `Record.juxtStage`, `Record.closeStage`): it gives the face the form of the step, keeps the
nodes and maps of the forms below the expressions, and on the expansions of a later record `R` it passes the runs of
the old form to those of the new one, and the absence of shared leaves from the new node to the old one. So in every
such `R` the form of the merged content has the runs of its map against its node (`Record.formAtX_mgContent`), and the
codes of the markers of its map are the codes of the gathering map, which names a new node, followed by those of the
maps of the two old forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **The runs of a gathering map on two maps at `R`** (`Record.formRunsX_gather_at`, its premises at `R` fixed). -/
def Record.GatherRunsAt (R : Record) : Prop :=
  ∀ {g t a₁ a₂ b₁ b₂ : ℕ} {A B : List ℕ} {k : Fin P.R.signature.coupons},
    R.exprs[g]? = some (.fixedMap t A B) → R.exprs[g + 1]? = some (.mtensor a₁ a₂) →
    R.exprs[g + 2]? = some (.mcomp g (g + 1)) → a₁ < g → a₂ < g →
    Cat.fixed t (legWord R.program A) (legWord R.program B) = some k →
    Record.FormAtX Cat K R a₁ b₁ → Record.FormAtX Cat K R a₂ b₂ →
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R
      (.comp (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
        (Cat.flatW (legWord R.program B)))
        (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)))
      (.tensor (Record.nodeTagged Cat K R b₁) (Record.nodeTagged Cat K R b₂)) back fwd bBack bFwd NewM NewC

/-- **The codes of a gathering map** are codes of legs of its node, distinct. -/
theorem codesAt_wrapOcc_legTag (ws : WordProgram) (g : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) :
    (codesAt (Cat.wrapOcc ws (Cat.legTag ws g 0) k u v) 0).Nodup ∧
      ∀ x ∈ codesAt (Cat.wrapOcc ws (Cat.legTag ws g 0) k u v) 0, (legOfCode x).1 = g := by
  have e : codesAt (Cat.wrapOcc ws (Cat.legTag ws g 0) k u v) 0 =
      (List.range u.length).map (fun j => legCode g 0 (0 + j)) ++
        (List.range v.length).map (fun j => legCode g 0 (u.length + j)) := by
    simp only [PlusCatalogue.wrapOcc]
    rw [codesAt_comp, codesAt_readsAt, codesAt_comp, codesAt_occ, codesAt_readsAt, List.nil_append]
  rw [e]
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact List.Nodup.map (fun a b h => by have := (legCode_inj h).2.2; omega) List.nodup_range
  · exact List.Nodup.map (fun a b h => by have := (legCode_inj h).2.2; omega) List.nodup_range
  · intro a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hb
    have := (legCode_inj hab).2.2
    simp only [List.mem_range] at hj hj'
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx <;>
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      rw [legOfCode_legCode]

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

namespace Record

/-! ## The steps extend the record -/

theorem extends_rotBy (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) : s.Extends (s.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · rename_i p ws h
    obtain ⟨more, hm⟩ := pushAll_grow s.program (Record.dualPairs l)
    rw [h] at hm
    have h₀ : s.Extends { s with program := ws } := ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩
    unfold Record.rotFace
    split
    · exact h₀
    · exact h₀.trans_mg ⟨⟨[], by
        simp only [Record.setForm, Record.setContent, List.append_nil]
        exact (pushExprs_fields_m2r _ _).2.2.2.2.1⟩, ⟨_, by
        simp only [Record.setForm, Record.setContent]; exact Record.pushExprs_exprs _ _⟩⟩
  · exact extends_refl_mg s

theorem extends_mgJuxt (s : Record) (fB fD : ℕ) : s.Extends (s.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · exact ⟨⟨_, (pushExprs_fields_m2r _ _).2.2.2.2.1⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩
  · exact extends_refl_mg s

/-! ## A rotation stage -/

/-- **A rotation is a stage on the forms** (see the head of the file). -/
theorem rotStage (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : FormsBelow s) (l : List (ℕ × Bool)) :
    ∃ f', (s.rotBy ops fi l).formOfNode ((s.rotBy ops fi l).contentOf fi) = some f' ∧
      FormsBelow (s.rotBy ops fi l) ∧ (f'.node = fm.node ∨ s.exprs.length ≤ f'.node) ∧
      ∀ R : Record, (s.rotBy ops fi l).Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
      (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node)) ∧
      (Record.FormAtX Cat K R fm.map fm.node → Record.TgtNodesAt K R fm.node →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
        Record.FormAtX Cat K R f'.map f'.node ∧ Record.TgtNodesAt K R f'.node ∧
          codesAt (Record.nodeTagged Cat K R f'.map) 0 = codesAt (Record.nodeTagged Cat K R fm.map) 0) := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [rotBy_nil]
    exact ⟨fm, hfo, hB, .inl rfl, fun _ _ _ _ => ⟨id, fun X hT _ => ⟨X, hT, rfl⟩⟩⟩
  obtain ⟨p, ws, -, he, hfo', hB'⟩ := formOfNode_rotBy_self ops s hfi hfo hB hl
  have hm : fm ∈ s.forms := List.mem_of_find?_eq_some hfo
  obtain ⟨hn, hmp⟩ := hB fm hm
  set s₀ : Record := { s with program := ws } with hs₀
  set k := (itemsString s.program l).length
  refine ⟨_, hfo', hB', .inr (by show s.exprs.length ≤ s.exprs.length + 4; omega), fun R hR hE RA => ?_⟩
  have hx : ∀ i (e : ENode), (rotateNodes ops s₀ fm p k)[i]? = some e → R.exprs[s₀.exprs.length + i]? = some e := by
    intro i e h
    refine Record.Extends.getElem?_mg hR ?_
    rw [he]
    show (s.exprs ++ _)[s.exprs.length + i]? = some e
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
  have h4 : R.exprs[s.exprs.length + 4]? = some (.rotate fm.node k) := hx 4 _ rfl
  refine ⟨fun hsh => ?_, fun X hT hsh => ?_⟩
  · exact Record.noShOcc_of_rotate hE h4 (by omega) hsh
  · obtain ⟨X', hc, hT', -⟩ := Record.formAtX_rotNodes ops hE RA hx hmp hn X hT hsh
    exact ⟨X', hT', hc⟩

/-! ## The juxtaposition stage -/

/-- **The juxtaposition is a stage on the forms**: the form of the face beyond becomes the form of the juxtaposition
of the two forms. -/
theorem juxtStage (s : Record) {fB fD : ℕ} {f₁ f₂ : BVForm} (hfB : fB < s.faces.length)
    (h₁ : s.formOfNode (s.contentOf fB) = some f₁) (h₂ : s.formOfNode (s.contentOf fD) = some f₂)
    (hne : f₁.node ≠ f₂.node) (hB : FormsBelow s) :
    ∃ f', (s.mgJuxt ops fB fD).formOfNode ((s.mgJuxt ops fB fD).contentOf fB) = some f' ∧
      FormsBelow (s.mgJuxt ops fB fD) ∧ s.exprs.length ≤ f'.node ∧
      ∀ R : Record, (s.mgJuxt ops fB fD).Extends R → Record.ExpOK Cat K R → Record.GatherRunsAt Cat K R →
      (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₁.node) ∧
          Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₂.node)) ∧
      (Record.FormAtX Cat K R f₁.map f₁.node → Record.FormAtX Cat K R f₂.map f₂.node →
        Record.TgtNodesAt K R f₁.node → Record.TgtNodesAt K R f₂.node →
        Record.FormAtX Cat K R f'.map f'.node ∧ Record.TgtNodesAt K R f'.node ∧
          ∃ W, codesAt (Record.nodeTagged Cat K R f'.map) 0 =
            W ++ (codesAt (Record.nodeTagged Cat K R f₁.map) 0 ++ codesAt (Record.nodeTagged Cat K R f₂.map) 0) ∧
            W.Nodup ∧ ∀ x ∈ W, (legOfCode x).1 = s.exprs.length) := by
  obtain ⟨hfo', hB'⟩ := formOfNode_mgJuxt_self ops s hfB h₁ h₂ hne hB
  obtain ⟨hn₁, hm₁⟩ := hB f₁ (List.mem_of_find?_eq_some h₁)
  obtain ⟨hn₂, hm₂⟩ := hB f₂ (List.mem_of_find?_eq_some h₂)
  refine ⟨_, hfo', hB', by simp, fun R hR hE GA => ?_⟩
  have hR' := hR
  rw [mgJuxt_eq ops s h₁ h₂] at hR'
  set g := s.exprs.length
  have hget : ∀ i (e : ENode), (ENode.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
        ((List.range (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))
        ((List.range (optWires f₁.right f₁.left ++ optWires f₂.right f₂.left).length).map
          (s.program.length + (optWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·)) ::
        juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))[i]? =
        some e → R.exprs[g + i]? = some e := by
    intro i e h
    refine Record.Extends.getElem?_mg hR' ?_
    show (s.exprs ++ _)[g + i]? = some e
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
  have e0 := hget 0 _ rfl
  rw [Nat.add_zero] at e0
  have e1 := hget 1 _ rfl
  have e2 := hget 2 _ rfl
  have e3 := hget 3 _ rfl
  have e4 := hget 4 _ rfl
  refine ⟨fun hsh => ?_, fun X₁ X₂ hT₁ hT₂ => ?_⟩
  · exact Record.noShOcc_of_juxt hE e4 (by omega) (by omega) hsh
  · -- the coupon of the gathering map
    obtain ⟨hg0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
    obtain ⟨s0, t0, hl0, -⟩ := hE.typed g hg0
    have hp0 := hE.plusAt hl0
    rw [plusAt_eq Cat _ K R _ hg0, hej0] at hp0
    simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hp0
    obtain ⟨k, hk, -⟩ := hp0
    have Y := GA e0 e1 e2 (by omega) (by omega) hk X₁ X₂
    obtain ⟨X', hc, hT'⟩ := Record.formAtX_juxtNodes hE e0 e1 e2 e3 e4 (by omega) (by omega) (by omega)
      (by omega) hk Y X₁ X₂ hT₁ hT₂
    obtain ⟨hW, hWg⟩ := codesAt_wrapOcc_legTag (Cat := Cat) R.program g k (Cat.flatW (legWord R.program _))
      (Cat.flatW (legWord R.program _))
    exact ⟨X', hT', _, hc, hW, hWg⟩

/-! ## A closing stage -/

/-- **A closing is a stage on the forms.** -/
theorem closeStage (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : FormsBelow s) (pos p : ℕ) (inv : Bool) :
    ∃ f', (s.mgClose fi pos p inv).formOfNode ((s.mgClose fi pos p inv).contentOf fi) = some f' ∧
      FormsBelow (s.mgClose fi pos p inv) ∧ s.exprs.length ≤ f'.node ∧
      ∀ R : Record, (s.mgClose fi pos p inv).Extends R → Record.ExpOK Cat K R →
      (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node)) ∧
      (Record.FormAtX Cat K R fm.map fm.node → Record.TgtNodesAt K R fm.node →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
        Record.FormAtX Cat K R f'.map f'.node ∧ Record.TgtNodesAt K R f'.node ∧
          codesAt (Record.nodeTagged Cat K R f'.map) 0 = codesAt (Record.nodeTagged Cat K R fm.map) 0) := by
  obtain ⟨hfo', hB'⟩ := formOfNode_mgClose_self s hfi hfo hB pos p inv
  obtain ⟨hn, hmp⟩ := hB fm (List.mem_of_find?_eq_some hfo)
  refine ⟨_, hfo', hB', by show s.exprs.length ≤ s.exprs.length + 1; omega, fun R hR hE => ?_⟩
  have hR' := hR
  rw [mgClose_unfold s hfo pos p inv] at hR'
  have hget : ∀ i (e : ENode), [ENode.close fm.map pos (if inv then s.program.length else p),
      ENode.close fm.node pos (if inv then s.program.length else p)][i]? = some e →
      R.exprs[s.exprs.length + i]? = some e := by
    intro i e h
    refine Record.Extends.getElem?_mg hR' ?_
    show (s.exprs ++ _)[s.exprs.length + i]? = some e
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
  have e0 := hget 0 _ rfl
  rw [Nat.add_zero] at e0
  have e1 := hget 1 _ rfl
  refine ⟨fun hsh => ?_, fun X hT hsh => ?_⟩
  · exact Record.noShOcc_of_close hE e1 (by omega) hsh
  · obtain ⟨X', hc, hT', -⟩ := Record.formAtX_closeNodes hE e0 e1 (by omega) (by omega) X hT hsh
    exact ⟨X', hT', hc⟩

/-! ## The five steps -/

/-- **The form of the merged content and its runs** (see the head of the file): the form found for the merged
content, and in every record `R` extending the record after the merged content is written, whose nodes have their
expansions and with the runs through rotations and gathering maps, the runs of its map against its node, from those
of the forms of the two contents, when no shared leaf occurs in the merged content. -/
theorem formAtX_mgContent {r : Record} {i : ℕ} {vis : Bool} (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hsh : MergeContentShape r i vis) {fmB fmD : BVForm}
    (hfoB : r.formOfNode (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some fmB)
    (hfoD : r.formOfNode (r.contentOf (r.faceIdx i)) = some fmD) :
    ∃ fm, (r.mgContent i vis ops).formOfNode ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        some fm ∧
      ∀ R : Record, (r.mgContent i vis ops).Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
        Record.GatherRunsAt Cat K R →
        Record.FormAtX Cat K R fmB.map fmB.node → Record.FormAtX Cat K R fmD.map fmD.node →
        Record.TgtNodesAt K R fmB.node → Record.TgtNodesAt K R fmD.node →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node) →
        Record.FormAtX Cat K R fm.map fm.node ∧
          ∃ W, codesAt (Record.nodeTagged Cat K R fm.map) 0 =
            W ++ (codesAt (Record.nodeTagged Cat K R fmB.map) 0 ++ codesAt (Record.nodeTagged Cat K R fmD.map) 0) ∧
            W.Nodup ∧ ∀ x ∈ W, r.exprs.length ≤ (legOfCode x).1 := by
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  set l₁ := (r.mgU i ++ r.mgS i vis).map r.itemPair with hl₁
  set l₂ := (r.mgDiskPre i vis).map r.itemPair with hl₂
  set l₃ := (r.mgV i vis).map r.itemPair with hl₃
  set pos := (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length with hpos
  have hBD : fB ≠ fD := hsh.fB_ne
  have hBr : FormsBelow r := fun h hh => by
    have := ((formsSound_iff K Kt r).mp hF).1 h hh; exact ⟨this.1, this.2.1⟩
  obtain ⟨-, hnB⟩ := hasForm_of_formOfNode hfoB
  obtain ⟨-, hnD⟩ := hasForm_of_formOfNode hfoD
  have hcBlt : fmB.node < r.exprs.length := (hBr fmB (List.mem_of_find?_eq_some hfoB)).1
  have hcDlt : fmD.node < r.exprs.length := (hBr fmD (List.mem_of_find?_eq_some hfoD)).1
  have hcont : ∀ j (hj : j < r.faces.length), r.contentOf j = (r.faces[j]'hj).2.2 := fun j hj => by
    simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hj]
  have hcBD : r.contentOf fB ≠ r.contentOf fD := by
    intro h
    apply hBD
    have hnd := hS.contentsFree.1
    rw [hcont fB hsh.fB_lt, hcont fD hsh.fD_lt] at h
    have h' : (r.faces.map fun f => f.2.2)[fB]'(by simpa using hsh.fB_lt) =
        (r.faces.map fun f => f.2.2)[fD]'(by simpa using hsh.fD_lt) := by simpa using h
    exact (List.Nodup.getElem_inj_iff hnd).mp h'
  -- step 1: the content beyond rotated
  obtain ⟨f₁, hf₁, hB₁, hn₁, H₁⟩ := rotStage ops r hsh.fB_lt hfoB hBr l₁
  set r₁ := r.rotBy ops fB l₁ with hr₁
  obtain ⟨c₁x, o₁⟩ := rotBy_out ops r hsh.fB_lt hfoB (by rw [← hnB]; exact hcBlt) l₁
  obtain ⟨-, hD₁⟩ := formOfNode_rotBy_other ops r hfoB l₁ (Ne.symm hBD) (by rw [hnB]; exact hcBD.symm)
    (by rw [← hnD]; exact hcDlt)
  have hfoD₁ : r₁.formOfNode (r₁.contentOf fD) = some fmD := by rw [hD₁]; exact hfoD
  -- step 2: the disk rotated
  obtain ⟨f₂, hf₂, hB₂, hn₂, H₂⟩ := rotStage ops r₁ (by rw [o₁.facesLen]; exact hsh.fD_lt) hfoD₁ hB₁ l₂
  set r₂ := r₁.rotBy ops fD l₂ with hr₂
  have hc₁ : r₁.contentOf fB = f₁.node := (hasForm_of_formOfNode hf₁).2.symm
  have hf₁lt : f₁.node < r₁.exprs.length := (hB₁ f₁ (List.mem_of_find?_eq_some hf₁)).1
  have hne₁D : r₁.contentOf fB ≠ fmD.node := by
    rw [hc₁]
    rcases hn₁ with h | h
    · rw [h, hnB, hnD]; exact hcBD
    · rw [hnD]; have := hnD ▸ hcDlt; omega
  obtain ⟨-, hB₂f⟩ := formOfNode_rotBy_other ops r₁ hfoD₁ l₂ hBD hne₁D (by rw [hc₁]; exact hf₁lt)
  have hfoB₂ : r₂.formOfNode (r₂.contentOf fB) = some f₁ := by rw [hB₂f]; exact hf₁
  obtain ⟨c₂x, o₂⟩ := rotBy_out ops r₁ (by rw [o₁.facesLen]; exact hsh.fD_lt) hfoD₁
    (by rw [← (hasForm_of_formOfNode hfoD₁).2]; exact lt_of_lt_of_le hcDlt o₁.ext.length_le) l₂
  have hfl₂ : r₂.faces.length = r.faces.length := by rw [o₂.facesLen, o₁.facesLen]
  -- step 3: the juxtaposition
  have hne₁₂ : f₁.node ≠ f₂.node := by
    rcases hn₂ with h | h
    · rw [h]; rw [hc₁] at hne₁D; exact hne₁D
    · omega
  obtain ⟨J, hJ, hB₃, hnJ, H₃⟩ := juxtStage ops r₂ (by rw [hfl₂]; exact hsh.fB_lt) hfoB₂ hf₂ hne₁₂ hB₂
  set r₃ := r₂.mgJuxt ops fB fD with hr₃
  have hfl₃ : r₃.faces.length = r.faces.length := by
    rw [hr₃, mgJuxt_eq ops r₂ hfoB₂ hf₂]; simp only [List.length_modify]; exact hfl₂
  -- step 4: the far side closed
  have hSlen : (r.mgS i vis).length ≤ 1 := by unfold Record.mgS; split <;> simp
  have hunf : r.mgContent i vis ops = (match r.mgS i vis with
      | [it] => r₃.mgClose fB pos it.node (r.itemInv it)
      | _ => r₃).rotBy ops fB l₃ := rfl
  obtain ⟨r₄, hr₄, f₄, hf₄, hB₄, hfl₄, hext₄, H₄⟩ : ∃ r₄ : Record, r.mgContent i vis ops = r₄.rotBy ops fB l₃ ∧
      ∃ f₄, r₄.formOfNode (r₄.contentOf fB) = some f₄ ∧ FormsBelow r₄ ∧ r₄.faces.length = r.faces.length ∧
        r₃.Extends r₄ ∧ ∀ R : Record, r₄.Extends R → Record.ExpOK Cat K R →
        (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₄.node) →
          Record.NoShOcc Cat K R (Record.nodeTagged Cat K R J.node)) ∧
        (Record.FormAtX Cat K R J.map J.node → Record.TgtNodesAt K R J.node →
          Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₄.node) →
          Record.FormAtX Cat K R f₄.map f₄.node ∧ Record.TgtNodesAt K R f₄.node ∧
            codesAt (Record.nodeTagged Cat K R f₄.map) 0 = codesAt (Record.nodeTagged Cat K R J.map) 0) := by
    obtain hS0 | ⟨it, hS1⟩ : r.mgS i vis = [] ∨ ∃ it, r.mgS i vis = [it] := by
      rcases h : r.mgS i vis with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl⟩
      · rw [h] at hSlen; simp at hSlen
    · exact ⟨r₃, by rw [hunf, hS0], J, hJ, hB₃, hfl₃, extends_refl_mg _,
        fun R _ _ => ⟨id, fun X hT _ => ⟨X, hT, rfl⟩⟩⟩
    · obtain ⟨C, hC, hBC, -, HC⟩ := closeStage r₃ (by rw [hfl₃]; exact hsh.fB_lt) hJ hB₃ pos it.node (r.itemInv it)
      have hlt₃ : r₃.contentOf fB < r₃.exprs.length := by
        rw [← (hasForm_of_formOfNode hJ).2]; exact (hB₃ J (List.mem_of_find?_eq_some hJ)).1
      obtain ⟨c₄x, o₄⟩ := mgClose_out r₃ (by rw [hfl₃]; exact hsh.fB_lt) hJ hlt₃ pos it.node (r.itemInv it)
      exact ⟨_, by rw [hunf, hS1], C, hC, hBC, by rw [o₄.facesLen, hfl₃], mgClose_extends _ _ _ _ _, HC⟩
  -- step 5: the rest rotated
  obtain ⟨f₅, hf₅, -, -, H₅⟩ := rotStage ops r₄ (by rw [hfl₄]; exact hsh.fB_lt) hf₄ hB₄ l₃
  refine ⟨f₅, by rw [hr₄]; exact hf₅, fun R hR hE RA GA XB XD TB TD hsh₅ => ?_⟩
  rw [hr₄] at hR
  have hR₄ : r₄.Extends R := (extends_rotBy ops r₄ fB l₃).trans_mg hR
  have hR₃ : r₃.Extends R := hext₄.trans_mg hR₄
  have hR₂ : r₂.Extends R := (extends_mgJuxt ops r₂ fB fD).trans_mg hR₃
  have hR₁ : r₁.Extends R := (extends_rotBy ops r₁ fD l₂).trans_mg hR₂
  obtain ⟨b₅, g₅⟩ := H₅ R hR hE RA
  obtain ⟨b₄, g₄⟩ := H₄ R hR₄ hE
  obtain ⟨b₃, g₃⟩ := H₃ R hR₃ hE GA
  obtain ⟨-, g₂⟩ := H₂ R hR₂ hE RA
  obtain ⟨-, g₁⟩ := H₁ R hR₁ hE RA
  -- no shared leaf in the earlier nodes
  have s₄ := b₅ hsh₅
  have s₃ := b₄ s₄
  obtain ⟨s₁, s₂⟩ := b₃ s₃
  -- the runs, step by step
  obtain ⟨X₁, T₁, c₁⟩ := g₁ XB TB s₁
  obtain ⟨X₂, T₂, c₂⟩ := g₂ XD TD s₂
  obtain ⟨X₃, T₃, W, c₃, hW, hWg⟩ := g₃ X₁ X₂ T₁ T₂
  obtain ⟨X₄, T₄, c₄⟩ := g₄ X₃ T₃ s₄
  obtain ⟨X₅, -, c₅⟩ := g₅ X₄ T₄ hsh₅
  have hle : r.exprs.length ≤ r₂.exprs.length := (o₁.ext.trans_mg o₂.ext).length_le
  refine ⟨X₅, W, by rw [c₅, c₄, c₃, c₁, c₂], hW, fun x hx => by rw [hWg x hx]; exact hle⟩

end Record

end SymPlGH.Paper.Section14Record
