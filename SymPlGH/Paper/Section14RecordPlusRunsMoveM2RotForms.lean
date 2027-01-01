module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotFormsLift
public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordRotSidesContraction

/-!
# The runs of the stored forms go over to the view of the rotated record (Lemma 14.8, Lemma 14.23)

When the content of the white face around `z` is rotated (`m2Wrap`), the stored forms of the view of the rotated
record are those of the record with the grown program, the form of the white content replaced by the rotated form
(`m2Rot_formShape`). The runs of the other forms pass to the view (`Record.RotFormShape.formRuns_old`). The runs of
the rotated form come from those of the old form: they pass to the view, then through the rotation of the map and of
the node (`Record.rotRunsAt_holds`), whose map keeps the codes of the old map (`Record.RotFormShape.formRuns_new`). The
target items of the old map are nodes of the program since the expressions have the shape for their targets
(`Record.mapTgtNodes_of`). So the runs of the stored forms go over to the view (`m2RotForms_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The runs of the stored forms go over to the view of the rotated record** (Lemma 14.8 with Lemma 14.23). -/
theorem m2RotForms_holds (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hrc : Cat.RotCovered K ops) (hls : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    M2RotForms Cat Kt K letters decs PM ops := by
  intro hrot _ hdim PL MC hbank Dt _ _ st r nm d facts _ hCat hNew hK hTS hrs hw hP' hRV
  have hI : RunInv K r := facts.2.2.2.1
  have hFS : r.FormsSound K Kt := facts.2.2.2.2.1
  have hon := facts.2.2.2.2.2.1
  obtain ⟨fm, p, Sh, hTV, hCV, hlsr, honV, hneV⟩ :=
    m2Rot_formShape Cat ops hrot hI hFS hK hdim PL MC hbank hon hw hCat hWL hOW hP'.covered
  set s := r.m2RotGrow d with hsdef
  set V := r.m2RotView ops d with hVdef
  set fi := r.m2WhiteIdx d
  set n := s.exprs.length with hn
  set k := (s.program.word p).length with hk
  have hlt : ∀ h ∈ s.forms, h.node < n ∧ h.map < n := fun h hh => form_lt hI.toCore hh
  have hclt : ∀ f < s.faces.length, Record.faceContent s f < n := by
    intro f hf
    rw [faceContent_eq_getElem hf]
    obtain ⟨tgt, ht⟩ := hI.toCore.contentLegs _ (List.getElem_mem hf)
    have h := lt_of_exprLegs_some ht
    exact h
  have hcf : (s.faces.map fun f => f.2.2).Nodup := hI.contentsFree.1
  intro g hg f hf hcfg
  rw [Sh.forms] at hg
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
  by_cases hnode : h.node = fm.node
  · -- the rotated form
    simp only [hnode, ite_true]
    have H₀ := hP'.forms fm Sh.mem fi Sh.hfi Sh.contentW
    obtain ⟨hc0, hm0⟩ := hlt fm Sh.mem
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, HE⟩ := H₀
    have hB' : Backward V.program := by rw [Sh.prog]; exact Sh.grow.backward
    have hE' : ∀ e ∈ s.exprs, e.NodesBelow V.program.length := by rw [Sh.prog]; exact Sh.grow.exprsBelow
    have X₀ := formRunsX_lift_lt htr hCat hNew hK Sh.grow hP'.covered Sh.ext hB' hE' Sh.shared hm0 hc0
      (formRunsX_of_formRunsE HE)
    -- the five nodes of the rotation
    have hget : ∀ j < 5, V.exprs[n + j]? = (rotateNodes ops s fm p k)[j]? := by
      intro j _
      rw [Sh.exprs, List.getElem?_append_right (by omega)]
      congr 1; omega
    have e0 : V.exprs[n]? = some (rotSideNode ops true (s.program.word p) p fm.right) := by
      have := hget 0 (by omega); simpa [rotateNodes] using this
    have e1 : V.exprs[n + 1]? = some (rotSideNode ops false (s.program.word p) p fm.left) := by
      have := hget 1 (by omega); simpa [rotateNodes] using this
    have e2 : V.exprs[n + 2]? = some (.rotMap n (n + 1) fm.map k) := by
      have := hget 2 (by omega); simpa [rotateNodes] using this
    have e3 : V.exprs[n + 3]? = some (.scalar (ops.rotConst fm.right fm.left (s.program.word p)) (n + 2)) := by
      have := hget 3 (by omega); simpa [rotateNodes] using this
    have e4 : V.exprs[n + 4]? = some (.rotate fm.node k) := by
      have := hget 4 (by omega); simpa [rotateNodes] using this
    -- the target items of the old map are nodes
    obtain ⟨-, ⟨more, hmore⟩, -, -⟩ := m2RotDual_spec hI.backward (m2RotItems_ne hw) (m2RotItems_below hI)
    have hTN := Record.mapTgtNodes_of hI hTS
    have hok : ∀ S T, V.exprLegs K fm.map = some (S, T) → ∀ it ∈ T, itemIsNode V.program it = true := by
      intro S T hl it hit
      rw [Sh.legsV _ hm0, hlsr _ hm0] at hl
      have h1 := hTN fm ⟨Sh.mem, fi, Sh.hfi, Sh.contentW⟩ S T hl it hit
      cases it with
      | node i b =>
        simp only [itemIsNode, decide_eq_true_eq] at h1 ⊢
        rw [Sh.prog, show s.program = r.program ++ more from hmore, List.length_append]; omega
      | wire a => simp [itemIsNode] at h1
    obtain ⟨S, T, hlN, hlM⟩ := Sh.legs
    have hFA : Record.FormAtX Cat K V fm.map fm.node :=
      ⟨⟨S, T, by rw [Sh.legsV _ hm0]; exact hlM, by rw [Sh.legsV _ hc0]; exact hlN⟩, _, _, _, _, _, _, X₀⟩
    -- the expansions of the view, its sides of rotations and the runs through its rotation maps
    have hX' : Record.ExpOKP Cat K V :=
      ⟨⟨hWL _, hOW _, hTV, hCV hrc⟩, fun q hq _ => Record.flatWord_pos hls honV hneV q hq⟩
    have hrsV : V.RotSides := by
      have h := m2RotStage_rotSides ops hrot hI hrs d
      show (r.m2RotView ops d).RotSides
      unfold Record.m2RotView; rw [if_pos hw]; exact h
    have hRA : Record.RotRunsAt Cat K V := Record.rotRunsAt_holds hX' htr hrsV hnil happ
    have hno : Record.NoShOcc Cat K V (Record.nodeTagged Cat K V (n + 4)) := by
      intro q hq p' y hy
      have hql : q < V.program.length := by
        obtain ⟨⟨c₀, o₀, hlet, -⟩, -⟩ := hq
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at hlet
        cases hlet
      exact hRV.sharedNoOcc q hql hq p' (.content fi y)
        ⟨by rw [Sh.len]; exact Sh.hfi, by rw [Sh.contentV]; exact hy⟩
    have sideP : ∀ (b : Bool) (o : Option ℕ) (t : ℕ),
        V.exprs[t]? = some (rotSideNode ops b (s.program.word p) p o) →
          V.exprs[t]? = some (.ident p) ∨ ∃ w inv, V.exprs[t]? = some (.transport p w inv) := by
      intro b o t he
      cases o with
      | none => exact .inl he
      | some w => exact .inr ⟨_, _, he⟩
    obtain ⟨⟨-, back', fwd', bBack', bFwd', NewM', NewC', X⟩, hcm⟩ :=
      hRA e4 e3 e2 (by omega) (by omega) (by omega) (by omega) (by omega) (sideP true fm.right n e0)
        (sideP false fm.left (n + 1) e1) hok hno hFA
    exact Sh.formRuns_new hcf hclt hm0 ⟨back, fwd, bBack, bFwd, NewM, NewC, HE⟩ X hcm
  · -- another form
    simp only [hnode, ite_false] at hcfg ⊢
    obtain ⟨hna, hma⟩ := hlt h hh
    rw [Sh.len] at hf
    have hfi : f ≠ fi := by
      rintro rfl
      rw [Sh.contentV] at hcfg
      omega
    rw [Sh.contentO f hfi] at hcfg
    exact Sh.formRuns_old htr hCat hNew hK hP'.covered hclt hna hma hnode (hP'.forms h hh f hf hcfg)

end SymPlGH.Paper.Section14Record
