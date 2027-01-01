module

public import SymPlGH.Paper.Section14CompositeSourcesStages
public import SymPlGH.Paper.Section14RecordMoveShadedForms
public import SymPlGH.Paper.Section14RecordMoveShadedExtends

/-!
# The sources at the shaded bigon (Lemma 14.9(a) on records; Section 14.10, Lemma 14.43, 'A port is bounded')

The merged content of the shaded bigon (`sbPipe`) is written by rotations of the two contents, cups placed in them,
a juxtaposition with the gathering map and closings. The juxtaposition (`sbJuxt`) writes the critical nodes of the move:
the gathering map on the letter nodes of at most two bank wires, the tensor product of the two maps of the stored forms
(at most two wires each), its composite with the gathering map and the juxtaposition of the two contents (the empty
source each). So every step grows the record (`sGrow_sbJuxt`, `sGrow_sbPipe`), and the shaded bigon checks the
sources (`sbF_moveSpecSrc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.TwoSorted

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem sbOptWires_length (R L : Option ℕ) : (Record.sbOptWires R L).length ≤ 2 := by
  cases R <;> cases L <;> simp [Record.sbOptWires]

/-- **The juxtaposition of two contents with the gathering map grows the record.** -/
theorem sGrow_sbJuxt (s : Record) (fB fD : ℕ) : Record.SGrow K s (s.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  rotate_left
  · exact Record.SGrow.refl s
  next f₁ f₂ hf₁ hf₂ =>
  dsimp only
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := Record.sbOptWires R L
  set tgt := Record.sbOptWires f₁.right f₁.left ++ Record.sbOptWires f₂.right f₂.left
  set n₀ := s.program.length
  set g := s.exprs.length
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g ci with hnew
  set r₁ : Record := { s with program := s.program ++ Record.sbWireNodes K (src ++ tgt) }
  have hn : ({ r₁.pushExprs new with
      faces := (r₁.pushExprs new).faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := ((r₁.pushExprs new).forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h } : Record).exprs = s.exprs ++ new := by
    simp [r₁, Record.pushExprs_exprs]
  have hp : ({ r₁.pushExprs new with
      faces := (r₁.pushExprs new).faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := ((r₁.pushExprs new).forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h } : Record).program =
        s.program ++ Record.sbWireNodes K (src ++ tgt) := by
    simp [r₁, Record.pushExprs_program]
  refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun Rf hR _ hF => ?_⟩
  obtain ⟨hm₁, -⟩ := Record.formOfNode_mem_node hf₁
  obtain ⟨hm₂, -⟩ := Record.formOfNode_mem_node hf₂
  have a0 := at_new hn hR (i := 0) (by simp [new, juxtNodes])
  have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
  have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
  have a3 := at_new hn hR (i := 3) (by simp [new, juxtNodes])
  have a4 := at_new hn hR (i := 4) (by simp [new, juxtNodes])
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.add_zero] at a0 a1 a2 a3 a4
  -- the gathering map
  have hwn : WireNodes K Rf.program ((List.range src.length).map (n₀ + ·)) := by
    intro p hp'
    simp only [List.mem_map, List.mem_range] at hp'
    obtain ⟨i, hi, rfl⟩ := hp'
    refine ⟨(src ++ tgt)[i]'(by simp; omega), ?_⟩
    have hlt : n₀ + i < (s.program ++ Record.sbWireNodes K (src ++ tgt)).length := by
      simp [Record.sbWireNodes, n₀]; omega
    rw [extends_word hR (by rw [hp]; exact hlt)]
    rw [hp]
    exact word_sbWireNodes K (src ++ tgt) s.program i (by simp; omega)
  have hG : Record.MapW K Rf 2 g := by
    have := mapW_fixedMap a0 hwn
    simp only [List.length_map, List.length_range] at this
    exact this.mono (sbOptWires_length R L)
  have hT : Record.MapW K Rf 4 (g + 1) := mapW_mtensor (hF f₁ hm₁).1 (hF f₂ hm₂).1 a1
  have hC : Record.MapW K Rf 2 (g + 2) := mapW_mcomp hG a2
  have hS : Record.MapW K Rf 2 (g + 3) := mapW_scalar hC a3
  have hJ : Record.MapW K Rf 0 (g + 4) := mapW_juxt (hF f₁ hm₁).2 (hF f₂ hm₂).2 a4
  refine ⟨fun h hh => ?_, fun j hj1 hj2 e he _ => ?_⟩
  · simp only [Record.pushExprs_forms, List.mem_map, List.mem_filter] at hh
    obtain ⟨h', ⟨hh', -⟩, rfl⟩ := hh
    split_ifs
    · exact ⟨hS, hJ⟩
    · exact hF h' hh'
  · rw [hn] at hj2
    simp only [List.length_append, new, juxtNodes, List.length_cons, List.length_nil] at hj2
    have : j = g ∨ j = g + 1 ∨ j = g + 2 ∨ j = g + 3 ∨ j = g + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact (hG.mono (by omega)).srcOK
    · exact hT.srcOK
    · exact (hC.mono (by omega)).srcOK
    · exact (hS.mono (by omega)).srcOK
    · exact (hJ.mono (by omega)).srcOK

/-- **A closing of the content of a face with its stored form grows the record.** -/
theorem sGrow_closeFace (r₀ : Record) (fi pos p₀ : ℕ) : Record.SGrow K r₀
    (match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀) := by
  split
  · next fm hfo =>
    have hn : (((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)).setForm fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩).exprs =
        r₀.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by
      simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]
    refine ⟨⟨⟨[], by simp [Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩,
      fun Rf hR _ hF => ⟨?_, critOK_of_none hn hR (fun e he => ?_)⟩⟩
    · intro g hg
      simp only [Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · have a0 := at_new hn hR (i := 0) (by simp)
        have a1 := at_new hn hR (i := 1) (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
        obtain ⟨hfm, -⟩ := Record.formOfNode_mem_node hfo
        exact ⟨mapW_close (hF fm hfm).1 a0, mapW_close (hF fm hfm).2 a1⟩
      · exact hF h hh
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.Critical]
  · exact Record.SGrow.refl r₀

/-- **The closing of the content of a face grows the record.** -/
theorem sGrow_sbClose (s : Record) (fi pos p : ℕ) (dual : Bool) : Record.SGrow K s (s.sbClose fi pos p dual) := by
  have g₀ : Record.SGrow K s (if dual then { s with program := s.program ++ [.dual p] } else s) := by
    by_cases hd : dual
    · simp only [hd, ↓reduceIte]; exact sGrow_pushWord s _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact Record.SGrow.refl s
  exact g₀.trans (sGrow_closeFace _ fi pos _)

theorem sGrow_sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record), Record.SGrow K s (Record.sbCloses ws fi l its s)
  | [], _, s => Record.SGrow.refl s
  | (_, p, _) :: rest, _, s => (sGrow_sbClose s fi _ p _).trans (sGrow_sbCloses ws fi rest _ _)

theorem sGrow_sbCupsP (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), Record.SGrow K s (Record.sbCupsP fi ws l pos s)
  | [], _, s => Record.SGrow.refl s
  | _ :: l, pos, s => (sGrow_cupFace s _ fi pos).trans (sGrow_sbCupsP fi ws l _ _)

variable (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

theorem sGrow_sbWrapF (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (s : Record), Record.SGrow K s (Record.sbWrapF ops fi l o s)
  | none, s => Record.SGrow.refl s
  | some _, s => (sGrow_sbCupsP fi s.program l 0 s).trans (sGrow_rotItems ops hrot fi _ _)

/-- **The pipeline of the shaded bigon grows the record.** -/
theorem sGrow_sbPipe (r : Record) (d : ℕ) : Record.SGrow K (r.sbScratch d) (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine (sGrow_rotItems ops hrot 0 _ _).trans ((sGrow_rotItems ops hrot 1 _ _).trans
    ((sGrow_sbWrapF ops hrot 0 _ _ _).trans ((sGrow_sbWrapF ops hrot 1 _ _ _).trans
      (((sGrow_sbJuxt ops _ 1 0).trans (sGrow_dropFace _ 0)).trans
        ((sGrow_rotItems ops hrot 0 _ _).trans (sGrow_sbCloses _ 0 _ _ _))))))

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

omit hrot in
/-- The forms of a record of the run have their sources in every final record. -/
theorem fw_of_holds (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b]) {x : Input D} {r Rf : Record}
    (hH : Holds D K Kt letters decs PM x r) (h : r.Extends Rf) : FW K Rf r := by
  obtain ⟨hI, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, -, -, -, -, hFS, -⟩ := hH
  exact fun fm hfm => formW_of_holds hK hbase hI hFS h hfm

omit hrot in
/-- **The maps of rotations read their sides** in every record extending a record whose rotations read sides. -/
theorem rotAt_of_rotSides {r Rf : Record} (hs : r.RotSides) (h : r.Extends Rf) :
    ∀ i, i < r.exprs.length → RotAt Rf i := by
  intro i hi tR tL m k he
  have he' : r.exprs[i]? = some (.rotMap tR tL m k) := by rw [← extends_getElem? h hi]; exact he
  obtain ⟨h1, h2⟩ := hs i tR tL m k he'
  exact ⟨rSide_of_rotSide h h1 hi, rSide_of_rotSide h h2 hi⟩

/-- **The shaded bigon checks the sources** (Lemma 14.9(a) on records). -/
theorem sbF_moveSpecSrc (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b]) :
    MoveSpecSrc D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r r' d hH _ _ _ hop hrs'
  simp only [Option.some.injEq] at hop
  subst hop
  have hI := hH.1
  obtain ⟨⟨more₀, hm₀⟩, -⟩ := Record.sb_extends hI d
  have g₀ : r.Extends (r.sbScratch d) := ⟨⟨more₀, by simp [Record.sbScratch, hm₀]⟩, ⟨[], by simp [Record.sbScratch]⟩⟩
  have gP := sGrow_sbPipe ops hrot r d
  have e₁ : (r.sbF d ops).exprs = (r.sbPipe d ops).exprs := rfl
  have e₂ : (r.sbF d ops).program = (r.sbPipe d ops).program := rfl
  have hext : r.Extends (r.sbF d ops) := by
    obtain ⟨⟨m, hm⟩, ⟨nw, hnw⟩⟩ := extends_trans g₀ gP.ext
    exact ⟨⟨m, by rw [e₂, hm]⟩, ⟨nw, by rw [e₁, hnw]⟩⟩
  refine ⟨hext, fun Rf hR j hj1 hj2 _ e he hce => ?_⟩
  have hR' : (r.sbPipe d ops).Extends Rf := by
    obtain ⟨⟨m, hm⟩, ⟨nw, hnw⟩⟩ := hR
    exact ⟨⟨m, by rw [hm, e₂]⟩, ⟨nw, by rw [hnw, e₁]⟩⟩
  have hF₀ : FW K Rf (r.sbScratch d) := fw_of_holds (r := r) D decs PM hK hbase hH (extends_trans hext hR)
  have hrot' : ∀ i, i < (r.sbPipe d ops).exprs.length → RotAt Rf i := by
    intro i hi; rw [← e₁] at hi; exact rotAt_of_rotSides hrs' hR i hi
  exact (gP.step Rf hR' hrot' hF₀).2 j (by simpa [Record.sbScratch] using hj1) (by rw [← e₁]; exact hj2) e he hce

end Move

end SymPlGH.Paper.Section14Composite
