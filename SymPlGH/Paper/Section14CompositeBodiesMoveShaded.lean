module

public import SymPlGH.Paper.Section14CompositeBodiesMoveM2
public import SymPlGH.Paper.Section14CompositeSourcesMoveShaded

/-!
# The constructions (C1) at the shaded bigon (Lemma 14.9(a) on records; Section 14.10, Lemma 14.43, 'A port is bounded')

The merged content of the shaded bigon (`sbPipe`) is written by rotations of the two contents, cups placed in them,
a juxtaposition with the gathering map and closings. The juxtaposition (`sbJuxt`) writes the one critical node of the
move: the composite of the gathering map with the tensor product of the maps of the two stored forms, whose
construction (C1) is the local tensor of the gathering map with the at most two discs and two strings of the two maps
(`bodyOK_mcomp_mtensor`); the map of the new form is a fixed scalar times that composite. So every step grows the
record (`bGrow_sbJuxt`, `bGrow_sbPipe`), and the shaded bigon checks the constructions (`sbF_moveSpecBodies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.TwoSorted

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The juxtaposition of two contents with the gathering map grows the record.** -/
theorem bGrow_sbJuxt (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (s : Record) (fB fD : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  rotate_left
  · exact Record.BGrow.refl s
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
  set s' : Record := { r₁.pushExprs new with
      faces := (r₁.pushExprs new).faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := ((r₁.pushExprs new).forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h } with hs'
  have hn : s'.exprs = s.exprs ++ new := by simp [s', r₁, Record.pushExprs_exprs]
  have hp : s'.program = s.program ++ Record.sbWireNodes K (src ++ tgt) := by
    simp [s', r₁, Record.pushExprs_program]
  have hx : s.Extends s' := ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
  obtain ⟨hm₁, -⟩ := Record.formOfNode_mem_node hf₁
  obtain ⟨hm₂, -⟩ := Record.formOfNode_mem_node hf₂
  refine ⟨hx, formShape_of_forms hx fun h hh => ?_, fun Rf hR hF => ?_⟩
  · simp only [s', Record.pushExprs_forms, List.mem_map, List.mem_filter] at hh
    obtain ⟨h', ⟨hh', -⟩, rfl⟩ := hh
    split_ifs
    · right
      have a2 := at_new hn (extends_refl s') (i := 2) (by simp [new, juxtNodes])
      have a3 := at_new hn (extends_refl s') (i := 3) (by simp [new, juxtNodes])
      simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getElem_cons_zero] at a2 a3
      exact show Record.MapShape Cat c s' (g + 3) from .scalar a3 (by omega) (.one a2 trivial)
    · exact Or.inl hh'
  · have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
    have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
    simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at a1 a2
    have hR' := extends_trans hx hR
    intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, rfl⟩ := new_mem hn hR hj1 hj2 he
    simp only [new, juxtNodes, List.length_cons, List.length_nil, List.cons_append, List.nil_append] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact absurd hce (by simp [new, ENode.BCritical])
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])
    · exact bodyOK_mcomp_mtensor hD hB hL a2 a1 ((hF f₁ hm₁).extend hR') ((hF f₂ hm₂).extend hR') hlt
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])

/-- **The closing of the content of a face grows the record.** -/
theorem bGrow_sbClose (s : Record) (fi pos p : ℕ) (dual : Bool) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.sbClose fi pos p dual) := by
  have g₀ : Record.BGrow Cat leg K Dc Bc Lc c s (if dual then { s with program := s.program ++ [.dual p] } else s) := by
    by_cases hd : dual
    · simp only [hd, ↓reduceIte]; exact bGrow_pushWord s _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact Record.BGrow.refl s
  exact g₀.trans (bGrow_closeFace _ fi pos _)

theorem bGrow_sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record),
      Record.BGrow Cat leg K Dc Bc Lc c s (Record.sbCloses ws fi l its s)
  | [], _, s => Record.BGrow.refl s
  | (_, p, _) :: rest, _, s => (bGrow_sbClose s fi _ p _).trans (bGrow_sbCloses ws fi rest _ _)

theorem bGrow_sbCupsP (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), Record.BGrow Cat leg K Dc Bc Lc c s (Record.sbCupsP fi ws l pos s)
  | [], _, s => Record.BGrow.refl s
  | _ :: l, pos, s => (bGrow_cupFace s _ fi pos).trans (bGrow_sbCupsP fi ws l _ _)

theorem bGrow_sbWrapF (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (s : Record), Record.BGrow Cat leg K Dc Bc Lc c s (Record.sbWrapF ops fi l o s)
  | none, s => Record.BGrow.refl s
  | some _, s => (bGrow_sbCupsP fi s.program l 0 s).trans (bGrow_rotItems ops fi _ _)

/-- **The pipeline of the shaded bigon grows the record.** -/
theorem bGrow_sbPipe (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (r : Record) (d : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c (r.sbScratch d) (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine (bGrow_rotItems ops 0 _ _).trans ((bGrow_rotItems ops 1 _ _).trans
    ((bGrow_sbWrapF ops 0 _ _ _).trans ((bGrow_sbWrapF ops 1 _ _ _).trans
      (((bGrow_sbJuxt ops hD hB hL _ 1 0).trans (bGrow_dropFace _ 0)).trans
        ((bGrow_rotItems ops 0 _ _).trans (bGrow_sbCloses _ 0 _ _ _))))))

section Move

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The shaded bigon grows the record.** -/
theorem bGrow_sbF (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) {r : Record} (hI : RunInv K r)
    (d : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.sbF d ops) := by
  obtain ⟨⟨more₀, hm₀⟩, -⟩ := Record.sb_extends hI d
  have g₀ : Record.BGrow Cat leg K Dc Bc Lc c r (r.sbScratch d) :=
    bGrow_of_same ⟨more₀, by simp [Record.sbScratch, hm₀]⟩ (by simp [Record.sbScratch])
      (by simp [Record.sbScratch])
  have gP := g₀.trans (bGrow_sbPipe ops hD hB hL r d)
  have e₁ : (r.sbF d ops).exprs = (r.sbPipe d ops).exprs := rfl
  have e₂ : (r.sbF d ops).program = (r.sbPipe d ops).program := rfl
  have e₃ : (r.sbF d ops).forms = (r.sbPipe d ops).forms := rfl
  have hx : r.Extends (r.sbF d ops) := by
    obtain ⟨⟨m, hm⟩, ⟨nw, hnw⟩⟩ := gP.ext
    exact ⟨⟨m, by rw [e₂, hm]⟩, ⟨nw, by rw [e₁, hnw]⟩⟩
  refine ⟨hx, fun hF fm hfm => ?_, fun Rf hR hF => ?_⟩
  · rw [e₃] at hfm
    have := gP.forms hF fm hfm
    exact this.extend ⟨⟨[], by rw [e₂]; simp⟩, ⟨[], by rw [e₁]; simp⟩⟩
  · have hR' : (r.sbPipe d ops).Extends Rf := by
      obtain ⟨⟨m, hm⟩, ⟨nw, hnw⟩⟩ := hR
      exact ⟨⟨m, by rw [hm, e₂]⟩, ⟨nw, by rw [hnw, e₁]⟩⟩
    intro j hj1 hj2 hlt e he hce
    exact gP.step Rf hR' hF j hj1 (by rw [← e₁]; exact hj2) hlt e he hce

/-- **The shaded bigon checks the constructions (C1)** (Lemma 14.9(a) on records). -/
theorem sbF_moveSpecBodies (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) :
    MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c .shadedBigon (fun r d => some (r.sbF d ops)) :=
  moveSpecBodies_of_bGrow D decs PM fun _ r _ d hH _ hop => by
    simp only [Option.some.injEq] at hop
    subst hop
    exact bGrow_sbF ops hD hB hL hH.1 d

end Move

end SymPlGH.Paper.Section14Composite
