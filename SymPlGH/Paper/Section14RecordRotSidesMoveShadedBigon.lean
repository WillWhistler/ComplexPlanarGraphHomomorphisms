module

public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedInvFacesShape
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14RecordRotSidesSteps
public import SymPlGH.Paper.Section14RecordRotSidesRun

/-!
# The shaded bigon keeps the sides of the maps of the rotations (Lemma 14.9(a) on records)

The merged content of the shaded bigon (`Record.sbPipe`) is written on the record with the program of the move; its
two contents are rotated past items of the faces, wrapped in cups and rotated past the strings of the stretches,
juxtaposed, rotated past items again and closed. The items and the strings lie on the program of the move
(`Record.sb_pipeItems`, `Record.sb_pL_lt`, `Record.sb_pI_lt`), so every rotation turns across a node of the program
by the length of its string, and the record after the move has sides for the maps of its rotations
(`Record.sbF_rotSides`, `sbF_moveSpecRotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem sbJuxt_rotGrow (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    r.RotGrow (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · dsimp only
    refine ⟨⟨_, by rw [Record.pushExprs_program]⟩, fun h => rotSides_extend_plain h
      (by rw [Record.pushExprs_program]) (Record.pushExprs_exprs _ _) ?_⟩
    intro e he tR tL j k
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp
    · simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
  · exact RotGrow.refl r

theorem sbClose_rotGrow (r : Record) (fi pos p : ℕ) (dual : Bool) : r.RotGrow (r.sbClose fi pos p dual) := by
  have h₀ : r.RotGrow (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split
    · exact RotGrow.plain rfl (new := []) (by simp) (by simp)
    · exact RotGrow.refl r
  unfold Record.sbClose
  simp only
  split
  · exact h₀.trans (((pushExprs_rotGrow _ _ (by simp)).trans (setContent_rotGrow _ _ _)).trans
      (setForm_rotGrow _ _ _))
  · exact h₀

theorem sbCloses_rotGrow (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), r.RotGrow (Record.sbCloses ws fi l its r)
  | [], _, r => RotGrow.refl r
  | (_key, p, inv) :: rest, _its, r =>
    (sbClose_rotGrow r fi _ p (!inv)).trans (sbCloses_rotGrow ws fi rest _ _)

theorem sbCupsP_rotGrow (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), s.RotGrow (Record.sbCupsP fi ws l pos s)
  | [], _, s => RotGrow.refl s
  | _ :: l, _, s => (s.cupFace_rotGrow _ fi _).trans (sbCupsP_rotGrow fi ws l _ _)

theorem sbWrapF_rotGrow (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (fi : ℕ)
    (l : List ℕ) (o : Option ℕ) (s : Record) (ho : ∀ p, o = some p → p < s.program.length) :
    s.RotGrow (Record.sbWrapF ops fi l o s) := by
  cases o with
  | none => exact RotGrow.refl s
  | some p =>
    have hc := sbCupsP_rotGrow fi s.program l 0 s
    refine hc.trans (rotItems_rotGrow ops hinv fi _ _ fun q b hq => ?_)
    simp only [List.mem_singleton, Item.node.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    exact lt_of_lt_of_le (ho q rfl) hc.length_le

end Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded bigon keeps the sides of the maps of the rotations** (Lemma 14.9(a) on records), at a record of the
run where the two faces across the bigon are faces of the record. -/
theorem Record.sbF_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    {d : ℕ} (hI : RunInv K r) (hFS : SBFaceShape r d) (h : r.RotSides) : (r.sbF d ops).RotSides := by
  obtain ⟨more₀, hm₀⟩ := (Record.sb_extends hI d).program
  have hpi := Record.sb_pipeItems hI d (sbF₁_mem hFS) (sbF₂_mem hFS)
  have hnode : ∀ it, it ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++ r.sbIts₆ d →
      ∀ p b, it = Item.node p b → p < (r.sb d).program.length := by
    intro it hit p b e
    have := (hpi it hit).1
    rw [e] at this
    exact this
  -- the scratch record
  have h₀ : (r.sbScratch d).RotSides :=
    rotSides_extend_plain h (more := more₀) hm₀ (new := []) (by simp [Record.sbScratch]) (by simp)
  have hp₀ : (r.sbScratch d).program = (r.sb d).program := rfl
  -- the pipeline
  set r₀ := r.sbScratch d
  have g₁ := Record.rotItems_rotGrow ops hinv 0 ((r.sbRot₁ d).map r.itemOf) r₀ fun p b hp => by
    rw [hp₀]; exact hnode _ (by simp only [List.mem_append]; exact .inl (.inl hp)) p b rfl
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀
  have g₂ := Record.rotItems_rotGrow ops hinv 1 ((r.sbRot₂ d).map r.itemOf) r₁ fun p b hp => by
    refine lt_of_lt_of_le ?_ g₁.length_le
    rw [hp₀]; exact hnode _ (by simp only [List.mem_append]; exact .inl (.inr hp)) p b rfl
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁
  have g₃ := Record.sbWrapF_rotGrow ops hinv 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 r₂ fun p hp =>
      lt_of_lt_of_le (Record.sb_pL_lt hI d p hp) (by rw [← hp₀]; exact (g₁.trans g₂).length_le)
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂
  have g₄ := Record.sbWrapF_rotGrow ops hinv 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃ fun p hp =>
      lt_of_lt_of_le (Record.sb_pI_lt hI d p hp) (by rw [← hp₀]; exact ((g₁.trans g₂).trans g₃).length_le)
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  have g₅ : r₄.RotGrow ((r₄.sbJuxt ops 1 0).dropFace 0) :=
    (r₄.sbJuxt_rotGrow ops 1 0).trans (Record.RotGrow.of_eq rfl rfl)
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0
  have g₆ := Record.rotItems_rotGrow ops hinv 0 (r.sbIts₆ d) r₅ fun p b hp => by
    refine lt_of_lt_of_le ?_ ((((g₁.trans g₂).trans g₃).trans g₄).trans g₅).length_le
    rw [hp₀]; exact hnode _ (by simp only [List.mem_append]; exact .inr hp) p b rfl
  have g₇ := Record.sbCloses_rotGrow (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
    (Record.rotItems ops 0 (r.sbIts₆ d) r₅)
  have hall := (((((g₁.trans g₂).trans g₃).trans g₄).trans g₅).trans g₆).trans g₇
  have hpipe : (r.sbPipe d ops).RotSides := hall.2 h₀
  exact Record.rotSides_congr (r := r.sbPipe d ops) rfl rfl hpipe

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The shaded bigon keeps the sides of the maps of the rotations** (Lemma 14.9(a) on records). -/
theorem sbF_moveSpecRotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) :
    MoveSpecRotSides D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH hA hs r' hop
  simp only [Option.some.injEq] at hop
  subst hop
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  exact Record.sbF_rotSides ops hinv hrun (sbFaceShape_of_denotes hde hu hrun hA) hs

end Move

end SymPlGH.Paper.Section14Record
