module

public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearFlip
public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPass
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexContentChain
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge
public import SymPlGH.Paper.Section14RecordRotSidesMoveM2

/-!
# The steps of the clearing of the unshaded bigon keep the sides of the maps of the rotations (Theorem 14.10,
`Clearing`)

The clearing of a vertex places cups (`Record.clearVertex_rotGrow`); a pass writes chains of cups
(`Record.passRec_rotGrow`); the listing of a face from another dart rotates its content past the items read first,
written as a new node of the program (`Record.wrapFix_rotGrow`, `Record.wrapPassRec_rotGrow`,
`Record.relistAuto_rotGrow`); the crossing on the stem read by the passage writes the dual of its node
(`Record.flipStem_rotGrow`). Each grows the program and keeps the sides of the maps of the rotations, the listing of
a face when the items it reads first lie on the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- A node of the expressions that is no map of a rotation. -/
def ENode.NoRot (e : ENode) : Prop := ∀ tR tL j k, e ≠ .rotMap tR tL j k

theorem placeCups_noRot : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ more, (placeCups s cups).1 = s.1 ++ more ∧ ∀ e ∈ more, e.NoRot
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cups, s => by
    have h₁ : ∃ m, (placeOneCup s c).1 = s.1 ++ m ∧ ∀ e ∈ m, e.NoRot := by
      unfold placeOneCup
      split
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> intro _ _ _ _ h <;> cases h
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; intro _ _ _ _ h; cases h
    obtain ⟨m, hm, hmd⟩ := h₁
    obtain ⟨m', hm', hmd'⟩ := placeCups_noRot cups (placeOneCup s c)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (placeCups (placeOneCup s c) cups).1 = _
      rw [hm', hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hmd e he
      · exact hmd' e he

theorem clearFaces_noRot (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ more, (clearFaces r ws x secs fs s).2.1 = s.1 ++ more ∧ ∀ e ∈ more, e.NoRot
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
    obtain ⟨m, hm, hmd⟩ := placeCups_noRot (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
    obtain ⟨m', hm', hmd'⟩ := clearFaces_noRot r ws x secs fs
      ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
        (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (clearFaces r ws x secs fs _).2.1 = _
      rw [hm']
      simp only at hm
      rw [hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hmd e he
      · exact hmd' e he

namespace Record

/-- **The clearing of a vertex keeps the sides of the maps of the rotations** between the stages. -/
theorem clearVertex_rotGrow {K : RecordKit} {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (x : ℕ) :
    r.RotGrow (r.clearVertex x) := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact RotGrow.refl r
  | some v =>
    obtain ⟨ρ, ch, gp, ws⟩ := v
    obtain ⟨hext, -, hex, -⟩ := clearVertex_extends hS hd
    obtain ⟨more, hmore⟩ := hext.program
    obtain ⟨m, hm, hmr⟩ := clearFaces_noRot r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    exact RotGrow.plain hmore (by rw [hex, hm]) hmr

theorem passCrossing_grow (ws : WordProgram) (Y K' : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), ∃ more, (passCrossing ws Y K' o).1 = ws ++ more
  | none => ⟨[], by simp [passCrossing]⟩
  | some (_, _, true) => ⟨_, rfl⟩
  | some (_, _, false) => ⟨_, rfl⟩

/-- **A pass keeps the sides of the maps of the rotations**: it writes chains of cups. -/
theorem passRec_rotGrow (r : Record) (k : ℕ) : r.RotGrow (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact RotGrow.refl r
  · obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.stretchOf (r.graph.L k)))
    obtain ⟨m₂, h₂⟩ := passCrossing_grow (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).1
      (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).2 r.keyBound
      ((r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id)
    refine RotGrow.plain (more := m₁ ++ m₂) (by rw [h₂, h₁, List.append_assoc]) (List.append_assoc _ _ _) ?_
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact cupChain_not_rotMap _ _ _ _ _ e he
    · exact cupChain_not_rotMap _ _ _ _ _ e he

theorem pushWords_rotGrow (s : Record) (more : WordProgram) : s.RotGrow (s.pushWords more) :=
  RotGrow.plain rfl (new := []) (by simp [Record.pushWords]) (by simp)

theorem relistPlain_rotGrow (r : Record) (fi j : ℕ) : r.RotGrow (r.relistPlain fi j) :=
  RotGrow.plain (more := []) (by simp [Record.relistPlain]) rfl (by simp [Record.relistNode])

theorem relistKeep_rotGrow (r : Record) (fi j : ℕ) : r.RotGrow (r.relistKeep fi j) := RotGrow.of_eq rfl rfl

/-- A side of a map of a rotation, read on a record with the same program and the same expressions before. -/
theorem RotSide.transfer {r r' : Record} {i k t : ℕ} (h : r.RotSide i k t) (hp : r'.program = r.program)
    (he : ∀ u < i, r'.exprs[u]? = r.exprs[u]?) : r'.RotSide i k t := by
  obtain ⟨ht, p, hpl, hk, hq⟩ := h
  exact ⟨ht, p, by rw [hp]; exact hpl, by rw [hp]; exact hk, by rw [he t ht]; exact hq⟩

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotated content set aside with its form keeps the sides of the maps of the rotations**, across a node of
the program. -/
theorem wrapFix_rotGrow (hinv : ops.rotInv = true) (s : Record) (fm : BVForm) (n p : ℕ)
    (hp : p < s.program.length) : s.RotGrow (s.wrapFix ops fm n p) := by
  refine ⟨⟨[], by simp [Record.wrapFix]⟩, fun h => ?_⟩
  have h₅ := rotateNodes_rotSides ops hinv h fm p (s.program.word p).length hp rfl
  have hl : (rotateNodes ops s fm p (s.program.word p).length).length = 5 := rfl
  have hex : (s.wrapFix ops fm n p).exprs = s.exprs ++ wrapNodes ops s fm p := rfl
  have hex₅ : (s.pushExprs (rotateNodes ops s fm p (s.program.word p).length)).exprs =
      s.exprs ++ rotateNodes ops s fm p (s.program.word p).length := Record.pushExprs_exprs _ _
  have hpr : (s.wrapFix ops fm n p).program = (s.pushExprs (rotateNodes ops s fm p (s.program.word p).length)).program := by
    rw [Record.pushExprs_program]; rfl
  have hagree : ∀ u < s.exprs.length + 4, (s.wrapFix ops fm n p).exprs[u]? =
      (s.pushExprs (rotateNodes ops s fm p (s.program.word p).length)).exprs[u]? := by
    intro u hu
    rw [hex, hex₅]
    by_cases hu' : u < s.exprs.length
    · rw [List.getElem?_append_left hu', List.getElem?_append_left hu']
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      unfold wrapNodes
      rw [List.getElem?_take_of_lt (by omega)]
  intro i tR tL j k hi
  have hi' : (s.pushExprs (rotateNodes ops s fm p (s.program.word p).length)).exprs[i]? =
      some (.rotMap tR tL j k) := by
    have hlt : i < s.exprs.length + 4 := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [hex, List.length_append] at this
      have h4 : (wrapNodes ops s fm p).length = 4 := rfl
      omega
    rw [← hagree i hlt]; exact hi
  have hlt : i < s.exprs.length + 4 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    rw [hex, List.length_append] at this
    have h4 : (wrapNodes ops s fm p).length = 4 := rfl
    omega
  obtain ⟨h₁, h₂⟩ := h₅ i tR tL j k hi'
  exact ⟨h₁.transfer hpr fun u hu => hagree u (by omega), h₂.transfer hpr fun u hu => hagree u (by omega)⟩

theorem frontDual_lt (ws : WordProgram) (w : ℕ) (xs : List (ℕ × Bool)) :
    (frontDual ws w xs).2 < (frontDual ws w xs).1.length := by
  cases xs with
  | nil => simp [frontDual]
  | cons x xs => simp [frontDual]

theorem frontDual_grow (ws : WordProgram) (w : ℕ) (xs : List (ℕ × Bool)) :
    ∃ more, (frontDual ws w xs).1 = ws ++ more := by
  cases xs with
  | nil => exact ⟨_, rfl⟩
  | cons x xs =>
    obtain ⟨m, hm⟩ := writePieces_grow ws (x :: xs)
    exact ⟨m ++ _, by simp only [frontDual]; rw [hm, List.append_assoc]⟩

/-- **The wrapped pass keeps the sides of the maps of the rotations.** -/
theorem wrapPassRec_rotGrow (hinv : ops.rotInv = true) (r : Record) (k fi : ℕ) :
    r.RotGrow (r.wrapPassRec k fi ops) := by
  unfold Record.wrapPassRec
  have g₁ : r.RotGrow (r.wrapMid k fi) := (relistPlain_rotGrow r fi (r.wrapJ fi)).trans (passRec_rotGrow _ k)
  have g₂ := pushWords_rotGrow (r.wrapMid k fi) ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)
  obtain ⟨m, hm⟩ := frontDual_grow (r.wrapMid k fi).program (r.passWy k).2 (r.wrapXs k fi)
  have hprog : ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)).program =
      (r.wrapFd k fi).1 := by
    show (r.wrapMid k fi).program ++ _ = _
    unfold Record.wrapFd; rw [hm, List.drop_left]
  refine (g₁.trans g₂).trans (wrapFix_rotGrow ops hinv _ _ _ _ ?_)
  rw [hprog]; exact frontDual_lt _ _ _

theorem passAuto_rotGrow (hinv : ops.rotInv = true) (r : Record) (k i : ℕ) : r.RotGrow (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact passRec_rotGrow r k
  · exact wrapPassRec_rotGrow ops hinv r k _

/-- **The listing of a face from its `j`-th dart keeps the sides of the maps of the rotations**, when the items read
first lie on a program that refers backwards. -/
theorem relistAuto_rotGrow (hinv : ops.rotInv = true) (r : Record) (fi j : ℕ) (hB : Backward r.program)
    (hfront : ∀ it ∈ r.relistFront fi j, it.node < r.program.length) : r.RotGrow (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact relistKeep_rotGrow r fi j
  · next hA =>
    have hxs : ∀ x ∈ r.relistXs fi j, x.1 < r.program.length := by
      intro x hx
      simp only [Record.relistXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
      exact hfront it hit
    have hne : r.relistXs fi j ≠ [] := by simp [Record.relistXs, wlpDualPairs, hA]
    obtain ⟨⟨m, hm⟩, -, hlt, -, -⟩ := writePieces_spec hB (r.relistXs fi j) hne hxs
    unfold Record.relistFix
    have g₁ := (relistPlain_rotGrow r fi j).trans
      (pushWords_rotGrow (r.relistPlain fi j) ((writePieces r.program (r.relistXs fi j)).1.drop r.program.length))
    refine g₁.trans (wrapFix_rotGrow ops hinv _ _ _ _ ?_)
    show _ < ((r.relistPlain fi j).program ++ _).length
    have e : (r.relistPlain fi j).program = r.program := rfl
    rw [e, hm, List.drop_left, ← hm]
    exact hlt

/-- **The crossing on the stem read by the passage keeps the sides of the maps of the rotations**: it writes the dual
of its node. -/
theorem flipStem_rotGrow (r : Record) (j : ℕ) : r.RotGrow (r.flipStem j) := by
  unfold Record.flipStem
  split
  · next x _ =>
    exact (RotGrow.plain (r' := ({ r with program := r.program ++ [.dual x.2] } : Record)) rfl (new := [])
      (by simp) (by simp)).trans (RotGrow.of_eq rfl rfl)
  · exact RotGrow.refl r

end Record

end SymPlGH.Paper.Section14Record
