module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCapStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNodePlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendStage
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14RecordPlusCloseFold
public import SymPlGH.Paper.Section14RecordPlusRunsR1
public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The expansion of the content of the merged face (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merge writes the content of the merged face in five steps (`Record.mgContent`): the content `xB` of the face
beyond rotated by the letters of `U S`, the content `xD` of the disk rotated by the letters before the near side of
`P`, the two juxtaposed, `S` closed against `c`, the result rotated by the letters of `V`; the dead root crossing may
then be closed (`Record.mergeCloseRoot`). On the expansions with markers, in any record `R` that extends the record
after the content is written and is well typed, the expansion of the new content is

`closeO o₆ (rotO o₅ (closeO o₃ (tensor (rotO o₁ xB) (rotO o₂ xD))))`

(`PlusCatalogue.rotO`, `PlusCatalogue.closeO`: a rotation `rotE` or a closing by `capStepM`, or nothing when the step
writes no node), with the ports of each step cut from the items of the target of the node it acts on
(`RotItems`, `CloseItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A rotation by the ports `Y`, the rest `C`, or none.** -/
def rotO : Option (List (ℕ × Bool) × List (ℕ × Bool)) → CExpr P.R.signature → CExpr P.R.signature
  | none, x => x
  | some YC, x => Cat.rotE ws x YC.1 YC.2

/-- **A closing by the pairing of `y` between the ports `A` and `B`, or none.** -/
def closeO : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) → CExpr P.R.signature → CExpr P.R.signature
  | none, x => x
  | some t, x => .comp x (Cat.capStepM ws t.1 t.2.1 t.2.2)

end PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The ports of a rotation by the first `n` letters of the items `t`**, the items `t'` of the target after it: the
items cut after `n` letters, `Y` the ports of the first part and `C` those of the rest, `t'` the rest then the first
part; no rotation leaves the items. -/
def RotItems (ws : WordProgram) (n : ℕ) (t : List Item) :
    Option (List (ℕ × Bool) × List (ℕ × Bool)) → List Item → Prop
  | none, t' => t' = t
  | some YC, t' => ∃ cY cC, splitItems ws n t = some (cY, cC) ∧ YC.1 = Cat.ports ws cY ∧ YC.2 = Cat.ports ws cC ∧
      t' = cC ++ cY

/-- **The ports of a closing at the letter `pos` of the items `t`**, the items `t'` of the target after it: the items
cut after `pos` letters and the rest after the letters of the string of a node `p` and its dual, `A` the ports of
the first part, `y` the flattened node `p` read backwards, `B` the ports of the last part, `t'` the first part then
the last; no closing leaves the items. -/
def CloseItems (ws : WordProgram) (pos : ℕ) (t : List Item) :
    Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) → List Item → Prop
  | none, t' => t' = t
  | some Ayb, t' => ∃ p c₁ c₂ d₁ d₂, p < ws.length ∧ splitItems ws pos t = some (c₁, c₂) ∧
      splitItems ws (2 * (ws.word p).length) c₂ = some (d₁, d₂) ∧
      itemsWord ws d₁ = ws.word p ++ WordNode.dualWord (ws.word p) ∧
      Ayb.1 = Cat.ports ws c₁ ∧ Ayb.2.1 = (Cat.flatAddr ws p, true) ∧ Ayb.2.2 = Cat.ports ws d₂ ∧ t' = c₁ ++ d₂


variable (K : RecordKit) {letters : List ℕ}

/-! ## The expansions of the nodes of the steps -/

section Steps

variable {R : Record}

theorem nodeTagged_of_plusAt {j : ℕ} {x : CExpr P.R.signature}
    (h : Record.plusAt Cat (Cat.legTag R.program) K R j = some x) : Record.nodeTagged Cat K R j = x := by
  unfold Record.nodeTagged; unfold Record.plusAt at h; rw [h]; rfl

theorem exprs_get_of_getElem? {j : ℕ} {e : ENode} (h : R.exprs[j]? = some e) :
    ∃ hj : j < R.exprs.length, R.exprs[j] = e := List.getElem?_eq_some_iff.mp h

/-- **The expansion of a rotation node** with its items. -/
theorem plusAt_rotate (hT : R.WellTyped K) {j a n : ℕ} (he : R.exprs[j]? = some (.rotate a n)) (ha : a < j)
    {x : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x) {ta : List Item}
    (hla : R.exprLegs K a = some ([], ta)) :
    ∃ cY cC, splitItems R.program n ta = some (cY, cC) ∧ R.exprLegs K j = some ([], cC ++ cY) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j =
        some (Cat.rotE R.program x (Cat.ports R.program cY) (Cat.ports R.program cC)) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, ite_true, hla, Option.bind_some, ite_true] at hlg'
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hlg'
  refine ⟨c.1, c.2, hc, by rw [hlg]; simp only [Prod.mk.injEq] at hce; rw [← hce.1, ← hce.2], ?_⟩
  unfold Record.plusAt
  rw [PlusCatalogue.plusFrom_rotate Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha]
  unfold Record.plusAt at hx
  rw [hx]; simp [hla, hc]

/-- **The expansion of a juxtaposition node** with its items. -/
theorem plusAt_juxt {j a b : ℕ} (he : R.exprs[j]? = some (.juxt a b)) (ha : a < j) (hb : b < j)
    {x y : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    (hy : Record.plusAt Cat (Cat.legTag R.program) K R b = some y) {ta tb : List Item}
    (hla : R.exprLegs K a = some ([], ta)) (hlb : R.exprLegs K b = some ([], tb)) :
    R.exprLegs K j = some ([], ta ++ tb) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j = some (.tensor x y) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  refine ⟨?_, ?_⟩
  · rw [exprLegs_eq K R j hj, hej]
    simp [ENode.legs, ha, hb, hla, hlb]
  · unfold Record.plusAt
    rw [PlusCatalogue.plusFrom_juxt Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha hb]
    unfold Record.plusAt at hx hy
    rw [hx, hy]; rfl

/-- **The expansion of a closing node** with its items. -/
theorem plusAt_close (hT : R.WellTyped K) {j a n p : ℕ} (he : R.exprs[j]? = some (.close a n p)) (ha : a < j)
    {x : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x) {ta : List Item}
    (hla : R.exprLegs K a = some ([], ta)) :
    ∃ c₁ c₂ d₁ d₂, splitItems R.program n ta = some (c₁, c₂) ∧
      splitItems R.program (2 * (R.program.word p).length) c₂ = some (d₁, d₂) ∧
      itemsWord R.program d₁ = R.program.word p ++ WordNode.dualWord (R.program.word p) ∧
      R.exprLegs K j = some ([], c₁ ++ d₂) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j =
        some (.comp x (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, true)
          (Cat.ports R.program d₂))) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, ite_true, hla, Option.bind_some] at hlg'
  obtain ⟨c, hc, hlg'⟩ := Option.bind_eq_some_iff.mp hlg'
  obtain ⟨d, hd, hlg'⟩ := Option.bind_eq_some_iff.mp hlg'
  split at hlg'
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hlg'
    refine ⟨c.1, c.2, d.1, d.2, hc, hd, hw, by rw [hlg, ← hlg'.1, ← hlg'.2], ?_⟩
    unfold Record.plusAt
    rw [PlusCatalogue.plusFrom_close (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha]
    unfold Record.plusAt at hx
    rw [hx]; simp [hla, hc, hd]
  · cases hlg'

/-- **A rotation step on the expansions**: the expansion of the new content is the old one rotated (`rotO`), with
the ports cut from its items. -/
theorem plusAt_rotO (hT : R.WellTyped K) {l : List (ℕ × Bool)} {c c' k : ℕ}
    (hcase : (l = [] ∧ c' = c) ∨ (l ≠ [] ∧ c < c' ∧ R.exprs[c']? = some (.rotate c k)))
    {x : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R c = some x) {t : List Item}
    (hl : R.exprLegs K c = some ([], t)) :
    ∃ o t', RotItems Cat R.program k t o t' ∧ (o = none ↔ l = []) ∧ R.exprLegs K c' = some ([], t') ∧
      Record.plusAt Cat (Cat.legTag R.program) K R c' = some (Cat.rotO R.program o x) := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hne, hlt, he⟩
  · exact ⟨none, t, rfl, by simp, hl, hx⟩
  · obtain ⟨cY, cC, hs, hl', hp⟩ := plusAt_rotate Cat K hT he hlt hx hl
    exact ⟨some (Cat.ports R.program cY, Cat.ports R.program cC), cC ++ cY, ⟨cY, cC, hs, rfl, rfl, rfl⟩,
      by simp [hne], hl', hp⟩

/-- **A closing step on the expansions** (`closeO`). -/
theorem plusAt_closeO (hT : R.WellTyped K) {S : List RItem} {c c' pos : ℕ}
    (hcase : (S = [] ∧ c' = c) ∨
      (S ≠ [] ∧ c < c' ∧ ∃ p₀, p₀ < R.program.length ∧ R.exprs[c']? = some (.close c pos p₀)))
    {x : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R c = some x) {t : List Item}
    (hl : R.exprLegs K c = some ([], t)) :
    ∃ o t', CloseItems Cat R.program pos t o t' ∧ (o = none ↔ S = []) ∧ R.exprLegs K c' = some ([], t') ∧
      Record.plusAt Cat (Cat.legTag R.program) K R c' = some (Cat.closeO R.program o x) := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hne, hlt, p₀, hp₀, he⟩
  · exact ⟨none, t, rfl, by simp, hl, hx⟩
  · obtain ⟨c₁, c₂, d₁, d₂, hs, hd, hw, hl', hp⟩ := plusAt_close Cat K hT he hlt hx hl
    exact ⟨some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂), c₁ ++ d₂,
      ⟨p₀, c₁, c₂, d₁, d₂, hp₀, hs, hd, hw, rfl, rfl, rfl, rfl⟩, by simp [hne], hl', hp⟩

end Steps

/-! ## The old contents -/

/-- **An old node of a record of a stage keeps an expansion in an extended record**, and its items. -/
theorem plusAt_old (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r R : Record} (hS : StageInv K letters r)
    (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hext : r.Extends R)
    {c : ℕ} (hc : c < r.exprs.length) :
    (∃ x, Record.plusAt Cat (Cat.legTag R.program) K R c = some x) ∧ R.exprLegs K c = r.exprLegs K c := by
  have hon := itemsOn_of_wellTyped hS.typed
  refine ⟨?_, exprLegs_extend hK hext hS.backward hS.exprsBelow hon c hc⟩
  obtain ⟨src, tgt, hlg, -⟩ := hS.typed c hc
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program)
      (Cat.idLeg r.program i j o a) [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨y, hy, -⟩ := PlusCatalogue.typed_fold r K (Cat.idLeg r.program) hleg hl hold hS.typed r.exprs [] [] 0
    rfl rfl rfl hcov (fun j la h => by simp at h) c (src, tgt) hlg
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.idLeg r.program) K (r.exprLegs K) r.exprs 0 List.Forall₂.nil) c
  rw [hy] at hrel
  obtain ⟨x, hx⟩ : ∃ x, (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none =
      some x := by
    revert hrel
    cases (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none with
    | none => intro h; cases h
    | some x => intro _; exact ⟨x, rfl⟩
  have hE := progExt_of_extends Cat hCat hS.backward hext
  obtain ⟨new, hn⟩ := hext.exprs
  have key := PlusCatalogue.plusFrom_ren hE (PlusCatalogue.legTag_legRen Cat hE.flat) K hK (r.exprLegs K)
    (R.exprLegs K) r.exprs new
    (fun j hj => exprLegs_extend hK hext hS.backward hS.exprsBelow hon j hj)
    (fun j _ x hx => hon j x hx) (fun i hi => hS.exprBackward i hi) hS.exprsBelow (fun e he => hcov e he) c hc
  exact ⟨_, by unfold Record.plusAt; rw [hn, key, hx]; rfl⟩

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The expansion of the content of the merged face**, with the form of the new content found and the new content
an expression node (`Record.nodeTagged_mgContent`). -/
theorem Record.nodeTagged_mgContent_form (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hcov : r.Covered Cat K)
    (hsh : MergeContentShape r i vis) {R : Record} (hR : (r.mgContent i vis ops).Extends R) (hT : R.WellTyped K) :
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₁ t₂ t₄ t₅ : List Item),
      R.exprLegs K (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], tB) ∧
      R.exprLegs K (r.contentOf (r.faceIdx i)) = some ([], tD) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length tB o₁ t₁ ∧
      (o₁ = none ↔ r.mgU i ++ r.mgS i vis = []) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length tD o₂ t₂ ∧
      (o₂ = none ↔ r.mgDiskPre i vis = []) ∧
      CloseItems Cat R.program (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length (t₁ ++ t₂)
        o₃ t₄ ∧
      (o₃ = none ↔ r.mgS i vis = []) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgV i vis).map r.itemPair)).length t₄ o₅ t₅ ∧
      (o₅ = none ↔ r.mgV i vis = []) ∧
      R.exprLegs K ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], t₅) ∧
      Record.nodeTagged Cat K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        Cat.rotO R.program o₅ (Cat.closeO R.program o₃
          (.tensor (Cat.rotO R.program o₁ (Record.nodeTagged Cat K R (r.contentOf (r.faceIdx (r.graph.mgKz i)))))
            (Cat.rotO R.program o₂ (Record.nodeTagged Cat K R (r.contentOf (r.faceIdx i)))))) ∧
      (r.mgContent i vis ops).HasForm ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) ∧
      (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) < (r.mgContent i vis ops).exprs.length ∧
      Record.plusAt Cat (Cat.legTag R.program) K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        some (Record.nodeTagged Cat K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))) ∧
      r.Extends (r.mgContent i vis ops) := by
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  set U := r.mgU i with hU
  set S := r.mgS i vis with hSd
  set V := r.mgV i vis with hV
  set DP := r.mgDiskPre i vis with hDP
  set l₁ := (U ++ S).map r.itemPair with hl₁
  set l₂ := DP.map r.itemPair with hl₂
  set l₃ := V.map r.itemPair with hl₃
  set pos := (itemsString r.program ((V ++ U).map r.itemPair)).length with hpos
  have hBD : fB ≠ fD := hsh.fB_ne
  obtain ⟨fmB, hfrB⟩ := faceRot_of_stage hS hF hsh.fB_lt
  obtain ⟨fmD, hfrD⟩ := faceRot_of_stage hS hF hsh.fD_lt
  have hfoB := hfrB.form
  have hfoD := hfrD.form
  obtain ⟨hhB, hnB⟩ := Record.hasForm_of_formOfNode hfoB
  obtain ⟨hhD, hnD⟩ := Record.hasForm_of_formOfNode hfoD
  have hcB : r.contentOf fB < r.exprs.length := hnB ▸ hfrB.sound.1
  have hcD : r.contentOf fD < r.exprs.length := hnD ▸ hfrD.sound.1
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
  -- the items of the two faces
  have hmemB : r.faces[fB]'hsh.fB_lt ∈ r.faces := List.getElem_mem _
  have hmemD : r.faces[fD]'hsh.fD_lt ∈ r.faces := List.getElem_mem _
  have hFB : r.faces[fB]'hsh.fB_lt = r.mgFB i := by
    simp only [Record.mgFB]; rw [List.getD_eq_getElem _ _ hsh.fB_lt]
  have hFD : r.faces[fD]'hsh.fD_lt = r.mgFD i := by
    simp only [Record.mgFD]; rw [List.getD_eq_getElem _ _ hsh.fD_lt]
  have hitB : ∀ it ∈ U ++ S ++ V, it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmemB (by rw [hFB, Record.faceReading_mgFB r i vis]; exact hit))
  have hitD : ∀ it ∈ DP, it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmemD (by
      rw [hFD, Record.reading_mgFD_split r i vis]; exact List.mem_append_left _ hit))
  have hl₂lt : ∀ x ∈ l₂, x.1 < r.program.length := fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hitD it hit
  have hl₃lt : ∀ x ∈ l₃, x.1 < r.program.length := fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hitB it (List.mem_append_right _ hit)
  -- step 1
  obtain ⟨c₁, h1⟩ := Record.rotBy_out ops r hsh.fB_lt hfoB hcB l₁
  set r₁ := r.rotBy ops fB l₁ with hr₁
  have hD1 : r₁.contentOf fD = r.contentOf fD := h1.other fD (Ne.symm hBD)
  obtain ⟨fmD1, hfoD1, -⟩ := Record.formOfNode_of_hasForm (s := r₁) (c := r₁.contentOf fD)
    (by rw [hD1]; exact h1.forms _ (Ne.symm hcBD) hhD)
  have hcD1 : r₁.contentOf fD < r₁.exprs.length := by
    rw [hD1]; exact lt_of_lt_of_le hcD h1.ext.length_le
  -- step 2
  obtain ⟨c₂, h2⟩ := Record.rotBy_out ops r₁ (by rw [h1.facesLen]; exact hsh.fD_lt) hfoD1 hcD1 l₂
  set r₂ := r₁.rotBy ops fD l₂ with hr₂
  rw [hD1] at h2
  have hc1D : c₁ ≠ r.contentOf fD := by
    rcases h1.node with ⟨-, hc, -⟩ | ⟨-, -, hle, -⟩
    · rw [hc]; exact hcBD
    · omega
  have hc12 : c₁ ≠ c₂ := by
    rcases h2.node with ⟨-, hc, -⟩ | ⟨-, -, hle, -⟩
    · rw [hc]; exact hc1D
    · have := h1.lt; omega
  have hB2 : r₂.contentOf fB = c₁ := (h2.other fB hBD).trans h1.content
  have hD2 : r₂.contentOf fD = c₂ := h2.content
  obtain ⟨f₁, hfo1, -⟩ := Record.formOfNode_of_hasForm (s := r₂) (c := r₂.contentOf fB)
    (by rw [hB2]; exact h2.forms _ hc1D h1.form)
  obtain ⟨f₂, hfo2, -⟩ := Record.formOfNode_of_hasForm (s := r₂) (c := r₂.contentOf fD) (by rw [hD2]; exact h2.form)
  have hlt1 : r₂.contentOf fB < r₂.exprs.length := by rw [hB2]; exact lt_of_lt_of_le h1.lt h2.ext.length_le
  have hlt2 : r₂.contentOf fD < r₂.exprs.length := by rw [hD2]; exact h2.lt
  -- step 3
  obtain ⟨c₃, h3⟩ := Record.mgJuxt_out ops r₂ (by rw [h2.facesLen, h1.facesLen]; exact hsh.fB_lt) hfo1 hfo2 hlt1 hlt2
    (by rw [hB2, hD2]; exact hc12)
  set r₃ := r₂.mgJuxt ops fB fD with hr₃
  rw [hB2, hD2] at h3
  have hfaces3 : r₃.faces.length = r.faces.length := by rw [h3.facesLen, h2.facesLen, h1.facesLen]
  have hext03 : r.Extends r₃ := (h1.ext.trans_mg h2.ext).trans_mg h3.ext
  -- step 4
  have hunf : r.mgContent i vis ops = (match S with
      | [it] => r₃.mgClose fB pos it.node (r.itemInv it)
      | _ => r₃).rotBy ops fB l₃ := rfl
  have hSlen : S.length ≤ 1 := by rw [hSd]; unfold Record.mgS; split <;> simp
  obtain ⟨r₄, hr₄, c₄, hext4, hfaces4, hB4, hform4, hlt4, hcase4⟩ : ∃ r₄ : Record,
      r.mgContent i vis ops = r₄.rotBy ops fB l₃ ∧ ∃ c₄, r₃.Extends r₄ ∧ r₄.faces.length = r₃.faces.length ∧
        r₄.contentOf fB = c₄ ∧ r₄.HasForm c₄ ∧ c₄ < r₄.exprs.length ∧
        ((S = [] ∧ c₄ = c₃) ∨
          (S ≠ [] ∧ c₃ < c₄ ∧ ∃ p₀, p₀ < r₄.program.length ∧ r₄.exprs[c₄]? = some (.close c₃ pos p₀))) := by
    obtain hS0 | ⟨it, hS1⟩ : S = [] ∨ ∃ it, S = [it] := by
      rcases h : S with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl⟩
      · rw [h] at hSlen; simp at hSlen
    · refine ⟨r₃, by rw [hunf, hS0], c₃, Record.extends_refl_mg _, rfl, h3.content, h3.form, h3.lt,
        Or.inl ⟨hS0, rfl⟩⟩
    · obtain ⟨g, hg, -⟩ := Record.formOfNode_of_hasForm (s := r₃) (c := r₃.contentOf fB)
        (by rw [h3.content]; exact h3.form)
      have hlt3 : r₃.contentOf fB < r₃.exprs.length := by rw [h3.content]; exact h3.lt
      obtain ⟨c₄, h4⟩ := Record.mgClose_out r₃ (by rw [hfaces3]; exact hsh.fB_lt) hg hlt3 pos it.node (r.itemInv it)
      rw [h3.content] at h4
      have hitp : it.node < r₃.program.length := by
        have := hitB it (by rw [hS1]; simp)
        exact lt_of_lt_of_le this hext03.programLength_le
      obtain ⟨p₀, hp₀, he₀⟩ := h4.node
      exact ⟨_, by rw [hunf, hS1], c₄, h4.ext, h4.facesLen, h4.content, h4.form, h4.lt,
        Or.inr ⟨by rw [hS1]; simp, h4.ltC, p₀, hp₀ hitp, he₀⟩⟩
  -- step 5
  obtain ⟨g₄, hg₄, -⟩ := Record.formOfNode_of_hasForm (s := r₄) (c := r₄.contentOf fB) (by rw [hB4]; exact hform4)
  obtain ⟨c₅, h5⟩ := Record.rotBy_out ops r₄ (by rw [hfaces4, hfaces3]; exact hsh.fB_lt) hg₄
    (by rw [hB4]; exact hlt4) l₃
  rw [hB4] at h5
  have hc5 : (r.mgContent i vis ops).contentOf fB = c₅ := by rw [hr₄]; exact h5.content
  rw [hr₄] at hR
  have hext04 : r.Extends r₄ := hext03.trans_mg hext4
  -- in `R`
  have hR4 : r₄.Extends R := h5.ext.trans_mg hR
  have hR3 : r₃.Extends R := hext4.trans_mg hR4
  have hR2 : r₂.Extends R := h3.ext.trans_mg hR3
  have hR1 : r₁.Extends R := h2.ext.trans_mg hR2
  have hR0 : r.Extends R := h1.ext.trans_mg hR1
  obtain ⟨⟨xB, hxB⟩, hlB⟩ := plusAt_old Cat K hCat hK hS hcov hl hold hR0 hcB
  obtain ⟨⟨xD, hxD⟩, hlD⟩ := plusAt_old Cat K hCat hK hS hcov hl hold hR0 hcD
  obtain ⟨itsB, hitsB, -⟩ := hS.contentItems _ hmemB
  obtain ⟨itsD, hitsD, -⟩ := hS.contentItems _ hmemD
  have hlB' : R.exprLegs K (r.contentOf fB) = some ([], itsB.flatten) := by
    rw [hlB, hcont fB hsh.fB_lt]; exact hitsB
  have hlD' : R.exprLegs K (r.contentOf fD) = some ([], itsD.flatten) := by
    rw [hlD, hcont fD hsh.fD_lt]; exact hitsD
  -- the rotation of the content beyond
  obtain ⟨o₁, t₁, hI1, ho1, hL1, hP1⟩ := plusAt_rotO Cat K hT (l := l₁)
    (k := (itemsString r.program l₁).length) (by
      rcases h1.node with ⟨h0, hc, -⟩ | ⟨hne, hlt, -, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · exact Or.inr ⟨hne, hlt, hR1.getElem?_mg he⟩) hxB hlB'
  -- the rotation of the disk
  have hk2 : itemsString r₁.program l₂ = itemsString r.program l₂ := by
    obtain ⟨more, hm⟩ := h1.ext.program; rw [hm]; exact itemsString_append_prog _ _ _ hl₂lt
  obtain ⟨o₂, t₂, hI2, ho2, hL2, hP2⟩ := plusAt_rotO Cat K hT (l := l₂)
    (k := (itemsString r.program l₂).length) (by
      rcases h2.node with ⟨h0, hc, -⟩ | ⟨hne, hlt, -, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · rw [hk2] at he; exact Or.inr ⟨hne, hlt, hR2.getElem?_mg he⟩) hxD hlD'
  -- the juxtaposition
  obtain ⟨hL3, hP3⟩ := plusAt_juxt Cat K (hR3.getElem?_mg h3.node) h3.ltB h3.ltD hP1 hP2 hL1 hL2
  -- the closing
  obtain ⟨o₃, t₄, hI3, ho3, hL4, hP4⟩ := plusAt_closeO Cat K hT (S := S) (pos := pos) (by
      rcases hcase4 with ⟨h0, hc⟩ | ⟨hne, hlt, p₀, hp₀, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · exact Or.inr ⟨hne, hlt, p₀, lt_of_lt_of_le hp₀ hR4.programLength_le, hR4.getElem?_mg he⟩) hP3 hL3
  -- the last rotation
  have hk5 : itemsString r₄.program l₃ = itemsString r.program l₃ := by
    obtain ⟨more, hm⟩ := hext04.program; rw [hm]; exact itemsString_append_prog _ _ _ hl₃lt
  obtain ⟨o₅, t₅, hI5, ho5, hL5, hP5⟩ := plusAt_rotO Cat K hT (l := l₃)
    (k := (itemsString r.program l₃).length) (by
      rcases h5.node with ⟨h0, hc, -⟩ | ⟨hne, hlt, -, he⟩
      · exact Or.inl ⟨h0, hc⟩
      · rw [hk5] at he; exact Or.inr ⟨hne, hlt, hR.getElem?_mg he⟩) hP4 hL4
  refine ⟨o₁, o₂, o₅, o₃, itsB.flatten, itsD.flatten, t₁, t₂, t₄, t₅, hlB', hlD', hI1, ?_, hI2, ?_, hI3, ho3, hI5,
    ?_, by rw [hc5]; exact hL5, ?_, by rw [hc5, hr₄]; exact h5.form, by rw [hc5, hr₄]; exact h5.lt,
    by rw [hc5, hP5, nodeTagged_of_plusAt Cat K hP5], by rw [hr₄]; exact hext04.trans_mg h5.ext⟩
  · rw [ho1, hl₁, List.map_eq_nil_iff]
  · rw [ho2, hl₂, List.map_eq_nil_iff]
  · rw [ho5, hl₃, List.map_eq_nil_iff]
  · rw [hc5, nodeTagged_of_plusAt Cat K hP5, nodeTagged_of_plusAt Cat K hxB, nodeTagged_of_plusAt Cat K hxD]

/-- **The expansion of the content of the merged face** in a well-typed record `R` that extends the record after
the content is written (see the head of the file). -/
theorem Record.nodeTagged_mgContent (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hcov : r.Covered Cat K)
    (hsh : MergeContentShape r i vis) {R : Record} (hR : (r.mgContent i vis ops).Extends R) (hT : R.WellTyped K) :
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₁ t₂ t₄ t₅ : List Item),
      R.exprLegs K (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], tB) ∧
      R.exprLegs K (r.contentOf (r.faceIdx i)) = some ([], tD) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length tB o₁ t₁ ∧
      (o₁ = none ↔ r.mgU i ++ r.mgS i vis = []) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length tD o₂ t₂ ∧
      (o₂ = none ↔ r.mgDiskPre i vis = []) ∧
      CloseItems Cat R.program (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length (t₁ ++ t₂)
        o₃ t₄ ∧
      (o₃ = none ↔ r.mgS i vis = []) ∧
      RotItems Cat R.program (itemsString r.program ((r.mgV i vis).map r.itemPair)).length t₄ o₅ t₅ ∧
      (o₅ = none ↔ r.mgV i vis = []) ∧
      R.exprLegs K ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], t₅) ∧
      Record.nodeTagged Cat K R ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        Cat.rotO R.program o₅ (Cat.closeO R.program o₃
          (.tensor (Cat.rotO R.program o₁ (Record.nodeTagged Cat K R (r.contentOf (r.faceIdx (r.graph.mgKz i)))))
            (Cat.rotO R.program o₂ (Record.nodeTagged Cat K R (r.contentOf (r.faceIdx i)))))) := by
  obtain ⟨o₁, o₂, o₅, o₃, tB, tD, t₁, t₂, t₄, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, -, -, -, -⟩ :=
    Record.nodeTagged_mgContent_form Cat K ops hl hold hCat hK hS hF hcov hsh hR hT
  exact ⟨o₁, o₂, o₅, o₃, tB, tD, t₁, t₂, t₄, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩

end SymPlGH.Paper.Section14Record
