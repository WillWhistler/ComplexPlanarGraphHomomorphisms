module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClosePlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseRuns
public import SymPlGH.Paper.Section14RecordMoveM2InvRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendStage
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvNodes
public import SymPlGH.Paper.Section14RecordDetachedItems

/-!
# The diagram after the closing against the crossing `K₀` (proof of Lemma 14.8)

Let `r₀` be the record with the crossing `K₀` over a leg that ends nowhere, its near and far sides read in the face
`f₀` of the content `top` (`Record.StubSides`), `r₁` the record without it (`Record.StubAt`), and `r'` the record after
the closing (`m2CloseStage`). Away from the face `f₀` the diagram of `r'` is that of `r₀`: the same faces, contents
(their expansions renamed), readings and trees but the crossing `K₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The expansion with markers depends only on the program and the expressions.** -/
theorem nodeTagged_congr {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := by
  funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]

/-- **The facts of the closing against the crossing `K₀`.** -/
structure Record.CloseHyp (Cat : PlusCatalogue P) (K : RecordKit) (r₀ r₁ : Record) (K₀ y top c₀ : ℕ) : Prop where
  stub : Record.StubAt r₀ r₁ K₀ y
  sides : Record.StubSides r₀ K₀ y top c₀
  core : RunInvCore K r₁
  cat : Cat.FlatRename
  kit : K.DetachedLocal
  cov : Record.Covered Cat K r₁
  hy : y < r₁.program.length

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ : ℕ} (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
include H

/-- The record after the closing. -/
abbrev r' (_ : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) : Record := m2CloseStage true top c₀ y r₁

theorem progC : H.r'.program = r₁.program ++ [.dual y] := rfl

theorem extends' : r₁.Extends H.r' := m2CloseStage_extends top c₀ y r₁

theorem facesLenC : H.r'.faces.length = r₀.faces.length := by
  show (r₁.faces.map _).length = _; rw [List.length_map, H.stub.facesLen]

theorem tagged0 : Record.nodeTagged Cat K r₀ = Record.nodeTagged Cat K r₁ :=
  (nodeTagged_congr H.stub.program H.stub.exprs).symm

theorem ren : ProgRename (Cat.plusProgram r₁.program) (Cat.plusProgram H.r'.program) (extRen Cat r₁ H.r') :=
  PlusCatalogue.plusProgram_progRename _ (progExt_of_extends Cat H.cat H.core.backward H.extends').flat

/-- The expansions of the old nodes, renamed. -/
theorem taggedOld {c : ℕ} (hc : c < r₁.exprs.length) :
    Record.nodeTagged Cat K H.r' c = renameP (extRen Cat r₁ H.r') (Record.nodeTagged Cat K r₀ c) := by
  rw [H.tagged0]
  exact nodeTagged_extendOf H.cat H.kit H.core.backward H.core.typed H.core.exprsBelow H.core.exprBackward H.cov
    H.extends' hc

theorem face_getD {f : ℕ} (hf : f < r₁.faces.length) : H.r'.faces.getD f ([], [], 0) =
    (if (r₁.faces.getD f ([], [], 0)).2.2 = top then
      ((r₁.faces.getD f ([], [], 0)).1, (r₁.faces.getD f ([], [], 0)).2.1, r₁.exprs.length + 1)
    else r₁.faces.getD f ([], [], 0)) := by
  show (r₁.faces.map _).getD f _ = _
  rw [List.getD_eq_getElem _ _ (by simpa using hf), List.getD_eq_getElem _ _ hf, List.getElem_map]

end Record.CloseHyp

/-! ## Bounds from the invariants of the run -/

section Bounds

variable {r : Record}

theorem itemNode_lt_core (hI : RunInvCore K r) {it : RItem} (hit : it ∈ r.allItems) :
    it.node < r.program.length := by
  have := hI.itemsOfTrees it hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp this
  rw [RTree.ritems_eq] at hit
  obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit
  cases y with
  | inr c => simp at hy'
  | inl it' =>
    simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
    subst hy'
    have ht' : t ∈ r.trees := ht
    exact (RTree.citems_facts t (hI.treesBelow t ht') _ hy).2

theorem crossNode_lt_core (hI : RunInvCore K r) {κ p : ℕ} (hc : (κ, p) ∈ Record.crossingItems r) :
    p < r.program.length := by
  unfold Record.crossingItems at hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact RTree.crossKN_below t (hI.treesBelow t ht) _ hc

theorem readNode_lt_core (hI : RunInvCore K r) {κ p d : ℕ} (hc : (κ, p, d) ∈ Record.readoutItems r) :
    p < r.program.length := by
  unfold Record.readoutItems at hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact RTree.readKND_below t (hI.treesBelow t ht) _ hc

theorem content_lt_core (hI : RunInvCore K r) {f : ℕ} (hf : f < r.faces.length) :
    Record.faceContent r f < r.exprs.length := by
  obtain ⟨tgt, ht⟩ := hI.contentLegs (r.faces.getD f ([], [], 0))
    (by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem hf)
  exact lt_of_exprLegs_some ht

end Bounds

/-- **The place of the two sides of `K₀`**, unpacked from `Record.StubSides`. -/
structure Record.CloseAt (r₀ : Record) (K₀ y top c₀ f₀ : ℕ) (I₁ I₂ : List RItem) : Prop where
  ok : f₀ < r₀.faces.length
  isTop : Record.faceContent r₀ f₀ = top
  uniq : ∀ f < r₀.faces.length, Record.faceContent r₀ f = top → f = f₀
  other : ∀ f, f ≠ f₀ → ∀ it ∈ (r₀.faces.getD f ([], [], 0)).2.1.flatten, stubTest K₀ it = false
  reading : Record.faceReading (r₀.faces.getD f₀ ([], [], 0)) = I₁ ++ [⟨K₀, some false, y⟩, ⟨K₀, some true, y⟩] ++ I₂
  fresh : ∀ it ∈ I₁ ++ I₂, stubTest K₀ it = false
  len : (I₁.map fun it => (r₀.program.word it.node).length).sum = c₀

theorem Record.StubSides.closeAt {r₀ : Record} {K₀ y top c₀ : ℕ} (h : Record.StubSides r₀ K₀ y top c₀) :
    ∃ f₀ I₁ I₂, Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂ := by
  obtain ⟨f₀, hf, ht, hu, ho, I₁, I₂, hr, hfr, hl⟩ := h
  exact ⟨f₀, I₁, I₂, hf, ht, hu, ho, hr, hfr, hl⟩

theorem filter_stub_flatten {K₀ : ℕ} {L : List (List RItem)} (h : ∀ it ∈ L.flatten, stubTest K₀ it = false) :
    L.map (List.filter fun it => !stubTest K₀ it) = L := by
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro l hl
  apply List.filter_eq_self.mpr
  intro it hit
  have := h it (List.mem_flatten.mpr ⟨l, hl, hit⟩)
  simp [this]

theorem flatten_map_filter {α : Type} (p : α → Bool) : ∀ L : List (List α),
    (L.map (List.filter p)).flatten = L.flatten.filter p
  | [] => rfl
  | l :: L => by
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.filter_append, flatten_map_filter p L]

theorem faceReading_filter (F : List ℕ × List (List RItem) × ℕ) (K₀ : ℕ) :
    Record.faceReading (F.1, F.2.1.map (List.filter fun it => !stubTest K₀ it), F.2.2) =
      (Record.faceReading F).filter fun it => !stubTest K₀ it := by
  unfold Record.faceReading
  simp only
  rw [← List.map_reverse, flatten_map_filter]

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
include H C

theorem lt₁ : f₀ < r₁.faces.length := by rw [H.stub.facesLen]; exact C.ok

theorem content_ne {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) : Record.faceContent r₁ f ≠ top := by
  rw [H.stub.content]; exact fun e => hne (C.uniq f hf e)

theorem content_old {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) :
    Record.faceContent H.r' f = Record.faceContent r₀ f := by
  have hf₁ : f < r₁.faces.length := by rw [H.stub.facesLen]; exact hf
  have hn := H.content_ne C hf hne
  unfold Record.faceContent at hn ⊢
  rw [H.face_getD hf₁, if_neg hn]
  exact H.stub.content f

theorem content_f₀ : Record.faceContent H.r' f₀ = r₁.exprs.length + 1 := by
  unfold Record.faceContent
  have ht : (r₁.faces.getD f₀ ([], [], 0)).2.2 = top := by
    have := H.stub.content f₀; unfold Record.faceContent at this; rw [this]; exact C.isTop
  rw [H.face_getD (H.lt₁ C), if_pos ht]

theorem top_lt : top < r₁.exprs.length := by
  rw [← C.isTop, ← H.stub.content f₀]; exact content_lt_core H.core (H.lt₁ C)

theorem tagged_old {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) :
    Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f) =
      renameP (extRen Cat r₁ H.r') (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f)) := by
  rw [H.content_old C hf hne]
  apply H.taggedOld
  rw [← H.stub.content f]; exact content_lt_core H.core (by rw [H.stub.facesLen]; exact hf)

theorem items_old {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) :
    (H.r'.faces.getD f ([], [], 0)).2.1 = (r₀.faces.getD f ([], [], 0)).2.1 := by
  have hf₁ : f < r₁.faces.length := by rw [H.stub.facesLen]; exact hf
  rw [H.face_getD hf₁, if_neg (by have := H.content_ne C hf hne; unfold Record.faceContent at this; exact this),
    H.stub.items f]
  exact filter_stub_flatten (C.other f hne)

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
include H

theorem prog0 : H.r'.program = r₀.program ++ [.dual y] := by rw [H.progC, H.stub.program]

theorem len0 : r₁.program.length = r₀.program.length := by rw [H.stub.program]

theorem itemLen_eq {q : ℕ} (hq : q < r₀.program.length) : Record.itemLen Cat H.r' q = Record.itemLen Cat r₀ q :=
  itemLen_extend Cat ⟨_, H.prog0⟩ hq

theorem crossings' : Record.crossingItems H.r' = (Record.crossingItems r₀).filter fun c => c.1 != K₀ := by
  rw [← H.stub.crossings]; rfl

theorem readouts' : Record.readoutItems H.r' = Record.readoutItems r₀ := by
  rw [← H.stub.readouts]; rfl

theorem invs' (κ : ℕ) (hκ : κ ≠ K₀) : (Record.crossingInvs H.r').lookup κ = (Record.crossingInvs r₀).lookup κ := by
  rw [← H.stub.invs κ hκ]; rfl

theorem sideDual' (κ c : ℕ) (hκ : κ ≠ K₀) : Record.sideDual H.r' κ c = Record.sideDual r₀ κ c := by
  unfold Record.sideDual; rw [H.invs' κ hκ]

theorem itemNode_lt {it : RItem} (hit : it ∈ r₀.allItems) (hs : stubTest K₀ it = false) :
    it.node < r₀.program.length := by
  rw [← H.len0]
  apply itemNode_lt_core H.core
  unfold Record.allItems at hit ⊢
  obtain ⟨F, hF, hin⟩ := List.mem_flatMap.mp hit
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  have hi₁ : i < r₁.faces.length := by rw [H.stub.facesLen]; exact hi
  have e := H.stub.items i
  rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi] at e
  refine List.mem_flatMap.mpr ⟨_, List.getElem_mem hi₁, ?_⟩
  rw [e, flatten_map_filter]
  exact List.mem_filter.mpr ⟨hin, by simp [hs]⟩

theorem crossNode_lt {κ p : ℕ} (hc : (κ, p) ∈ Record.crossingItems r₀) : p < r₀.program.length := by
  by_cases hκ : κ = K₀
  · subst hκ; rw [H.stub.crossUniq p hc, ← H.len0]; exact H.hy
  · rw [← H.len0]; apply crossNode_lt_core H.core (κ := κ)
    rw [H.stub.crossings]; exact List.mem_filter.mpr ⟨hc, by simpa using hκ⟩

theorem readNode_lt {κ p d : ℕ} (hc : (κ, p, d) ∈ Record.readoutItems r₀) : p < r₀.program.length := by
  rw [← H.len0]; apply readNode_lt_core H.core (κ := κ) (d := d); rw [H.stub.readouts]; exact hc

theorem readoutPairs_eq : ∀ (d p : ℕ), p < r₀.program.length → ∀ off,
    Record.readoutPairs Cat H.r' p d off = Record.readoutPairs Cat r₀ p d off
  | 0, _, _, _ => rfl
  | d + 1, p, hp, off => by
    have hB : Backward r₀.program := by rw [← H.stub.program]; exact H.core.backward
    simp only [Record.readoutPairs]
    have hn : nodeAt H.r'.program p = nodeAt r₀.program p := by unfold nodeAt; rw [H.prog0, getD_prefix hp]
    rw [hn]
    cases hc : nodeAt r₀.program p with
    | cat l x =>
      have hlx : l < p ∧ x < p := by
        have := hB p hp; unfold nodeAt at hc; rw [List.getD_eq_getElem _ _ hp] at hc; rw [hc] at this; exact this
      simp only []
      have hn' : nodeAt H.r'.program l = nodeAt r₀.program l := by unfold nodeAt; rw [H.prog0, getD_prefix (by omega)]
      rw [hn']
      cases hc' : nodeAt r₀.program l with
      | cat dx z =>
        have hdz : dx < l ∧ z < l := by
          have := hB l (by omega); unfold nodeAt at hc'; rw [List.getD_eq_getElem _ _ (by omega)] at hc'
          rw [hc'] at this; exact this
        simp only []
        rw [H.itemLen_eq (by omega), H.itemLen_eq (by omega), H.itemLen_eq (by omega),
          readoutPairs_eq d z (by omega)]
      | _ => rfl
    | _ => rfl

variable (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
include C

theorem reading_f₀ : Record.faceReading (H.r'.faces.getD f₀ ([], [], 0)) = I₁ ++ I₂ := by
  have ht : (r₁.faces.getD f₀ ([], [], 0)).2.2 = top := by
    have := H.stub.content f₀; unfold Record.faceContent at this; rw [this]; exact C.isTop
  rw [H.face_getD (H.lt₁ C), if_pos ht]
  have e : ((r₁.faces.getD f₀ ([], [], 0)).1, (r₁.faces.getD f₀ ([], [], 0)).2.1, r₁.exprs.length + 1) =
      ((r₀.faces.getD f₀ ([], [], 0)).1,
        (r₀.faces.getD f₀ ([], [], 0)).2.1.map (List.filter fun it => !stubTest K₀ it), r₁.exprs.length + 1) := by
    rw [H.stub.darts, H.stub.items]
  rw [e]
  have e2 := faceReading_filter ((r₀.faces.getD f₀ ([], [], 0)).1, (r₀.faces.getD f₀ ([], [], 0)).2.1,
    r₁.exprs.length + 1) K₀
  simp only at e2
  rw [e2]
  have e3 : Record.faceReading ((r₀.faces.getD f₀ ([], [], 0)).1, (r₀.faces.getD f₀ ([], [], 0)).2.1,
      r₁.exprs.length + 1) = Record.faceReading (r₀.faces.getD f₀ ([], [], 0)) := rfl
  rw [e3, C.reading, List.filter_append, List.filter_append]
  have h1 : I₁.filter (fun it => !stubTest K₀ it) = I₁ :=
    List.filter_eq_self.mpr fun it hit => by simp [C.fresh it (List.mem_append_left _ hit)]
  have h2 : I₂.filter (fun it => !stubTest K₀ it) = I₂ :=
    List.filter_eq_self.mpr fun it hit => by simp [C.fresh it (List.mem_append_right _ hit)]
  rw [h1, h2]
  simp [stubTest]

end Record.CloseHyp

/-! ## The content of the face `f₀` after the closing -/

/-- **The cut of the closing**: the items of the old content, split at the closing. -/
structure Record.CloseCut (K : RecordKit) (r₁ : Record) (y top c₀ : ℕ) (T : List Item)
    (cc ee : List Item × List Item) : Prop where
  legs : r₁.exprLegs K top = some ([], T)
  cut₁ : splitItems r₁.program c₀ T = some cc
  cut₂ : splitItems r₁.program (2 * (r₁.program.word y).length) cc.2 = some ee
  word : itemsWord r₁.program ee.1 = WordNode.dualWord (r₁.program.word y) ++ r₁.program.word y

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)

/-- The old content, renamed into the program after the closing. -/
abbrev Xr : CExpr P.R.signature := renameP (extRen Cat r₁ H.r') (Record.nodeTagged Cat K r₀ top)

/-- The ports before the closed letters. -/
abbrev pA (cc : List Item × List Item) : List (ℕ × Bool) := Cat.ports H.r'.program cc.1

/-- The ports after the closed letters. -/
abbrev pB (ee : List Item × List Item) : List (ℕ × Bool) := Cat.ports H.r'.program ee.2

/-- The port of the pairing: the node for `Y^∨`, dualized. -/
abbrev pY : ℕ × Bool := (Cat.flatAddr H.r'.program r₁.program.length, true)

/-- The identities around the pairing. -/
abbrev Qc (cc ee : List Item × List Item) : CExpr P.R.signature :=
  Cat.capStepM H.r'.program (H.pA cc) H.pY (H.pB ee)

/-- The program of the expansion after the closing. -/
abbrev W' : WordProgram := Cat.plusProgram H.r'.program

/-- **The letter of the old diagram that a letter of the new one goes back to**: in the face `f₀` the letter of the
old content that a letter of the closing continues (`PlusCatalogue.closeBack`); elsewhere the letter itself. -/
def backW (f₀ : ℕ) (cc ee : List Item × List Item) : WPos → WPos
  | .content f x => if f = f₀ then .content f (Cat.closeBack H.r'.program H.Xr (H.pA cc) H.pY (H.pB ee) x)
      else .content f x
  | .side κ c k => .side κ c k

/-- **The letter of the new diagram that a letter of the old one goes to**: a side of `K₀` to the letter of the old
content that it was read at; every other letter to itself. -/
def gW (f₀ : ℕ) (cc : List Item × List Item) : WPos → WPos
  | .content f x => .content f x
  | .side κ c k => if κ = K₀ ∧ c < 2 then
      .content f₀ ((tgtL H.W' H.Xr 0).getD
        (Cat.pLen H.r'.program (H.pA cc) + (if c = 0 then k else Cat.plen H.r'.program H.pY + k)) (0, 0))
      else .side κ c k

variable {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
include H U hsome

theorem tagged_top (htop : top < r₁.exprs.length) :
    Record.nodeTagged Cat K H.r' (r₁.exprs.length + 1) = .comp H.Xr (H.Qc cc ee) := by
  have := nodeTagged_closeContent H.cat H.kit H.core.backward H.core.typed H.core.exprsBelow H.core.exprBackward
    H.cov htop U.legs U.cut₁ U.cut₂ hsome
  rw [this, Record.CloseHyp.Xr, H.tagged0]

end Record.CloseHyp

theorem length_itemWord' (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord
  split <;> simp [length_crossWord, WordNode.dualWord]

theorem length_flatMap_itemWordC (r : Record) (l : List RItem) :
    (l.flatMap r.itemWord).length = (l.map fun it => (r.program.word it.node).length).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp [List.flatMap_cons, length_itemWord', ih]

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
include H U

theorem itemsOn_T : ∀ it ∈ T, it.InProgram r₁.program := fun it hit =>
  itemsOn_of_wellTyped H.core.typed top _ U.legs it (by simpa using hit)

theorem itemsOn_cc : (∀ it ∈ cc.1, it.InProgram r₁.program) ∧ ∀ it ∈ cc.2, it.InProgram r₁.program := by
  obtain ⟨hcT, -⟩ := splitItems_spec' _ _ _ _ U.cut₁
  exact ⟨fun it hit => H.itemsOn_T U it (by rw [hcT]; simp [hit]),
    fun it hit => H.itemsOn_T U it (by rw [hcT]; simp [hit])⟩

theorem itemsOn_ee : (∀ it ∈ ee.1, it.InProgram r₁.program) ∧ ∀ it ∈ ee.2, it.InProgram r₁.program := by
  obtain ⟨hcT, -⟩ := splitItems_spec' _ _ _ _ U.cut₂
  exact ⟨fun it hit => (H.itemsOn_cc U).2 it (by rw [hcT]; simp [hit]),
    fun it hit => (H.itemsOn_cc U).2 it (by rw [hcT]; simp [hit])⟩

omit U in
theorem wordP : H.r'.program.word r₁.program.length = WordNode.dualWord (r₁.program.word y) := by
  rw [H.progC, word_dual_snoc]

theorem cut₁' : splitItems H.r'.program c₀ T = some cc := by
  rw [H.progC, splitItems_append' _ _ _ _ (H.itemsOn_T U)]; exact U.cut₁

theorem cut₂' : splitItems H.r'.program (2 * (H.r'.program.word r₁.program.length).length) cc.2 = some ee := by
  rw [H.wordP, length_dualWord', H.progC, splitItems_append' _ _ _ _ (H.itemsOn_cc U).2]; exact U.cut₂

theorem word' : itemsWord H.r'.program ee.1 = H.r'.program.word r₁.program.length ++
    WordNode.dualWord (H.r'.program.word r₁.program.length) := by
  rw [H.wordP, H.progC, itemsWord_append_prog _ _ _ (H.itemsOn_ee U).1, U.word, dualWord_dualWord'']

include C in
/-- **The items around the closed letters spell the reading of the face** before and after the two sides. -/
theorem cut_words (hRI : RunInv K H.r') :
    itemsWord H.r'.program cc.1 = I₁.flatMap H.r'.itemWord ∧
      itemsWord H.r'.program ee.2 = I₂.flatMap H.r'.itemWord := by
  have htop := H.top_lt C
  have hext := H.extends'
  have hlegs : H.r'.exprLegs K top = some ([], T) := by
    rw [exprLegs_extend H.kit hext H.core.backward H.core.exprsBelow (itemsOn_of_wellTyped H.core.typed) top htop,
      U.legs]
  have hlen' : H.r'.exprs.length = r₁.exprs.length + 2 := by show (r₁.exprs ++ _).length = _; simp
  obtain ⟨src, tgt, he, hs, ht, hon⟩ := hRI.typed top (by omega)
  rw [hlegs] at he; cases he
  have hLtop : H.r'.LegsAt K top [] T := ⟨hlegs, hs, ht, hon⟩
  have hget : H.r'.exprs[r₁.exprs.length + 1]'(by omega) = .close top c₀ r₁.program.length := by
    show (r₁.exprs ++ _)[_] = _
    rw [List.getElem_append_right (by omega)]; simp
  obtain ⟨hL, -, hLt, -⟩ := legsAt_close (r := H.r') (by omega) hget (by omega) hLtop (H.cut₁' U) (H.cut₂' U)
    (H.word' U)
  have hF : H.r'.faces.getD f₀ ([], [], 0) ∈ H.r'.faces := by
    rw [List.getD_eq_getElem _ _ (by rw [H.facesLenC]; exact C.ok)]; exact List.getElem_mem _
  have hcw := hRI.contentWord _ hF
  have hcf := H.content_f₀ C
  unfold Record.faceContent at hcf
  rw [hcf, H.reading_f₀ C, ← hLt] at hcw
  simp only [itemsWord, List.flatMap_append] at hcw
  have hl₁ : (itemsWord H.r'.program cc.1).length = c₀ := (splitItems_spec' _ _ _ _ (H.cut₁' U)).2
  have hl₂ : (I₁.flatMap H.r'.itemWord).length = c₀ := by
    rw [length_flatMap_itemWordC]
    refine Eq.trans ?_ C.len
    congr 1
    apply List.map_congr_left
    intro it hit
    have hn := H.itemNode_lt (it := it) ?_ (C.fresh it (List.mem_append_left _ hit))
    · rw [H.prog0, WordProgram.word_append _ _ hn]
    · unfold Record.allItems
      refine List.mem_flatMap.mpr ⟨r₀.faces.getD f₀ ([], [], 0), ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ C.ok]; exact List.getElem_mem _
      · have hr := C.reading
        unfold Record.faceReading at hr
        have : it ∈ (r₀.faces.getD f₀ ([], [], 0)).2.1.reverse.flatten := by rw [hr]; simp [hit]
        simpa [List.mem_flatten] using this
  exact List.append_inj hcw (hl₁.trans hl₂.symm)

end Record.CloseHyp

/-! ## The letters of the readings and of the ports -/

theorem length_slotsOf (r : Record) (l : List RItem) :
    (slotsOf Cat r l).length = (l.map fun it => Record.itemLen Cat r it.node).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp only [slotsOf, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

theorem slotsOf_congr {r r' : Record} {l : List RItem}
    (h : ∀ it ∈ l, Record.itemLen Cat r' it.node = Record.itemLen Cat r it.node) :
    slotsOf Cat r' l = slotsOf Cat r l := by
  unfold slotsOf
  exact List.flatMap_congr fun it hit => by rw [h it hit]

theorem length_flatW_itemWord (r : Record) (it : RItem) :
    (Cat.flatW (r.itemWord it)).length = Record.itemLen Cat r it.node := by
  unfold Record.itemWord Record.itemLen
  split
  · rw [length_flatW_dualWord]; simp only [crossWord]; split
    · rw [length_flatW_dualWord]
    · rfl
  · simp only [crossWord]; split
    · rw [length_flatW_dualWord]
    · rfl
  · rfl

theorem length_flatW_flatMap_itemWord (r : Record) (l : List RItem) :
    (Cat.flatW (l.flatMap r.itemWord)).length = (slotsOf Cat r l).length := by
  rw [length_slotsOf]
  induction l with
  | nil => rfl
  | cons it l ih =>
      rw [List.flatMap_cons, Cat.flatW_append, List.length_append, length_flatW_itemWord, ih]
      simp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
include H

/-- The letters of the string `Y` in the datum. -/
theorem plen_pY : Cat.plen H.r'.program H.pY = Record.itemLen Cat r₀ y := by
  unfold PlusCatalogue.plen Record.itemLen
  rw [length_portWordAt_flatAddr (by rw [H.progC]; simp), H.wordP, length_flatW_dualWord, H.stub.program]

include C in
theorem reading_item_lt {it : RItem} (hit : it ∈ I₁ ++ I₂) : it.node < r₀.program.length := by
  apply H.itemNode_lt _ (C.fresh it hit)
  unfold Record.allItems
  refine List.mem_flatMap.mpr ⟨r₀.faces.getD f₀ ([], [], 0), ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ C.ok]; exact List.getElem_mem _
  · have hr := C.reading
    unfold Record.faceReading at hr
    have : it ∈ (r₀.faces.getD f₀ ([], [], 0)).2.1.reverse.flatten := by
      rw [hr]; rcases List.mem_append.mp hit with h | h <;> simp [h]
    simpa [List.mem_flatten] using this

include C in
theorem slots_eq {l : List RItem} (hl : ∀ it ∈ l, it ∈ I₁ ++ I₂) : slotsOf Cat H.r' l = slotsOf Cat r₀ l :=
  slotsOf_congr fun it hit => H.itemLen_eq (H.reading_item_lt C (hl it hit))

include C U in
/-- The letters of the ports before the closed letters are those of the items of the reading before the near side. -/
theorem pLen_pA (hRI : RunInv K H.r') : Cat.pLen H.r'.program (H.pA cc) = (slotsOf Cat r₀ I₁).length := by
  have honA : ∀ it ∈ cc.1, it.InProgram H.r'.program := fun it hit => by
    rw [H.progC]; exact ((H.itemsOn_cc U).1 it hit).append _
  rw [← length_tgtL_idPorts' Cat H.r'.program _ 0, length_tgtL_idPorts_items _ honA, flatLenItems,
    (H.cut_words C U hRI).1, length_flatW_flatMap_itemWord, H.slots_eq C (fun it hit => List.mem_append_left _ hit)]

include C U in
theorem pLen_pB (hRI : RunInv K H.r') : Cat.pLen H.r'.program (H.pB ee) = (slotsOf Cat r₀ I₂).length := by
  have honB : ∀ it ∈ ee.2, it.InProgram H.r'.program := fun it hit => by
    rw [H.progC]; exact ((H.itemsOn_ee U).2 it hit).append _
  rw [← length_tgtL_idPorts' Cat H.r'.program _ 0, length_tgtL_idPorts_items _ honB, flatLenItems,
    (H.cut_words C U hRI).2, length_flatW_flatMap_itemWord, H.slots_eq C (fun it hit => List.mem_append_right _ hit)]

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
include H C

/-- The letters of the reading of the face `f₀` before the closing: those of the items before the near side, the
near side, the far side, those of the items after. -/
theorem slots₀ : Record.readingSlots Cat r₀ f₀ = slotsOf Cat r₀ I₁ ++
    ((List.range (Record.itemLen Cat r₀ y)).map fun k => (K₀, 0, k)) ++
    ((List.range (Record.itemLen Cat r₀ y)).map fun k => (K₀, 1, k)) ++ slotsOf Cat r₀ I₂ := by
  rw [readingSlots_eq, C.reading, slotsOf_append, slotsOf_append]
  simp [slotsOf, RItem.sideCode, nearSide, farSide, List.append_assoc]

theorem slots' : Record.readingSlots Cat H.r' f₀ = slotsOf Cat r₀ I₁ ++ slotsOf Cat r₀ I₂ := by
  rw [readingSlots_eq, H.reading_f₀ C, slotsOf_append,
    H.slots_eq C (fun it hit => List.mem_append_left _ hit), H.slots_eq C (fun it hit => List.mem_append_right _ hit)]

theorem slots_old {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) :
    Record.readingSlots Cat H.r' f = Record.readingSlots Cat r₀ f := by
  rw [readingSlots_eq, readingSlots_eq]
  have e : Record.faceReading (H.r'.faces.getD f ([], [], 0)) = Record.faceReading (r₀.faces.getD f ([], [], 0)) := by
    unfold Record.faceReading; rw [H.items_old C hf hne]
  rw [e]
  apply slotsOf_congr
  intro it hit
  apply H.itemLen_eq
  apply H.itemNode_lt _ (C.other f hne it (by unfold Record.faceReading at hit; simpa [List.mem_flatten] using hit))
  unfold Record.allItems
  refine List.mem_flatMap.mpr ⟨r₀.faces.getD f ([], [], 0), ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
  · unfold Record.faceReading at hit; simpa [List.mem_flatten] using hit

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
