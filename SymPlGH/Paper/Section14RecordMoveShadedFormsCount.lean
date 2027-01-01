module

public import SymPlGH.Paper.Section14RecordMoveShadedForms
public import SymPlGH.Paper.Section14RecordMoveShadedBounds

/-!
# The counts of the shaded bigon with the stored forms (proof of Lemma 14.23, Table 14.count)

Every operation of the merged content appends to the program and to the expressions (`Record.Grows`): a rotation past
one item at most one program node and five expression nodes, a cup two expression nodes, the juxtaposition six
program nodes (the letters of the bank wires) and five expression nodes, a closing at most one program node (the
dual) and two expression nodes.

So the shaded bigon with its forms (`Record.sbF`) extends the program and the expressions of the record without the
forms, and writes at most `|rot₁| + |rot₂| + |rest₂| + 9 + s` more program nodes and
`5(|rot₁| + |rot₂| + |rest₂|) + 24 + 2s` expression nodes in place of the bare merged content, `s` the removed
crossings (`Record.sbF_program_le`, `Record.sbF_exprs_le`). The items rotated past lie in the two faces, so they are
at most twice the items of the readings, at most `2(2C + R)` (`Record.sbRot_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A record grows into another** by at most `a` program nodes and `b` expression nodes, appended. -/
def Record.Grows (r r' : Record) (a b : ℕ) : Prop :=
  (∃ more : WordProgram, r'.program = r.program ++ more ∧ more.length ≤ a) ∧
    ∃ new : List ENode, r'.exprs = r.exprs ++ new ∧ new.length ≤ b

namespace Record

theorem Grows.refl (r : Record) : r.Grows r 0 0 := ⟨⟨[], by simp, le_rfl⟩, ⟨[], by simp, le_rfl⟩⟩

theorem Grows.mono {r r' : Record} {a b a' b' : ℕ} (h : r.Grows r' a b) (ha : a ≤ a') (hb : b ≤ b') :
    r.Grows r' a' b' :=
  ⟨let ⟨m, e, l⟩ := h.1; ⟨m, e, l.trans ha⟩, let ⟨n, e, l⟩ := h.2; ⟨n, e, l.trans hb⟩⟩

theorem Grows.trans {r r' r'' : Record} {a b a' b' : ℕ} (h : r.Grows r' a b) (h' : r'.Grows r'' a' b') :
    r.Grows r'' (a + a') (b + b') := by
  obtain ⟨⟨m, e, l⟩, ⟨n, f, k⟩⟩ := h
  obtain ⟨⟨m', e', l'⟩, ⟨n', f', k'⟩⟩ := h'
  exact ⟨⟨m ++ m', by rw [e', e, List.append_assoc], by simp; omega⟩,
    ⟨n ++ n', by rw [f', f, List.append_assoc], by simp; omega⟩⟩

theorem grows_pushExprs (r : Record) (es : List ENode) : r.Grows (r.pushExprs es) 0 es.length :=
  ⟨⟨[], by rw [Record.pushExprs_program]; simp, le_rfl⟩, ⟨es, Record.pushExprs_exprs r es, le_rfl⟩⟩

theorem grows_rotFace (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    r.Grows (r.rotFace ops fi p k) 0 5 := by
  unfold Record.rotFace
  split
  · exact (Grows.refl r).mono le_rfl (by omega)
  · rename_i fm _
    have := grows_pushExprs r (rotateNodes ops r fm p k)
    exact this

theorem grows_pushWord (r : Record) (n : WordNode ℕ ℕ) : r.Grows (r.pushWord n) 1 0 :=
  ⟨⟨[n], rfl, le_rfl⟩, ⟨[], by simp [Record.pushWord], le_rfl⟩⟩

theorem grows_rotItemFace (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi : ℕ) (it : Item) :
    r.Grows (r.rotItemFace ops fi it) 1 5 := by
  cases it with
  | node p b =>
    cases b
    · exact ((grows_pushWord r _).trans (grows_rotFace ops _ fi _ _)).mono le_rfl le_rfl
    · exact (grows_rotFace ops r fi _ _).mono (by omega) le_rfl
  | wire a => exact ((grows_pushWord r _).trans (grows_rotFace ops _ fi _ _)).mono le_rfl le_rfl

theorem grows_rotItems (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ (its : List Item) (r : Record), r.Grows (Record.rotItems ops fi its r) its.length (5 * its.length)
  | [], r => Grows.refl r
  | it :: its, r => by
    have h := (grows_rotItemFace ops r fi it).trans (grows_rotItems ops fi its (r.rotItemFace ops fi it))
    exact h.mono (by simp; omega) (by simp; omega)

theorem grows_cupFace (r : Record) (P fi pos : ℕ) : r.Grows (r.cupFace P fi pos) 0 2 := by
  unfold Record.cupFace
  split
  · exact (Grows.refl r).mono le_rfl (by omega)
  · exact grows_pushExprs r _

theorem grows_sbWrap (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (o : Option ℕ) (r : Record) :
    r.Grows (sbWrap ops fi o r) 1 7 := by
  cases o with
  | none => exact (Grows.refl r).mono (by omega) (by omega)
  | some p => exact ((grows_cupFace r p fi 0).trans (grows_rotItems ops fi [.node p false] _)).mono le_rfl le_rfl

theorem grows_sbCupsP (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (r : Record), r.Grows (sbCupsP fi ws l pos r) 0 (2 * l.length)
  | [], _, r => Grows.refl r
  | x :: l, pos, r => by
    have h := (grows_cupFace r x fi pos).trans
      (grows_sbCupsP fi ws l (pos + (ws.word x).length) _)
    exact h.mono (by omega) (by simp; omega)

theorem grows_sbWrapF (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (l : List ℕ) (o : Option ℕ)
    (r : Record) : r.Grows (sbWrapF ops fi l o r) 1 (5 + 2 * l.length) := by
  cases o with
  | none => exact (Grows.refl r).mono (by omega) (by omega)
  | some p =>
    exact ((grows_sbCupsP fi r.program l 0 r).trans (grows_rotItems ops fi [.node p false] _)).mono le_rfl
      (by simp; omega)

theorem grows_sbJuxt (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    r.Grows (r.sbJuxt ops fB fD) 6 5 := by
  unfold Record.sbJuxt
  split
  · rename_i f₁ f₂ _ _
    set W := sbWireNodes K (sbOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
        (ops.gatherL f₁.right f₁.left f₂.right f₂.left) ++
        (sbOptWires f₁.right f₁.left ++ sbOptWires f₂.right f₂.left))
    have hW : W.length ≤ 6 := by
      simp only [W, sbWireNodes, sbOptWires, List.length_map, List.length_append]
      have h : ∀ o : Option ℕ, o.toList.length ≤ 1 := fun o => by cases o <;> simp
      have := h (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
      have := h (ops.gatherL f₁.right f₁.left f₂.right f₂.left)
      have := h f₁.right; have := h f₁.left; have := h f₂.right; have := h f₂.left
      omega
    have g₁ : r.Grows ({ r with program := r.program ++ W } : Record) 6 0 :=
      ⟨⟨W, rfl, hW⟩, ⟨[], by simp, le_rfl⟩⟩
    have g₂ := grows_pushExprs ({ r with program := r.program ++ W } : Record)
      ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
        ((List.range (sbOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (r.program.length + ·))
        ((List.range (sbOptWires f₁.right f₁.left ++ sbOptWires f₂.right f₂.left).length).map
          (r.program.length + (sbOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·))] ++
        juxtNodes (r.exprs.length + 1) f₁ f₂ r.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))
    exact (g₁.trans g₂).mono le_rfl (by simp [juxtNodes])
  · exact (Grows.refl r).mono (by omega) (by omega)

theorem grows_dropFace (r : Record) (fi : ℕ) : r.Grows (r.dropFace fi) 0 0 :=
  ⟨⟨[], by simp [Record.dropFace], le_rfl⟩, ⟨[], by simp [Record.dropFace], le_rfl⟩⟩

theorem grows_sbClose (r : Record) (fi pos p : ℕ) (dual : Bool) : r.Grows (r.sbClose fi pos p dual) 1 2 := by
  have h₀ : r.Grows (if dual then { r with program := r.program ++ [.dual p] } else r) 1 0 := by
    split
    · exact ⟨⟨[.dual p], rfl, le_rfl⟩, ⟨[], by simp, le_rfl⟩⟩
    · exact (Grows.refl r).mono (by omega) le_rfl
  unfold Record.sbClose
  simp only
  split
  · exact (h₀.trans (grows_pushExprs _ _)).mono le_rfl le_rfl
  · exact h₀.mono le_rfl (by omega)

theorem grows_sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record),
      r.Grows (Record.sbCloses ws fi l its r) l.length (2 * l.length)
  | [], _, r => Grows.refl r
  | (key, p, inv) :: rest, its, r => by
    have h := (grows_sbClose r fi (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (!inv)).trans
      (grows_sbCloses ws fi rest (its.filter fun it => decide (it.key ≠ key)) _)
    exact h.mono (by simp; omega) (by simp; omega)

variable (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

/-- **The pipeline of the merged content grows the record with the program of the move.** -/
theorem grows_sbPipe : (r.sbScratch d).Grows (r.sbPipe d ops)
    ((r.sbRot₁ d).length + (r.sbRot₂ d).length + (r.sbRest₂ d).length + 9 +
      (NormStep.stubs (r.sbParts d).steps).length)
    (5 * ((r.sbRot₁ d).length + (r.sbRot₂ d).length + (r.sbRest₂ d).length) + 24 +
      2 * (NormStep.stubs (r.sbParts d).steps).length +
      2 * ((stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)).length +
        (stretchContour (r.sbParts d).I).length)) := by
  unfold Record.sbPipe
  simp only
  set r₀ := r.sbScratch d
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁
  set r₃ := sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂
  set r₄ := sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0
  set its₆ := (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
    (r.sbRest₂ d).map r.itemOf
  set r₆ := Record.rotItems ops 0 its₆ r₅
  have h₁ := grows_rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀
  have h₂ := grows_rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁
  have h₃ := grows_sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂
  have h₄ := grows_sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  have h₅ : r₄.Grows r₅ 6 5 := ((grows_sbJuxt ops r₄ 1 0).trans (grows_dropFace _ 0)).mono (by omega) (by omega)
  have h₆ := grows_rotItems ops 0 its₆ r₅
  have h₇ := grows_sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) r₆
  have hl : its₆.length ≤ 1 + (r.sbRest₂ d).length := by
    simp only [its₆]; cases (r.sbParts d).sI.1 <;> simp
  have e₁ := Record.length_sbLeftPieces r d
  have e₂ := Record.length_sbIPieces r d
  refine ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).mono ?_ ?_
  · simp only [List.length_map] at *; omega
  · simp only [List.length_map] at *; omega

/-- **The program of the shaded bigon with its forms** extends that of the move without them. -/
theorem sbF_program : ∃ more : WordProgram, (r.sbF d ops).program = (r.sb d).program ++ more ∧
    more.length ≤ (r.sbRot₁ d).length + (r.sbRot₂ d).length + (r.sbRest₂ d).length + 9 +
      (NormStep.stubs (r.sbParts d).steps).length :=
  (grows_sbPipe r d ops).1

/-- **The expressions of the shaded bigon with its forms** extend the old expressions. -/
theorem sbF_exprs : ∃ new : List ENode, (r.sbF d ops).exprs = r.exprs ++ new ∧
    new.length ≤ 5 * ((r.sbRot₁ d).length + (r.sbRot₂ d).length + (r.sbRest₂ d).length) + 24 +
      2 * (NormStep.stubs (r.sbParts d).steps).length +
      2 * ((stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)).length +
        (stretchContour (r.sbParts d).I).length) :=
  (grows_sbPipe r d ops).2

/-! ## The items rotated past -/

theorem length_le_flatMap {α β : Type} (f : α → List β) : ∀ {l : List α} {a : α}, a ∈ l →
    (f a).length ≤ (l.flatMap f).length
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := length_le_flatMap f h
      simp only [List.flatMap_cons, List.length_append]; omega

theorem flatten_length_le_allItems {f : List ℕ × List (List RItem) × ℕ} (i : ℕ) :
    (r.faces.getD i f).2.1.flatten.length ≤ r.allItems.length + f.2.1.flatten.length := by
  by_cases hi : i < r.faces.length
  · have hm : r.faces.getD i f ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have := length_le_flatMap (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) hm
    unfold Record.allItems
    omega
  · rw [List.getD_eq_default _ _ (by omega)]; omega

theorem rot_rest_length_le {α : Type} (n : ℕ) : ∀ (L : List (List α)) (j : ℕ),
    ((L.drop (j + 1)).reverse.flatten ++ (L.getD j []).take n).length + ((L.getD j []).drop n).length ≤
      L.flatten.length
  | [], _ => by simp
  | a :: L, 0 => by simp; omega
  | a :: L, j + 1 => by
    have := rot_rest_length_le n L j
    simp only [List.drop_succ_cons, List.getD_cons_succ, List.flatten_cons, List.length_append] at this ⊢
    omega

/-- **The items rotated past lie in the two faces**: at most twice the items of the readings. -/
theorem sbRot_le : (r.sbRot₁ d).length + (r.sbRot₂ d).length + (r.sbRest₂ d).length ≤ 2 * r.allItems.length := by
  have h₁ := rot_rest_length_le (stretchItemsOf (r.sbParts d).I).length (r.sbF₁ d).2.1
    ((r.sbF₁ d).1.idxOf (r.graph.sbQ d))
  have h₂ := rot_rest_length_le (stretchItemsOf (r.sbParts d).J).length (r.sbF₂ d).2.1
    ((r.sbF₂ d).1.idxOf (r.graph.sbP d))
  have g₁ := flatten_length_le_allItems r (f := ([], [], 0)) (SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d))
  have g₂ := flatten_length_le_allItems r (f := ([], [], 0)) (SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d))
  simp only [List.flatten_nil, List.length_nil, add_zero] at g₁ g₂
  have e₁ : (r.sbF₁ d).2.1.flatten.length ≤ r.allItems.length := g₁
  have e₂ : (r.sbF₂ d).2.1.flatten.length ≤ r.allItems.length := g₂
  unfold Record.sbRot₁ Record.sbRot₂ Record.sbRest₂
  omega

variable {r d}

/-- **The program of the shaded bigon with its forms** grows by at most `40λ + 13` nodes, `λ` the tree leaves, when
the trees have at most two crossings for each leaf and the items are keyed. -/
theorem sbF_program_le (h : SBShape r d) (hcr : r.treeCrossings ≤ 2 * r.treeLeaves) (hk : r.ItemsKeyed) :
    (r.sbF d ops).programNodes ≤ r.programNodes + 40 * r.treeLeaves + 13 := by
  obtain ⟨more, hm, hl⟩ := sbF_program r d ops
  have h₁ := Record.sb_program_le h hcr
  have h₂ := Record.sb_exprs_le h hcr
  have h₃ := Record.sb_exprs_length r d
  have h₄ := sbRot_le r d
  have h₅ := items_le r hk
  have h₆ := items_eq_length r
  have h₇ := treeLeaves_eq' r
  have e : (r.sbF d ops).programNodes = (r.sb d).programNodes + more.length := by
    unfold Record.programNodes; rw [hm, List.length_append]
  unfold Record.exprNodes at h₂
  omega

/-- **The contours of the strings of the shaded bigon** have at most `5λ` items each. -/
theorem sb_contours_le (h : SBShape r d) :
    (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)).length ≤ 5 * r.treeLeaves ∧
      (stretchContour (r.sbParts d).I).length ≤ 5 * r.treeLeaves := by
  have hcon : ∀ fs : List (Bool × RTree), (stretchContour fs).length =
      2 * (fs.map fun g => g.2.crossingKeys.length).sum + (fs.map fun g => g.2.readoutKeys.length).sum := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp only [stretchContour, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, RTree.contour_length, RTree.ritems_length]
      omega
  have hsub : ∀ (fs : List (Bool × RTree)) (g : RTree → ℕ), ((fs.filter fun f => !f.1).map fun f => g f.2).sum ≤
      (fs.map fun f => g f.2).sum := by
    intro fs g
    have := sum_filter_add (fun f : Bool × RTree => !f.1) (fun f => g f.2) fs
    omega
  have hsubI : ∀ g : RTree → ℕ, ((r.sbParts d).I.map fun f => g f.2).sum ≤
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => g f.2).sum := by
    intro g; simp [List.map_append, List.sum_append]
  have hcross := Record.sb_hang_le h fun t => t.crossingKeys.length
  have hread := Record.sb_hang_le h fun t => t.readoutKeys.length
  have hhc := Record.sb_hang_crossings h
  have hleaves := treeLeaves_eq' r
  have hR : r.treeReadouts = (r.trees.map fun t => t.readoutKeys.length).sum := rfl
  have a₁ := hsub ((r.sbParts d).J ++ (r.sbParts d).I) fun t => t.crossingKeys.length
  have a₂ := hsub ((r.sbParts d).J ++ (r.sbParts d).I) fun t => t.readoutKeys.length
  have b₁ := hsubI fun t => t.crossingKeys.length
  have b₂ := hsubI fun t => t.readoutKeys.length
  rw [hcon, hcon]
  constructor <;> omega

/-- **The expressions of the shaded bigon with its forms** grow by at most `78λ + 26` nodes. -/
theorem sbF_exprs_le (h : SBShape r d) (hcr : r.treeCrossings ≤ 2 * r.treeLeaves) (hk : r.ItemsKeyed) :
    (r.sbF d ops).exprNodes ≤ r.exprNodes + 78 * r.treeLeaves + 26 := by
  obtain ⟨new, hm, hl⟩ := sbF_exprs r d ops
  have hct := sb_contours_le h
  have h₂ := Record.sb_exprs_le h hcr
  have h₃ := Record.sb_exprs_length r d
  have h₄ := sbRot_le r d
  have h₅ := items_le r hk
  have h₆ := items_eq_length r
  have h₇ := treeLeaves_eq' r
  have e : (r.sbF d ops).exprNodes = r.exprNodes + new.length := by
    unfold Record.exprNodes; rw [hm, List.length_append]
  unfold Record.exprNodes at h₂
  omega

end Record

end SymPlGH.Paper.Section14Record
