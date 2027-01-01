module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsMergeRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf

/-!
# The runs of the shaded doubled leaf: the record after the box (Lemma 14.39(d))

In the record before the box (`Record.slPreBox`) the face `W` reads `V L S_h M' X`, with the cups of the strings of `I`
and of the trees of the left side in its content. Here `V` is the block of the closed tree `tu₀` of the leaf that `W`
reads first. `L` and `X` are its graft part and the items that the cups pair it with. For the leaf at `x`
(`slSide d = false`):

* `V = S_u 2b⁻`, `L = ℓ_1 … ℓ_k far_k … far_1`, `M' = ρ near(J)`, `X = near(I) 2b⁺`.

For the leaf at `y`:

* `V = S_u near(J)`, `L = near(I) 2b⁺`, `M' = ρ 2b⁻`, `X = ℓ_1 … ℓ_k far_k … far_1`.

The box takes `tu₀` away and absorbs the two cups. The record after the box (`Record.slBoxRec`) has the program and the
expressions of the move. It has the trees before the box without those of `tu₀`: the re-rooted tree of the leaf
emptied, and for the leaf at `x` the crossing `2b` and the trees of the left side taken away, for the leaf at `y` the
crossings of the trees of the left side and the trees of the right side taken away. In their place it has a fresh
crossing for each entry of `V`, by the node with the dual string (`Record.slNV`) and with the inverse passage
(`Record.slBoxPs`). The face `W` reads the far sides of the fresh crossings, then `S_h M'`, and holds the rotated
content of `W` (`Record.slRf₂`). A new last face reads the items that the cups paired with the graft part
(`Record.slBoxCr`: `near(I) far_k … far_1` for the leaf at `x`, `ℓ_1 … ℓ_k 2b⁺` for the leaf at `y`), then the near
sides of the fresh crossings backwards, and holds the regrouped box of the leaf (`Record.slBoxR`).

The step from the record before the box to the record after it keeps the runs of the diagram (the statement
`SLBoxStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.TwoSorted SymPlGH.Source

/-- **The near sides of a stretch split at a part**: the part before uses the keys and nodes of its trees of the left
side, the part after the rest. -/
theorem sbStretchNear_append : ∀ (A B : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    sbStretchNear (A ++ B) ks ns = sbStretchNear A ks ns ++
      sbStretchNear B (ks.drop (A.filter fun f => !f.1).length) (ns.drop (A.filter fun f => !f.1).length)
  | [], B, ks, ns => by simp [sbStretchNear]
  | f :: A, B, ks, ns => by
    rw [List.cons_append, sbStretchNear.eq_2 ks ns f (A ++ B),
      sbStretchNear.eq_2 ks ns f A]
    by_cases h : f.1
    · simp only [h, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true, List.append_assoc,
        sbStretchNear_append A B ks ns]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Bool.not_false, List.length_cons]
      have e1 : ks.drop ((A.filter fun f => !f.1).length + 1) = ks.tail.drop (A.filter fun f => !f.1).length := by
        cases ks <;> simp
      have e2 : ns.drop ((A.filter fun f => !f.1).length + 1) = ns.tail.drop (A.filter fun f => !f.1).length := by
        cases ns <;> simp
      rw [e1, e2]
      cases ns.headD none with
      | none => exact sbStretchNear_append A B ks.tail ns.tail
      | some p => simp only [sbStretchNear_append A B ks.tail ns.tail, List.cons_append]

namespace Record

/-! ## The blocks of the reading of `W` -/

section Blocks

variable (r : Record) (d : ℕ)

/-- The number of trees of the left side in `J`. -/
def slLeftJ : ℕ := ((r.sbParts d).J.filter fun f => !f.1).length

/-- **The near sides of `J`**: its trees of the right side, and the near sides of the crossings of its trees of the left
side. -/
def slNearJ : List RItem := sbStretchNear (r.sbParts d).J (r.sbLeftKeys d) (r.sbParts d).sL.1

/-- **The near sides of `I`**, with the keys and nodes after those of `J`. -/
def slNearI : List RItem :=
  sbStretchNear (r.sbParts d).I ((r.sbLeftKeys d).drop (r.slLeftJ d)) ((r.sbParts d).sL.1.drop (r.slLeftJ d))

/-- The far sides of the crossings of the trees of the left side, the last first. -/
def slFarL : List RItem := sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1

theorem slNearJI : sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 = r.slNearJ d ++ r.slNearI d :=
  sbStretchNear_append _ _ _ _

/-- The relabelling of the items through the re-rooting. -/
abbrev slRl : RItem → RItem := relabel r.sbKeyBound (r.sbRrKeys d)

/-- **The block `V`**: `S_u 2b⁻` for the leaf at `x`, `S_u near(J)` for the leaf at `y`. -/
def slBoxV : List RItem :=
  (r.slSegU d ++ (if r.graph.slSide d then r.slNearJ d else r.sbSide2b d false)).map (r.slRl d)

/-- **The block `L`**, the graft part of the closed tree of the leaf that `W` reads after `V`: the items of the trees of
the left side and the far sides of their crossings for the leaf at `x`, `near(I) 2b⁺` for the leaf at `y`. -/
def slBoxL : List RItem :=
  (if r.graph.slSide d then r.slNearI d ++ r.sbSide2b d true else r.sbLeftItems d ++ r.slFarL d).map (r.slRl d)

/-- **The white corner of the hub `S_h`**. -/
def slBoxSg : List RItem := (r.slSegR d).map (r.slRl d)

/-- **The block `M'`**: `ρ near(J)` for the leaf at `x`, `ρ 2b⁻` for the leaf at `y`. -/
def slBoxM : List RItem :=
  (r.slRho d ++ (if r.graph.slSide d then r.sbSide2b d false else r.slNearJ d)).map (r.slRl d)

/-- **The block `X`** that `W` reads last: `near(I) 2b⁺` for the leaf at `x`, the items of the trees of the left side
and the far sides of their crossings for the leaf at `y`. -/
def slBoxX : List RItem :=
  (if r.graph.slSide d then r.sbLeftItems d ++ r.slFarL d else r.slNearI d ++ r.sbSide2b d true).map (r.slRl d)

/-- **The items that the cups pair with the graft part**, as the box face reads them: `near(I) far_k … far_1` for the
leaf at `x`, `ℓ_1 … ℓ_k 2b⁺` for the leaf at `y`. -/
def slBoxCr : List RItem :=
  (if r.graph.slSide d then r.sbLeftItems d ++ r.sbSide2b d true else r.slNearI d ++ r.slFarL d).map (r.slRl d)

/-- **The reading of `W` before the box in blocks**: `V L S_h M' X`. -/
theorem slPreRead_blocks : r.slPreRead d = r.slBoxV d ++ r.slBoxL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxX d := by
  unfold slPreRead slBoxV slBoxL slBoxSg slBoxM slBoxX slPreP slPreQ
  rw [slNearJI]
  cases r.graph.slSide d <;> simp [slFarL, List.append_assoc]

end Blocks

/-! ## The record after the box -/

section Rec

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The first fresh key**: above the keys of the record before the box and of the record `R` of the move. -/
def slFreshKey : ℕ := (r.slPreBox ops R d).sbKeyBound + R.sbKeyBound

/-- **The fresh crossings of the entries of `V`** (key, node): the fresh keys in order, by the nodes with the dual
strings of the entries of `V`. -/
def slBoxPs : List (ℕ × ℕ) :=
  ((List.range (r.slNV ops scale d N).1.length).map (r.slFreshKey ops R d + ·)).zip (r.slNV ops scale d N).1

/-- **The trees after the box**: the vertex trees before the box with the re-rooted tree of the leaf emptied; the new
crossings that are no part of the closed tree of the leaf (those of the trees of the left side for the leaf at `x`,
the crossing `2b` for the leaf at `y`); and the fresh crossings, each a tree of its own with the inverse passage. -/
def slBoxTrees : List (ℕ × RTree) :=
  ((r.sbRrTrees d).set (if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix)
      ((if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.1, .equality .nil)) ++
    (if r.graph.slSide d then
      (match (r.sbParts d).sI.1 with
        | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil))]
        | none => [])
    else sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) ++
    (r.slBoxPs ops scale R d N).map fun x => (0, RTree.crossing x.1 x.2 true (.equality .nil))

/-- **The stretches after the box**: the trees of the closed tree of the leaf taken out of the stretches `I` and `J`
(those of the left side for the leaf at `x`, of the right side for the leaf at `y`). -/
def slBoxStretches : List (ℕ × List (Bool × RTree)) :=
  r.stretches.map fun s => if s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d then
    (s.1, s.2.filter fun f => f.1 != r.graph.slSide d) else s

/-- **The record after the box** (see the head of the file). -/
def slBoxRec : Record :=
  { r.slPreBox ops R d with
    exprs := R.exprs
    vertexTrees := r.slBoxTrees ops scale R d N
    stretches := r.slBoxStretches d
    faces := ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [slFarIts (r.slBoxPs ops scale R d N) ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale R d N)).reverse], (r.slBoxR ops scale d N).2.node)] }

theorem slBoxRec_program : (r.slBoxRec ops scale R d N).program = R.program := rfl
theorem slBoxRec_exprs : (r.slBoxRec ops scale R d N).exprs = R.exprs := rfl
theorem slBoxRec_forms : (r.slBoxRec ops scale R d N).forms = (r.slPreBox ops R d).forms := rfl
theorem slBoxRec_vertexTrees : (r.slBoxRec ops scale R d N).vertexTrees = r.slBoxTrees ops scale R d N := rfl
theorem slBoxRec_stretches : (r.slBoxRec ops scale R d N).stretches = r.slBoxStretches d := rfl

theorem slBoxPs_snd : (r.slBoxPs ops scale R d N).map Prod.snd = (r.slNV ops scale d N).1 := by
  unfold slBoxPs
  rw [List.map_snd_zip (by simp)]

theorem slBoxPs_fst : (r.slBoxPs ops scale R d N).map Prod.fst =
    (List.range (r.slNV ops scale d N).1.length).map (r.slFreshKey ops R d + ·) := by
  unfold slBoxPs
  rw [List.map_fst_zip (by simp)]

theorem slBoxRec_faces_length : (r.slBoxRec ops scale R d N).faces.length = r.faces.length + 1 := by
  simp [slBoxRec, slPreBox_faces_length]

/-- The box face is the last face, numbered as the faces of `r`. -/
theorem slBoxRec_getD_box : (r.slBoxRec ops scale R d N).faces.getD r.faces.length ([], [], 0) =
    ([], [r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale R d N)).reverse], (r.slBoxR ops scale d N).2.node) := by
  show (_ ++ _ : List _).getD _ _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [slPreBox_faces_length])]
  simp [slPreBox_faces_length]

theorem slBoxRec_getD_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    (r.slBoxRec ops scale R d N).faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0) =
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [slFarIts (r.slBoxPs ops scale R d N) ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node) := by
  show (_ ++ _ : List _).getD _ _ = _
  have hl : Section14Record.faceOf r (r.graph.L d) < (r.slPreBox ops R d).faces.length := by
    rw [slPreBox_faces_length]; exact hW
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl), List.getElem?_set_self hl]
  rfl

theorem slBoxRec_getD_O {f : ℕ} (hf : f ≠ Section14Record.faceOf r (r.graph.L d)) (hfl : f < r.faces.length) :
    (r.slBoxRec ops scale R d N).faces.getD f ([], [], 0) = (r.slPreBox ops R d).faces.getD f ([], [], 0) := by
  show (_ ++ _ : List _).getD _ _ = _
  have hl : f < (r.slPreBox ops R d).faces.length := by rw [slPreBox_faces_length]; exact hfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl),
    List.getElem?_set_ne (Ne.symm hf), ← List.getD_eq_getElem?_getD]

theorem slBoxRec_reading_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    Record.faceReading ((r.slBoxRec ops scale R d N).faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      slFarIts (r.slBoxPs ops scale R d N) ++ (r.slBoxSg d ++ r.slBoxM d) := by
  rw [slBoxRec_getD_W ops scale r R d N hW, faceReading_single]

theorem slBoxRec_content_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    Record.faceContent (r.slBoxRec ops scale R d N) (Section14Record.faceOf r (r.graph.L d)) = (r.slRf₂ ops d).2.node := by
  unfold Record.faceContent; rw [slBoxRec_getD_W ops scale r R d N hW]

theorem slBoxRec_reading_box :
    Record.faceReading ((r.slBoxRec ops scale R d N).faces.getD r.faces.length ([], [], 0)) =
      r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale R d N)).reverse := by
  rw [slBoxRec_getD_box, faceReading_single]

theorem slBoxRec_content_box :
    Record.faceContent (r.slBoxRec ops scale R d N) r.faces.length = (r.slBoxR ops scale d N).2.node := by
  unfold Record.faceContent; rw [slBoxRec_getD_box]

end Rec

end Record

/-! ## The statement -/

section Stage

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box of the closed tree of the leaf keeps the runs of the diagram**: from the record before the box to the
record after it (`Record.slBoxRec`, with `R` the record after the move), on the wire `N` that the test of the leaf
gives, the final digon read with the tip on the shore `R`. -/
def SLBoxStage : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    (r.graph.slFinal d = true → r.graph.slSide d = true) →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    PlusRunInvW Cat K (r.slPreBox ops r' d) → PlusRunInvW Cat K (r.slBoxRec ops scale r' d N)

end Stage

end SymPlGH.Paper.Section14Record
