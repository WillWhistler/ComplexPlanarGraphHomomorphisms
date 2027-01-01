module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold

/-!
# The boxes of the entrance with forms

The fixed tensors on no source letters of the record of the entrance with forms (its boxes, `boxGs`) are, face after
face and pair after pair, the box of the edge on the leaves of the wires `W_{s,1}` of the two sectors of the pair and
the boxes of the two sectors (`dartGs`): at a vertex of half-degree one the box of the weight; at a middle corner the
split box; at the last corner the split box and the box of the weight (`ewf_boxGs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-- The legs of a box. -/
def fixedG : ENode → Option (List ℕ)
  | .fixed _ [] g => some g
  | _ => none

/-- **The legs of the boxes of a list of nodes.** -/
def boxGs (es : List ENode) : List (List ℕ) := es.filterMap fixedG

theorem boxGs_append (a b : List ENode) : boxGs (a ++ b) = boxGs a ++ boxGs b := List.filterMap_append

theorem boxGs_push (r : Record) (es : List ENode) : boxGs (r.pushExprs es).exprs = boxGs r.exprs ++ boxGs es := by
  rw [Record.pushExprs_exprs, boxGs_append]

section Steps

variable {K : RecordKit} (banks : List ℕ) (base₀ : ℕ)

theorem boxGs_box (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    boxGs (boxStep banks base₀ R Lo tag t g r).1.exprs = boxGs r.exprs ++ [g] := by
  show boxGs (r.pushExprs _).exprs = _
  rw [boxGs_push]; rfl

theorem boxGs_cup (p : ℕ) (r : Record) : boxGs (cupStep p r).1.exprs = boxGs r.exprs := by
  show boxGs (r.pushExprs _).exprs = _
  rw [boxGs_push]; simp [boxGs, fixedG]

theorem boxGs_close (i p : ℕ) (rf : Record × BVForm) : boxGs (closeStep i p rf).1.exprs = boxGs rf.1.exprs := by
  show boxGs (rf.1.pushExprs _).exprs = _
  rw [boxGs_push]; simp [boxGs, fixedG]

theorem boxGs_scalar (c : ℕ) (rf : Record × BVForm) : boxGs (scalarStep c rf).1.exprs = boxGs rf.1.exprs := by
  show boxGs (rf.1.pushExprs _).exprs = _
  rw [boxGs_push]; simp [boxGs, fixedG]

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem boxGs_rot (p : ℕ) (rf : Record × BVForm) : boxGs (rotStep ops p 1 rf).1.exprs = boxGs rf.1.exprs := by
  show boxGs (rf.1.pushExprs _).exprs = _
  rw [boxGs_push]
  have h : ∀ (s : Bool) (Q : Word) (q : ℕ) (o : Option ℕ), fixedG (rotSideNode ops s Q q o) = none := by
    intro s Q q o; cases o <;> rfl
  have h0 : boxGs (rotateNodes ops rf.1 rf.2 p 1) = [] := by
    simp only [boxGs, rotateNodes, List.filterMap_cons, h]; rfl
  show boxGs rf.1.exprs ++ boxGs (rotateNodes ops rf.1 rf.2 p 1) = _
  rw [h0, List.append_nil]

theorem boxGs_juxt (f₁ : BVForm) (rf : Record × BVForm) :
    boxGs (juxtStep banks base₀ ops f₁ rf).1.exprs = boxGs rf.1.exprs := by
  rw [(juxtStep_eq banks base₀ ops f₁ rf).1, boxGs_push]
  simp [boxGs, juxtPre, fixedG]

theorem boxGs_scalars : ∀ (cs : List ℕ) (rf : Record × BVForm), boxGs (scalarsStep cs rf).1.exprs = boxGs rf.1.exprs
  | [], rf => rfl
  | c :: cs, rf => by
    have := boxGs_scalars cs (scalarStep c rf)
    simp only [scalarsStep, List.foldl_cons] at this ⊢
    rw [this, boxGs_scalar]

end Steps

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- **The boxes of a sector** `k` of a vertex of half-degree `m` with nodes from `o`. -/
def secGs (m o k : ℕ) : List (List ℕ) :=
  if m = 1 then [[o + 2, o]]
  else if k = 0 then []
  else if k + 1 < m then [[o + k + 1, keepDual m o k, o + m + k]]
  else [[o + m, keepDual m o k, o + 2 * m - 1], [o + 2 * m, o]]

/-- The boxes of the sector of an unshaded dart. -/
def dartGs (d : Fin (board D x).dartCount) : List (List ℕ) :=
  secGs (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d)

/-- **The boxes of the pairs of a list of darts.** -/
def pairsGs : List (Fin (board D x).dartCount) → List (List ℕ)
  | dR :: dL :: l => [dartKeep x dR, dartKeep x dL] :: (dartGs x dR ++ dartGs x dL ++ pairsGs l)
  | _ => []

/-- **The boxes of the content of a face.** -/
def faceGs (d : Fin (board D x).dartCount) : List (List ℕ) :=
  match (faceWalk x d).reverse with
  | dR :: dL :: l => pairsGs x (dR :: dL :: l)
  | _ => [[]]

theorem boxGs_sector (s : Bool) (key m o k : ℕ) (r : Record) :
    boxGs (sectorStep C x wt ops B banks s key m o k r).1.exprs = boxGs r.exprs ++ secGs m o k := by
  unfold sectorStep secGs
  split_ifs
  · rw [boxGs_box]
  · rw [boxGs_cup]; simp
  · rw [boxGs_rot, boxGs_box]
  · simp only
    rw [boxGs_close, boxGs_juxt, boxGs_box, boxGs_rot, boxGs_box]
    simp

theorem boxGs_dart (d : Fin (board D x).dartCount) (r : Record) :
    boxGs (dartStep C x wt ops B banks d r).1.exprs = boxGs r.exprs ++ dartGs x d := by
  unfold dartStep dartGs
  exact boxGs_sector C x wt ops B banks _ _ _ _ _ r

theorem boxGs_pair (dR dL : Fin (board D x).dartCount) (r : Record) :
    boxGs (pairStep C x wt ops B banks dR dL r).1.exprs =
      boxGs r.exprs ++ ([dartKeep x dR, dartKeep x dL] :: (dartGs x dR ++ dartGs x dL)) := by
  unfold pairStep
  simp only
  rw [boxGs_close, boxGs_juxt, boxGs_dart, boxGs_rot, boxGs_close, boxGs_juxt, boxGs_dart, boxGs_rot, boxGs_box]
  simp

theorem boxGs_pairsRest : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    boxGs (pairsRest C x wt ops B banks l rf).1.exprs = boxGs rf.1.exprs ++ pairsGs x l
  | dR :: dL :: l, rf => by
    simp only [pairsRest]
    rw [boxGs_pairsRest l, boxGs_juxt, boxGs_pair]
    simp [pairsGs]
  | [], rf => by simp [pairsRest, pairsGs]
  | [_], rf => by simp [pairsRest, pairsGs]

theorem boxGs_face (d : Fin (board D x).dartCount) (r : Record) :
    boxGs (faceStep C x wt ops B banks d r).1.exprs = boxGs r.exprs ++ faceGs x d := by
  unfold faceStep faceGs
  cases h : (faceWalk x d).reverse with
  | nil => simp only; rw [boxGs_box]
  | cons dR l =>
    cases l with
    | nil => simp only; rw [boxGs_box]
    | cons dL l =>
      simp only
      rw [boxGs_pairsRest, boxGs_pair]
      simp [pairsGs]

theorem boxGs_faces : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    boxGs (facesStep C x wt ops B banks first ds r).1.exprs = boxGs r.exprs ++ ds.flatMap (faceGs x)
  | _, [], r => by simp [facesStep]
  | first, d :: ds, r => by
    simp only [facesStep]
    rw [boxGs_faces false ds]
    have : boxGs (if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r).1.exprs = boxGs r.exprs ++ faceGs x d := by
      split_ifs
      · rw [boxGs_scalars, boxGs_face]
      · rw [boxGs_face]
    rw [this]
    simp

/-- **The boxes of the entrance with forms**, face after face. -/
theorem ewf_boxGs : boxGs (entranceWithForms C x wt ops B banks).exprs = (faceStarts x).flatMap (faceGs x) := by
  have := boxGs_faces C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  rw [show boxGs (entranceBase C x wt K banks).exprs = [] from rfl, List.nil_append] at this
  exact this

end Instance

end SymPlGH.Paper.Section14Record
