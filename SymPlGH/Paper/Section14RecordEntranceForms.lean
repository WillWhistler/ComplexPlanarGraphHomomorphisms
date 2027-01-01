module

public import SymPlGH.Paper.Section14RecordFormsRotate
public import SymPlGH.Paper.Section14RecordEntrance

/-!
# The base-vector forms of the contents of the faces of `D₀` (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

Every box of the entrance has the form given by its completed map applied to the base vectors of its banks; the cup
of a string is its own map applied to no base vector (it commutes with the passages); a fixed scalar multiplies the
map (`FormOf.smul`); closings close the map (`FormOf.close`), and juxtapositions and rotations compose the maps with
the maps of the kit that gather or carry the base vectors (`FormOf.juxt`, `FormOf.rotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Scalars and vectors without base vectors -/

/-- **The form of a multiple** (proof of Lemma 14.23, `Boxes`): a fixed scalar multiplies the map. -/
theorem FormOf.smul {dim : ℕ → ℕ} {Kt : OpenKit} {v base J : NVal} (h : FormOf dim Kt v base J) (c : ℂ) :
    FormOf dim Kt (NVal.smul c v) base (NVal.smul c J) := by
  refine ⟨fun o vo => ?_, fun s => ?_⟩
  · have e := h.1 o vo
    simp only [NVal.smul, NVal.comp] at e ⊢
    by_cases hc : base.tgt = J.src
    · simp only [hc, if_true] at e ⊢
      rw [e, ← sumOver_mul_left]
      exact sumOver_congr dim _ fun m _ => by ring
    · simp only [hc, if_false] at e ⊢
      rw [e, mul_zero]
  · exact SymPlGH.Paper.WireSystemRoute.isNaturalMap_const_mul c (h.2 s)

/-- The base vectors of no displacement wire: the unit. -/
theorem baseOf_none (K : RecordKit) : K.baseOf none none = NVal.unit.tensor NVal.unit := rfl

/-- **A vector that commutes with the passages is its own map** applied to no base vector. -/
theorem FormOf.self {dim : ℕ → ℕ} {Kt : OpenKit} {v : NVal} (hv : v.src = [])
    (nat : ∀ s : Bool, IsNaturalMap Kt.dim Kt.q (Kt.pass s) v.src v.tgt v.f) :
    FormOf dim Kt v (NVal.unit.tensor NVal.unit) v := by
  refine ⟨fun o _ => ?_, nat⟩
  simp only [NVal.comp, NVal.tensor, NVal.unit, hv, List.append_nil, if_true, sumOver, List.take_nil,
    List.drop_nil, and_self, if_true, mul_one]

/-! ## The data of the forms of the boxes of the entrance -/

/-- **The base-vector forms of the boxes of the entrance in the kit**: for the box `w_f` of the weight of a vertex,
the split box of the corner `i` of a vertex of the shore `s` and half-degree `m`, and the box of an edge, the bank
wire of each side (either may be absent) and the label of the completed map of the box. -/
structure EntranceBoxData where
  wR : ℕ → Option ℕ
  wL : ℕ → Option ℕ
  wTag : ℕ → ℕ
  sR : Bool → ℕ → ℕ → Option ℕ
  sL : Bool → ℕ → ℕ → Option ℕ
  sTag : Bool → ℕ → ℕ → ℕ
  eR : Option ℕ
  eL : Option ℕ
  eTag : ℕ

/-! ## Writing a content with its form -/

section Build

variable (banks : List ℕ) (base₀ : ℕ)

/-- The node of the program of a bank wire: the leaves of the bank wires follow the program of the entrance, from
`base₀`. -/
def bankNode (b : ℕ) : ℕ := base₀ + banks.idxOf b

/-- The nodes of the program of the base vectors of two optional wires, the right one first. -/
def bankNodes (R L : Option ℕ) : List ℕ := (R.toList ++ L.toList).map (bankNode banks base₀)

/-- **A box with its completed map**: the map from the base vectors of its banks, then the box. -/
def boxStep (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) : Record × BVForm :=
  (r.pushExprs [.fixedMap tag (bankNodes banks base₀ R L) g, .fixed t [] g],
    ⟨r.exprs.length + 1, R, L, r.exprs.length⟩)

/-- **A cup as its own map**, on no base vector. -/
def cupStep (p : ℕ) (r : Record) : Record × BVForm :=
  (r.pushExprs [.cup p, .cup p], ⟨r.exprs.length + 1, none, none, r.exprs.length⟩)

/-- **A closing** of a node with its form. -/
def closeStep (i p : ℕ) (rf : Record × BVForm) : Record × BVForm :=
  (rf.1.pushExprs [.close rf.2.map i p, .close rf.2.node i p],
    ⟨rf.1.exprs.length + 1, rf.2.right, rf.2.left, rf.1.exprs.length⟩)

/-- **A fixed scalar** times a node with its form. -/
def scalarStep (c : ℕ) (rf : Record × BVForm) : Record × BVForm :=
  (rf.1.pushExprs [.scalar c rf.2.map, .scalar c rf.2.node],
    ⟨rf.1.exprs.length + 1, rf.2.right, rf.2.left, rf.1.exprs.length⟩)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation** by the first `k` letters of a node with its form, across the string of the node `p`. -/
def rotStep (p k : ℕ) (rf : Record × BVForm) : Record × BVForm :=
  (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k), rotateForm ops rf.1 rf.2 p)

/-- **A juxtaposition** of two nodes with their forms: the gather map of the kit, then `juxtNodes`. -/
def juxtStep (f₁ : BVForm) (rf : Record × BVForm) : Record × BVForm :=
  let f₂ := rf.2
  let r₁ := rf.1.pushExpr (.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
    (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
      (ops.gatherL f₁.right f₁.left f₂.right f₂.left))
    (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left))
  (r₁.pushExprs (juxtNodes r₁.exprs.length f₁ f₂ rf.1.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)),
    ⟨r₁.exprs.length + 3, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
      ops.gatherL f₁.right f₁.left f₂.right f₂.left, r₁.exprs.length + 2⟩)

end Build

/-! ## The contents of the faces of `D₀` with their forms -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- The first node of the leaves of the bank wires: after the program of the entrance. -/
def bankBase : ℕ := (entranceAt C x wt).program.length

/-- **The sector of a corner with its form**, as `sectorTreeN`; each rotation is across the dual of the rotated
letter (the node `o + m + j` of a site is the dual of `o + j`); the incidence leg is `keepDual m o k`. -/
def sectorStep (s : Bool) (key m o k : ℕ) (r : Record) : Record × BVForm :=
  if m = 1 then boxStep banks (bankBase C x wt) (B.wR key) (B.wL key) (B.wTag key) (C.wbox key) [o + 2, o] r
  else if k = 0 then cupStep (keepDual m o k) r
  else if k + 1 < m then
    rotStep ops (o + m + (k + 1)) 1
      (boxStep banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1)) (C.split s (k + 1))
        [o + k + 1, keepDual m o k, o + m + k] r)
  else
    let a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r)
    let b := boxStep banks (bankBase C x wt) (B.wR key) (B.wL key) (B.wTag key) (C.wbox key) [o + 2 * m, o] a.1
    closeStep 2 (o + m) (juxtStep banks (bankBase C x wt) ops a.2 b)

/-- The sector of an unshaded dart with its form. -/
def dartStep (d : Fin (board D x).dartCount) (r : Record) : Record × BVForm :=
  sectorStep C x wt ops B banks (shoreSide (dartSite x d)) (wt (dartSite x d)) (halfDegree x (dartSite x d))
    (siteOffset x (dartSite x d)) (sectorIndex x d) r

/-- **A pair of sectors with its form**, as `pairTreeN`: the box `ed` on the leaves of the wires `W_{s,1}` of the two
sectors, each rotation across the dual of the rotated leaf. -/
def pairStep (dR dL : Fin (board D x).dartCount) (r : Record) : Record × BVForm :=
  let e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r)
  let sR := dartStep C x wt ops B banks dR e.1
  let c₁ := closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 sR)
  let r₁ := rotStep ops (dartKeepDual x dL) 1 c₁
  let sL := dartStep C x wt ops B banks dL r₁.1
  closeStep (dartItems x dR).length (dartKeep x dL) (juxtStep banks (bankBase C x wt) ops r₁.2 sL)

/-- The further pairs of a face, each juxtaposed with the content so far. -/
def pairsRest : List (Fin (board D x).dartCount) → Record × BVForm → Record × BVForm
  | dR :: dL :: l, rf => pairsRest l (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1))
  | _, rf => rf

/-- **The content of a face with its form**, as `faceTree`: the pairs of sectors against the walk, juxtaposed. -/
def faceStep (d : Fin (board D x).dartCount) (r : Record) : Record × BVForm :=
  match (faceWalk x d).reverse with
  | dR :: dL :: l => pairsRest C x wt ops B banks l (pairStep C x wt ops B banks dR dL r)
  | _ => boxStep banks (bankBase C x wt) none none 0 C.edgeBox [] r

/-- The fixed scalars of the entrance times a node with its form. -/
def scalarsStep (cs : List ℕ) (rf : Record × BVForm) : Record × BVForm := cs.foldl (fun a c => scalarStep c a) rf

/-- **The faces with their forms**, written face after face, the first with the fixed scalars of the entrance: the
faces of the record and the forms of their contents. -/
def facesStep : Bool → List (Fin (board D x).dartCount) → Record →
    Record × List (List ℕ × List (List RItem) × ℕ) × List BVForm
  | _, [], r => (r, [], [])
  | first, d :: ds, r =>
    let rf := if first then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      else faceStep C x wt ops B banks d r
    let rest := facesStep false ds rf.1
    (rest.1, ((faceWalk x d).map Fin.val, (faceWalk x d).map (dartItems x), rf.2.node) :: rest.2.1, rf.2 :: rest.2.2)

variable (K) in
/-- The record of `D₀` before its expressions: its program followed by one leaf for each bank wire, on the letter of
the wire in the kit. -/
def entranceBase : Record :=
  { entranceAt C x wt with
    program := (entranceAt C x wt).program ++ banks.map fun b => .letter (K.wire b).1 (K.wire b).2
    exprs := []
    faces := []
    forms := [] }

/-- **The record of the diagram `D₀` with the base-vector forms of its contents** (Lemma 14.21, proof of Lemma 14.23,
`Boxes`): the record of `D₀` with a leaf of the program for each bank wire, and the contents of its faces written
with the completed maps of the boxes and the maps of the kit of their juxtapositions and rotations; the form of the
content of every face is stored. -/
def entranceWithForms : Record :=
  let b := facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  { b.1 with faces := b.2.1, forms := b.2.2 }

end Instance

end SymPlGH.Paper.Section14Record
