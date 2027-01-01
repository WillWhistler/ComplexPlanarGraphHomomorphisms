module

public import SymPlGH.Paper.Section14RecordProgramFormsTree

/-!
# The record of `D₀` with forms in closed form (Lemma 14.21, proof of Lemma 14.23)

The sector of a corner, the pair of sectors of an edge and the content of a face, with their forms, are trees of
steps (`sectorF`, `pairF`, `faceF`); the content of the first face carries the fixed scalars of the entrance
(`scalarsF`). The record `entranceWithForms` has the expressions of these trees, the content of the `i`-th face
written at the address after the contents of the faces before it, and their forms (`entranceWithForms_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Trees of numbers -/

section Numbers

variable (C : EntranceCodes) (B : EntranceBoxData)

/-- **The sector of a corner as a tree of steps** (`sectorStep`). -/
def sectorF (s : Bool) (key m o k : ℕ) : FTree :=
  if m = 1 then .box (B.wR key) (B.wL key) (B.wTag key) (C.wbox key) [o + 2, o]
  else if k = 0 then .cup (keepDual m o k)
  else if k + 1 < m then
    .rot (.box (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1)) (C.split s (k + 1))
      [o + k + 1, keepDual m o k, o + m + k]) (o + m + (k + 1)) 1
  else
    .close (.juxt (.rot (.box (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1]) (o + 2 * m) 1)
      (.box (B.wR key) (B.wL key) (B.wTag key) (C.wbox key) [o + 2 * m, o])) 2 (o + m)

/-- **The pair of sectors of an edge as a tree of steps** (`pairStep`), from the leaves `nR`, `nL`, the incidence
legs `pR`, `pL`, the sectors `tR`, `tL` and the number `lenR` of items of the sector of the right shore. -/
def pairFN (nR nL pR pL : ℕ) (tR tL : FTree) (lenR : ℕ) : FTree :=
  .close (.juxt (.rot (.close (.juxt (.rot (.box B.eR B.eL B.eTag C.edgeBox [nR, nL]) pR 1) tR) 1 nR) pL 1) tL)
    lenR nL

/-- The further pairs of a face, each juxtaposed with the content so far. -/
def juxtsF : List FTree → FTree → FTree
  | [], t => t
  | u :: us, t => juxtsF us (.juxt t u)

/-- A content times fixed scalars. -/
def scalarsF (cs : List ℕ) (t : FTree) : FTree := cs.foldl (fun u c => .scalar c u) t

end Numbers

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- The sector of an unshaded dart as a tree of steps. -/
def dartF (d : Fin (board D x).dartCount) : FTree :=
  sectorF C B (shoreSide (dartSite x d)) (wt (dartSite x d)) (halfDegree x (dartSite x d))
    (siteOffset x (dartSite x d)) (sectorIndex x d)

/-- The pair of sectors at two darts as a tree of steps. -/
def pairF (dR dL : Fin (board D x).dartCount) : FTree :=
  pairFN C B (dartKeep x dR) (dartKeep x dL) (dartKeepDual x dR) (dartKeepDual x dL) (dartF C x wt B dR)
    (dartF C x wt B dL) (dartItems x dR).length

/-- The pairs of a list of darts taken two at a time. -/
def pairsFs : List (Fin (board D x).dartCount) → List FTree
  | dR :: dL :: l => pairF C x wt B dR dL :: pairsFs l
  | _ => []

/-- **The content of a face as a tree of steps** (`faceStep`). -/
def faceF (d : Fin (board D x).dartCount) : FTree :=
  match pairsFs C x wt B (faceWalk x d).reverse with
  | t :: ts => juxtsF ts t
  | [] => .box none none 0 C.edgeBox []

theorem sectorStep_eq (s : Bool) (key m o k : ℕ) (r : Record) :
    sectorStep C x wt ops B banks s key m o k r = (sectorF C B s key m o k).run ops banks (bankBase C x wt) r := by
  unfold sectorStep sectorF
  split_ifs <;> rfl

theorem dartStep_eq (d : Fin (board D x).dartCount) (r : Record) :
    dartStep C x wt ops B banks d r = (dartF C x wt B d).run ops banks (bankBase C x wt) r :=
  sectorStep_eq C x wt ops B banks _ _ _ _ _ r

theorem pairStep_eq (dR dL : Fin (board D x).dartCount) (r : Record) :
    pairStep C x wt ops B banks dR dL r = (pairF C x wt B dR dL).run ops banks (bankBase C x wt) r := by
  simp only [pairStep, pairF, pairFN, dartStep_eq, FTree.run]

theorem pairsRest_eq : ∀ (l : List (Fin (board D x).dartCount)) (t : FTree) (r : Record),
    pairsRest C x wt ops B banks l (t.run ops banks (bankBase C x wt) r) =
      (juxtsF (pairsFs C x wt B l) t).run ops banks (bankBase C x wt) r
  | dR :: dL :: l, t, r => by
      rw [pairsRest, pairStep_eq]
      have := pairsRest_eq l (.juxt t (pairF C x wt B dR dL)) r
      simp only [FTree.run] at this
      rw [this]
      rfl
  | [], t, r => by simp [pairsRest, pairsFs, juxtsF]
  | [_], t, r => by simp [pairsRest, pairsFs, juxtsF]

theorem faceStep_eq (d : Fin (board D x).dartCount) (r : Record) :
    faceStep C x wt ops B banks d r = (faceF C x wt B d).run ops banks (bankBase C x wt) r := by
  unfold faceStep faceF
  split
  · next dR dL l h =>
      rw [h, pairsFs, pairStep_eq, pairsRest_eq]
  · next h =>
      have : pairsFs C x wt B (faceWalk x d).reverse = [] := by
        match hw : (faceWalk x d).reverse with
        | dR :: dL :: l => exact absurd hw (h dR dL l)
        | [] => rfl
        | [_] => rfl
      rw [this]
      rfl

theorem scalarsStep_eq : ∀ (cs : List ℕ) (t : FTree) (r : Record),
    scalarsStep cs (t.run ops banks (bankBase C x wt) r) = (scalarsF cs t).run ops banks (bankBase C x wt) r
  | [], t, r => rfl
  | c :: cs, t, r => by
      have := scalarsStep_eq cs (.scalar c t) r
      unfold scalarsStep scalarsF at this ⊢
      rw [List.foldl_cons, List.foldl_cons]
      exact this

/-- The content of the `i`-th face: the first face, when it is the first of the entrance, carries the fixed scalars. -/
def faceContentF (first : Bool) (i : ℕ) (d : Fin (board D x).dartCount) : FTree :=
  if first ∧ i = 0 then scalarsF (entranceScalars C x wt) (faceF C x wt B d) else faceF C x wt B d

variable {ops banks} in
/-- **The faces with their forms, written from the address `base`** with the content `T i d` of the `i`-th face `d`:
the nodes, the faces and the forms. -/
def facesRec (wd : ℕ → Word) : (ℕ → Fin (board D x).dartCount → FTree) → ℕ → List (Fin (board D x).dartCount) →
    List ENode × List (List ℕ × List (List RItem) × ℕ) × List BVForm
  | _, _, [] => ([], [], [])
  | T, base, d :: ds =>
    let e := (T 0 d).emit ops banks (bankBase C x wt) wd base
    let rest := facesRec wd (fun i => T (i + 1)) (base + (T 0 d).size) ds
    (e.1 ++ rest.1, ((faceWalk x d).map Fin.val, (faceWalk x d).map (dartItems x), e.2.node) :: rest.2.1,
      e.2 :: rest.2.2)

theorem faceContentF_false_succ (first : Bool) :
    (fun i => faceContentF C x wt B first (i + 1)) = faceContentF C x wt B false := by
  funext i d
  simp [faceContentF]

/-- **The faces with their forms in closed form**: the steps append the nodes of the contents of the faces. -/
theorem facesStep_eq : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    facesStep C x wt ops B banks first ds r =
      (r.pushExprs (facesRec C x wt (ops := ops) (banks := banks) r.program.word (faceContentF C x wt B first)
          r.exprs.length ds).1,
        (facesRec C x wt (ops := ops) (banks := banks) r.program.word (faceContentF C x wt B first)
          r.exprs.length ds).2)
  | _, [], r => rfl
  | first, d :: ds, r => by
      have h0 : (if first then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
          else faceStep C x wt ops B banks d r) = (faceContentF C x wt B first 0 d).run ops banks (bankBase C x wt) r := by
        cases first
        · simp [faceContentF, faceStep_eq]
        · simp [faceContentF, faceStep_eq, scalarsStep_eq]
      rw [facesStep, h0, FTree.run_eq]
      dsimp only; rw [facesStep_eq false ds]
      simp only [Record.pushExprs_program, Record.pushExprs_exprs, List.length_append, FTree.length_emit,
        facesRec, ← faceContentF_false_succ C x wt B first, Record.pushExprs_append]

end Instance

end SymPlGH.Paper.Section14Record
