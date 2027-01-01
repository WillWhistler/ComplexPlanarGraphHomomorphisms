module

public import SymPlGH.Paper.Section14RecordProgramFormsFace

/-!
# The faces of `D₀` with their forms from the tables, in closed form (proof of Lemma 14.21)

The faces with their forms are written face after face (`facesRec`); from the tables the same recursion reads the
darts as numbers (`tFacesRec`, `facesRec_seed`), and it has a closed form (`tFacesRec_closed`): the content of the
`i`-th face at the address after the contents of the faces before it, the first face carrying the fixed scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Tables

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ) (wd : ℕ → Word) (b : BoardIn)

/-- **The faces with their forms from the tables**, written from the address `base` with the content `T i d` of the
`i`-th face `d`. -/
def tFacesRec : (ℕ → ℕ → FTree) → ℕ → List ℕ → List ENode × List (List ℕ × List (List RItem) × ℕ) × List BVForm
  | _, _, [] => ([], [], [])
  | T, base, d :: ds =>
    let e := (T 0 d).emit ops banks base₀ wd base
    let rest := tFacesRec (fun i => T (i + 1)) (base + (T 0 d).size) ds
    (e.1 ++ rest.1, (tWalk b d, (tWalk b d).map (tItems b), e.2.node) :: rest.2.1, e.2 :: rest.2.2)

/-- The address of the content of the `i`-th face. -/
def facesBase (T : ℕ → ℕ → FTree) (ds : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).map fun j => (T j (ds.getD j 0)).size).sum

/-- **The faces with their forms in closed form.** -/
def tFacesCF (T : ℕ → ℕ → FTree) (base : ℕ) (ds : List ℕ) :
    List ENode × List (List ℕ × List (List RItem) × ℕ) × List BVForm :=
  (((List.range ds.length).map fun i => ((T i (ds.getD i 0)).emit ops banks base₀ wd (base + facesBase T ds i)).1).flatten,
    (List.range ds.length).map (fun i => (tWalk b (ds.getD i 0), (tWalk b (ds.getD i 0)).map (tItems b),
      ((T i (ds.getD i 0)).emit ops banks base₀ wd (base + facesBase T ds i)).2.node)),
    (List.range ds.length).map fun i => ((T i (ds.getD i 0)).emit ops banks base₀ wd (base + facesBase T ds i)).2)

theorem tFacesRec_closed : ∀ (T : ℕ → ℕ → FTree) (base : ℕ) (ds : List ℕ),
    tFacesRec ops banks base₀ wd b T base ds = tFacesCF ops banks base₀ wd b T base ds
  | _, _, [] => rfl
  | T, base, d :: ds => by
      rw [tFacesRec, tFacesRec_closed (fun i => T (i + 1)) (base + (T 0 d).size) ds]
      simp only [tFacesCF, facesBase, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.flatten_cons, List.getD_cons_zero, List.getD_cons_succ, List.range_zero, List.map_nil, List.sum_nil,
        Nat.add_zero, List.sum_cons, Function.comp_def, Nat.add_assoc]

end Tables

section Seed

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (B : EntranceBoxData) (x : Input D) (w : Bool → List ℕ → ℕ → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (wd : ℕ → Word)

theorem facesRec_seed : ∀ (T : ℕ → Fin (board D x).dartCount → FTree) (TN : ℕ → ℕ → FTree)
    (hT : ∀ i d, T i d = TN i d.val) (base : ℕ) (ds : List (Fin (board D x).dartCount)),
    facesRec C x (siteWeight x w) (ops := ops) (banks := banks) wd T base ds =
      tFacesRec ops banks (bankBase C x (siteWeight x w)) wd (seedTables x) TN base (ds.map Fin.val)
  | _, _, _, _, [] => rfl
  | T, TN, hT, base, d :: ds => by
      rw [facesRec, List.map_cons, tFacesRec, facesRec_seed (fun i => T (i + 1)) (fun i => TN (i + 1))
        (fun i d => hT (i + 1) d), hT 0 d, tWalk_seed]
      simp only [List.map_map]
      have : (tItems (seedTables x) ∘ Fin.val) = dartItems x := funext fun e => tItems_seed x e
      rw [this]

end Seed

theorem Record.pushExprs_fixed (r : Record) : ∀ es : List ENode,
    (r.pushExprs es).graph = r.graph ∧ (r.pushExprs es).vertexTrees = r.vertexTrees ∧
      (r.pushExprs es).stretches = r.stretches ∧ (r.pushExprs es).program = r.program ∧ (r.pushExprs es).q = r.q
  | [] => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | e :: es => Record.pushExprs_fixed (r.pushExpr e) es

section Closed

variable (C : EntranceCodes) (B : EntranceBoxData) (w : Bool → List ℕ → ℕ → ℕ)

/-- The content of the `i`-th face from the tables: the first face carries the fixed scalars of the entrance. -/
def tFaceContentF (b : BoardIn) (i d : ℕ) : FTree :=
  if i = 0 then scalarsF (tScalars C w b) (tFaceF C B w b d) else tFaceF C B w b d

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (x : Input D)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ)

/-- **The record of `D₀` with forms from the tables of the instance** (Lemma 14.21): the record of `D₀` with the
bank leaves, the expressions, faces and forms of the closed form of its faces. -/
theorem entranceWithForms_tables :
    entranceWithForms C x (siteWeight x w) ops B banks =
      { entranceBase C x (siteWeight x w) K banks with
        exprs := (tFacesCF ops banks (bankBase C x (siteWeight x w))
          (entranceBase C x (siteWeight x w) K banks).program.word (seedTables x)
          (tFaceContentF C B w (seedTables x)) 0 (tStarts (seedTables x))).1
        faces := (tFacesCF ops banks (bankBase C x (siteWeight x w))
          (entranceBase C x (siteWeight x w) K banks).program.word (seedTables x)
          (tFaceContentF C B w (seedTables x)) 0 (tStarts (seedTables x))).2.1
        forms := (tFacesCF ops banks (bankBase C x (siteWeight x w))
          (entranceBase C x (siteWeight x w) K banks).program.word (seedTables x)
          (tFaceContentF C B w (seedTables x)) 0 (tStarts (seedTables x))).2.2 } := by
  have hT : ∀ i (d : Fin (board D x).dartCount), faceContentF C x (siteWeight x w) B true i d =
      tFaceContentF C B w (seedTables x) i d.val := by
    intro i d
    simp only [faceContentF, tFaceContentF, true_and, tFaceF_seed, tScalars_seed]
  unfold entranceWithForms
  rw [facesStep_eq, facesRec_seed C x w ops banks _ _ _ hT, tFacesRec_closed, ← tStarts_seed]
  have h1 : (entranceBase C x (siteWeight x w) K banks).exprs = [] := rfl
  obtain ⟨g1, g2, g3, g4, g5⟩ := Record.pushExprs_fixed (entranceBase C x (siteWeight x w) K banks)
    (tFacesCF ops banks (bankBase C x (siteWeight x w)) (entranceBase C x (siteWeight x w) K banks).program.word
      (seedTables x) (tFaceContentF C B w (seedTables x)) 0 (tStarts (seedTables x))).1
  simp only [Record.pushExprs_exprs, h1, List.nil_append, List.length_nil, g1, g2, g3, g4, g5]

end Closed

end SymPlGH.Paper.Section14Record
