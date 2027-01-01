module

public import SymPlGH.Evaluation.Odd.Record.PostfixLabels
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocks

/-!
# The vertices of a tree state by a stack reading of its tokens

See Section 15.

The vertices of an expression (`treeVertices`) are computed by reading its postfix tokens, each with
its own label symbols (`Expr.postLabels`), with a stack. An entry of the stack is the length of the
output word, the coded vertices (`codeX`: coupon, label codes, outputs, grow position and the label
codes twisting each output) and a descriptor of the shape (`descOf`) recognising the three steps of
`stepVertices`: a coupon with empty input inserted at a gap, a coupon attached at a letter, and a
reader at a letter. A leaf token pushes its entry; a tensor token joins the two last entries
(shifting the right vertices); a composition token applies the step of its right factor to the
vertices of its left factor (`foldStep`, `foldl_foldStep`). The slot action, the output letters of
the coupons and the coupons with empty input are read from tables (`FoldTables`, `XTables`). The
plain coded vertices (`VCode`) and their operations also serve the reading of the caps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

/-- A coded vertex: coupon, label codes, outputs. -/
abbrev VCode := ℕ × (List ℕ × List (Option (ℕ × List ℕ)))

/-- A descriptor of the shape of an expression. -/
abbrev Desc := ℕ × List ℕ

/-- An entry of the stack: the length of the output word, the coded vertices and the descriptor. -/
abbrev Entry := ℕ × (List VCode × Desc)

/-- The tables of the reading: the output letters of each coupon, and the slot action on codes at
finitely many keys (the identity elsewhere). -/
structure FoldTables where
  outTable : List (List ℕ)
  actKeys : List (ℕ × (ℕ × ℕ))
  actVal : ℕ × (ℕ × ℕ) → ℕ

/-- The output letters of a coupon code. -/
def FoldTables.outLetters (T : FoldTables) (k : ℕ) : List ℕ := T.outTable.getD k []

/-- The slot action of a label code on a slot of a letter. -/
def FoldTables.actNat (T : FoldTables) (c a i : ℕ) : ℕ :=
  if (c, (a, i)) ∈ T.actKeys then T.actVal (c, (a, i)) else i

variable (T : FoldTables)

/-- Move the positions of the external outputs. -/
def moveC (f : ℕ → ℕ) (x : VCode) : VCode :=
  (x.1, (x.2.1, x.2.2.map fun o => o.map fun y => (f y.1, y.2)))

/-- Make the external output at a position internal. -/
def closeC (p : ℕ) (x : VCode) : VCode :=
  (x.1, (x.2.1, x.2.2.map fun o => o.bind fun y => if y.1 = p then none else some y))

/-- Transport the slots of the outputs before `L` by the slot action of the label code `c`. -/
def transportC (L c : ℕ) (x : VCode) : VCode :=
  (x.1, (x.2.1, x.2.2.mapIdx fun j o => o.map fun y =>
    if y.1 < L then
      match (T.outLetters x.1)[j]? with
      | some a => (y.1, y.2.map (T.actNat c a))
      | none => y
    else y))

/-- Record a reader slot on the output at a position. -/
def readC (p i : ℕ) (x : VCode) : VCode :=
  (x.1, (x.2.1, x.2.2.map fun o => o.map fun y => if y.1 = p then (y.1, y.2 ++ [i]) else y))

/-- A fresh vertex at positions `p, …, p + m - 1`. -/
def freshC (k : ℕ) (labels : List ℕ) (p m : ℕ) : VCode :=
  (k, (labels, (List.range m).map fun j => some (p + j, [])))

/-- The descriptor of a leaf token with its label symbols. -/
def leafDesc (tok : ExprToken) (labs : List ℕ) : Desc :=
  if tok.1 = 0 then (0, [tok.2.getD 0 0, labs.getD 0 0])
  else if tok.1 = 1 then (1, [tok.2.length, labs.getD 0 0])
  else if tok.1 = 2 then (2, [labs.getD 1 0])
  else (9, [])

/-- The descriptor of a tensor product with label code `c`: `5` for `id l ⊗ coupon k`, `6` for
`id l ⊗ read a`, `7` for `(id l ⊗ coupon k) ⊗ id r`, `8` for `(id l ⊗ read a) ⊗ id r`. -/
def tensorDesc (c : ℕ) (df dg : Desc) : Desc :=
  if df.1 = 1 ∧ dg.1 = 0 then (5, [df.2.getD 0 0, dg.2.getD 0 0, c, df.2.getD 1 0, dg.2.getD 1 0])
  else if df.1 = 1 ∧ dg.1 = 2 then (6, [df.2.getD 0 0, dg.2.getD 0 0])
  else if df.1 = 5 ∧ dg.1 = 1 then
    (7, [df.2.getD 0 0, df.2.getD 1 0, c, df.2.getD 2 0, df.2.getD 3 0, df.2.getD 4 0, dg.2.getD 1 0])
  else if df.1 = 6 ∧ dg.1 = 1 then (8, [df.2.getD 0 0, df.2.getD 1 0])
  else (4, [])

/-- A coded vertex of a tree state with its grow position and, for each output, the label codes of
the coupons twisting it. -/
abbrev XCode := VCode × (Option ℕ × List (List ℕ))

/-- An entry of the stack of the tree reading: the length of the output word, the coded vertices
with their grow positions and twists, and the descriptor. -/
abbrev XEntry := ℕ × (List XCode × Desc)

/-- The tables of the tree reading: the tables of the reading and the codes of the coupons with
empty input. -/
structure XTables extends FoldTables where
  emptyIn : List ℕ

/-- Move the positions of the external outputs and the grow position. -/
def moveX (f : ℕ → ℕ) (x : XCode) : XCode := (moveC f x.1, (x.2.1.map f, x.2.2))

/-- Make the external output at a position internal. -/
def closeX (p : ℕ) (x : XCode) : XCode := (closeC p x.1, x.2)

/-- Append the label code `c` to the twists of the outputs at positions before `L`. -/
def twistC (L c : ℕ) (outs : List (Option (ℕ × List ℕ))) (tws : List (List ℕ)) : List (List ℕ) :=
  tws.mapIdx fun j tw =>
    if ((outs.getD j none).map fun y => decide (y.1 < L)).getD false then tw ++ [c] else tw

/-- Record a reader slot on the output at a position. -/
def readX (p i : ℕ) (x : XCode) : XCode := (readC p i x.1, x.2)

/-- A fresh vertex at positions `p, …, p + m - 1` with grow position `g` and no twists. -/
def freshX (k : ℕ) (labels : List ℕ) (p m : ℕ) (g : Option ℕ) : XCode :=
  (freshC k labels p m, (g, List.replicate m []))

variable (X : XTables)

/-- Transport the slots of the outputs before `L` by the slot action of the label code `c`, and
record the twist `c` on them. -/
def transportX (L c : ℕ) (x : XCode) : XCode :=
  (transportC X.toFoldTables L c x.1, (x.2.1, twistC L c x.1.2.2 x.2.2))

/-- **The step of a composition** on coded vertices: a coupon with empty input inserted at a gap,
a coupon attached at a letter, or a reader. -/
def stepVerts (vs : List XCode) (g₃ : ℕ) (d : Desc) : List XCode :=
  if d.1 = 7 then
    if d.2.getD 1 0 ∈ X.emptyIn then
      (vs.map fun x => moveX (fun q => if d.2.getD 0 0 ≤ q then q + (X.outLetters (d.2.getD 1 0)).length else q)
          (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x)) ++
        [freshX (d.2.getD 1 0) [g₃, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0, d.2.getD 6 0, d.2.getD 5 0]
          (d.2.getD 0 0) (X.outLetters (d.2.getD 1 0)).length none]
    else
      (vs.map fun x => moveX (fun q => if d.2.getD 0 0 < q then q + (X.outLetters (d.2.getD 1 0)).length - 1 else q)
          (closeX (d.2.getD 0 0) (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x))) ++
        [freshX (d.2.getD 1 0) [g₃, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0, d.2.getD 6 0, d.2.getD 5 0]
          (d.2.getD 0 0) (X.outLetters (d.2.getD 1 0)).length (some (d.2.getD 0 0))]
  else if d.1 = 8 then vs.map (readX (d.2.getD 0 0) (d.2.getD 1 0))
  else vs

/-- **One token of the stack reading.** -/
def foldStep (st : List XEntry) (tl : ExprToken × List ℕ) : List XEntry :=
  if tl.1.1 = 3 then
    (((st[0]?.getD (0, ([], (0, [])))).1,
      (stepVerts X ((st[1]?.getD (0, ([], (0, [])))).2.1) (tl.2.getD 0 0)
        ((st[0]?.getD (0, ([], (0, [])))).2.2), (3, [])))) :: st.drop 2
  else if tl.1.1 = 4 then
    (((st[1]?.getD (0, ([], (0, [])))).1 + (st[0]?.getD (0, ([], (0, [])))).1,
      ((st[1]?.getD (0, ([], (0, [])))).2.1 ++
          ((st[0]?.getD (0, ([], (0, [])))).2.1.map
            (moveX (· + (st[1]?.getD (0, ([], (0, [])))).1))),
        tensorDesc (tl.2.getD 0 0) ((st[1]?.getD (0, ([], (0, [])))).2.2)
          ((st[0]?.getD (0, ([], (0, [])))).2.2)))) :: st.drop 2
  else if tl.1.1 = 0 then
    ((X.outLetters (tl.1.2.getD 0 0)).length,
      ([freshX (tl.1.2.getD 0 0) [tl.2.getD 0 0] 0 (X.outLetters (tl.1.2.getD 0 0)).length none],
        leafDesc tl.1 tl.2)) :: st
  else if tl.1.1 = 1 then (tl.1.2.length, ([], leafDesc tl.1 tl.2)) :: st
  else (1, ([], leafDesc tl.1 tl.2)) :: st

section Spec

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- A vertex coded with its label codes. -/
def codeV (x : TreeVertex S G) : VCode := (x.coupon.val, (x.labels.map fun g => (code g).val, x.outputs))

/-- **The descriptor of an expression.** -/
def descOf : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → Desc
  | _, _, .coupon k, g => (0, [k.val, (code g).val])
  | _, _, .id w, g => (1, [w.length, (code g).val])
  | _, _, .read _, ℓ => (2, [(Expr.readerLetter hr ℓ.2).val])
  | _, _, .comp _ _, _ => (3, [])
  | _, _, .tensor f g, ℓ => tensorDesc (code ℓ.1).val (descOf f ℓ.2.1) (descOf g ℓ.2.2)

/-- A vertex coded with its label codes, its grow position and the label codes of its twists. -/
def codeX (x : TreeVertex S G) : XCode :=
  (codeV code x, (x.grownAt, x.twists.map fun tw => tw.map fun g => (code g).val))

/-- **The entry of an expression.** -/
def entryOf (act : G → Fin n → ℕ → ℕ) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e) : XEntry :=
  (v.length, ((treeVertices act e ℓ).map (codeX code), descOf code hr e ℓ))

/-- A tensor description has tag `4`, `5`, `6`, `7` or `8`. -/
theorem tensorDesc_fst (c : ℕ) (df dg : Desc) :
    (tensorDesc c df dg).1 = 4 ∨ (tensorDesc c df dg).1 = 5 ∨ (tensorDesc c df dg).1 = 6 ∨
      (tensorDesc c df dg).1 = 7 ∨ (tensorDesc c df dg).1 = 8 := by
  unfold tensorDesc
  split_ifs <;> simp

/-- A tensor description does not have tag `0`. -/
@[simp] theorem tensorDesc_fst_ne_zero (c : ℕ) (df dg : Desc) : (tensorDesc c df dg).1 ≠ 0 := by
  rcases tensorDesc_fst c df dg with h | h | h | h | h <;> omega
/-- A tensor description does not have tag `1`. -/
@[simp] theorem tensorDesc_fst_ne_one (c : ℕ) (df dg : Desc) : (tensorDesc c df dg).1 ≠ 1 := by
  rcases tensorDesc_fst c df dg with h | h | h | h | h <;> omega
/-- A tensor description does not have tag `2`. -/
@[simp] theorem tensorDesc_fst_ne_two (c : ℕ) (df dg : Desc) : (tensorDesc c df dg).1 ≠ 2 := by
  rcases tensorDesc_fst c df dg with h | h | h | h | h <;> omega

/-- A tensor description has tag `5` exactly for a `1` on the left and `0` on the right. -/
@[simp] theorem tensorDesc_fst_eq_five (c : ℕ) (df dg : Desc) :
    (tensorDesc c df dg).1 = 5 ↔ df.1 = 1 ∧ dg.1 = 0 := by
  unfold tensorDesc; split_ifs <;> simp_all
/-- A tensor description has tag `6` exactly for a `1` on the left and `2` on the right. -/
@[simp] theorem tensorDesc_fst_eq_six (c : ℕ) (df dg : Desc) :
    (tensorDesc c df dg).1 = 6 ↔ df.1 = 1 ∧ dg.1 = 2 := by
  unfold tensorDesc; split_ifs <;> simp_all
/-- A tensor description has tag `7` exactly for a `5` on the left and `1` on the right. -/
@[simp] theorem tensorDesc_fst_eq_seven (c : ℕ) (df dg : Desc) :
    (tensorDesc c df dg).1 = 7 ↔ df.1 = 5 ∧ dg.1 = 1 := by
  unfold tensorDesc; split_ifs <;> simp_all
/-- A tensor description has tag `8` exactly for a `6` on the left and `1` on the right. -/
@[simp] theorem tensorDesc_fst_eq_eight (c : ℕ) (df dg : Desc) :
    (tensorDesc c df dg).1 = 8 ↔ df.1 = 6 ∧ dg.1 = 1 := by
  unfold tensorDesc; split_ifs <;> simp_all

/-- A first arm of tag `1` and a second arm of tag `0` give the tensor description of tag `5` with
    the five entries of the arms and the cut `c`. -/
@[simp] theorem tensorDesc_of_five (c : ℕ) (df dg : Desc) (h1 : df.1 = 1) (h2 : dg.1 = 0) :
    tensorDesc c df dg = (5, [df.2.getD 0 0, dg.2.getD 0 0, c, df.2.getD 1 0, dg.2.getD 1 0]) := by
  unfold tensorDesc; simp [h1, h2]
/-- A first arm of tag `1` and a second arm of tag `2` give the tensor description of tag `6` with
    the first entries of the two arms. -/
@[simp] theorem tensorDesc_of_six (c : ℕ) (df dg : Desc) (h1 : df.1 = 1) (h2 : dg.1 = 2) :
    tensorDesc c df dg = (6, [df.2.getD 0 0, dg.2.getD 0 0]) := by
  unfold tensorDesc; simp [h1, h2]
/-- A first arm of tag `5` and a second arm of tag `1` give the tensor description of tag `7` with
    the entries of the first arm, the cut `c` and the second entry of the second arm. -/
@[simp] theorem tensorDesc_of_seven (c : ℕ) (df dg : Desc) (h1 : df.1 = 5) (h2 : dg.1 = 1) :
    tensorDesc c df dg =
      (7, [df.2.getD 0 0, df.2.getD 1 0, c, df.2.getD 2 0, df.2.getD 3 0, df.2.getD 4 0, dg.2.getD 1 0]) := by
  unfold tensorDesc; simp [h1, h2]
/-- A first arm of tag `6` and a second arm of tag `1` give the tensor description of tag `8` with
    the two entries of the first arm. -/
@[simp] theorem tensorDesc_of_eight (c : ℕ) (df dg : Desc) (h1 : df.1 = 6) (h2 : dg.1 = 1) :
    tensorDesc c df dg = (8, [df.2.getD 0 0, df.2.getD 1 0]) := by
  unfold tensorDesc; simp [h1, h2]

variable {act : G → Fin n → ℕ → ℕ}
  (hout : ∀ k : Fin S.coupons, T.outLetters k.val = (S.output k).map Fin.val)
  (hact : ∀ (g : G) (a : Fin n) (i : ℕ), T.actNat (code g).val a.val i = act g a i)


include hout hact in
/-- Coding commutes with transport. -/
theorem codeV_transport (L : ℕ) (g : G) (x : TreeVertex S G) :
    codeV code (x.transportBefore act L g) = transportC T L (code g).val (codeV code x) := by
  unfold codeV TreeVertex.transportBefore transportC
  simp only [hout]
  refine congrArg (fun F => (x.coupon.val, (x.labels.map fun g => (code g).val, List.mapIdx F x.outputs)))
    (funext fun j => funext fun o => ?_)
  cases o with
  | none => rfl
  | some y =>
    simp only [Option.map_some]
    split_ifs
    · rw [List.getElem?_map]
      cases (S.output x.coupon)[j]? with
      | none => rfl
      | some a => simp [hact]
    · rfl

/-- Extended coding commutes with moving positions. -/
theorem codeX_move (f : ℕ → ℕ) (x : TreeVertex S G) :
    codeX code (x.movePositions f) = moveX f (codeX code x) := rfl

/-- Extended coding commutes with closing a position. -/
theorem codeX_close (p : ℕ) (x : TreeVertex S G) :
    codeX code (x.closeAt p) = closeX p (codeX code x) := rfl

/-- Extended coding commutes with reading at a position. -/
theorem codeX_read (p i : ℕ) (x : TreeVertex S G) :
    codeX code (x.readAt p i) = readX p i (codeX code x) := rfl

/-- The extended code of a fresh vertex is the coded fresh vertex. -/
theorem codeX_fresh (k : Fin S.coupons) (labels : List G) (p m : ℕ) :
    codeX code (freshVertex k labels p m) =
      freshX k.val (labels.map fun g => (code g).val) p m none := by
  simp [codeX, freshX, freshVertex, codeV, freshC]

/-- The extended code of a grown vertex is the coded grown vertex. -/
theorem codeX_grown (k : Fin S.coupons) (labels : List G) (p m : ℕ) :
    codeX code (grownVertex k labels p m) =
      freshX k.val (labels.map fun g => (code g).val) p m (some p) := by
  simp [codeX, freshX, grownVertex, freshVertex, codeV, freshC]

/-- Coding the twists updated by transport before `L` gives the numeric twist update of the coded
    twists. -/
theorem twistC_codes (L : ℕ) (g : G) (x : TreeVertex S G) :
    (x.twists.mapIdx fun j tw =>
        match x.outputs[j]? with
        | some (some y) => if y.1 < L then tw ++ [g] else tw
        | _ => tw).map (fun tw => tw.map fun g => (code g).val) =
      twistC L (code g).val x.outputs (x.twists.map fun tw => tw.map fun g => (code g).val) := by
  unfold twistC
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, List.getD_eq_getElem?_getD]
    cases hx : x.outputs[j]? with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some y => by_cases hy : y.1 < L <;> simp [hy]

variable (X : XTables)
  (hout' : ∀ k : Fin S.coupons, X.outLetters k.val = (S.output k).map Fin.val)
  (hact' : ∀ (g : G) (a : Fin n) (i : ℕ), X.actNat (code g).val a.val i = act g a i)
  (hin : ∀ k : Fin S.coupons, k.val ∈ X.emptyIn ↔ S.input k = [])

include hout' hact' in
/-- Extended coding commutes with transport. -/
theorem codeX_transport (L : ℕ) (g : G) (x : TreeVertex S G) :
    codeX code (x.transportBefore act L g) = transportX X L (code g).val (codeX code x) := by
  unfold codeX transportX
  rw [codeV_transport X.toFoldTables code hout' hact']
  simp only [Prod.mk.injEq, true_and]
  exact ⟨rfl, twistC_codes code L g x⟩

include hout' hact' hin in
/-- **The step of a composition on coded vertices.** -/
theorem map_stepVertices (vs : List (TreeVertex S G)) (g₃ : G) :
    ∀ {v w : List (Fin n)} (B : Expr S v w) (ℓ : Expr.Labels G readers B),
      (stepVertices act vs g₃ B ℓ).map (codeX code) =
        stepVerts X (vs.map (codeX code)) (code g₃).val (descOf code hr B ℓ)
  | _, _, .coupon _, _ => by simp [stepVertices, descOf, stepVerts]
  | _, _, .id _, _ => by simp [stepVertices, descOf, stepVerts]
  | _, _, .read _, _ => by simp [stepVertices, descOf, stepVerts]
  | _, _, .comp _ _, _ => by simp [stepVertices, descOf, stepVerts]
  | _, _, .tensor f g, ℓ => by
    cases f with
    | tensor f₁ f₂ =>
      cases f₁ with
      | id l =>
        cases f₂ with
        | coupon k =>
          cases g with
          | id r =>
            by_cases hk : S.input k = []
            · have hk' : k.val ∈ X.emptyIn := (hin k).2 hk
              simp [stepVertices, descOf, stepVerts, List.map_map, Function.comp_def, hk, hk',
                codeX_move, codeX_transport code X hout' hact', codeX_fresh, hout']
            · have hk' : k.val ∉ X.emptyIn := fun h => hk ((hin k).1 h)
              simp [stepVertices, descOf, stepVerts, List.map_map, Function.comp_def, hk, hk',
                codeX_move, codeX_close, codeX_transport code X hout' hact', codeX_grown, hout']
          | _ => simp [stepVertices, descOf, stepVerts]
        | read a =>
          cases g with
          | id r => simp [stepVertices, descOf, stepVerts, List.map_map, Function.comp_def, codeX_read,
              Expr.readerLetter]
          | _ => simp [stepVertices, descOf, stepVerts]
        | _ => cases g <;> simp [stepVertices, descOf, stepVerts]
      | _ => cases f₂ <;> cases g <;> simp [stepVertices, descOf, stepVerts]
    | _ => cases g <;> simp [stepVertices, descOf, stepVerts]

include hout' hact' hin in
/-- **The stack reading pushes the entry of an expression.** -/
theorem foldl_foldStep : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e)
    (st : List XEntry),
    (e.tokens.zip (Expr.postLabels code hr e ℓ)).foldl (foldStep X) st = entryOf code hr act e ℓ :: st
  | _, _, .coupon k, g, st => by
    simp [Expr.tokens, Expr.postLabels, foldStep, entryOf, treeVertices, codeX_fresh, hout', descOf, leafDesc]
  | _, _, .id w, g, st => by
    simp [Expr.tokens, Expr.postLabels, foldStep, entryOf, treeVertices, descOf, leafDesc]
  | _, _, .read a, ℓ, st => by
    simp [Expr.tokens, Expr.postLabels, foldStep, entryOf, treeVertices, descOf, leafDesc]
  | _, _, .comp f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_foldStep f ℓ.2.1 st, foldl_foldStep g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    simp [foldStep, entryOf, treeVertices, descOf, map_stepVertices code hr X hout' hact' hin]
  | _, _, .tensor f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_foldStep f ℓ.2.1 st, foldl_foldStep g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    simp [foldStep, entryOf, treeVertices, descOf, List.map_map, Function.comp_def, codeX_move]

end Spec

end TreeFold

end SymPlGH.Evaluation.Odd.Record
