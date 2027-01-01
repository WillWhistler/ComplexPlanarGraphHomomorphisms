module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesFold
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFacts

/-!
# The caps of a cap system by a stack reading of its tokens

See Section 15.

The caps of a cap system (`capVertices`) are computed by reading its postfix tokens, each with its own
label symbols, with a stack. An entry is the length of the input word, the coded caps relative to the
positions of that word (`capRel`), and the descriptor of the shape (`TreeFold.descOf`). A composition
whose left factor is a cap step `(id l ⊗ coupon k) ⊗ id r` puts the cap at the positions
`l, …, l + |input k| - 1` in front of the caps of its right factor, whose positions are moved past it
(`relabelC`). For a cap system this is `capVertices` on the positions of its word (`capRel_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CapFold

open TreeFold (Desc Entry VCode moveC freshC tensorDesc leafDesc descOf)

/-- A coded cap: coupon, label codes, positions. -/
abbrev CCode := ℕ × (List ℕ × List ℕ)

/-- A coded cap as a coded vertex: its positions as outputs without slots. -/
def toV (x : CCode) : VCode := (x.1, (x.2.1, x.2.2.map fun i => some (i, [])))

/-- The input letters of each coupon. -/
structure CapTables where
  inTable : List (List ℕ)

variable (T : CapTables)

/-- The input letters of a coupon code. -/
def CapTables.inLetters (k : ℕ) : List ℕ := T.inTable.getD k []

/-- Move the positions of a coded cap past a cap at `l` closing `m` letters. -/
def relabelC (l m : ℕ) (x : CCode) : CCode := (x.1, (x.2.1, x.2.2.map fun i => if i < l then i else i + m))

/-- The cap of a cap step with descriptor `d` and composition label code `c`. -/
def capOf (c : ℕ) (d : Desc) : CCode :=
  (d.2.getD 1 0, ([c, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0, d.2.getD 6 0, d.2.getD 5 0],
    (List.range (T.inLetters (d.2.getD 1 0)).length).map fun j => d.2.getD 0 0 + j))

/-- The caps of a composition from the descriptor of its left factor and the caps of its right factor. -/
def compCaps (c : ℕ) (d : Desc) (caps : List CCode) : List CCode :=
  if d.1 = 7 then capOf T c d :: caps.map (relabelC (d.2.getD 0 0) (T.inLetters (d.2.getD 1 0)).length)
  else []

local notation "dflt" => ((0, ([], (0, []))) : Entry)

/-- The move of the positions past a cap at `l` closing `m` letters. -/
def capMove (l m : ℕ) : ℕ → ℕ := fun i => if i < l then i else i + m

/-- The caps of a composition, as coded vertices. -/
def compCapsV (c : ℕ) (d : Desc) (caps : List VCode) : List VCode :=
  if d.1 = 7 then
    freshC (d.2.getD 1 0) [c, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0, d.2.getD 6 0, d.2.getD 5 0]
        (d.2.getD 0 0) (T.inLetters (d.2.getD 1 0)).length ::
      caps.map (moveC (capMove (d.2.getD 0 0) (T.inLetters (d.2.getD 1 0)).length))
  else []

/-- **One token of the stack reading of caps.** -/
def capStep (st : List Entry) (tl : ExprToken × List ℕ) : List Entry :=
  if tl.1.1 = 3 then
    (((st[1]?.getD dflt).1, (compCapsV T (tl.2.getD 0 0) ((st[1]?.getD dflt).2.2) ((st[0]?.getD dflt).2.1),
      (3, [])))) :: st.drop 2
  else if tl.1.1 = 4 then
    (((st[1]?.getD dflt).1 + (st[0]?.getD dflt).1, ([], tensorDesc (tl.2.getD 0 0) ((st[1]?.getD dflt).2.2)
      ((st[0]?.getD dflt).2.2)))) :: st.drop 2
  else if tl.1.1 = 0 then ((T.inLetters (tl.1.2.getD 0 0)).length, ([], leafDesc tl.1 tl.2)) :: st
  else if tl.1.1 = 1 then (tl.1.2.length, ([], leafDesc tl.1 tl.2)) :: st
  else (1, ([], leafDesc tl.1 tl.2)) :: st

/-- Relabelling a cap code moves its vertex. -/
theorem toV_relabel (l m : ℕ) (x : CCode) : toV (relabelC l m x) = moveC (capMove l m) (toV x) := by
  simp [toV, relabelC, moveC, capMove, List.map_map, Function.comp_def]

/-- The vertices of the composed caps are the composed cap vertices of the vertices of the caps. -/
theorem map_compCaps (c : ℕ) (d : Desc) (caps : List CCode) :
    (compCaps T c d caps).map toV = compCapsV T c d (caps.map toV) := by
  unfold compCaps compCapsV
  split_ifs
  · simp only [List.map_cons, List.map_map]
    congr 1
    · simp [toV, capOf, freshC, List.map_map, Function.comp_def]
    · exact List.map_congr_left fun x _ => toV_relabel _ _ x
  · rfl

section Spec

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- A cap coded with its label codes. -/
def codeC (x : CapVertex S G) : CCode := (x.coupon.val, (x.labels.map fun g => (code g).val, x.positions))

/-- **The caps of an expression relative to the positions of its input word.** -/
def capRel : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → List CCode
  | _, _, .comp f g, ℓ => compCaps T (code ℓ.1).val (descOf code hr f ℓ.2.1) (capRel g ℓ.2.2)
  | _, _, _, _ => []

/-- The entry of an expression. -/
def capEntryOf {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) : Entry :=
  (u.length, ((capRel T code hr e ℓ).map toV, descOf code hr e ℓ))

variable (hin : ∀ k : Fin S.coupons, T.inLetters k.val = (S.input k).map Fin.val)

include hin in
/-- **The stack reading of caps pushes the entry of an expression.** -/
theorem foldl_capStep : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e)
    (st : List Entry),
    (e.tokens.zip (Expr.postLabels code hr e ℓ)).foldl (capStep T) st = capEntryOf T code hr e ℓ :: st
  | _, _, .coupon k, g, st => by
    simp [Expr.tokens, Expr.postLabels, capStep, capEntryOf, capRel, descOf, leafDesc, hin]
  | _, _, .id w, g, st => by
    simp [Expr.tokens, Expr.postLabels, capStep, capEntryOf, capRel, descOf, leafDesc]
  | _, _, .read a, ℓ, st => by
    simp [Expr.tokens, Expr.postLabels, capStep, capEntryOf, capRel, descOf, leafDesc]
  | _, _, .comp f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_capStep f ℓ.2.1 st, foldl_capStep g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    simp [capStep, capEntryOf, capRel, descOf, map_compCaps]
  | _, _, .tensor f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_capStep f ℓ.2.1 st, foldl_capStep g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    simp [capStep, capEntryOf, capRel, descOf]

/-- The positions of a cap moved by a map. -/
def mapPos (f : ℕ → ℕ) (x : CapVertex S G) : CapVertex S G := ⟨x.coupon, x.labels, x.positions.map f⟩

/-- The label of a coupon carried along an equality of its output word. -/
def castLabel {v : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (x : Expr.Labels G readers (hk ▸ Expr.coupon k : Expr S (S.input k) v)) : G := by
  subst hk
  exact x

/-- The cap vertices after one cap. -/
theorem capVertices_step {l r v w' : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) (orig : List ℕ) :
    capVertices (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ orig =
      ⟨k, [ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1.1, ℓ.2.1.2.1.2.1, ℓ.2.1.2.2, castLabel k hk ℓ.2.1.2.1.2.2],
          (orig.drop l.length).take (S.input k).length⟩ ::
        capVertices rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length)) := by
  subst hk
  rfl

/-- The cap relation after one cap. -/
theorem capRel_step {l r v w' : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) :
    capRel T code hr (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ =
      (k.val, ([(code ℓ.1).val, (code ℓ.2.1.1).val, (code ℓ.2.1.2.1.1).val, (code ℓ.2.1.2.1.2.1).val,
          (code ℓ.2.1.2.2).val, (code (castLabel k hk ℓ.2.1.2.1.2.2)).val],
        (List.range (T.inLetters k.val).length).map fun j => l.length + j)) ::
        (capRel T code hr rest ℓ.2.2).map (relabelC l.length (T.inLetters k.val).length) := by
  subst hk
  simp [capRel, compCaps, capOf, descOf, castLabel]

/-- Mapping the original positions by `f` maps the positions of the cap vertices by `f`. -/
theorem capVertices_map (f : ℕ → ℕ) {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ),
      capVertices c ℓ (orig.map f) = (capVertices c ℓ orig).map (mapPos f) := by
  induction hc with
  | done => intro ℓ orig; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig
    rw [capVertices_step k hk rest ℓ, capVertices_step k hk rest ℓ, List.map_cons, ← List.map_take,
      ← List.map_drop, ← List.map_drop, ← List.map_append, ih]
    simp [mapPos, List.map_take]

/-- Removing `m` entries at `l` from `range n` gives the list `0, …, n - m - 1` with the entries
    from `l` on shifted by `m`. -/
theorem range_take_drop (n l m : ℕ) (h : l + m ≤ n) :
    (List.range n).take l ++ (List.range n).drop (l + m) =
      (List.range (n - m)).map fun i => if i < l then i else i + m := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hi : i < l
    · rw [List.getElem_append_left (by simp; omega)]
      simp [hi]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hi]
      omega

include hin in
/-- **The reading of caps is `capVertices`** on the positions of the word of a cap system. -/
theorem capRel_eq {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ ℓ : Expr.Labels G readers c, capRel T code hr c ℓ = (capVertices c ℓ (List.range w.length)).map (codeC code) := by
  induction hc with
  | done => intro ℓ; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ
    rw [capRel_step T code hr k hk rest ℓ, capVertices_step k hk rest ℓ, ih, hin, List.length_map,
      range_take_drop _ _ _ (by simp), capVertices_map _ ‹_›, List.map_cons, List.map_map, List.map_map]
    simp only [List.length_append, List.length_nil, Nat.add_zero]
    rw [show l.length + (S.input k).length + r.length - (S.input k).length = l.length + r.length by omega]
    congr 1
    · simp only [codeC, List.map_cons, List.map_nil]
      congr
      apply List.ext_getElem
      · simp
        omega
      · intro i h1 h2
        simp

end Spec

end CapFold

end SymPlGH.Evaluation.Odd.Record
