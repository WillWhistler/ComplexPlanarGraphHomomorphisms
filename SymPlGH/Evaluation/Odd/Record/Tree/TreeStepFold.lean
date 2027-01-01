module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSource

/-!
# The steps of a tree state by a stack reading of its tokens

Lemmas 12.7 and 12.8 (in the local step the key `κ` is a fixed projection onto boundedly
many label positions), Lemmas 15.23 and 15.24.

The steps of the tree of an expression (`treeStepCount`), the positions read by each step (`treeKeyList`) and the
window of each step (`treeMove`) are computed by reading the postfix tokens with a stack (`seStep`). An entry of the
stack (`SEntry`) holds the tag of the token, the number of steps, the number of labels, the number of labels of the
first part, the descriptor of a layer, for every label in the order of the codes the step reading it first and the
step of its parent reading it, the window of every step, and for every token the number of steps after which its
part is complete. A leaf token pushes its entry; a composition joins a state and its layer (`seComp`), a tensor
token two parts (`seTensor`), as the steps of the tree do (`foldl_seStep`, `seOf`).

On a flat tree state the steps are counted (`seSteps_seOf`), a position is read by a step exactly when the step is
the first one reading it or the step of its parent (`mem_treeKeyList_iff_seReads`), and the windows are those of the
moves (`seWins_seOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **An entry of the stack reading of the steps**: the tag of the token, the number of steps, the number of labels,
the number of labels of the first part, the descriptor of a layer (the length of its left identity and whether it
reads), for every label the first step reading it and one more than the step of its parent reading it (`0` for none),
the window of every step, and for every token the number of steps after which its part is complete. -/
abbrev SEntry : Type := ℕ × ℕ × ℕ × ℕ × (ℕ × Bool) × List (ℕ × ℕ) × List (ℕ × Bool) × List ℕ

/-- The tag of an entry. -/
def seTag (E : SEntry) : ℕ := E.1
/-- The number of steps of an entry. -/
def seSteps (E : SEntry) : ℕ := E.2.1
/-- The number of labels of an entry. -/
def seArity (E : SEntry) : ℕ := E.2.2.1
/-- The number of labels of the first part of an entry. -/
def seArity1 (E : SEntry) : ℕ := E.2.2.2.1
/-- The layer descriptor of an entry. -/
def seDesc (E : SEntry) : ℕ × Bool := E.2.2.2.2.1
/-- The reading steps of the labels of an entry. -/
def seReads (E : SEntry) : List (ℕ × ℕ) := E.2.2.2.2.2.1
/-- The windows of the steps of an entry. -/
def seWins (E : SEntry) : List (ℕ × Bool) := E.2.2.2.2.2.2.1
/-- The completion steps of the tokens of an entry. -/
def seFins (E : SEntry) : List ℕ := E.2.2.2.2.2.2.2

/-- **The entry of a leaf token**: a coupon with one step reading its label, a reader with one step reading its two
labels, otherwise an identity with no step, described by the length of its word. -/
def seLeaf (t : ExprToken) : SEntry :=
  if t.1 = 0 then (0, 1, 1, 0, (0, false), [(0, 0)], [(0, false)], [1])
  else if t.1 = 2 then (2, 1, 2, 0, (0, true), [(0, 0), (0, 0)], [(0, true)], [1])
  else (1, 0, 1, 0, (t.2.length, false), [(0, 0)], [], [0])

/-- The parent step of the first label. -/
def setSr (v : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => (p.1, v) :: ps

/-- The reading steps of a label after `d` earlier steps. -/
def shiftRead (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + d, if p.2 = 0 then 0 else p.2 + d)

/-- **The entry of a composition** of a state `s` with a layer `L`: the steps of `s`, then the layer, which reads the
label of the composition, the top label of `s` and the labels of the layer, with the window of the layer; the tokens
of the layer and the composition are complete after the layer. -/
def seComp (s L : SEntry) : SEntry :=
  (3, seSteps s + 1, 1 + seArity s + seArity L, seArity s, (0, false),
    (seSteps s, 0) :: (setSr (seSteps s + 1) (seReads s) ++ (seReads L).map fun _ => (seSteps s, 0)),
    seWins s ++ [seDesc L],
    seFins s ++ (seFins L).map (fun _ => seSteps s + 1) ++ [seSteps s + 1])

/-- **The entry of a tensor product** of `f` and `g`: the steps of `g`, then those of `f`, then the check, which reads
the label of the product and the top labels of its parts; a layer is described by its left identity. -/
def seTensor (f g : SEntry) : SEntry :=
  (4, seSteps g + seSteps f + 1, 1 + seArity f + seArity g, seArity f,
    (if seTag f = 1 then ((seDesc f).1, decide (seTag g = 2)) else seDesc f),
    (seSteps g + seSteps f, 0) :: (setSr (seSteps g + seSteps f + 1) ((seReads f).map (shiftRead (seSteps g))) ++
      setSr (seSteps g + seSteps f + 1) (seReads g)),
    seWins g ++ seWins f ++ [(0, false)],
    (seFins f).map (· + seSteps g) ++ seFins g ++ [seSteps g + seSteps f + 1])

/-- The default entry. -/
def sdflt : SEntry := (0, 0, 0, 0, (0, false), [], [], [])

/-- **One token of the stack reading of the steps.** -/
def seStep (p : List SEntry × ExprToken) : List SEntry :=
  if p.2.1 = 3 then seComp (p.1[1]?.getD sdflt) (p.1[0]?.getD sdflt) :: p.1.drop 2
  else if p.2.1 = 4 then seTensor (p.1[1]?.getD sdflt) (p.1[0]?.getD sdflt) :: p.1.drop 2
  else seLeaf p.2 :: p.1

variable {n : ℕ} {S : CouponSignature n}

/-- **The entry of an expression.** -/
def seOf : ∀ {u v : List (Fin n)}, Expr S u v → SEntry
  | _, _, .coupon k => seLeaf (0, [k.val])
  | _, _, .id w => seLeaf (1, w.map Fin.val)
  | _, _, .read a => seLeaf (2, [a.val])
  | _, _, .comp f g => seComp (seOf f) (seOf g)
  | _, _, .tensor f g => seTensor (seOf f) (seOf g)

/-- **The stack reading pushes the entry of an expression.** -/
theorem foldl_seStep {u v : List (Fin n)} (e : Expr S u v) (rest : List ExprToken) (st : List SEntry) :
    (e.tokens ++ rest).foldl (fun s t => seStep (s, t)) st = rest.foldl (fun s t => seStep (s, t)) (seOf e :: st) := by
  induction e generalizing rest st with
  | coupon k => simp [Expr.tokens, seStep, seOf]
  | id w => simp [Expr.tokens, seStep, seOf]
  | read a => simp [Expr.tokens, seStep, seOf]
  | comp f g ihf ihg =>
    simp only [Expr.tokens, List.append_assoc, ihf, ihg, List.singleton_append, List.foldl_cons]
    simp [seStep, seOf]
  | tensor f g ihf ihg =>
    simp only [Expr.tokens, List.append_assoc, ihf, ihg, List.singleton_append, List.foldl_cons]
    simp [seStep, seOf]

/-- Casting an expression keeps its step entry. -/
theorem seOf_cast {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) : seOf (h ▸ e : Expr S u' v) = seOf e := by
  subst h
  rfl

/-- A composite entry has one more step than its first factor. -/
@[simp] theorem seSteps_seComp (s L : SEntry) : seSteps (seComp s L) = seSteps s + 1 := rfl
/-- A tensor entry has the steps of both factors plus one. -/
@[simp] theorem seSteps_seTensor (f g : SEntry) : seSteps (seTensor f g) = seSteps g + seSteps f + 1 := rfl
/-- A composite entry has arity one plus those of its factors. -/
@[simp] theorem seArity_seComp (s L : SEntry) : seArity (seComp s L) = 1 + seArity s + seArity L := rfl
/-- A tensor entry has arity one plus those of its factors. -/
@[simp] theorem seArity_seTensor (f g : SEntry) : seArity (seTensor f g) = 1 + seArity f + seArity g := rfl
/-- The first arity of a composite entry is the arity of its first factor. -/
@[simp] theorem seArity1_seComp (s L : SEntry) : seArity1 (seComp s L) = seArity s := rfl
/-- The reads of a composite entry are those of the first factor followed by the second factor's at
the step count. -/
@[simp] theorem seReads_seComp (s L : SEntry) : seReads (seComp s L) =
    (seSteps s, 0) :: (setSr (seSteps s + 1) (seReads s) ++ (seReads L).map fun _ => (seSteps s, 0)) := rfl
/-- The reads of a tensor entry are those of the factors, adjusted. -/
@[simp] theorem seReads_seTensor (f g : SEntry) : seReads (seTensor f g) =
    (seSteps g + seSteps f, 0) :: (setSr (seSteps g + seSteps f + 1) ((seReads f).map (shiftRead (seSteps g))) ++
      setSr (seSteps g + seSteps f + 1) (seReads g)) := rfl
/-- The windows of a composite entry are those of the first factor followed by the second factor's
description. -/
@[simp] theorem seWins_seComp (s L : SEntry) : seWins (seComp s L) = seWins s ++ [seDesc L] := rfl
/-- The windows of a tensor entry are those of the factors followed by the default. -/
@[simp] theorem seWins_seTensor (f g : SEntry) : seWins (seTensor f g) = seWins g ++ seWins f ++ [(0, false)] := rfl
/-- The finish steps of a composite entry are those of the first factor, then the next step once
    for each finish of the second factor, then the next step again. -/
@[simp] theorem seFins_seComp (s L : SEntry) : seFins (seComp s L) =
    seFins s ++ (seFins L).map (fun _ => seSteps s + 1) ++ [seSteps s + 1] := rfl
/-- The finish steps of a tensor entry are those of the factors followed by the final step. -/
@[simp] theorem seFins_seTensor (f g : SEntry) : seFins (seTensor f g) =
    (seFins f).map (· + seSteps g) ++ seFins g ++ [seSteps g + seSteps f + 1] := rfl

/-- Setting the second read component keeps the length. -/
theorem length_setSr (v : ℕ) (l : List (ℕ × ℕ)) : (setSr v l).length = l.length := by
  cases l <;> rfl

/-- Every read after setting is a tail read or a head read with the new component. -/
theorem mem_setSr {v : ℕ} {l : List (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ setSr v l) :
    x ∈ l.tail ∨ ∃ y ∈ l, x = (y.1, v) := by
  cases l with
  | nil => simp [setSr] at hx
  | cons p ps =>
    simp only [setSr, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
    · exact Or.inl hx

/-! ### Counts -/

/-- The arity of the entry of an expression is its arity. -/
theorem seArity_seOf : ∀ {u v : List (Fin n)} (e : Expr S u v), seArity (seOf e) = Expr.arity e
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by simp only [seOf, seArity_seComp, seArity_seOf f, seArity_seOf g, Expr.arity]
  | _, _, .tensor f g => by simp only [seOf, seArity_seTensor, seArity_seOf f, seArity_seOf g, Expr.arity]

/-- The entry of an expression has one read per label. -/
theorem length_seReads_seOf : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (seReads (seOf e)).length = Expr.arity e
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp only [seOf, seReads_seComp, List.length_cons, List.length_append, length_setSr, List.length_map,
      length_seReads_seOf f, length_seReads_seOf g, Expr.arity]
    omega
  | _, _, .tensor f g => by
    simp only [seOf, seReads_seTensor, List.length_cons, List.length_append, length_setSr, List.length_map,
      length_seReads_seOf f, length_seReads_seOf g, Expr.arity]
    omega

/-- The entry of an expression has one finish step per token. -/
theorem length_seFins_seOf : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (seFins (seOf e)).length = e.tokens.length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp only [seOf, seFins_seComp, List.length_append, List.length_map, List.length_singleton,
      length_seFins_seOf f, length_seFins_seOf g, Expr.tokens]
  | _, _, .tensor f g => by
    simp only [seOf, seFins_seTensor, List.length_append, List.length_map, List.length_singleton,
      length_seFins_seOf f, length_seFins_seOf g, Expr.tokens]

/-! ### The reading steps of the labels -/

/-- The reading steps of the label at a position. -/
def readAt (E : SEntry) (p : ℕ) : ℕ × ℕ := (seReads E).getD p (0, 0)

/-- The top label of an expression is read by no parent within it. -/
theorem readAt_seOf_zero_snd : ∀ {u v : List (Fin n)} (e : Expr S u v), (readAt (seOf e) 0).2 = 0
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp _ _ => rfl
  | _, _, .tensor _ _ => rfl

/-- Every valid read position gives a read of the entry. -/
theorem readAt_mem {E : SEntry} {p : ℕ} (h : p < (seReads E).length) : readAt E p ∈ seReads E := by
  unfold readAt
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- The first read of a composite entry is at its step count. -/
theorem readAt_seComp_zero (s L : SEntry) : readAt (seComp s L) 0 = (seSteps s, 0) := rfl

/-- The second read of a composite entry is its first factor's head read at the next step. -/
theorem readAt_seComp_one (s L : SEntry) (h : 0 < (seReads s).length) :
    readAt (seComp s L) 1 = ((readAt s 0).1, seSteps s + 1) := by
  unfold readAt
  rw [seReads_seComp, List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [length_setSr]; exact h)]
  cases hs : seReads s with
  | nil => rw [hs] at h; simp at h
  | cons x xs => rfl

/-- Later reads of a composite entry are those of its first factor. -/
theorem readAt_seComp_succ_succ (s L : SEntry) (p : ℕ) (h : p + 1 < (seReads s).length) :
    readAt (seComp s L) (p + 2) = readAt s (p + 1) := by
  unfold readAt
  rw [seReads_seComp, List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [length_setSr]; exact h)]
  cases hs : seReads s with
  | nil => rw [hs] at h; simp at h
  | cons x xs => rfl

/-- The reads of the second factor in a composite entry are at the step count. -/
theorem readAt_seComp_layer (s L : SEntry) (i : ℕ) (h : i < (seReads L).length) :
    readAt (seComp s L) (1 + (seReads s).length + i) = (seSteps s, 0) := by
  unfold readAt
  rw [seReads_seComp, show 1 + (seReads s).length + i = ((seReads s).length + i) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by rw [length_setSr]; omega), length_setSr, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map]

/-- The first read of a tensor entry is at the combined step count. -/
theorem readAt_seTensor_zero (f g : SEntry) : readAt (seTensor f g) 0 = (seSteps g + seSteps f, 0) := rfl

/-- The second read of a tensor entry is the first factor's head read shifted. -/
theorem readAt_seTensor_one (f g : SEntry) (h : 0 < (seReads f).length) :
    readAt (seTensor f g) 1 = ((readAt f 0).1 + seSteps g, seSteps g + seSteps f + 1) := by
  unfold readAt
  rw [seReads_seTensor, List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [length_setSr, List.length_map]; exact h)]
  cases hs : seReads f with
  | nil => rw [hs] at h; simp at h
  | cons x xs => rfl

/-- Later reads of the first factor in a tensor entry are shifted. -/
theorem readAt_seTensor_succ_succ (f g : SEntry) (p : ℕ) (h : p + 1 < (seReads f).length) :
    readAt (seTensor f g) (p + 2) = shiftRead (seSteps g) (readAt f (p + 1)) := by
  unfold readAt
  rw [seReads_seTensor, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by rw [length_setSr, List.length_map]; exact h)]
  cases hs : seReads f with
  | nil => rw [hs] at h; simp at h
  | cons x xs =>
    rw [hs] at h
    simp only [List.length_cons] at h
    simp only [List.map_cons, setSr, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]

/-- The middle read of a tensor entry is the second factor's head read at the final step. -/
theorem readAt_seTensor_mid (f g : SEntry) (h : 0 < (seReads g).length) :
    readAt (seTensor f g) (1 + (seReads f).length) = ((readAt g 0).1, seSteps g + seSteps f + 1) := by
  unfold readAt
  rw [seReads_seTensor, show 1 + (seReads f).length = (seReads f).length + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by rw [length_setSr, List.length_map]), length_setSr, List.length_map,
    Nat.sub_self]
  cases hs : seReads g with
  | nil => rw [hs] at h; simp at h
  | cons x xs => rfl

/-- The reads of the second factor in a tensor entry are its reads. -/
theorem readAt_seTensor_right (f g : SEntry) (i : ℕ) (h : i + 1 < (seReads g).length) :
    readAt (seTensor f g) (1 + (seReads f).length + (i + 1)) = readAt g (i + 1) := by
  unfold readAt
  rw [seReads_seTensor, show 1 + (seReads f).length + (i + 1) = ((seReads f).length + (i + 1)) + 1 by omega,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [length_setSr, List.length_map]; omega),
    length_setSr, List.length_map, Nat.add_sub_cancel_left]
  cases hs : seReads g with
  | nil => rw [hs] at h; simp at h
  | cons x xs => rfl

/-- **The reading steps of a flat tree state**: every label is first read before the last step, its parent reads it
at most at the last step and after its first reading, and the top label has no parent. -/
def ReadsOK (E : SEntry) : Prop :=
  ∀ x ∈ seReads E, x.1 < seSteps E ∧ x.2 ≤ seSteps E ∧ (x.2 = 0 ∨ x.1 + 1 < x.2)

/-- Valid reads are preserved by composition. -/
theorem readsOK_seComp (s L : SEntry) (hs : ReadsOK s) : ReadsOK (seComp s L) := by
  intro x hx
  rw [seReads_seComp, List.mem_cons, List.mem_append] at hx
  simp only [seSteps_seComp]
  rcases hx with rfl | hx | hx
  · simp
  · rcases mem_setSr hx with hx | ⟨y, hy, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hs x (List.mem_of_mem_tail hx)
      exact ⟨by omega, by omega, h3⟩
    · obtain ⟨h1, -, -⟩ := hs y hy
      exact ⟨by omega, le_rfl, Or.inr (by simp only; omega)⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    simp

/-- Valid reads are preserved by tensor products. -/
theorem readsOK_seTensor (f g : SEntry) (hf : ReadsOK f) (hg : ReadsOK g) : ReadsOK (seTensor f g) := by
  intro x hx
  rw [seReads_seTensor, List.mem_cons, List.mem_append] at hx
  simp only [seSteps_seTensor]
  rcases hx with rfl | hx | hx
  · simp
  · rcases mem_setSr hx with hx | ⟨y, hy, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hx)
      obtain ⟨h1, h2, h3⟩ := hf y hy
      unfold shiftRead
      split_ifs with h0
      · exact ⟨by omega, by omega, Or.inl rfl⟩
      · exact ⟨by omega, by omega, Or.inr (by rcases h3 with h3 | h3 <;> omega)⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨h1, -, -⟩ := hf z hz
      simp only [shiftRead]
      exact ⟨by omega, le_rfl, Or.inr (by omega)⟩
  · rcases mem_setSr hx with hx | ⟨y, hy, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hg x (List.mem_of_mem_tail hx)
      exact ⟨by omega, by omega, h3⟩
    · obtain ⟨h1, -, -⟩ := hg y hy
      exact ⟨by omega, le_rfl, Or.inr (by simp only; omega)⟩

open Bend in
/-- The entry of a flat tree state has valid reads. -/
theorem readsOK_seOf {v : List (Fin n)} {e : Expr S [] v} (he : IsFlatTreeState e) : ReadsOK (seOf e) := by
  induction he with
  | state k h =>
    rw [seOf_cast]
    intro x hx
    simp only [seOf, seLeaf, seReads, ↓reduceIte, List.mem_singleton] at hx
    subst hx
    simp [seSteps, seOf, seLeaf]
  | insert s k h _ ih => exact readsOK_seComp _ _ ih
  | read s _ ih => exact readsOK_seComp _ _ ih
  | juxtapose s s' _ _ ih ih' => exact readsOK_seTensor _ _ ih ih'

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The stack reading counts the steps.** -/
theorem seSteps_seOf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    seSteps (seOf e) = R.treeStepCount e
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f _ => by
    simp only [seOf, seSteps_seComp, seSteps_seOf f, treeStepCount]
  | _, _, .tensor f g => by
    simp only [seOf, seSteps_seTensor, seSteps_seOf f, seSteps_seOf g, treeStepCount]

/-- The positions read by the steps of an expression are those of the reading steps of its entry. -/
def KeysRead {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ j < R.treeStepCount e, ∀ p < Expr.arity e,
    (p ∈ R.treeKeyList e j ↔ (readAt (seOf e) p).1 = j ∨ (readAt (seOf e) p).2 = j + 1)

/-- Key reads are preserved by composition. -/
theorem keysRead_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (hok : ReadsOK (seOf s)) (hs : R.KeysRead s) : R.KeysRead (Expr.comp s L) := by
  intro j hj p hp
  have hlen := length_seReads_seOf s
  have hlenL := length_seReads_seOf L
  have hpos := R.arity_pos s
  have hS := R.seSteps_seOf s
  have h0 := readAt_seOf_zero_snd s
  change j < R.treeStepCount s + 1 at hj
  change p < 1 + Expr.arity s + Expr.arity L at hp
  change p ∈ R.treeKeyList (Expr.comp s L) j ↔ (readAt (seComp (seOf s) (seOf L)) p).1 = j ∨
    (readAt (seComp (seOf s) (seOf L)) p).2 = j + 1
  have hokS : ∀ q < Expr.arity s, (readAt (seOf s) q).1 < R.treeStepCount s ∧
      (readAt (seOf s) q).2 ≤ R.treeStepCount s := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hok _ (readAt_mem (by rw [hlen]; exact hq))
    rw [hS] at h1 h2
    exact ⟨h1, h2⟩
  rcases Nat.lt_or_ge j (R.treeStepCount s) with hj' | hj'
  · rw [R.treeKeyList_comp_of_lt s L hj']
    rcases p with _ | p
    · rw [readAt_seComp_zero]
      simp only [List.mem_map, Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_const, false_iff, not_or]
      rw [hS]
      omega
    · have hmem : p + 1 ∈ (R.treeKeyList s j).map (· + 1) ↔ p ∈ R.treeKeyList s j := by
        simp
      rw [hmem]
      rcases Nat.lt_or_ge p (Expr.arity s) with hp' | hp'
      · rw [hs j hj' p hp']
        rcases p with _ | p
        · rw [readAt_seComp_one _ _ (by omega), h0, hS]
          dsimp only
          constructor <;> rintro (h | h) <;> first | exact Or.inl h | omega
        · rw [show p + 1 + 1 = p + 2 by omega, readAt_seComp_succ_succ _ _ p (by omega)]
      · have hno : p ∉ R.treeKeyList s j := fun h => by
          have := R.treeKeyList_lt s j p h
          omega
        rw [show p + 1 = 1 + (seReads (seOf s)).length + (p - Expr.arity s) by omega,
          readAt_seComp_layer _ _ _ (by rw [hlenL]; omega), hS]
        simp only [hno, false_iff, not_or]
        omega
  · have hjs : j = R.treeStepCount s := by omega
    subst hjs
    rw [R.treeKeyList_comp_count]
    simp only [List.mem_cons, List.mem_map, List.mem_range]
    rcases p with _ | p
    · rw [readAt_seComp_zero, hS]
      simp
    · rcases p with _ | p
      · rw [readAt_seComp_one _ _ (by omega), hS]
        simp
      · rcases Nat.lt_or_ge (p + 1) (Expr.arity s) with hp' | hp'
        · rw [readAt_seComp_succ_succ _ _ p (by omega)]
          obtain ⟨h1, h2⟩ := hokS (p + 1) hp'
          constructor
          · rintro (h | h | ⟨i, hi, hi'⟩) <;> omega
          · rintro (h | h) <;> omega
        · rw [show p + 1 + 1 = 1 + (seReads (seOf s)).length + (p + 1 - Expr.arity s) by omega,
            readAt_seComp_layer _ _ _ (by rw [hlenL]; omega), hS]
          simp only [true_or, iff_true]
          exact Or.inr (Or.inr ⟨p + 1 - Expr.arity s, by omega, by omega⟩)

/-- Key reads are preserved by tensor products. -/
theorem keysRead_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (hokf : ReadsOK (seOf f)) (hokg : ReadsOK (seOf g)) (hf : R.KeysRead f) (hg : R.KeysRead g) :
    R.KeysRead (Expr.tensor f g) := by
  intro j hj p hp
  have hlenf := length_seReads_seOf f
  have hleng := length_seReads_seOf g
  have hposf := R.arity_pos f
  have hposg := R.arity_pos g
  have hSf := R.seSteps_seOf f
  have hSg := R.seSteps_seOf g
  have h0f := readAt_seOf_zero_snd f
  have h0g := readAt_seOf_zero_snd g
  change j < R.treeStepCount g + R.treeStepCount f + 1 at hj
  change p < 1 + Expr.arity f + Expr.arity g at hp
  change p ∈ R.treeKeyList (Expr.tensor f g) j ↔ (readAt (seTensor (seOf f) (seOf g)) p).1 = j ∨
    (readAt (seTensor (seOf f) (seOf g)) p).2 = j + 1
  have hokF : ∀ q < Expr.arity f, (readAt (seOf f) q).1 < R.treeStepCount f ∧
      (readAt (seOf f) q).2 ≤ R.treeStepCount f := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hokf _ (readAt_mem (by rw [hlenf]; exact hq))
    rw [hSf] at h1 h2
    exact ⟨h1, h2⟩
  have hokG : ∀ q < Expr.arity g, (readAt (seOf g) q).1 < R.treeStepCount g ∧
      (readAt (seOf g) q).2 ≤ R.treeStepCount g := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hokg _ (readAt_mem (by rw [hleng]; exact hq))
    rw [hSg] at h1 h2
    exact ⟨h1, h2⟩
  -- the reading steps at the three ranges of positions
  have hr0 : readAt (seTensor (seOf f) (seOf g)) 0 = (R.treeStepCount g + R.treeStepCount f, 0) := by
    rw [readAt_seTensor_zero, hSf, hSg]
  have hrf : ∀ q < Expr.arity f, readAt (seTensor (seOf f) (seOf g)) (q + 1) =
      ((readAt (seOf f) q).1 + R.treeStepCount g,
        if q = 0 then R.treeStepCount g + R.treeStepCount f + 1
        else if (readAt (seOf f) q).2 = 0 then 0 else (readAt (seOf f) q).2 + R.treeStepCount g) := by
    intro q hq
    rcases q with _ | q
    · rw [readAt_seTensor_one _ _ (by omega), hSf, hSg]
      simp
    · rw [show q + 1 + 1 = q + 2 by omega, readAt_seTensor_succ_succ _ _ q (by omega), hSg]
      simp [shiftRead]
  have hrg : ∀ q < Expr.arity g, readAt (seTensor (seOf f) (seOf g)) (1 + Expr.arity f + q) =
      ((readAt (seOf g) q).1, if q = 0 then R.treeStepCount g + R.treeStepCount f + 1 else (readAt (seOf g) q).2) := by
    intro q hq
    rcases q with _ | q
    · rw [Nat.add_zero, ← hlenf, readAt_seTensor_mid _ _ (by omega), hSf, hSg]
      simp
    · rw [← hlenf, readAt_seTensor_right _ _ q (by omega)]
      simp
  rcases Nat.lt_or_ge j (R.treeStepCount g) with h1 | h1
  · rw [R.treeKeyList_tensor_of_lt f g h1]
    rcases Nat.lt_or_ge p (1 + Expr.arity f) with hp1 | hp1
    · have hno : p ∉ (R.treeKeyList g j).map (· + (1 + Expr.arity f)) := fun h => by
        obtain ⟨a, -, ha⟩ := List.mem_map.mp h
        omega
      simp only [hno, false_iff, not_or]
      rcases p with _ | p
      · rw [hr0]
        omega
      · rw [hrf p (by omega)]
        dsimp only
        obtain ⟨h3, h4⟩ := hokF p (by omega)
        split_ifs <;> (try simp only [not_false_eq_true, and_true]) <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, p = 1 + Expr.arity f + q := ⟨p - (1 + Expr.arity f), by omega⟩
      have hmem : 1 + Expr.arity f + q ∈ (R.treeKeyList g j).map (· + (1 + Expr.arity f)) ↔
          q ∈ R.treeKeyList g j := by
        simp only [List.mem_map]
        exact ⟨fun ⟨a, ha, he⟩ => by rwa [show q = a by omega], fun h => ⟨q, h, by omega⟩⟩
      rw [hmem, hg j h1 q (by omega), hrg q (by omega)]
      rcases q with _ | q
      · simp only [↓reduceIte, h0g]
        omega
      · simp
  · rcases Nat.lt_or_ge j (R.treeStepCount g + R.treeStepCount f) with h2 | h2
    · rw [R.treeKeyList_tensor_of_le f g h1 h2]
      rcases p with _ | p
      · rw [hr0]
        simp only [List.mem_map, Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_const, false_iff, not_or]
        omega
      · have hmem : p + 1 ∈ (R.treeKeyList f (j - R.treeStepCount g)).map (· + 1) ↔
            p ∈ R.treeKeyList f (j - R.treeStepCount g) := by
          simp
        rw [hmem]
        rcases Nat.lt_or_ge p (Expr.arity f) with hp' | hp'
        · rw [hf _ (by omega) p hp', hrf p hp']
          dsimp only
          rcases p with _ | p
          · simp only [↓reduceIte, h0f]
            omega
          · simp only [Nat.add_one_ne_zero, ↓reduceIte]
            split_ifs with hz <;> (try simp only [or_false]) <;> omega
        · have hno : p ∉ R.treeKeyList f (j - R.treeStepCount g) := fun h => by
            have := R.treeKeyList_lt f _ p h
            omega
          obtain ⟨q, rfl⟩ : ∃ q, p = Expr.arity f + q := ⟨p - Expr.arity f, by omega⟩
          rw [show Expr.arity f + q + 1 = 1 + Expr.arity f + q by omega, hrg q (by omega)]
          dsimp only
          simp only [hno, false_iff, not_or]
          obtain ⟨h3, h4⟩ := hokG q (by omega)
          split_ifs <;> omega
    · have hjc : j = R.treeStepCount g + R.treeStepCount f := by omega
      subst hjc
      rw [R.treeKeyList_tensor_check]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases p with _ | p
      · rw [hr0]
        simp
      · rcases Nat.lt_or_ge p (Expr.arity f) with hp' | hp'
        · rw [hrf p hp']
          dsimp only
          obtain ⟨h3, h4⟩ := hokF p hp'
          rcases p with _ | p
          · simp
          · simp only [Nat.add_one_ne_zero, ↓reduceIte]
            split_ifs with hz <;> (try simp only [or_false, false_or]) <;> omega
        · obtain ⟨q, rfl⟩ : ∃ q, p = Expr.arity f + q := ⟨p - Expr.arity f, by omega⟩
          rw [show Expr.arity f + q + 1 = 1 + Expr.arity f + q by omega, hrg q (by omega)]
          obtain ⟨h3, h4⟩ := hokG q (by omega)
          rcases q with _ | q
          · simp
          · simp only [Nat.add_one_ne_zero, ↓reduceIte]
            omega

open Bend in
/-- **A position is read by a step of a flat tree state** exactly when the step is the first reading it or the step of
its parent. -/
theorem keysRead_flat {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    R.KeysRead e := by
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u'),
        R.KeysRead (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) := by
      intro u' hu
      subst hu
      intro j hj p hp
      change j < 1 at hj
      change p < 1 at hp
      obtain rfl : j = 0 := by omega
      obtain rfl : p = 0 := by omega
      simp [treeKeyList, readAt, seOf, seLeaf, seReads]
    exact key h
  | insert s k h hs ih => exact R.keysRead_comp s _ (readsOK_seOf hs) ih
  | read s hs ih => exact R.keysRead_comp s _ (readsOK_seOf hs) ih
  | juxtapose s s' hs hs' ih ih' => exact R.keysRead_tensor s s' (readsOK_seOf hs) (readsOK_seOf hs') ih ih'

/-! ### The windows of the steps -/

/-- **The windows of the steps of an expression are those of its entry**: the length of the word left of the window
of the move of every step and whether the window has a letter. -/
def WinsRead {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  (seWins (seOf e)).length = R.treeStepCount e ∧ ∀ j < R.treeStepCount e,
    (seWins (seOf e))[j]? = some ((R.treeMove e j).l.length, decide ((R.treeMove e j).x ≠ []))

/-- Window reads are preserved by composition when the description of `L` records the left length
    and the nonemptiness of the layer move. -/
theorem winsRead_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (hs : R.WinsRead s)
    (hL : seDesc (seOf L) = ((R.layerMove s L).l.length, decide ((R.layerMove s L).x ≠ []))) :
    R.WinsRead (Expr.comp s L) := by
  obtain ⟨hlen, hs⟩ := hs
  have hS := R.seSteps_seOf s
  refine ⟨?_, fun j hj => ?_⟩
  · change (seWins (seOf s) ++ [seDesc (seOf L)]).length = R.treeStepCount s + 1
    rw [List.length_append, hlen, List.length_singleton]
  · change j < R.treeStepCount s + 1 at hj
    change (seWins (seOf s) ++ [seDesc (seOf L)])[j]? = _
    rcases Nat.lt_or_ge j (R.treeStepCount s) with h1 | h1
    · rw [List.getElem?_append_left (by rw [hlen]; exact h1), hs j h1, R.treeMove_comp_of_lt s L h1]
      rfl
    · obtain rfl : j = R.treeStepCount s := by omega
      rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, R.treeMove_comp_count, hL]
      rfl

/-- Window reads are preserved by tensor products. -/
theorem winsRead_tensor {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg)
    (hf : R.WinsRead f) (hg : R.WinsRead g) : R.WinsRead (Expr.tensor f g) := by
  obtain ⟨hlf, hf⟩ := hf
  obtain ⟨hlg, hg⟩ := hg
  refine ⟨?_, fun j hj => ?_⟩
  · change (seWins (seOf g) ++ seWins (seOf f) ++ [(0, false)]).length =
      R.treeStepCount g + R.treeStepCount f + 1
    rw [List.length_append, List.length_append, hlf, hlg, List.length_singleton]
  · change j < R.treeStepCount g + R.treeStepCount f + 1 at hj
    change (seWins (seOf g) ++ seWins (seOf f) ++ [(0, false)])[j]? = _
    rcases Nat.lt_or_ge j (R.treeStepCount g) with h1 | h1
    · rw [List.append_assoc, List.getElem?_append_left (by rw [hlg]; exact h1), hg j h1,
        R.treeMove_tensor_of_lt f g h1]
      rfl
    · rcases Nat.lt_or_ge j (R.treeStepCount g + R.treeStepCount f) with h2 | h2
      · rw [List.getElem?_append_left (by rw [List.length_append, hlf, hlg]; omega),
          List.getElem?_append_right (by rw [hlg]; omega), hlg, hf _ (by omega), R.treeMove_tensor_of_le f g h1 h2]
        rfl
      · obtain rfl : j = R.treeStepCount g + R.treeStepCount f := by omega
        rw [List.getElem?_append_right (by rw [List.length_append, hlf, hlg]), List.length_append, hlf, hlg,
          Nat.sub_self, R.treeMove_tensor_check]
        rfl

open Bend in
/-- **The windows of the steps of a flat tree state are those of its entry.** -/
theorem winsRead_flat {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    R.WinsRead e := by
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u'), R.signature.input k = [] →
        R.WinsRead (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) := by
      intro u' hu h0
      subst hu
      refine ⟨rfl, fun j hj => ?_⟩
      change j < 1 at hj
      obtain rfl : j = 0 := by omega
      change some ((0 : ℕ), false) = some (([] : List (Fin R.letters)).length, decide (R.signature.input k ≠ []))
      rw [h0]
      rfl
    exact key h h
  | @insert l r s k h _ ih =>
    refine R.winsRead_comp s _ ih ?_
    have hX : seOf (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) = seLeaf (0, [k.val]) :=
      seOf_cast h (Expr.coupon k)
    simp [seOf, hX, seDesc, seTensor, seTag, seLeaf, layerMove, layerMoveCore, TreeMove.relabel]
  | @read l r a s _ ih =>
    refine R.winsRead_comp s _ ih ?_
    simp [seOf, seDesc, seTensor, seTag, seLeaf, layerMove, layerMoveCore, TreeMove.relabel]
  | juxtapose s s' _ _ ih ih' => exact R.winsRead_tensor s s' ih ih'

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
