module

public import SymPlGH.Even.Direct.Cut.CutTranslate

/-!
# Reading runs of the values

See Lemmas 14.34 and 14.37. The values on a whole ribbon, or on an interval on either side of a crossing, are read
by the same operations with the port prefixes applied there. The letters read at a key of the oracle are segments
(`ReadSeg`): a literal selected letter, or a run of the values in coordinate order (its first coordinate, its length,
read reversed, read dualized) under a group term; a run reads the selected letters of its values (`segLetters`). A run
is one reference to a node of the decorated program of the values: the node of the slice of its values, or of the slice
with dual letters, read forward or as its dual (`runNode`, `den_runRef`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A segment of the letters read at a key**: a literal selected letter, or a run of the values in coordinate order
(its first coordinate, its length, read reversed, read dualized) under a group term on the left. -/
inductive ReadSeg (R : RecordDatum L) where
  | lit (s : Σ a : Fin R.letters, Fin (R.readerCount a))
  | run (start len : ℕ) (rev dual : Bool) (g : AccTerm)

/-- **The selected letter of a value** under a reading and an outer member. -/
def valSel (D : DecoReading R) (g : R.Perms) (v : CutVal R) : Σ a : Fin R.letters, Fin (R.readerCount a) :=
  D.selOf (g * v.2.2) (v.1, v.2.1, [])

/-- **The selected letters of a segment**, the values in coordinate order given. -/
def segLetters (D : DecoReading R) (leaf : ℕ → R.Perms) (vals : List (CutVal R)) : ReadSeg R → SelWord R
  | .lit s => [s]
  | .run st len rev dual g =>
      let w := ((vals.drop st).take len).map fun v => valSel D (g.eval leaf (fun _ => 1)) (if dual then dualV v else v)
      if rev then w.reverse else w

/-- **The slot of a value** in any group under an outer member: its letter, its start, and the outer member times its
member. -/
def valSlot {G : Type} [Group G] (g : G) (v : CutValG G) : SlotItem R G := .inr (v.1, v.2.1, g * v.2.2)

/-- **The slots of a segment** in any group, the values in coordinate order given. -/
def segSlots {G : Type} [Group G] (leaf : ℕ → G) (vals : List (CutValG G)) : ReadSeg R → List (SlotItem R G)
  | .lit s => [.inl s]
  | .run st len rev dual g =>
      let w := ((vals.drop st).take len).map fun v =>
        valSlot (R := R) (g.eval leaf (fun _ => 1)) (if dual then dualV v else v)
      if rev then w.reverse else w

/-- The value selection is the selection of the value slot. -/
theorem valSel_eq_sel (D : DecoReading R) (g : R.Perms) (v : CutVal R) :
    valSel D g v = (valSlot g v : SlotItem R R.Perms).sel D := rfl

/-- **The selected letters of a segment are those of its slots** at the slot permutations. -/
theorem segLetters_eq_map_segSlots (D : DecoReading R) (leaf : ℕ → R.Perms) (vals : List (CutVal R))
    (s : ReadSeg R) : segLetters D leaf vals s = (segSlots leaf vals s).map (SlotItem.sel D) := by
  cases s with
  | lit s => rfl
  | run st len rev dual g =>
      simp only [segLetters, segSlots]
      split_ifs <;> simp [List.map_reverse, List.map_map, Function.comp_def, valSel_eq_sel]

/-- The selected letter of a decorated letter is that of its value, the decorations read by the reading. -/
theorem selOf_eq_valSel (D : DecoReading R) (g : R.Perms) (t : DecoLetter) :
    D.selOf g t = valSel D g (evalDeco D.decoVal t) := by
  unfold valSel evalDeco DecoReading.selOf
  simp

/-- The node of a run among the two nodes of its slice: the slice when the reading flips the letters as often as the
order, the slice with dual letters otherwise. -/
def runNode (n t : ℕ) (rev dual : Bool) : ℕ := if rev ^^ dual then t else n

/-- **A run is one reference**: the node of the slice of its values (or of their duals) read forward, or as its dual
when reversed, under the group word of its term. -/
theorem den_runRef {ext : DecoProgram} {dv : ℕ → R.Perms} {n t : ℕ} {u : List (CutVal R)}
    (hn : (ext.word n).map (evalDeco dv) = u) (ht : (ext.word t).map (evalDeco dv) = u.map dualV)
    (D : DecoReading R) (hD : D.decoVal = dv) (gv : R.Perms) (rev dual : Bool) :
    DecoSel.den ext D (.ref (runNode n t rev dual) gv (!rev)) =
      let w := u.map fun v => valSel D gv (if dual then dualV v else v)
      if rev then w.reverse else w := by
  have key : ∀ i, (ext.word i).map (D.selOf gv) = ((ext.word i).map (evalDeco dv)).map (valSel D gv) := by
    intro i
    rw [List.map_map]
    exact List.map_congr_left fun x _ => by rw [selOf_eq_valSel, hD]; rfl
  have keyd : ∀ i, ((ext.word i).reverse.map DecoLetter.dual).map (D.selOf gv) =
      (((ext.word i).map (evalDeco dv)).map dualV).reverse.map (valSel D gv) := by
    intro i
    rw [List.map_map, List.map_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => by rw [Function.comp_apply, selOf_eq_valSel, hD]; rfl
  unfold runNode
  cases rev <;> cases dual <;> simp only [DecoSel.den, decoWordAt, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · rw [key, hn]
  · rw [key, ht, List.map_map]
    rfl
  · rw [keyd, ht, List.map_map, List.map_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => by simp only [Function.comp_apply, dualV_dualV]
  · rw [keyd, hn, List.map_reverse, List.map_map]
    rfl

/-- **A run is one reference** in any group: the slots of the node of the slice of its values (or of their duals),
read forward or as its dual when reversed, under the value of the group word of its term. -/
theorem slots_runRef {G : Type} [Group G] {ext : DecoProgram} {dv : ℕ → G} {n t : ℕ} {u : List (CutValG G)}
    (hn : (ext.word n).map (evalDeco dv) = u) (ht : (ext.word t).map (evalDeco dv) = u.map dualV)
    (gv : G) (rev dual : Bool) :
    DecoSel.slots ext dv (.ref (runNode n t rev dual) gv (!rev) : DecoSel R G) =
      let w := u.map fun v => valSlot (R := R) gv (if dual then dualV v else v)
      if rev then w.reverse else w := by
  have key : ∀ i, (ext.word i).map (fun t => (.inr (t.1, t.2.1, gv * (t.2.2.map dv).prod) : SlotItem R G)) =
      ((ext.word i).map (evalDeco dv)).map (valSlot (R := R) gv) := by
    intro i
    rw [List.map_map]
    rfl
  have keyd : ∀ i, ((ext.word i).reverse.map DecoLetter.dual).map
      (fun t => (.inr (t.1, t.2.1, gv * (t.2.2.map dv).prod) : SlotItem R G)) =
      (((ext.word i).map (evalDeco dv)).map dualV).reverse.map (valSlot (R := R) gv) := by
    intro i
    rw [List.map_map, List.map_reverse, List.map_reverse, List.map_map, List.map_map]
    rfl
  unfold runNode
  cases rev <;> cases dual <;> simp only [DecoSel.slots, decoWordAt, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · rw [key, hn]
  · rw [key, ht, List.map_map]
    rfl
  · rw [keyd, ht, List.map_map, List.map_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => by simp only [Function.comp_apply, dualV_dualV]
  · rw [keyd, hn, List.map_reverse, List.map_map]
    rfl

/-! ## The decorations at a position -/

/-- **The decorations of the letter at a position of the word of a node**, outermost first: down the concatenations by
the lengths, reflected under a dual, collecting the decorations (a reference to a later node reads the empty word). -/
def decosAt (ext : DecoProgram) : ℕ → ℕ → List ℕ
  | i, x =>
      match ext[i]? with
      | some (.cat l r) =>
          if x < (if l < i then (ext.word l).length else 0) then
            (if l < i then decosAt ext l x else [])
          else (if r < i then decosAt ext r (x - (if l < i then (ext.word l).length else 0)) else [])
      | some (.dual j) => if j < i then decosAt ext j ((ext.word j).length - 1 - x) else []
      | some (.deco h j) => if j < i then h :: decosAt ext j x else []
      | _ => []
termination_by i => i

/-- **The decorations at a position are those of the letter there.** -/
theorem decosAt_spec (ext : DecoProgram) : ∀ (i x : ℕ), x < (ext.word i).length →
    ((ext.word i)[x]?.map fun t => t.2.2) = some (decosAt ext i x) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro x hx
      by_cases hi : i < ext.length
      · have hw := DecoProgram.word_eq_read ext hi
        rw [decosAt, List.getElem?_eq_getElem hi]
        rw [hw] at hx ⊢
        cases hn : ext[i] with
        | empty => rw [hn] at hx; simp [DecoNode.read] at hx
        | letter q =>
            rw [hn] at hx
            simp only [DecoNode.read, List.length_singleton] at hx
            simp only [DecoNode.read]
            rw [show x = 0 by omega]
            rfl
        | cat l r =>
            rw [hn] at hx
            simp only [DecoNode.read, List.length_append] at hx ⊢
            by_cases hl : l < i <;> by_cases hr : r < i <;>
              simp only [hl, hr, ↓reduceIte, List.length_nil, List.nil_append, List.append_nil, Nat.not_lt_zero,
                Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hx ⊢
            · by_cases hxl : x < (ext.word l).length
              · rw [List.getElem?_append_left hxl, ite_eq_left hxl]
                exact ih l hl x hxl
              · rw [List.getElem?_append_right (by omega), ite_eq_right hxl]
                exact ih r hr _ (by omega)
            · rw [ite_eq_left hx]
              exact ih l hl x hx
            · exact ih r hr x hx
        | dual j =>
            rw [hn] at hx
            simp only [DecoNode.read, List.length_map, List.length_reverse] at hx ⊢
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte] at hx ⊢
              rw [List.getElem?_map, List.getElem?_reverse hx, Option.map_map]
              have := ih j hj ((ext.word j).length - 1 - x) (by omega)
              rw [← this]
              rfl
            · simp only [hj, ↓reduceIte, List.length_nil] at hx
              exact absurd hx (Nat.not_lt_zero _)
        | deco h j =>
            rw [hn] at hx
            simp only [DecoNode.read, List.length_map] at hx ⊢
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte] at hx ⊢
              have := ih j hj x hx
              rw [List.getElem?_eq_getElem hx, Option.map_some, Option.some.injEq] at this
              rw [List.getElem?_map, List.getElem?_eq_getElem hx, Option.map_some, Option.map_some]
              simp only [DecoLetter.decorate, this]
            · simp only [hj, ↓reduceIte, List.length_nil] at hx
              exact absurd hx (Nat.not_lt_zero _)
      · rw [DecoProgram.word_of_length_le ext (by omega)] at hx
        exact absurd hx (by simp)

/-- The member of the value of the letter at a position: the product of its decorations. -/
theorem member_at {G : Type} [Group G] (ext : DecoProgram) (dv : ℕ → G) {i x : ℕ} (hx : x < (ext.word i).length) :
    (((ext.word i).map (evalDeco dv))[x]?.map fun v => v.2.2) = some (((decosAt ext i x).map dv).prod) := by
  have h := decosAt_spec ext i x hx
  rw [List.getElem?_eq_getElem hx, Option.map_some, Option.some.injEq] at h
  rw [List.getElem?_map, List.getElem?_eq_getElem hx, Option.map_some, Option.map_some]
  simp only [evalDeco, h]

end CutGraph

end SymPlGH.Record.Direct
