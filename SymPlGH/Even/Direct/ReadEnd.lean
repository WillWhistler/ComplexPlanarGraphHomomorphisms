module

public import SymPlGH.Even.Direct.Leaf.LeafWords
public import SymPlGH.Even.Direct.DecoProgramDepth

/-!
# The end at which the letter of a strand start enters

See Lemma 14.34. The reader of a strand start sits at the end of its ribbon where its letter enters: the
orientation of the leaf occurrence of its letter. The descended end of a node (`DecoProgram.endNE`) reaches a leaf
through the first nonempty side of every concatenation and turns at every dual; it also records whether the word is
nonempty. The end of a reader is the descended end of its letter piece (`readEnd`); for a word of one letter it is the
orientation of its leaf occurrence (`readEnd_eq_occs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace DecoProgram

/-- **The descended end of a node and whether its word is nonempty**: the orientation of the leaf reached through the
first nonempty side of every concatenation, turned at every dual. -/
def endNE (P : DecoProgram) (i : ℕ) : Bool × Bool :=
  match P.node i with
  | .empty => (false, false)
  | .letter _ => (true, true)
  | .cat l r =>
      ((if (if _hl : l < i then endNE P l else (false, false)).2 then
          (if _hl : l < i then endNE P l else (false, false)).1
        else (if _hr : r < i then endNE P r else (false, false)).1),
        (if _hl : l < i then endNE P l else (false, false)).2 ||
          (if _hr : r < i then endNE P r else (false, false)).2)
  | .dual j =>
      ((if _hj : j < i then endNE P j else (false, false)).2 &&
          !(if _hj : j < i then endNE P j else (false, false)).1,
        (if _hj : j < i then endNE P j else (false, false)).2)
  | .deco _ j => if _hj : j < i then endNE P j else (false, false)
termination_by i

/-- The end at an address outside the program is the default. -/
theorem endNE_of_length_le (P : DecoProgram) {i : ℕ} (hi : P.length ≤ i) : P.endNE i = (false, false) := by
  rw [endNE, node_of_length_le P hi]

/-- **Appending nodes keeps the ends of the earlier nodes.** -/
theorem endNE_append (P Q : DecoProgram) : ∀ i, i < P.length → (P ++ Q).endNE i = P.endNE i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have e : ∀ j, j < i → (if _h : j < i then (P ++ Q).endNE j else (false, false)) =
      (if _h : j < i then P.endNE j else (false, false)) := fun j hj => by
    simp only [hj, dite_true]
    exact ih j hj (by omega)
  have e' : ∀ j, (if _h : j < i then (P ++ Q).endNE j else (false, false)) =
      (if _h : j < i then P.endNE j else (false, false)) := fun j => by
    by_cases hj : j < i
    · exact e j hj
    · simp [hj]
  rw [endNE, endNE, node_append P Q hi]
  generalize P.node i = n
  cases n with
  | empty => rfl
  | letter p => rfl
  | cat l r => simp only [e' l, e' r]
  | dual j => simp only [e' j]
  | deco h j => exact e' j

/-- The leaf occurrences of a node are as many as the letters of its word. -/
theorem length_occs (P : DecoProgram) : ∀ i, (P.occs i).length = (P.word i).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [occs, word_eq_node]
  generalize P.node i = n
  cases n with
  | empty => rfl
  | letter p => rfl
  | cat l r =>
      simp only [DecoNode.read, List.length_append]
      congr 1
      · split_ifs with hl
        · exact ih l hl
        · rfl
      · split_ifs with hr
        · exact ih r hr
        · rfl
  | dual j =>
      simp only [DecoNode.read]
      split_ifs with hj
      · simp [ih j hj]
      · rfl
  | deco h j =>
      simp only [DecoNode.read]
      split_ifs with hj
      · simp [ih j hj]
      · rfl

/-- The end of a concatenation is read off the ends of its parts. -/
theorem endSpec_cat {El Er : Bool × Bool} {Wl Wr : DecoWord} {Ol Or : List (ℕ × Bool)}
    (l1 : El.2 = decide (Wl ≠ [])) (l3 : Wl.length = 1 → El.1 = (Ol.headD (0, false)).2)
    (r1 : Er.2 = decide (Wr ≠ [])) (r2 : Er.2 = false → Er.1 = false)
    (r3 : Wr.length = 1 → Er.1 = (Or.headD (0, false)).2)
    (ol : Ol.length = Wl.length) (or : Or.length = Wr.length) :
    (El.2 || Er.2) = decide (Wl ++ Wr ≠ []) ∧ ((El.2 || Er.2) = false → (if El.2 then El.1 else Er.1) = false) ∧
      ((Wl ++ Wr).length = 1 → (if El.2 then El.1 else Er.1) = ((Ol ++ Or).headD (0, false)).2) := by
  refine ⟨by rw [l1, r1]; simp, fun h => ?_, fun h => ?_⟩
  · simp only [Bool.or_eq_false_iff] at h
    simp [h.1, r2 h.2]
  · rw [List.length_append] at h
    by_cases hW : Wl = []
    · subst hW
      have hEl : El.2 = false := by simp [l1]
      have hOl : Ol = [] := List.eq_nil_of_length_eq_zero (by simpa using ol)
      subst hOl
      simp only [hEl, Bool.false_eq_true, ite_false, List.nil_append]
      exact r3 (by simpa using h)
    · have hEl : El.2 = true := by simp [l1, hW]
      have h1 : Wl.length = 1 := by
        have := List.length_pos_of_ne_nil hW
        omega
      simp only [hEl, ite_true]
      rw [l3 h1]
      have hOl : Ol ≠ [] := fun h0 => by simp [h0] at ol; omega
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hOl
      rfl

/-- The end of a dual is read off the end of its argument. -/
theorem endSpec_dual {E : Bool × Bool} {W : DecoWord} {O : List (ℕ × Bool)}
    (h1 : E.2 = decide (W ≠ [])) (h3 : W.length = 1 → E.1 = (O.headD (0, false)).2)
    (ho : O.length = W.length) :
    E.2 = decide (W.reverse.map DecoLetter.dual ≠ []) ∧ (E.2 = false → (E.2 && !E.1) = false) ∧
      ((W.reverse.map DecoLetter.dual).length = 1 →
        (E.2 && !E.1) = ((O.reverse.map fun x => (x.1, !x.2)).headD (0, false)).2) := by
  refine ⟨by rw [h1]; simp, fun h => by simp [h], fun h => ?_⟩
  have hW : W.length = 1 := by simpa using h
  have hE : E.2 = true := by
    rw [h1]
    simp only [ne_eq, decide_eq_true_eq]
    intro h0
    simp [h0] at hW
  obtain ⟨x, rfl⟩ : ∃ x, O = [x] := List.length_eq_one_iff.mp (by omega)
  rw [hE, h3 hW]
  simp

/-- **The descended end of a word of one letter is the orientation of its leaf occurrence**; the second component says
whether the word is nonempty, and the end of an empty word is `false`. -/
theorem endNE_spec (P : DecoProgram) : ∀ i, (P.endNE i).2 = decide (P.word i ≠ []) ∧
    ((P.endNE i).2 = false → (P.endNE i).1 = false) ∧
      ((P.word i).length = 1 → (P.endNE i).1 = ((P.occs i).headD (0, false)).2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have g : ∀ j, (if j < i then P.endNE j else (false, false)).2 = decide ((if j < i then P.word j else []) ≠ []) ∧
      ((if j < i then P.endNE j else (false, false)).2 = false →
        (if j < i then P.endNE j else (false, false)).1 = false) ∧
      ((if j < i then P.word j else []).length = 1 →
        (if j < i then P.endNE j else (false, false)).1 = ((if j < i then P.occs j else []).headD (0, false)).2) :=
    fun j => by
      by_cases hj : j < i
      · simp only [hj, ite_true]
        exact ih j hj
      · simp [hj]
  have go : ∀ j, (if j < i then P.occs j else []).length = (if j < i then P.word j else []).length := fun j => by
    split_ifs
    · exact length_occs P j
    · rfl
  rw [endNE, occs, word_eq_node]
  generalize P.node i = n
  cases n with
  | empty => simp [DecoNode.read]
  | letter p => simp [DecoNode.read]
  | cat l r =>
      simp only [DecoNode.read, dite_eq_ite]
      exact endSpec_cat (g l).1 (g l).2.2 (g r).1 (g r).2.1 (g r).2.2 (go l) (go r)
  | dual j =>
      simp only [DecoNode.read, dite_eq_ite]
      have hd : (if j < i then (P.occs j).reverse.map (fun x => (x.1, !x.2)) else []) =
          (if j < i then P.occs j else []).reverse.map (fun x => (x.1, !x.2)) := by
        split_ifs <;> rfl
      rw [hd]
      exact endSpec_dual (g j).1 (g j).2.2 (go j)
  | deco h j =>
      simp only [DecoNode.read, dite_eq_ite]
      by_cases hj : j < i
      · simp only [hj, ite_true]
        obtain ⟨g1, g2, g3⟩ := ih j hj
        refine ⟨by rw [g1]; simp, g2, fun h' => ?_⟩
        exact g3 (by simpa using h')
      · simp [hj]

end DecoProgram

/-- **The end of a ribbon at which the letter of a letter piece enters** (Lemma 14.34): the descended end of the piece,
the true end when its leaf is read forward. -/
def readEnd (P : DecoProgram) (a : ℕ) : Bool := (P.endNE a).1

/-- **The end of a letter piece of one letter is the orientation of its leaf occurrence.** -/
theorem readEnd_eq_occs (P : DecoProgram) {a : ℕ} (h : (P.word a).length = 1) :
    readEnd P a = ((P.occs a).headD (0, false)).2 :=
  (DecoProgram.endNE_spec P a).2.2 h

end SymPlGH.Record.Direct
