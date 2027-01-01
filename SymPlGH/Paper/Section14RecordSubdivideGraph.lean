module

public import SymPlGH.Paper.Section14RecordSubdivide

/-!
# The dart code after the subdivision of an edge (proof of Lemma 14.11)

The enumeration `Equiv.subdivide` reads the subdivided state `OState.subdivide` on the dart code of
`Record.subdivide`, with its rotation, pairing, shores, face colours and the names of the black corners, exactly when
the enumeration `e` reads the state on the dart code of the record (`subdivide_graph_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem getD_rangeMap_append {α : Type} (n : ℕ) (g : ℕ → α) (new : List α) (d : α) (i : ℕ) :
    ((List.range n).map g ++ new).getD i d = if i < n then g i else new.getD (i - n) d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h)]
    simp [h]

theorem Record.subShift_lt {n i : ℕ} (h : i < n) : Record.subShift n i = i := by
  simp [Record.subShift, h]

theorem Record.subShift_eq_iff {n i k : ℕ} (hk : k < n) : Record.subShift n i = k ↔ i = k := by
  unfold Record.subShift
  split_ifs with h
  · exact Iff.rfl
  · constructor
    · intro e; omega
    · intro e; omega

theorem Record.subShift_ne_add {n i : ℕ} (k : ℕ) (hk : k < 4) : Record.subShift n i ≠ n + k := by
  unfold Record.subShift
  split_ifs with h <;> omega

/-- The conjuncts of a denotation on the dart code. -/
def GraphMatch (r : Record) {Dt : Type} [Fintype Dt] [DecidableEq Dt] {m : ℕ} (e : Dt ≃ Fin m)
    (st : OState Dt) : Prop :=
  (∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0) ∧
    (∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) ∧
    (∀ d, st.C.shore d = r.graph.shore.getD (e d) false) ∧
    (∀ d, st.C.faceColour d = r.graph.shaded.getD (e d) false) ∧
    (∀ d, st.black d = true → st.cname d = r.graph.cornerNames.getD (e d) 0)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section
variable (st : OState Dt) (a : Dt)
variable {cn : ℕ}

@[simp] theorem subdivide_left_inl (x : Dt) : (st.subdivide a cn).S.left (.inl x) = .inl (st.S.left x) := rfl
@[simp] theorem subdivide_left_inr (i : Fin 4) :
    (st.subdivide a cn).S.left (.inr i) = .inr (Subdivide.newLeftFun i) := rfl
theorem subdivide_right_apply (z : Dt ⊕ Fin 4) :
    (st.subdivide a cn).S.right z = Subdivide.rightFun st.S a z := rfl
@[simp] theorem subdivide_shore (z : Dt ⊕ Fin 4) : (st.subdivide a cn).C.shore z = Subdivide.shore st.C a z := rfl
@[simp] theorem subdivide_colour (z : Dt ⊕ Fin 4) :
    (st.subdivide a cn).C.faceColour z = Subdivide.colour st.C a z := rfl
@[simp] theorem subdivide_cname (z : Dt ⊕ Fin 4) : (st.subdivide a cn).cname z = st.subCname cn z := rfl

theorem black_subdivide_inl (x : Dt) : (st.subdivide a cn).black (.inl x) = st.black x := rfl

theorem right_right (x : Dt) : st.S.right (st.S.right x) = x := st.C.pairInvolutive x

end

section Lists
variable (r : Record) (j c i : ℕ)

theorem sub_left_getD : (r.subdivide j c).graph.left.getD i 0 = if i < r.graph.count then
    Record.subShift r.graph.count (r.graph.left.getD i 0) else
    [r.graph.count + 1, r.graph.count, r.graph.count + 3, r.graph.count + 2].getD (i - r.graph.count) 0 := by
  simp only [Record.subdivide, Record.subGraph, getD_rangeMap_append]

theorem sub_right_getD : (r.subdivide j c).graph.right.getD i 0 = if i < r.graph.count then
    (if i = j then r.graph.count
      else if i = r.subB j ∧ r.graph.right.getD i 0 = j then r.graph.count + 3
      else Record.subShift r.graph.count (r.graph.right.getD i 0)) else
    [j, r.graph.count + 2, r.graph.count + 1, r.subB j].getD (i - r.graph.count) 0 := by
  simp only [Record.subdivide, Record.subGraph, getD_rangeMap_append]

theorem sub_shore_getD : (r.subdivide j c).graph.shore.getD i false = if i < r.graph.count then
    r.graph.shore.getD i false else
    [!r.graph.shore.getD j false, !r.graph.shore.getD j false, r.graph.shore.getD j false,
      r.graph.shore.getD j false].getD (i - r.graph.count) false := by
  simp only [Record.subdivide, Record.subGraph, Record.subExt, getD_rangeMap_append]

theorem sub_shaded_getD : (r.subdivide j c).graph.shaded.getD i false = if i < r.graph.count then
    r.graph.shaded.getD i false else
    [!r.graph.shaded.getD j false, r.graph.shaded.getD j false, !r.graph.shaded.getD j false,
      r.graph.shaded.getD j false].getD (i - r.graph.count) false := by
  simp only [Record.subdivide, Record.subGraph, Record.subExt, getD_rangeMap_append]

theorem sub_cornerNames_getD : (r.subdivide j c).graph.cornerNames.getD i 0 = if i < r.graph.count then
    r.graph.cornerNames.getD i 0 else [0, c, 0, c + 1].getD (i - r.graph.count) 0 := by
  simp only [Record.subdivide, Record.subGraph, Record.subExt, getD_rangeMap_append]

end Lists

variable {r : Record} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {a : Dt}
variable {cn : ℕ}

/-- **The dart code after the subdivision.** -/
theorem subdivide_graph_iff :
    GraphMatch r e st ↔ GraphMatch (r.subdivide (e a).val cn) e.subdivide (st.subdivide a cn) := by
  have hra : st.S.right a ≠ a := Subdivide.right_ne_self st.C a
  have hn : ∀ x : Dt, (e x).val < r.graph.count := fun x => (e x).isLt
  have heinj : ∀ x y : Dt, (e x).val = (e y).val → x = y := fun x y h => e.injective (Fin.ext h)
  have hne : (e (st.S.right a)).val ≠ (e a).val := fun h => hra (heinj _ _ h)
  have hsub : ∀ k : ℕ, k < 4 → r.graph.count + k - r.graph.count = k := fun k _ => by omega
  have hnl : ∀ k : ℕ, ¬ r.graph.count + k < r.graph.count := fun k => by omega
  constructor
  · rintro ⟨hl, hr, hs, hc, hk⟩
    have hb : r.subB (e a).val = (e (st.S.right a)).val := by rw [Record.subB, hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | i)
      · rw [subdivide_left_inl, Equiv.subdivide_inl, Equiv.subdivide_inl, sub_left_getD, if_pos (hn _),
          ← hl, Record.subShift_lt (hn _)]
      · rw [subdivide_left_inr, Equiv.subdivide_inr, Equiv.subdivide_inr, sub_left_getD, if_neg (hnl _),
          hsub _ i.isLt]
        fin_cases i <;> rfl
    · rintro (x | i)
      · rw [subdivide_right_apply, Equiv.subdivide_inl, sub_right_getD, if_pos (hn _)]
        by_cases h1 : x = a
        · subst h1
          simp only [Subdivide.rightFun, if_true, Equiv.subdivide_inr]
          simp
        · by_cases h2 : x = st.S.right a
          · subst h2
            simp only [Subdivide.rightFun, h1, if_false, if_true, Equiv.subdivide_inr, hne, hb, true_and,
              ← hr, right_right]
            simp
          · have hne1 : (e x).val ≠ (e a).val := fun h => h1 (heinj _ _ h)
            have hne2 : (e x).val ≠ (e (st.S.right a)).val := fun h => h2 (heinj _ _ h)
            simp only [Subdivide.rightFun, h1, h2, if_false, Equiv.subdivide_inl, hne1, hb, hne2, false_and,
              ← hr, Record.subShift_lt (hn _)]
      · rw [subdivide_right_apply, Equiv.subdivide_inr, sub_right_getD, if_neg (hnl _), hsub _ i.isLt]
        fin_cases i
        · simp [Subdivide.rightFun]
        · simp [Subdivide.rightFun]
        · simp [Subdivide.rightFun]
        · simp only [Subdivide.rightFun, Equiv.subdivide_inl, hb]
          simp
    · rintro (x | i)
      · rw [Equiv.subdivide_inl, sub_shore_getD, if_pos (hn _), ← hs]; rfl
      · rw [Equiv.subdivide_inr, sub_shore_getD, if_neg (hnl _), hsub _ i.isLt, ← hs]
        fin_cases i <;> rfl
    · rintro (x | i)
      · rw [Equiv.subdivide_inl, sub_shaded_getD, if_pos (hn _), ← hc]; rfl
      · rw [Equiv.subdivide_inr, sub_shaded_getD, if_neg (hnl _), hsub _ i.isLt, ← hc]
        fin_cases i <;> rfl
    · rintro (x | i) hbl
      · rw [black_subdivide_inl] at hbl
        rw [Equiv.subdivide_inl, sub_cornerNames_getD, if_pos (hn _), ← hk x hbl]; rfl
      · rw [Equiv.subdivide_inr, sub_cornerNames_getD, if_neg (hnl _), hsub _ i.isLt]
        fin_cases i <;> rfl
  · rintro ⟨hl, hr, hs, hc, hk⟩
    have h3 := hr (.inr 3)
    rw [subdivide_right_apply, Equiv.subdivide_inr, sub_right_getD, if_neg (hnl _),
      hsub _ (by decide)] at h3
    simp only [Subdivide.rightFun, Equiv.subdivide_inl] at h3
    simp at h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have := hl (.inl x)
      rw [subdivide_left_inl, Equiv.subdivide_inl, Equiv.subdivide_inl, sub_left_getD, if_pos (hn _)] at this
      exact ((Record.subShift_eq_iff (hn _)).1 this.symm).symm
    · intro x
      by_cases h1 : x = a
      · subst h1
        rw [h3, Record.subB]
      · by_cases h2 : x = st.S.right a
        · subst h2
          have hx := hr (.inl (st.S.right a))
          rw [subdivide_right_apply, Equiv.subdivide_inl, sub_right_getD, if_pos (hn _)] at hx
          simp only [Subdivide.rightFun, h1, if_false, if_true, Equiv.subdivide_inr, hne, ← h3, true_and] at hx
          rw [right_right]
          split_ifs at hx with h4
          · exact h4.symm
          · exact absurd hx.symm (Record.subShift_ne_add 3 (by omega))
        · have hx := hr (.inl x)
          have hne1 : (e x).val ≠ (e a).val := fun h => h1 (heinj _ _ h)
          have hne2 : (e x).val ≠ (e (st.S.right a)).val := fun h => h2 (heinj _ _ h)
          rw [subdivide_right_apply, Equiv.subdivide_inl, sub_right_getD, if_pos (hn _)] at hx
          simp only [Subdivide.rightFun, h1, h2, if_false, Equiv.subdivide_inl, hne1, ← h3, hne2,
            false_and] at hx
          exact ((Record.subShift_eq_iff (hn _)).1 hx.symm).symm
    · intro x
      have := hs (.inl x)
      rw [Equiv.subdivide_inl, sub_shore_getD, if_pos (hn _)] at this
      exact this
    · intro x
      have := hc (.inl x)
      rw [Equiv.subdivide_inl, sub_shaded_getD, if_pos (hn _)] at this
      exact this
    · intro x hbl
      have := hk (.inl x) (by rw [black_subdivide_inl]; exact hbl)
      rw [Equiv.subdivide_inl, sub_cornerNames_getD, if_pos (hn _)] at this
      exact this

end SymPlGH.Paper.Section14Record
