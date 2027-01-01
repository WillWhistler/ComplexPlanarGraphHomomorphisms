module

public import SymPlGH.Paper.Section14RecordSubdivideGraph
public import SymPlGH.Paper.Section14RecordSubdivideLists

/-!
# The faces after the subdivision of an edge (proof of Lemma 14.11)

A white face of the state through the white dart `a` reads `a, q₁, q₂` where it read `a`; the entries of the two new
darts are empty, and every other entry is unchanged: the fringes of the edge of `b = right a` are now on the edge of
`p₁ = right a`, and the white corner at `right q₂ = b` is the one at `right a`. So the reading of every white face is
unchanged (`reading_subdivide`), and a face of the state is a face of the record exactly when the subdivided face is
the subdivided face of the record (`faceMatch_subdivide_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The darts of a face after the subdivision. -/
def subDarts (a : Dt) (l : List Dt) : List (Dt ⊕ Fin 4) := insTwo Sum.inl a (Sum.inr 1 : Dt ⊕ Fin 4) (Sum.inr 3) l

theorem insAfter_map_inl (a : Dt) (l : List Dt) :
    Subdivide.insAfter (Sum.inl a : Dt ⊕ Fin 4) [.inr 1, .inr 3] (l.map Sum.inl) = subDarts a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [subDarts, insTwo_cons, ← subDarts, ← ih]
    by_cases h : x = a
    · subst h; simp [Subdivide.insAfter]
    · simp [Subdivide.insAfter, h]

theorem Deco.chain_eq_chainOf {D : Type} (dc : Deco D) : ∀ (p : D) (l : List D),
    dc.chain p l = chainOf dc.entry p l
  | _, [] => rfl
  | p, w :: ws => by
    show dc.chain w ws ++ dc.entry w p = chainOf dc.entry w ws ++ dc.entry w p
    rw [Deco.chain_eq_chainOf dc w ws]

section Entries

variable (st : OState Dt) (a : Dt)
variable {cn : ℕ}

@[simp] theorem seg_subdivide_inl (x : Dt) : (st.subdivide a cn).seg (.inl x) = st.seg x := rfl
@[simp] theorem seg_subdivide_inr (i : Fin 4) : (st.subdivide a cn).seg (.inr i) = [] := rfl
theorem subdivide_fringes (z : Dt ⊕ Fin 4) : (st.subdivide a cn).fringes z = st.subFringes a z := rfl

theorem subdivide_fringes_right (w : Dt) (hw : w ≠ st.S.right a) :
    (st.subdivide a cn).fringes ((st.subdivide a cn).S.right (.inl w)) = st.fringes (st.S.right w) := by
  rw [subdivide_right_apply, subdivide_fringes]
  by_cases h1 : w = a
  · subst h1; simp [Subdivide.rightFun, OState.subFringes]
  · have h2 : st.S.right w ≠ st.S.right a := fun h => h1 (st.S.right.injective h)
    simp [Subdivide.rightFun, h1, hw, OState.subFringes, h2]

theorem subdivide_seg_right (p : Dt) (hp : p ≠ st.S.right a) (p' : Dt ⊕ Fin 4)
    (hc : PrevCorr Sum.inl a (Sum.inr 3 : Dt ⊕ Fin 4) p p') :
    (st.subdivide a cn).seg ((st.subdivide a cn).S.right p') = st.seg (st.S.right p) := by
  unfold PrevCorr at hc
  split_ifs at hc with h1
  · subst hc h1
    rw [subdivide_right_apply]
    simp [Subdivide.rightFun]
  · subst hc
    rw [subdivide_right_apply]
    simp [Subdivide.rightFun, h1, hp]

theorem subdivide_entry (w p : Dt) (hw : w ≠ st.S.right a) (hp : p ≠ st.S.right a) (p' : Dt ⊕ Fin 4)
    (hc : PrevCorr Sum.inl a (Sum.inr 3 : Dt ⊕ Fin 4) p p') :
    (st.subdivide a cn).frame.dc.entry (.inl w) p' = st.frame.dc.entry w p := by
  show ((st.subdivide a cn).deco.fringeLegs ((st.subdivide a cn).S.right (.inl w))).map Sum.inl ++
      (st.subdivide a cn).seg ((st.subdivide a cn).S.right p') =
    (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.seg (st.S.right p)
  rw [subdivide_seg_right st a p hp p' hc]
  unfold Deco.fringeLegs
  rw [show (st.subdivide a cn).deco.fringes = (st.subdivide a cn).fringes from rfl,
    subdivide_fringes_right st a w hw]
  rfl

theorem subdivide_entry_one : (st.subdivide a cn).frame.dc.entry (.inr 1) (.inl a) = [] := by
  show ((st.subdivide a cn).deco.fringeLegs ((st.subdivide a cn).S.right (.inr 1))).map Sum.inl ++
      (st.subdivide a cn).seg ((st.subdivide a cn).S.right (.inl a)) = []
  rw [subdivide_right_apply, subdivide_right_apply]
  simp [Deco.fringeLegs, OState.deco, Subdivide.rightFun, subdivide_fringes, OState.subFringes]

theorem subdivide_entry_three : (st.subdivide a cn).frame.dc.entry (.inr 3) (.inr 1) = [] := by
  show ((st.subdivide a cn).deco.fringeLegs ((st.subdivide a cn).S.right (.inr 3))).map Sum.inl ++
      (st.subdivide a cn).seg ((st.subdivide a cn).S.right (.inr 1)) = []
  rw [subdivide_right_apply, subdivide_right_apply]
  simp [Deco.fringeLegs, OState.deco, Subdivide.rightFun, subdivide_fringes, OState.subFringes]

/-- **The reading of a face after the subdivision**, the face missing `right a`. -/
theorem reading_subdivide (ds : List Dt) (hds : ∀ d ∈ ds, d ≠ st.S.right a) :
    (st.subdivide a cn).frame.dc.reading (subDarts a ds) = st.frame.dc.reading ds := by
  unfold Deco.reading
  cases hg : ds.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hg
    subst hg; rfl
  | some g =>
    obtain ⟨g', h1, h2⟩ := getLast?_insTwo Sum.inl a (Sum.inr 1 : Dt ⊕ Fin 4) (Sum.inr 3) ds g hg
    rw [subDarts, h1]
    simp only
    rw [Deco.chain_eq_chainOf, Deco.chain_eq_chainOf]
    exact chainOf_insTwo Sum.inl a (Sum.inr 1 : Dt ⊕ Fin 4) (Sum.inr 3) _ _ ds
      (fun w hw p hp p' hc => subdivide_entry st a w p (hds w hw) (hds p hp) p' hc)
      (subdivide_entry_one st a) (subdivide_entry_three st a) ds (fun _ h => h) g
      (List.mem_of_getLast? hg) g' h2

end Entries

/-! ## The faces of the record -/

section Darts

variable {m : ℕ} (e : Dt ≃ Fin m)

theorem subdivide_symm_lt (i : ℕ) (hi : i < m) (h : i < m + 4) :
    e.subdivide.symm ⟨i, h⟩ = .inl (e.symm ⟨i, hi⟩) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp

theorem subdivide_symm_add (k : Fin 4) (h : m + k.val < m + 4) :
    e.subdivide.symm ⟨m + k.val, h⟩ = .inr k := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp

theorem dartsOf_cons_of_lt (i : ℕ) (hi : i < m) (l : List ℕ) :
    dartsOf e (i :: l) = e.symm ⟨i, hi⟩ :: dartsOf e l := by
  simp [dartsOf, hi]

theorem dartsOf_cons_of_ge (i : ℕ) (hi : ¬ i < m) (l : List ℕ) : dartsOf e (i :: l) = dartsOf e l := by
  simp [dartsOf, hi]

/-- **The darts of a subdivided face of the record.** -/
theorem dartsOf_subFace (a : Dt) (l : List ℕ) :
    dartsOf e.subdivide (Subdivide.insAfter (e a).val [m + 1, m + 3] (l.filter (· < m))) =
      subDarts a (dartsOf e l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x < m
    · rw [List.filter_cons_of_pos (by simpa using hx), dartsOf_cons_of_lt e x hx, subDarts, insTwo_cons,
        ← subDarts]
      have hsplit : ∀ L : List ℕ, Subdivide.insAfter (e a).val [m + 1, m + 3] (x :: L) =
          (if x = (e a).val then [x, m + 1, m + 3] else [x]) ++ Subdivide.insAfter (e a).val [m + 1, m + 3] L := by
        intro L; by_cases h : x = (e a).val <;> simp [Subdivide.insAfter, h]
      rw [hsplit, ← ih]
      have hiff : e.symm ⟨x, hx⟩ = a ↔ x = (e a).val := by
        rw [Equiv.symm_apply_eq]; exact ⟨fun h => by rw [← h], fun h => Fin.ext h⟩
      unfold dartsOf
      rw [List.filterMap_append]
      congr 1
      by_cases hxa : x = (e a).val
      · rw [if_pos hxa, if_pos (hiff.2 hxa)]
        have h1 : m + 1 < m + 4 := by omega
        have h3 : m + 3 < m + 4 := by omega
        simp only [List.filterMap_cons, List.filterMap_nil, dif_pos (show x < m + 4 by omega), dif_pos h1,
          dif_pos h3, subdivide_symm_lt e x hx]
        have e1 : e.subdivide.symm ⟨m + 1, h1⟩ = Sum.inr 1 := by
          rw [Equiv.symm_apply_eq]; apply Fin.ext; simp
        have e3 : e.subdivide.symm ⟨m + 3, h3⟩ = Sum.inr 3 := by
          rw [Equiv.symm_apply_eq]; apply Fin.ext; simp
        rw [e1, e3]
      · rw [if_neg hxa, if_neg (fun h => hxa (hiff.1 h))]
        simp only [List.filterMap_cons, List.filterMap_nil, dif_pos (show x < m + 4 by omega),
          subdivide_symm_lt e x hx]
    · rw [List.filter_cons_of_neg (by simpa using hx), dartsOf_cons_of_ge e x hx, ih]

/-- **The item lists of a subdivided face of the record.** -/
theorem subItems_eq (a : Dt) (l : List ℕ) (its : List (List RItem)) :
    Record.subItems (e a).val (l.filter (· < m)) its = insItems a [] (dartsOf e l) its := by
  induction l generalizing its with
  | nil => cases its <;> rfl
  | cons x xs ih =>
    by_cases hx : x < m
    · rw [List.filter_cons_of_pos (by simpa using hx), dartsOf_cons_of_lt e x hx]
      have hiff : e.symm ⟨x, hx⟩ = a ↔ x = (e a).val := by
        rw [Equiv.symm_apply_eq]; exact ⟨fun h => by rw [← h], fun h => Fin.ext h⟩
      cases its with
      | nil => rfl
      | cons y ys =>
        simp only [Record.subItems, insItems, ih]
        by_cases hxa : x = (e a).val
        · rw [if_pos hxa, if_pos (hiff.2 hxa)]
        · rw [if_neg hxa, if_neg (fun h => hxa (hiff.1 h))]
    · rw [List.filter_cons_of_neg (by simpa using hx), dartsOf_cons_of_ge e x hx, ih]

end Darts

theorem insItems_reverse_flatten {α γ : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α) (its : List (List γ)), (insItems a [] l its).reverse.flatten = its.reverse.flatten
  | [], its => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [insItems]
    split_ifs <;> simp [insItems_reverse_flatten a xs ys]

theorem faceReading_subFace (n j : ℕ) (f : List ℕ × List (List RItem) × ℕ) (a : Dt) {m : ℕ} (e : Dt ≃ Fin m)
    (hj : j = (e a).val) (hn : n = m) :
    Record.faceReading (Record.subFace n j f) = Record.faceReading f := by
  subst hj hn
  unfold Record.faceReading Record.subFace
  simp only
  rw [subItems_eq e a, insItems_reverse_flatten]

variable {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {a : Dt}
variable {cn : ℕ}

theorem nodeValue_subdivide (j c i : ℕ) : nodeValue K (r.subdivide j c) i = nodeValue K r i := rfl

/-- **A face of the state is a face of the record exactly when the subdivided face is a face of the subdivided
record**, for a face of white darts through the white dart `a`. -/
theorem faceMatch_subdivide_iff (c : ℕ) (f : List ℕ × List (List RItem) × ℕ) (ds : List Dt) (R : List ℕ → ℂ)
    (rd : List SymPlGH.Decision.Even.Open.Item) (ha : st.C.faceColour a = false)
    (hds : ∀ d ∈ ds, st.C.faceColour d = false) :
    FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R rd ↔
      FaceMatch K (r.subdivide (e a).val c) nm e.subdivide (st.subdivide a cn).frame.dc.entry
        (st.subdivide a cn).ltr (Record.subFace r.graph.count (e a).val f) (subDarts a ds) R rd := by
  have hb : st.C.faceColour (st.S.right a) = true := by
    rw [st.C.colourAcrossEdge a, ha]; rfl
  have hnb : ∀ d ∈ ds, d ≠ st.S.right a := fun d hd h => by
    have := hds d hd
    rw [h, hb] at this
    exact absurd this (by simp)
  have hD : dartsOf e.subdivide (Record.subFace r.graph.count (e a).val f).1 = subDarts a (dartsOf e f.1) :=
    dartsOf_subFace e a f.1
  have hI : (Record.subFace r.graph.count (e a).val f).2.1 = insItems a [] (dartsOf e f.1) f.2.1 :=
    subItems_eq e a f.1 f.2.1
  have hR : Record.faceReading (Record.subFace r.graph.count (e a).val f) = Record.faceReading f :=
    faceReading_subFace _ _ f a e rfl rfl
  have hC : (Record.subFace r.graph.count (e a).val f).2.2 = f.2.2 := rfl
  have hrot := insTwo_rotate_iff Sum.inl a (Sum.inr 1 : Dt ⊕ Fin 4) (Sum.inr 3) Sum.getLeft? (fun _ => rfl) rfl rfl ds
    (dartsOf e f.1)
  -- the second part does not depend on the darts once the rotation is fixed
  have hpart2 : (∃ j t, ds = (dartsOf e f.1).rotate j ∧
        rd = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t ∧
        ∀ l : List ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map st.ltr) l →
          R (l.rotate t) = contentMap K r f.2.2 l) ↔
      (∃ j t, subDarts a ds = (subDarts a (dartsOf e f.1)).rotate j ∧
        rd = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t ∧
        ∀ l : List ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map st.ltr) l →
          R (l.rotate t) = contentMap K r f.2.2 l) := by
    constructor
    · rintro ⟨j, t, h1, h2, h3⟩
      obtain ⟨k, hk⟩ := hrot.1 ⟨j, h1⟩
      exact ⟨k, t, hk, h2, h3⟩
    · rintro ⟨j, t, h1, h2, h3⟩
      obtain ⟨k, hk⟩ := hrot.2 ⟨j, h1⟩
      exact ⟨k, t, hk, h2, h3⟩
  unfold FaceMatch
  rw [hD, hI, hR, hC]
  show _ ↔ _ ∧ ∃ j t, subDarts a ds = (subDarts a (dartsOf e f.1)).rotate j ∧
        rd = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t ∧
        ∀ l : List ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map st.ltr) l →
          R (l.rotate t) = contentMap K r f.2.2 l
  rw [← hpart2]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, t, hds', -, -⟩ := id h2
    have hmem : ∀ d ∈ dartsOf e f.1, d ≠ st.S.right a := fun d hd =>
      hnb d (by rw [hds']; exact (List.mem_rotate).2 hd)
    refine ⟨?_, h2⟩
    refine (forall₂_zip_rotate_insTwo_iff Sum.inl a (Sum.inr 1 : Dt ⊕ Fin 4) (Sum.inr 3) []
      (fun w p its => st.frame.dc.entry w p = (readingLegs r.program nm its).map Sum.inl)
      (fun w p its => (st.subdivide a cn).frame.dc.entry w p = (readingLegs r.program nm its).map Sum.inl)
      (dartsOf e f.1) ?_ ?_ ?_ f.2.1).1 h1
    · intro w hw p hp p' hc y
      rw [subdivide_entry st a w p (hmem w hw) (hmem p hp) p' hc]
    · rw [subdivide_entry_one]; rfl
    · rw [subdivide_entry_three]; rfl
  · rintro ⟨h1, h2⟩
    obtain ⟨j, t, hds', -, -⟩ := id h2
    have hmem : ∀ d ∈ dartsOf e f.1, d ≠ st.S.right a := fun d hd =>
      hnb d (by rw [hds']; exact (List.mem_rotate).2 hd)
    refine ⟨?_, h2⟩
    refine (forall₂_zip_rotate_insTwo_iff Sum.inl a (Sum.inr 1 : Dt ⊕ Fin 4) (Sum.inr 3) []
      (fun w p its => st.frame.dc.entry w p = (readingLegs r.program nm its).map Sum.inl)
      (fun w p its => (st.subdivide a cn).frame.dc.entry w p = (readingLegs r.program nm its).map Sum.inl)
      (dartsOf e f.1) ?_ ?_ ?_ f.2.1).2 h1
    · intro w hw p hp p' hc y
      rw [subdivide_entry st a w p (hmem w hw) (hmem p hp) p' hc]
    · rw [subdivide_entry_one]; rfl
    · rw [subdivide_entry_three]; rfl

end SymPlGH.Paper.Section14Record
