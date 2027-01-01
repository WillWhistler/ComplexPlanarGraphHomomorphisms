module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPatRoles
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCells

/-!
# The identities of the local tables at bits, for plain, reflected and rejected codes

At the blocks of type Q, on each closed $X$ path $c=c'+t$ is substituted; a left attachment contributes only a
linear extra sign, a right attachment contributes $(-1)^{td}$, and the equations are reversed at adjoints
(Lemma 17.27).

The identity of a local table at bits (`TabId`): at every homogeneous solution of its rows, the local mixed term plus
the correction at the marks is the effective attachment term. It holds for the phase table of an atom with the identity
of the atom at bits (`tabId_phaseLocal`), for a table with an added row (`tabId_contra`), and for the reflected table
with the marks and the bits of the two words exchanged (`tabId_reflect`). The laws of a table for the data of the
closed paths (`QTabLaw`: marked odd coefficients, no quadratic part, conservation from the homogeneous rows, and off
the pinned tables the rows on the marks, the identity and the conservation of the marks) pass to a table with an
added row and to the reflected table (`QTabLaw.contra`, `QTabLaw.reflect`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record LabelProp

namespace LabelProp

variable {n : ℕ} (nb : Fin n → ℕ) (ξ : Fin n → ZMod 2)

/-- The effective attachment row of a local table. -/
def tabEff (t : QLocal) : List Bool :=
  List.zipWith (fun b (l : Fin 4) => xor b (decide (l.val % 2 = 1))) t.2.1 t.2.2.2.1

/-- **The identity of a local table at bits**: at every homogeneous solution of its rows, the local mixed term plus the
correction at the marks `m` is the effective attachment term. -/
def TabId (wo wi : List (Fin n)) (m : List (ZMod 2)) (t : QLocal) : Prop :=
  ∀ y : List (ZMod 2), y.length = wordBits nb wo + wordBits nb wi → (∀ r ∈ t.1, listDot r.1 y = 0) →
    atomCut nb wo wi y m + atomCorr nb ξ wo wi y m = listDot (tabEff t) y

/-- The table identity is preserved by contragredience. -/
theorem tabId_contra {wo wi : List (Fin n)} {m : List (ZMod 2)} {t : QLocal} (h : TabId nb ξ wo wi m t) :
    TabId nb ξ wo wi m (contraLocal t) :=
  fun y hy hr => h y hy fun r hrm => hr r (List.mem_cons_of_mem _ hrm)

/-- Padding a list to its own length leaves it unchanged. -/
theorem padTo_of_length {α : Type} (d : α) (l : List α) {w : ℕ} (h : l.length = w) : padTo d w l = l := by
  subst h
  simp [padTo]

/-- Negation in `Fin 4` preserves parity. -/
theorem neg_parity (l : Fin 4) : decide ((-l).val % 2 = 1) = decide (l.val % 2 = 1) := by
  revert l; decide

/-- Zipping commutes with swapping. -/
theorem zipWith_swapAt {α β γ : Type} (f : α → β → γ) (k : ℕ) (A : List α) (B : List β) (h : A.length = B.length) :
    List.zipWith f (swapAt k A) (swapAt k B) = swapAt k (List.zipWith f A B) := by
  simp only [swapAt]
  rw [List.zipWith_append (by simp [h]), List.drop_zipWith, List.take_zipWith]

/-- The effective table of a reflected local table. -/
theorem tabEff_reflect (k m' : ℕ) (t : QLocal) (hat : t.2.1.length = k + m') (hlin : t.2.2.2.1.length = k + m') :
    tabEff (reflectLocal k m' t) = swapAt k (tabEff t) := by
  unfold tabEff reflectLocal
  simp only
  rw [padTo_of_length _ _ hat, padTo_of_length _ _ hlin]
  have e : List.zipWith (fun b (l : Fin 4) => xor b (decide (l.val % 2 = 1))) (swapAt k t.2.1)
      ((swapAt k t.2.2.2.1).map fun a => -a) =
      List.zipWith (fun b (l : Fin 4) => xor b (decide (l.val % 2 = 1))) (swapAt k t.2.1) (swapAt k t.2.2.2.1) := by
    rw [List.zipWith_map_right]
    congr 1
    funext b l
    rw [neg_parity]
  rw [e, zipWith_swapAt _ _ _ _ (by rw [hat, hlin])]

/-- The atom cut is invariant under swapping the two sides. -/
theorem atomCut_swap (wo wi : List (Fin n)) (b a mb ma : List (ZMod 2)) (hb : b.length = wordBits nb wo)
    (ha : a.length = wordBits nb wi) (hmb : mb.length = wordBits nb wo) (hma : ma.length = wordBits nb wi) :
    atomCut nb wi wo (a ++ b) (ma ++ mb) = atomCut nb wo wi (b ++ a) (mb ++ ma) := by
  unfold atomCut
  rw [List.take_left' ha, List.take_left' hma, List.drop_left' ha, List.drop_left' hma, List.take_left' hb,
    List.take_left' hmb, List.drop_left' hb, List.drop_left' hmb, add_comm]

/-- The atom correction is invariant under swapping the two sides. -/
theorem atomCorr_swap (wo wi : List (Fin n)) (b a mb ma : List (ZMod 2)) (hb : b.length = wordBits nb wo)
    (ha : a.length = wordBits nb wi) (hmb : mb.length = wordBits nb wo) (hma : ma.length = wordBits nb wi) :
    atomCorr nb ξ wi wo (a ++ b) (ma ++ mb) = atomCorr nb ξ wo wi (b ++ a) (mb ++ ma) := by
  unfold atomCorr
  rw [List.take_left' ha, List.take_left' hma, List.drop_left' ha, List.drop_left' hma, List.take_left' hb,
    List.take_left' hmb, List.drop_left' hb, List.drop_left' hmb, add_comm]

/-- **The identity of the reflected table** (Lemma 17.27, Clifford summands, the reversed equations at adjoints): with
the bits and the marks of the two words exchanged. -/
theorem tabId_reflect (wo wi : List (Fin n)) (m : List (ZMod 2)) (t : QLocal)
    (hm : m.length = wordBits nb wo + wordBits nb wi) (hat : t.2.1.length = wordBits nb wo + wordBits nb wi)
    (hlin : t.2.2.2.1.length = wordBits nb wo + wordBits nb wi) (h : TabId nb ξ wo wi m t) :
    TabId nb ξ wi wo (m.drop (wordBits nb wo) ++ m.take (wordBits nb wo))
      (reflectLocal (wordBits nb wo) (wordBits nb wi) t) := by
  intro y hy hrow
  set a := y.take (wordBits nb wi) with ha_def
  set b := y.drop (wordBits nb wi) with hb_def
  have hy' : y = a ++ b := (List.take_append_drop _ y).symm
  have ha : a.length = wordBits nb wi := by rw [ha_def, List.length_take]; omega
  have hb : b.length = wordBits nb wo := by rw [hb_def, List.length_drop]; omega
  have hmb : (m.take (wordBits nb wo)).length = wordBits nb wo := by rw [List.length_take]; omega
  have hma : (m.drop (wordBits nb wo)).length = wordBits nb wi := by rw [List.length_drop]; omega
  have hrow' : ∀ r ∈ t.1, listDot r.1 (b ++ a) = 0 := by
    intro r hr
    have := hrow _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [hy', ← hb, ← ha, listDot_swapAt _ _ _ (by rw [length_padTo, ha, hb])] at this
    rw [show b.length + a.length = (b ++ a).length by simp, listDot_padTo] at this
    exact this
  have hf := h (b ++ a) (by simp [ha, hb]) hrow'
  rw [hy', atomCut_swap nb _ _ _ _ _ _ hb ha hmb hma, atomCorr_swap nb ξ _ _ _ _ _ _ hb ha hmb hma,
    List.take_append_drop, hf, tabEff_reflect _ _ t hat hlin, ← hb,
    listDot_swapAt _ _ _ (by rw [hb, ha]; unfold tabEff; rw [List.length_zipWith, hat, hlin]; omega)]

/-- **The laws of a local table** for the data of the closed paths, at the words `wo`, `wi` and the marks `m`: the odd
linear coefficients are marked, no quadratic part, the homogeneous rows force conservation, the lengths are those of the
words; when the table is not pinned its rows vanish on the marks, its identity at bits holds and the marks conserve. -/
structure QTabLaw (wo wi : List (Fin n)) (m : List (ZMod 2)) (t : QLocal) (pinned : Prop) : Prop where
  odd : OddMarked t.2.1 t.2.2.2.1 m
  quad : t.2.2.2.2.1 = []
  cons : ∀ y : List (ZMod 2), y.length = wordBits nb wo + wordBits nb wi → (∀ r ∈ t.1, listDot r.1 y = 0) →
    Conserves nb wo y
  lenM : m.length = wordBits nb wo + wordBits nb wi
  lenA : t.2.1.length = wordBits nb wo + wordBits nb wi
  lenR : ∀ r ∈ t.1, r.1.length ≤ wordBits nb wo + wordBits nb wi
  rows : ¬ pinned → ∀ r ∈ t.1, listDot r.1 m = 0
  id : ¬ pinned → TabId nb ξ wo wi m t
  marks : ¬ pinned → Conserves nb wo m

/-- The table law is preserved by contragredience. -/
theorem QTabLaw.contra {wo wi : List (Fin n)} {m : List (ZMod 2)} {t : QLocal} {P : Prop}
    (h : QTabLaw nb ξ wo wi m t P) : QTabLaw nb ξ wo wi m (contraLocal t) P where
  odd := h.odd
  quad := h.quad
  cons y hy hr := h.cons y hy fun r hrm => hr r (List.mem_cons_of_mem _ hrm)
  lenM := h.lenM
  lenA := h.lenA
  lenR r hr := by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact h.lenR r hr
  rows hp r hr := by
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · exact h.rows hp r hr
  id hp := tabId_contra nb ξ (h.id hp)
  marks := h.marks

/-- Conservation is invariant under swapping the two sides. -/
theorem conserves_swap (wo wi : List (Fin n)) (b a : List (ZMod 2)) (hb : b.length = wordBits nb wo)
    (ha : a.length = wordBits nb wi) (h : Conserves nb wo (b ++ a)) : Conserves nb wi (a ++ b) := by
  unfold Conserves at h ⊢
  rw [List.take_left' hb, List.drop_left' hb] at h
  rw [List.take_left' ha, List.drop_left' ha, h]

/-- Odd marking is preserved by dropping and taking. -/
theorem oddMarked_drop_take {att : List Bool} {lin : List (Fin 4)} {χ : List (ZMod 2)} (h : OddMarked att lin χ)
    (k : ℕ) : OddMarked (att.drop k) (lin.drop k) (χ.drop k) ∧ OddMarked (att.take k) (lin.take k) (χ.take k) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨by simp [h1], by simp [h2], fun i hi => ?_⟩, ⟨by simp [h1], by simp [h2], fun i hi => ?_⟩⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_drop] at hi ⊢
    have := h3 (k + i)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
    exact this hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take] at hi ⊢
    split_ifs at hi ⊢ with hik
    · have := h3 i
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
      exact this hi
    · simp at hi

/-- The table law is preserved by reflection. -/
theorem QTabLaw.reflect {wo wi : List (Fin n)} {m : List (ZMod 2)} {t : QLocal} {P : Prop}
    (h : QTabLaw nb ξ wo wi m t P) (hlin : t.2.2.2.1.length = wordBits nb wo + wordBits nb wi) :
    QTabLaw nb ξ wi wo (m.drop (wordBits nb wo) ++ m.take (wordBits nb wo))
      (reflectLocal (wordBits nb wo) (wordBits nb wi) t) P where
  odd := by
    have hd := oddMarked_drop_take h.odd (wordBits nb wo)
    show OddMarked (swapAt (wordBits nb wo) (padTo false (wordBits nb wo + wordBits nb wi) t.2.1))
      ((swapAt (wordBits nb wo) (padTo 0 (wordBits nb wo + wordBits nb wi) t.2.2.2.1)).map fun a => -a) _
    rw [padTo_of_length _ _ h.lenA, padTo_of_length _ _ hlin]
    have e := hd.1.append hd.2
    refine ⟨by simpa [swapAt] using e.1, by simpa [swapAt] using e.2.1, fun i hi => ?_⟩
    have hi' : ((swapAt (wordBits nb wo) t.2.2.2.1).getD i 0).val % 2 = 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hi
      rw [List.getD_eq_getElem?_getD]
      cases hg : (swapAt (wordBits nb wo) t.2.2.2.1)[i]? with
      | none => simp [hg] at hi
      | some l =>
        simp only [hg, Option.map_some, Option.getD_some] at hi ⊢
        have := neg_parity l
        simp only [decide_eq_decide] at this
        exact this.mp hi
    exact e.2.2 i (by simpa [swapAt] using hi')
  quad := by simp [reflectLocal, h.quad]
  cons y hy hr := by
    set a := y.take (wordBits nb wi) with ha_def
    set b := y.drop (wordBits nb wi) with hb_def
    have hy' : y = a ++ b := (List.take_append_drop _ y).symm
    have ha : a.length = wordBits nb wi := by rw [ha_def, List.length_take]; omega
    have hb : b.length = wordBits nb wo := by rw [hb_def, List.length_drop]; omega
    rw [hy']
    refine conserves_swap nb wo wi b a hb ha (h.cons (b ++ a) (by simp [ha, hb]) fun r hrm => ?_)
    have := hr _ (List.mem_map.mpr ⟨r, hrm, rfl⟩)
    simp only at this
    rw [hy', ← hb, ← ha, listDot_swapAt _ _ _ (by rw [length_padTo, ha, hb])] at this
    rw [← listDot_padTo r.1 (b ++ a)]
    rw [show (b ++ a).length = b.length + a.length by simp]
    exact this
  lenM := by simp [h.lenM]
  lenA := by simp [reflectLocal, swapAt, length_padTo]
  lenR r hr := by
    obtain ⟨r', -, rfl⟩ := List.mem_map.mp hr
    simp [swapAt, length_padTo]
  rows hp r hr := by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hmb : (m.take (wordBits nb wo)).length = wordBits nb wo := by rw [List.length_take]; have := h.lenM; omega
    have hma : (m.drop (wordBits nb wo)).length = wordBits nb wi := by rw [List.length_drop]; have := h.lenM; omega
    show listDot (swapAt (wordBits nb wo) (padTo false (wordBits nb wo + wordBits nb wi) r'.1)) _ = 0
    have e := listDot_swapAt (padTo false (wordBits nb wo + wordBits nb wi) r'.1) (m.drop (wordBits nb wo))
      (m.take (wordBits nb wo)) (by rw [length_padTo, hma, hmb])
    rw [hmb, List.take_append_drop] at e
    have e2 : listDot (padTo false (wordBits nb wo + wordBits nb wi) r'.1) m = listDot r'.1 m := by
      rw [← h.lenM, listDot_padTo]
    rw [e, e2]
    exact h.rows hp r' hr'
  id hp := tabId_reflect nb ξ wo wi m t h.lenM h.lenA hlin (h.id hp)
  marks hp := by
    have hmb : (m.take (wordBits nb wo)).length = wordBits nb wo := by rw [List.length_take]; have := h.lenM; omega
    have hma : (m.drop (wordBits nb wo)).length = wordBits nb wi := by rw [List.length_drop]; have := h.lenM; omega
    refine conserves_swap nb wo wi _ _ hmb hma ?_
    rw [List.take_append_drop]
    exact h.marks hp

end LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] (nb : Fin T.letters → ℕ)

/-- **The identity of the phase table of an atom** with the identity of the atom at bits. -/
theorem tabId_phaseLocal (wo wi : List (Fin T.letters)) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off : Fin 2) (lo : ℕ → Fin 2)
    (hlo : ∀ j, j < wo.length → (posOut lin j).val % 2 = (lo j).val) (hli : ∀ j, (posIn lin j).val % 2 = 0)
    (hB : BitId ρ rS nb wo wi att lo) :
    TabId nb (qXi ρ rS) wo wi (xMarks ρ nb wo ++ xMarks ρ nb wi) (phaseLocal nb wo wi lin ν att κ off) := by
  intro y hy hrow
  have hr := hrow (coefW nb (posOut (wo := wo) (wi := wi) fun _ => 1) wo 0 ++
    coefW nb (posIn (wo := wo) (wi := wi) fun _ => 1) wi 0, decide (off = 1)) (List.mem_singleton_self _)
  rw [hB y hy hr]
  congr 1
  simp only [tabEff, phaseLocal, attEffOf]
  rw [← List.zipWith_map_right (f := fun l : Fin 4 => decide (l.val % 2 = 1)) (g := xor), List.map_append,
    coefW4_map_par nb (posOut lin) lo _ 0 fun j _ hj => by
      have := hlo j (by simpa using hj)
      revert this
      generalize posOut lin j = a
      generalize lo j = b
      revert a b
      decide,
    coefW4_map_par nb (posIn lin) (fun _ => 0) _ 0 fun j _ _ => by
      have := hli j
      revert this
      generalize posIn lin j = a
      revert a
      decide]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
