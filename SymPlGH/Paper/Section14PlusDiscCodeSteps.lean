module

public import SymPlGH.Paper.Section14PlusDiscPrograms

/-!
# The codes of the directions computed by the query are those of the values (proof of Lemma 14.36)

The query of codes computes the code of every entry from the codes of the entries of its row at its choice, by a table
of its shape (`codeList`). The code of an entry is the table at the computed codes of its row (`codeList_step`). When
at every entry a nonzero value is a nonzero multiple of the direction of the table at the codes of its row, as soon as
the nonzero values of its row are multiples of the directions of their computed codes (the direction step of the rule
of the entry), every nonzero value is a nonzero multiple of the direction of its computed code (`codeList_hcode`, the
fact `hcodeD` of the fold at the computed codes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

section CodeSteps

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ} [NeZero r]
  (Sh : DiscShapes K V r)
  {E : Type} {eE : BitEncoding E} {d : ℕ}
  (entsP : Program E (List (FoldDiscEntry Sh.count)) eE (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((E × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
  (out : Fin Sh.count → Fin r → List (Fin r) → Fin r)

/-- A step of the query appends one code. -/
theorem codeStep_eq_append (e : E) (zs : List (Fin d)) (st : List (Fin r)) (te : ℕ × FoldDiscEntry Sh.count) :
    ∃ c, codeStep Sh chooseP out e zs st te = st ++ [c] :=
  ⟨_, rfl⟩

/-- The steps of the query extend the codes so far. -/
theorem foldl_codeStep_prefix (e : E) (zs : List (Fin d)) :
    ∀ (l : List (ℕ × FoldDiscEntry Sh.count)) (st : List (Fin r)),
      ∃ w, l.foldl (codeStep Sh chooseP out e zs) st = st ++ w ∧ w.length = l.length
  | [], st => ⟨[], by simp, rfl⟩
  | te :: l, st => by
      obtain ⟨w, hw, hl⟩ := foldl_codeStep_prefix e zs l (codeStep Sh chooseP out e zs st te)
      obtain ⟨c, hc⟩ := codeStep_eq_append Sh chooseP out e zs st te
      refine ⟨[c] ++ w, ?_, ?_⟩
      · rw [List.foldl_cons, hw, hc, List.append_assoc]
      · simp [hl]

/-- **The code of an entry is the table of its shape at its choice at the computed codes of its row**, when its row
names earlier entries. -/
theorem codeList_step (e : E) (zs : List (Fin d)) {t : ℕ} (ht : t < (entsP.run e).length)
    (hrow : ∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), zs)), p < t) :
    (codeList Sh entsP chooseP out e zs).getD t 0 =
      out (entsP.run e)[t].1 (chooseP.run ((e, t), zs))
        (((entsP.run e)[t].row (chooseP.run ((e, t), zs))).map fun p => (codeList Sh entsP chooseP out e zs).getD p 0) := by
  set ents := entsP.run e with hents
  set Lm := ents.mapIdx fun t ent => (t, ent) with hLm
  have hLlen : Lm.length = ents.length := by rw [hLm, List.length_mapIdx]
  set P := (Lm.take t).foldl (codeStep Sh chooseP out e zs) [] with hP
  have hPl : P.length = t := by
    obtain ⟨w, hw, hl⟩ := foldl_codeStep_prefix Sh chooseP out e zs (Lm.take t) []
    rw [hP, hw, List.nil_append, hl, List.length_take, hLlen]
    omega
  have hsplit : Lm = Lm.take t ++ (t, ents[t]) :: Lm.drop (t + 1) := by
    have hg : Lm[t]'(by rw [hLlen]; exact ht) = (t, ents[t]) := by
      simp [hLm]
    rw [← hg, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have hL : codeList Sh entsP chooseP out e zs = Lm.foldl (codeStep Sh chooseP out e zs) [] := rfl
  obtain ⟨w, hw, -⟩ := foldl_codeStep_prefix Sh chooseP out e zs (Lm.drop (t + 1))
    (codeStep Sh chooseP out e zs P (t, ents[t]))
  have hLeq : codeList Sh entsP chooseP out e zs = codeStep Sh chooseP out e zs P (t, ents[t]) ++ w := by
    rw [hL, hsplit, List.foldl_append, List.foldl_cons, ← hP, hw]
  have hget : ∀ p < t, (codeList Sh entsP chooseP out e zs).getD p 0 = P.getD p 0 := by
    intro p hp
    rw [hLeq, List.getD_append _ _ _ _ (by simp [codeStep, hPl]; omega)]
    simp only [codeStep]
    rw [List.getD_append _ _ _ _ (by rw [hPl]; exact hp)]
  rw [hLeq, List.getD_append _ _ _ _ (by simp [codeStep, hPl])]
  simp only [codeStep]
  rw [List.getD_append_right _ _ _ _ (by rw [hPl]), hPl, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have h := hget p (hrow p hp)
  rw [hLeq] at h
  simp only [codeStep] at h
  exact h.symm

/-- The steps of the query with the table that returns the choice append the choices. -/
theorem foldl_codeStep_choice (e : E) (zs : List (Fin d)) :
    ∀ (l : List (ℕ × FoldDiscEntry Sh.count)) (st : List (Fin r)),
      l.foldl (codeStep Sh chooseP (fun _ v _ => v) e zs) st = st ++ l.map fun te => chooseP.run ((e, te.1), zs)
  | [], st => by simp
  | te :: l, st => by
      rw [List.foldl_cons, foldl_codeStep_choice e zs l, List.map_cons]
      simp [codeStep]

/-- **With the table that returns the choice, the code of an entry is its choice** (the codes of the entries read
directly by the choice program, as the directions of the discs). -/
theorem codeList_choice (e : E) (zs : List (Fin d)) {t : ℕ} (ht : t < (entsP.run e).length) :
    (codeList Sh entsP chooseP (fun _ v _ => v) e zs).getD t 0 = chooseP.run ((e, t), zs) := by
  unfold codeList
  rw [foldl_codeStep_choice, List.nil_append, List.getD_eq_getElem _ _ (by simpa using ht)]
  simp

variable {n : ℕ} (dir : Fin r → V)

/-- **Every nonzero value is a nonzero multiple of the direction of its computed code** (the fact `hcodeD` at the
codes computed by the query): when the rows name earlier entries and at every entry the direction step holds — a
nonzero value is a nonzero multiple of the direction of the table of its shape at its choice at the computed codes of
its row, as soon as every nonzero value of its row is a nonzero multiple of the direction of its computed code. -/
theorem codeList_hcode (e : E) (dom : (Fin n → Fin d) → Prop) (val : ℕ → (Fin n → Fin d) → V)
    (hrow : ∀ t (ht : t < (entsP.run e).length) z, dom z →
      ∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z)), p < t)
    (hstep : ∀ t (ht : t < (entsP.run e).length) z, dom z → val t z ≠ 0 →
      (∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z)), val p z ≠ 0 →
        ∃ c : K, c ≠ 0 ∧ val p z = c • dir ((codeList Sh entsP chooseP out e (List.ofFn z)).getD p 0)) →
      ∃ c : K, c ≠ 0 ∧ val t z = c • dir (out (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z))
        (((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).map
          fun p => (codeList Sh entsP chooseP out e (List.ofFn z)).getD p 0))) :
    ∀ t < (entsP.run e).length, ∀ z, dom z → val t z ≠ 0 →
      ∃ c : K, c ≠ 0 ∧ val t z = c • dir ((codeList Sh entsP chooseP out e (List.ofFn z)).getD t 0) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht z hz hv
    rw [codeList_step Sh entsP chooseP out e (List.ofFn z) ht (hrow t ht z hz)]
    exact hstep t ht z hz hv fun p hp hvp =>
      ih p (hrow t ht z hz p hp) (lt_trans (hrow t ht z hz p hp) ht) z hz hvp

end CodeSteps

end SymPlGH.Paper.Section14Record
