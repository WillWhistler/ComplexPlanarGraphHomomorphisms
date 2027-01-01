module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeRJoins

/-!
# The emitted vector without another wire on the left side (Lemma 14.11, (B2), (B5); Lemma 14.40)

Without another wire, the emitted vector on the left side of the hub is the expression `U ; (cup ; (J ⊗ I))`: the
unit `U` (a local tensor with no legs, so with no letters and no markers), the cup of the exposed wire, the aligned
map `J` and the identity `I` of the dual of the exposed wire. Its joins (`emitNL_joins`) are those of `U` and of `J`,
the first half of the cup with the source letters of `J`, and the second half of the cup with the letters of `I`,
reversed. Every outer letter is attached to the place of the source of `J` that the cup bends it to, with the letter
of the new readout as its outer end; there are no runs of their own (`Record.SwapContent.emitNL_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- The emitted vector without another wire on the left side of the hub. -/
abbrev emitNLE (U J : CExpr P.R.signature) (pc pd : ℕ × Bool) : CExpr P.R.signature :=
  .comp U (.comp (.cup pc) (.tensor J (.identity pd)))

theorem runTgt_cup0 {W : WordProgram} {pc : ℕ × Bool} {m : ℕ} (hc : (portWordAt W pc).length = m) :
    runTgt W (CExpr.cup (S := P.R.signature) pc) 0 = lettersAt 0 m false ++ (lettersAt 0 m true).reverse := by
  simp only [runTgt, hc]

section Joins

variable {W : WordProgram} {U J : CExpr P.R.signature} {pc pd : ℕ × Bool} {m : ℕ} {oU cU : ℕ → ℕ}
  (hU : GatherShape W U 0 0 oU cU)
  (hc : (portWordAt W pc).length = m) (hd : (portWordAt W pd).length = m)
  (hJ : (runSrc W J 0).length = m)

include hU hc hd hJ in
/-- **The joins of the emitted vector without another wire on the left side** (see the head of the file). -/
theorem emitNL_joins {x y : ℕ × ℕ} (h : JoinsAt W (emitNLE U J pc pd) 0 x y) :
    (x.1 < leafCount U ∧ y.1 < leafCount U) ∨
    (leafCount U + 1 ≤ x.1 ∧ leafCount U + 1 ≤ y.1 ∧
      JoinsAt W J 0 (unshiftL (leafCount U + 1) x) (unshiftL (leafCount U + 1) y)) ∨
    (∃ i < m, x = (leafCount U, i) ∧ y = shiftL (leafCount U + 1) (srcLetter W J i)) ∨
    (∃ t < m, x = (leafCount U, m - 1 - t) ∧ y = (leafCount U + 1 + leafCount J, t)) := by
  rcases joinsAt_comp0 U _ h with ⟨hx, hy, -⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hk, hy₀, rfl⟩
  · exact .inl ⟨hx, hy⟩
  · rcases joinsAt_comp0 _ _ hj with ⟨-, -, hj'⟩ | ⟨hx', hy', hj'⟩ | ⟨k, a, b, y₀, hk, hy₀, hyy⟩
    · exact absurd hj' joinsAt_cup_false
    · rcases joinsAt_tensor0 _ _ hj' with ⟨-, -, hj''⟩ | ⟨-, -, hj''⟩
      · simp only [unshiftL, leafCount] at hx' hy'
        have ex : unshiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) (unshiftL (leafCount U) x) =
            unshiftL (leafCount U + 1) x := Prod.ext (by simp only [unshiftL, leafCount]; omega) rfl
        have ey : unshiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) (unshiftL (leafCount U) y) =
            unshiftL (leafCount U + 1) y := Prod.ext (by simp only [unshiftL, leafCount]; omega) rfl
        rw [ex, ey] at hj''
        exact .inr (.inl ⟨by omega, by omega, hj''⟩)
      · exact absurd hj'' joinsAt_identity_false
    · rw [runTgt_cup0 hc] at hk
      rw [emitL_srcT hd] at hy₀
      have hxx : x = shiftL (leafCount U) (unshiftL (leafCount U) x) := (shiftL_unshiftL hx).symm
      have hyy' : y = shiftL (leafCount U) (shiftL 1 y₀) := by
        rw [show (1 : ℕ) = leafCount (CExpr.cup (S := P.R.signature) pc) from rfl, ← hyy]
        exact (shiftL_unshiftL hy).symm
      by_cases k1 : k < m
      · rw [List.getElem?_append_left (by rw [length_lettersAt']; omega)] at hk
        rw [List.getElem?_append_left (by rw [hJ]; omega)] at hy₀
        obtain ⟨hx1, -⟩ := lettersAt_get hk
        obtain ⟨-, rfl, -⟩ := src_of_getElem? hy₀
        refine .inr (.inr (.inl ⟨k, k1, ?_, ?_⟩))
        · rw [hxx, hx1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
        · rw [hyy']; exact Prod.ext (by simp only [shiftL]; omega) rfl
      · rw [List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt'] at hk
        rw [List.getElem?_append_right (by rw [hJ]; omega), hJ] at hy₀
        have hlt : k - m < m := by
          by_contra hc'
          rw [List.getElem?_eq_none (by rw [List.length_reverse, length_lettersAt']; omega)] at hk; cases hk
        rw [List.getElem?_reverse (by rw [length_lettersAt']; omega)] at hk
        simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map,
          List.getElem?_range (show m - 1 - (k - m) < m by omega), Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hk
        obtain ⟨hy1, -⟩ := lettersAt_get hy₀
        refine .inr (.inr (.inr ⟨k - m, hlt, ?_, ?_⟩))
        · rw [hxx, ← hk.1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
        · rw [hyy', hy1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
  · obtain ⟨hk1, -⟩ := tgt_of_getElem? hk
    rw [hU.tgtLen] at hk1
    omega

end Joins

/-! ## The letters, the markers and the target -/

section Pieces

variable {W : WordProgram} {U J : CExpr P.R.signature} {pc pd : ℕ × Bool}

theorem emitNL_markers {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (emitNLE U J pc pd)) :
    e ∈ markers U ∨ ∃ e' ∈ markers J, e = (e'.1 + (leafCount U + 1), e'.2) := by
  rcases mem_markers_comp.mp he with he | ⟨e₁, he₁, rfl⟩
  · exact .inl he
  rcases mem_markers_comp.mp he₁ with he₂ | ⟨e₂, he₂, rfl⟩
  · simp [markers, leavesFrom] at he₂
  · rw [markers_tensor] at he₂
    rcases List.mem_append.mp he₂ with he₃ | he₃
    · refine .inr ⟨e₂, he₃, ?_⟩
      simp only [leafCount, Prod.mk.injEq, and_true]; omega
    · obtain ⟨e₃, he₃, -⟩ := List.mem_map.mp he₃
      simp [markers, leavesFrom] at he₃

theorem emitNL_tgt : runTgt W (emitNLE U J pc pd) 0 =
    (runTgt W J 0).map (shiftLB (leafCount U + 1)) ++
      lettersAt (leafCount U + 1 + leafCount J) (portWordAt W pd).length false := by
  rw [show runTgt W (emitNLE U J pc pd) 0 = runTgt W J (0 + leafCount U + 1) ++
      runTgt W (CExpr.identity pd) (0 + leafCount U + 1 + leafCount J) from rfl,
    show 0 + leafCount U + 1 = leafCount U + 1 by omega, runTgt_offset W J (leafCount U + 1)]
  rfl

theorem emitNL_letter {y : ℕ × ℕ} (h : RunLetter W (emitNLE U J pc pd) y) :
    (y.1 < leafCount U ∧ LetterAt W U 0 y) ∨
    (y.1 = leafCount U ∧ y.2 < (portWordAt W pc).length) ∨
    (leafCount U + 1 ≤ y.1 ∧ y.1 < leafCount U + 1 + leafCount J) ∨
    (y.1 = leafCount U + 1 + leafCount J ∧ y.2 < (portWordAt W pd).length) := by
  rw [runLetter_eq] at h
  rcases letterAt_comp.mp h with h | h
  · exact .inl ⟨by have := (letterAt_range h).2; omega, h⟩
  rcases letterAt_comp.mp h with h' | h
  · obtain ⟨e, he, h1, h2⟩ := h'
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    simp only at h1
    rcases h2 with h2 | h2
    · simp [runSrc] at h2
    · simp only [runTgt, List.map_append, List.mem_append, lettersAt, List.map_map, List.map_reverse,
        List.mem_map, List.mem_range, List.mem_reverse, Function.comp] at h2
      refine .inr (.inl ⟨by omega, ?_⟩)
      rcases h2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
  · rcases letterAt_tensor.mp h with h' | h'
    · have r := letterAt_range h'
      simp only [leafCount] at r
      exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · obtain ⟨e, he, h1, h2⟩ := h'
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only at h1
      refine .inr (.inr (.inr ⟨by simp only [leafCount] at h1; omega, ?_⟩))
      rcases h2 with h2 | h2 <;>
        · simp only [runSrc, runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range] at h2
          obtain ⟨i, hi, rfl⟩ := h2
          exact hi

end Pieces

/-! ## The joins of the cup and the regions of the outer letters -/

section Zips

variable {W : WordProgram} {U J : CExpr P.R.signature} {pc pd : ℕ × Bool} {m : ℕ} {oU cU : ℕ → ℕ}
  (hU : GatherShape W U 0 0 oU cU)
  (hc : (portWordAt W pc).length = m) (hd : (portWordAt W pd).length = m)
  (hJ : (runSrc W J 0).length = m)

include hc hJ in
/-- A letter of the first half of the cup with the source letter of `J` at its place. -/
theorem emitNL_zipCupJ {i : ℕ} (hi : i < m) :
    LinkedAt W (emitNLE U J pc pd) 0 (leafCount U, i) (shiftL (leafCount U + 1) (srcLetter W J i)) := by
  have h1 : (runTgt W (CExpr.cup (S := P.R.signature) pc) 0)[i]? = some ((0, i), false) := by
    rw [runTgt_cup0 hc, List.getElem?_append_left (by rw [length_lettersAt']; omega)]
    exact lettersAt_get' hi
  have h2 : (runSrc W (CExpr.tensor J (CExpr.identity (S := P.R.signature) pd)) 0)[i]? =
      some (srcLetter W J i, ((runSrc W J 0).getD i ((0, 0), false)).2) := by
    rw [show runSrc W (CExpr.tensor J (CExpr.identity (S := P.R.signature) pd)) 0 =
      runSrc W J 0 ++ runSrc W (CExpr.identity pd) (0 + leafCount J) from rfl,
      List.getElem?_append_left (by rw [hJ]; omega)]
    exact getElem?_src (by rw [hJ]; omega)
  have := linkedAt_comp_right0 (f := U) (linkedAt_comp_zip0 h1 h2)
  rw [show shiftL (leafCount U) (0, i) = (leafCount U, i) from Prod.ext (by simp only [shiftL]; omega) rfl,
    show shiftL (leafCount U) (shiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) (srcLetter W J i)) =
      shiftL (leafCount U + 1) (srcLetter W J i) from Prod.ext (by simp only [shiftL, leafCount]; omega) rfl] at this
  exact this

include hc hd hJ in
/-- A letter of the second half of the cup with the letter of `I` at its place. -/
theorem emitNL_zipCupI {t : ℕ} (ht : t < m) :
    LinkedAt W (emitNLE U J pc pd) 0 (leafCount U, m - 1 - t) (leafCount U + 1 + leafCount J, t) := by
  have h1 : (runTgt W (CExpr.cup (S := P.R.signature) pc) 0)[m + t]? = some ((0, m - 1 - t), true) := by
    rw [runTgt_cup0 hc, List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt',
      show m + t - m = t by omega, List.getElem?_reverse (by rw [length_lettersAt']; omega)]
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (show m - 1 - t < m by omega), Option.map_some]
  have h2 : (runSrc W (CExpr.tensor J (CExpr.identity (S := P.R.signature) pd)) 0)[m + t]? =
      some ((leafCount J, t), false) := by
    rw [emitL_srcT hd, List.getElem?_append_right (by rw [hJ]; omega), hJ, show m + t - m = t by omega]
    exact lettersAt_get' ht
  have := linkedAt_comp_right0 (f := U) (linkedAt_comp_zip0 h1 h2)
  rw [show shiftL (leafCount U) (0, m - 1 - t) = (leafCount U, m - 1 - t) from
      Prod.ext (by simp only [shiftL]; omega) rfl,
    show shiftL (leafCount U) (shiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) (leafCount J, t)) =
      (leafCount U + 1 + leafCount J, t) from Prod.ext (by simp only [shiftL, leafCount]; omega) rfl] at this
  exact this

include hU hc hd in
/-- **The region of an outer letter or marker of the emitted vector without another wire on the left side**: a
letter of the cup or of `I`. -/
theorem emitNL_region {y : ℕ × ℕ}
    (h : RunLetter W (emitNLE U J pc pd) y ∨ ∃ e ∈ markers (emitNLE U J pc pd), y = (e.1, 0))
    (hout : ¬ EmbIn (leafCount U + 1) (leafCount J) y) :
    (y.1 = leafCount U ∧ y.2 < m) ∨ (y.1 = leafCount U + 1 + leafCount J ∧ y.2 < m) := by
  rcases h with h | ⟨e, he, rfl⟩
  · rcases emitNL_letter h with ⟨-, hl⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · rcases hU.cover y hl with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> omega
    · exact .inl ⟨hy, by rw [← hc]; exact hy'⟩
    · exact absurd ⟨hy, hy'⟩ hout
    · exact .inr ⟨hy, by rw [← hd]; exact hy'⟩
  · rcases emitNL_markers he with he' | ⟨e', he', rfl⟩
    · rcases hU.marks e he' with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> omega
    · have hlt : e'.1 < leafCount J := markers_lt he'
      exact absurd ⟨by simp, by simp only; omega⟩ hout

end Zips

/-! ## The outer part -/

/-- **The classes of the outer letters without another wire on the left side** (see the head of the file). -/
def emitNLlab (LU m : ℕ) : WPos → ℕ ⊕ ℕ
  | .content _ y => if y.1 < LU then .inl 0 else if y.1 = LU then .inl y.2 else .inl (m - 1 - y.2)
  | .side _ _ k => .inl (m - 1 - k)

/-- The outer end of a place of the source of `J` without another wire: the letter of the new readout that the cup
bends it to. -/
def emitNoEnd (κ₀ m k : ℕ) : WPos := .side κ₀ 2 (m - 1 - k)

theorem emitNLlab_inl (LU m : ℕ) (x : WPos) : ∃ k, emitNLlab LU m x = .inl k := by
  cases x with
  | content f y =>
    simp only [emitNLlab]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | side κ c k => exact ⟨_, rfl⟩

section Outer

variable {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The outer part of the emitted vector without another wire on the left side** (see the head of the file). -/
theorem Record.SwapContent.emitNL_outer {s s' : Record} {fi κ₀ pD : ℕ} {U J C : CExpr P.R.signature}
    {pc pd : ℕ × Bool} {m : ℕ} {oU cU : ℕ → ℕ} {NewM NewC : ℕ × ℕ → Prop} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {srcL : ℕ → Letter} {iE : ℕ → WPos}
    (Hs : Record.SwapContent Cat K s s' fi κ₀ pD false (emitNLE U J pc pd) C
      (embNew (leafCount U + 1) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount U + 1) x))
      (fun y => shiftL (leafCount U + 1) (fwd y))
      (lettersAt (leafCount U + 1 + leafCount J) m false)
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount U + 1))))
    (hU : GatherShape (Cat.plusProgram s.program) U 0 0 oU cU)
    (hc : (portWordAt (Cat.plusProgram s.program) pc).length = m)
    (hd : (portWordAt (Cat.plusProgram s.program) pd).length = m)
    (hJ : (runSrc (Cat.plusProgram s.program) J 0).length = m)
    (hsM : ∀ i < m, ∃ a, (Cat.flatW (s.program.word pD))[m - 1 - i]? = some a ∧ a.1 = (srcL i).1 ∧
      a.2 = !(srcL i).2) :
    Record.EmitOuter Cat K s' fi κ₀ (leafCount U + 1) (Cat.plusProgram s.program) J srcL
      (emitNoEnd κ₀ m) (emitNLlab (leafCount U) m) iE iE := by
  have hm : Record.itemLen Cat s pD = m := by rw [← Hs.tgtLenT]; simp [lettersAt]
  have hfl : fi < s'.faces.length := by rw [Hs.length]; exact Hs.fi_lt
  have wl : ∀ u w, LinkedAt (Cat.plusProgram s.program) (emitNLE U J pc pd) 0 u w →
      Record.WLinked Cat K s' (.content fi u) (.content fi w) := by
    intro u w h
    rw [← Hs.content_fi, ← Hs.plusProgram] at h
    exact linkedAt_wLinked Cat K hfl h
  have joinE : ∀ {f f' : ℕ} {x y : ℕ × ℕ}, Record.WJoin Cat K s' (.content f x) (.content f' y) → f = fi →
      JoinsAt (Cat.plusProgram s.program) (emitNLE U J pc pd) 0 x y ∧ f' = fi := by
    intro f f' x y h hf
    obtain ⟨rfl, -, φ, hj⟩ := h
    subst hf
    rw [Hs.plusProgram, Hs.content_fi] at hj
    exact ⟨⟨φ, hj⟩, rfl⟩
  have lettE : ∀ {x : WPos}, (Record.WLetter Cat K s' x ∨ Record.WEnd Cat K s' x) → ∀ y, x = .content fi y →
      RunLetter (Cat.plusProgram s.program) (emitNLE U J pc pd) y ∨
        ∃ e ∈ markers (emitNLE U J pc pd), y = (e.1, 0) := by
    rintro x (hx | hx) y rfl
    · have := hx.2; rw [Hs.plusProgram, Hs.content_fi] at this; exact .inl this
    · obtain ⟨-, e, he, hy⟩ := hx; rw [Hs.content_fi] at he; exact .inr ⟨e, he, hy⟩
  have readLt : ∀ {x : WPos} {κ c k : ℕ}, x = .side κ c k → κ = κ₀ →
      (Record.WLetter Cat K s' x ∨ Record.WEnd Cat K s' x) → c = 2 ∧ k < m := by
    rintro x κ c k rfl rfl (hx | hx)
    · rcases hx with ⟨p, hp, -⟩ | ⟨p, d, hp, hc', hk⟩
      · exact absurd ((Hs.cross κ p).mp hp) (Hs.freshCross p)
      · rcases (Hs.readouts κ p d).mp hp with h | ⟨-, rfl, -⟩
        · exact absurd h (Hs.freshRead p d)
        · rw [Hs.itemLen, hm] at hk; exact ⟨hc', hk⟩
    · obtain ⟨p, d, hp, hc', hk, -⟩ := hx
      rcases (Hs.readouts κ p d).mp hp with h | ⟨-, rfl, -⟩
      · exact absurd h (Hs.freshRead p d)
      · rw [Hs.itemLen, hm] at hk; exact ⟨hc', hk⟩
  have readLink : ∀ {t : ℕ}, t < m → Record.WLinked Cat K s'
      (.content fi (leafCount U + 1 + leafCount J, t)) (.side κ₀ 2 t) := by
    intro t ht
    exact Relation.EqvGen.rel _ _ (Hs.slot_join (lettersAt_get' ht))
  have iLink : ∀ {t : ℕ}, t < m → LinkedAt (Cat.plusProgram s.program) (emitNLE U J pc pd) 0
      (leafCount U + 1 + leafCount J, t)
      (shiftL (leafCount U + 1) (srcLetter (Cat.plusProgram s.program) J (m - 1 - t))) := by
    intro t ht
    have h1 := emitNL_zipCupI (U := U) hc hd hJ ht
    have h2 := emitNL_zipCupJ (U := U) (pd := pd) hc hJ (show m - 1 - t < m by omega)
    exact h1.symm'.trans' h2
  have labC : ∀ {f i : ℕ}, emitNLlab (leafCount U) m (.content f (leafCount U, i)) = .inl i := by
    intro f i; simp [emitNLlab]
  have labI : ∀ {f : ℕ} {y : ℕ × ℕ}, leafCount U + 1 ≤ y.1 →
      emitNLlab (leafCount U) m (.content f y) = .inl (m - 1 - y.2) := by
    intro f y hy
    simp only [emitNLlab, show ¬ y.1 < leafCount U by omega, show ¬ y.1 = leafCount U by omega, ite_false]
  have labU : ∀ {f : ℕ} {y : ℕ × ℕ}, y.1 < leafCount U → emitNLlab (leafCount U) m (.content f y) = .inl 0 := by
    intro f y hy
    simp only [emitNLlab, hy, ite_true]
  have srcEq : ∀ k, srcAt (Cat.plusProgram s.program) J k = srcLetter (Cat.plusProgram s.program) J k :=
    fun k => rfl
  have noInr : ∀ {x : WPos} {j : ℕ}, emitNLlab (leafCount U) m x = .inr j → False := by
    intro x j h
    obtain ⟨k, hk⟩ := emitNLlab_inl (leafCount U) m x
    rw [hk] at h; cases h
  refine
    { end_ := ?_, out := ?_, label := ?_, link := ?_, join := ?_, joinJ := ?_, attached := ?_, attachEnd := ?_,
      inner := fun x j _ _ h => (noInr h).elim, innerEnds := fun c j _ _ h => (noInr h).elim,
      innerStart := fun x j _ _ h => (noInr h).elim, aux := ?_, start := ?_ }
  · -- end_
    intro k hk
    rw [hJ] at hk
    exact Hs.readout_end (by rw [hm]; omega)
  · -- out
    intro k hk
    rfl
  · -- label
    intro k hk
    rw [hJ] at hk
    simp only [emitNoEnd, emitNLlab]; congr 1; omega
  · -- link
    intro k hk
    rw [hJ] at hk
    have ht : m - 1 - k < m := by omega
    have h1 := iLink ht
    rw [show m - 1 - (m - 1 - k) = k by omega] at h1
    rw [srcEq]
    exact (wl _ _ h1.symm').trans _ _ _ (readLink ht)
  · -- join
    intro a b h ha hb
    cases a with
    | content f x =>
      obtain ⟨hf, hx⟩ := ha
      subst f
      cases b with
      | content f' y =>
        obtain ⟨hj, rfl⟩ := joinE h rfl
        have hy : ¬ EmbIn (leafCount U + 1) (leafCount J) y := hb.2
        rcases emitNL_joins hU hc hd hJ hj with ⟨h1, h2⟩ | ⟨h1, -, hjJ⟩ | ⟨i, hi, -, rfl⟩ | ⟨t, ht, rfl, rfl⟩
        · rw [labU h1, labU h2]
        · exact absurd ⟨h1, by
            have := (joinsAt_range (ws := (Cat.plusProgram s.program)) _ 0 hjJ).1.2
            simp only [unshiftL] at this; omega⟩ hx
        · exact absurd (embIn_shift (oJ := leafCount U + 1)
            (srcLetter_lt_leaf (W := (Cat.plusProgram s.program)) (by rw [hJ]; omega))) hy
        · rw [labC, labI (by simp only; omega)]
      | side κ c k =>
        have hκ : κ = κ₀ := hb
        rcases Hs.slot_cases h with ⟨-, -, b', hb'⟩ | ⟨hne, -⟩
        · obtain ⟨rfl, hk⟩ := lettersAt_get hb'
          rw [labI (by simp only; omega)]; rfl
        · exact absurd hκ hne
    | side κ c k =>
      cases b with
      | content _ _ => exact absurd h id
      | side κ' c' k' =>
        have hκ : κ = κ₀ := ha
        subst hκ
        exact (Hs.readout_no_join h).elim
  · -- joinJ
    intro a y ha hy hj
    cases a with
    | content f x =>
      obtain ⟨hf, hx⟩ := ha
      subst f
      rcases hj with hj | hj
      · obtain ⟨hj, -⟩ := joinE hj rfl
        rcases emitNL_joins hU hc hd hJ hj with ⟨-, h2⟩ | ⟨h1, -, hjJ⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨t, -, -, rfl⟩
        · exact absurd hy.1 (by omega)
        · exact absurd ⟨h1, by
            have := (joinsAt_range (ws := (Cat.plusProgram s.program)) _ 0 hjJ).1.2
            simp only [unshiftL] at this; omega⟩ hx
        · exact ⟨i, by rw [hJ]; omega, by rw [srcEq, unshift_shift_emb], labC⟩
        · exact absurd hy.2 (by simp only; omega)
      · obtain ⟨hj, -⟩ := joinE hj rfl
        rcases emitNL_joins hU hc hd hJ hj with ⟨h1, -⟩ | ⟨-, h2, hjJ⟩ | ⟨i, -, rfl, -⟩ | ⟨t, -, rfl, -⟩
        · exact absurd hy.1 (by omega)
        · exact absurd ⟨h2, by
            have := (joinsAt_range (ws := (Cat.plusProgram s.program)) _ 0 hjJ).2.2
            simp only [unshiftL] at this; omega⟩ hx
        · exact absurd hy.1 (by simp only; omega)
        · exact absurd hy.1 (by simp only; omega)
    | side κ c k =>
      have hκ : κ = κ₀ := ha
      rcases hj with hj | hj
      · exact absurd hj id
      · rcases Hs.slot_cases hj with ⟨-, -, b', hb'⟩ | ⟨hne, -⟩
        · obtain ⟨rfl, -⟩ := lettersAt_get hb'
          exact absurd hy (fun h => by have := h.2; simp only at this; omega)
        · exact absurd hκ hne
  · -- attached
    intro x k hx ha hlab
    cases x with
    | content f y =>
      obtain ⟨hf, hy⟩ := ha
      subst f
      rcases emitNL_region hU hc hd (lettE hx y rfl) hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hy' : y = (leafCount U, y.2) := Prod.ext h1 rfl
        rw [hy', labC] at hlab
        cases hlab
        refine ⟨by rw [hJ]; exact h2, ?_⟩
        rw [hy', srcEq]
        exact wl _ _ (emitNL_zipCupJ (U := U) (pd := pd) hc hJ h2)
      · have hy' : y = (leafCount U + 1 + leafCount J, y.2) := Prod.ext h1 rfl
        rw [hy', labI (by simp only; omega)] at hlab
        cases hlab
        refine ⟨by rw [hJ]; omega, ?_⟩
        rw [hy', srcEq]
        exact wl _ _ (iLink h2)
    | side κ c t =>
      have hκ : κ = κ₀ := ha
      obtain ⟨rfl, ht⟩ := readLt rfl hκ hx
      subst hκ
      simp only [emitNLlab] at hlab
      cases hlab
      refine ⟨by rw [hJ]; omega, ?_⟩
      rw [srcEq]
      exact (readLink ht).symm.trans _ _ _ (wl _ _ (iLink ht))
  · -- attachEnd
    intro c k hc' ha hlab
    cases c with
    | content f y =>
      obtain ⟨hf, hy⟩ := ha
      subst f
      obtain ⟨-, e, he, rfl⟩ := hc'
      rw [Hs.content_fi] at he
      rcases emitNL_markers he with he' | ⟨e', he', rfl⟩
      · rcases hU.marks e he' with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> omega
      · have hlt : e'.1 < leafCount J := markers_lt he'
        exact absurd ⟨by simp, by simp only; omega⟩ hy
    | side κ c' t =>
      have hκ : κ = κ₀ := ha
      obtain ⟨rfl, ht⟩ := readLt rfl hκ (.inr hc')
      subst hκ
      simp only [emitNLlab] at hlab
      cases hlab
      simp only [emitNoEnd]
      congr 1; omega
  · -- aux
    intro k hk
    rw [hJ] at hk
    have ht : m - 1 - k < m := by omega
    simp only [emitNoEnd]
    rw [(Hs.readout_flags (by rw [hm]; exact ht)).1]
    obtain ⟨a, ha, h1, -⟩ := hsM k hk
    constructor
    · rintro ⟨a', ha', hc'⟩
      rw [ha] at ha'; cases ha'
      rw [← isColour_congr_fst Cat h1]; exact hc'
    · intro hc'
      exact ⟨a, ha, by rw [isColour_congr_fst Cat h1]; exact hc'⟩
  · -- start
    intro k hk
    rw [hJ] at hk
    have ht : m - 1 - k < m := by omega
    simp only [emitNoEnd]
    rw [(Hs.readout_flags (by rw [hm]; exact ht)).2]
    obtain ⟨a, ha, h1, h2⟩ := hsM k hk
    constructor
    · rintro ⟨a', ha', hc', hd'⟩
      rw [ha] at ha'; cases ha'
      refine ⟨?_, by rw [← isColour_congr_fst Cat h1]; exact hc'⟩
      rw [h2] at hd'; simpa using hd'
    · rintro ⟨hd', hc'⟩
      exact ⟨a, ha, by rw [isColour_congr_fst Cat h1]; exact hc', by rw [h2, hd']; rfl⟩

end Outer

end SymPlGH.Paper.Section14Record
