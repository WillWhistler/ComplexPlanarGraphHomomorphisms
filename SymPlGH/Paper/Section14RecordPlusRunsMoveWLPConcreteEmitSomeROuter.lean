module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeRJoins

/-!
# The outer part of the emitted vector on the right side (Lemma 14.11, (B2), (B5); Lemma 14.40)

On the right side of the hub the emitted vector with another wire is `G ; ((cup ⊗ H) ; (I ⊗ J))`
(`emitR_joins`). Its letters outside `J` are attached to the places of the source of `J` or lie on runs of their
own (`Record.SwapContent.emitR_outer`): a letter of the cup, of `I` or of the new readout is attached to the place of
the exposed wire that the cup bends it to, with the letter of the readout as its outer end; an output of `H` is
attached to the place of the source of `J` that it meets, after those of the exposed wire, with the output marker of
`H` as its outer end; and an output of `G` with the input of `H` at its place forms a run of its own, from the output
marker of `G` to the input marker of `H`, which starts at the one of the two legs where the letter leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData}

/-- **The classes of the outer letters on the right side** (see the head of the file). -/
def emitRlab (W : WordProgram) (G H : CExpr P.R.signature) (ma m : ℕ) : WPos → ℕ ⊕ ℕ
  | .content _ y =>
    if y.1 < leafCount G then pickCls (fun j => j < ma ∧ LinkedAt W G 0 y (tgtLetter W G j)) .inr (.inr 0)
    else if y.1 = leafCount G then .inl (m - 1 - y.2)
    else if y.1 < leafCount G + 1 + leafCount H then
      pickCls (fun j => j < ma ∧ LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (j, 0)) .inr
        (pickCls (fun j => j < ma ∧ LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (tgtLetter W H j))
          (fun j => .inl (m + j)) (.inr 0))
    else .inl (m - 1 - y.2)
  | .side _ _ k => .inl (m - 1 - k)

/-- The outer end of a place of the source of `J` on the right side. -/
def emitRoEnd (fi κ₀ LG : ℕ) (oH : ℕ → ℕ) (m k : ℕ) : WPos :=
  if k < m then .side κ₀ 2 (m - 1 - k) else .content fi (oH (k - m) + (LG + 1), 0)

section Labels

variable {W : WordProgram} {G H : CExpr P.R.signature} {ma m : ℕ} {oG cG oH cH : ℕ → ℕ}
  (hG : GatherShape W G 0 ma oG cG) (hH : GatherShape W H ma ma oH cH)

include hG in
theorem emitRlab_G {f : ℕ} {y : ℕ × ℕ} (hy : y.1 < leafCount G) {j : ℕ} (hj : j < ma)
    (hl : LinkedAt W G 0 y (tgtLetter W G j)) : emitRlab W G H ma m (.content f y) = .inr j := by
  simp only [emitRlab, hy, ite_true]
  exact pickCls_spec ⟨hj, hl⟩ (fun j' ⟨hj', hl'⟩ => hG.sepO j' hj' j hj (hl'.symm'.trans' hl)) _ _

include hH in
theorem emitRlab_Hin {f : ℕ} {y : ℕ × ℕ} (hy : leafCount G + 1 ≤ y.1) (hy' : y.1 < leafCount G + 1 + leafCount H)
    {j : ℕ} (hj : j < ma) (hl : LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (j, 0)) :
    emitRlab W G H ma m (.content f y) = .inr j := by
  simp only [emitRlab, show ¬ y.1 < leafCount G by omega, show ¬ y.1 = leafCount G by omega, hy', ite_true, ite_false]
  exact pickCls_spec ⟨hj, hl⟩ (fun j' ⟨hj', hl'⟩ => hH.sepI j' hj' j hj (hl'.symm'.trans' hl)) _ _

include hH in
theorem emitRlab_Hout {f : ℕ} {y : ℕ × ℕ} (hy : leafCount G + 1 ≤ y.1) (hy' : y.1 < leafCount G + 1 + leafCount H)
    {j : ℕ} (hj : j < ma) (hl : LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (tgtLetter W H j)) :
    emitRlab W G H ma m (.content f y) = .inl (m + j) := by
  simp only [emitRlab, show ¬ y.1 < leafCount G by omega, show ¬ y.1 = leafCount G by omega, hy', ite_true, ite_false]
  rw [pickCls_none (fun j' ⟨hj', hl'⟩ => hH.sepIO j' hj' j hj (hl'.symm'.trans' hl))]
  exact pickCls_spec ⟨hj, hl⟩ (fun j' ⟨hj', hl'⟩ => hH.sepO j' hj' j hj (hl'.symm'.trans' hl)) _ _

theorem emitRlab_cup {f i : ℕ} :
    emitRlab W G H ma m (.content f (leafCount G, i)) = .inl (m - 1 - i) := by
  simp [emitRlab]

theorem emitRlab_far {f : ℕ} {y : ℕ × ℕ} (hy : leafCount G + 1 + leafCount H ≤ y.1) :
    emitRlab W G H ma m (.content f y) = .inl (m - 1 - y.2) := by
  simp only [emitRlab, show ¬ y.1 < leafCount G by omega, show ¬ y.1 = leafCount G by omega,
    show ¬ y.1 < leafCount G + 1 + leafCount H by omega, ite_false]

theorem emitRlab_G_eq {f f' : ℕ} {y y' : ℕ × ℕ} (hy : y.1 < leafCount G) (hy' : y'.1 < leafCount G)
    (hl : LinkedAt W G 0 y y') : emitRlab W G H ma m (.content f y) = emitRlab W G H ma m (.content f' y') := by
  simp only [emitRlab, hy, hy', ite_true]
  exact pickCls_congr (fun j => ⟨fun ⟨a, b⟩ => ⟨a, hl.symm'.trans' b⟩, fun ⟨a, b⟩ => ⟨a, hl.trans' b⟩⟩) _ _

theorem emitRlab_H_eq {f f' : ℕ} {y y' : ℕ × ℕ} (hy : leafCount G + 1 ≤ y.1)
    (hyl : y.1 < leafCount G + 1 + leafCount H) (hy' : leafCount G + 1 ≤ y'.1)
    (hyl' : y'.1 < leafCount G + 1 + leafCount H)
    (hl : LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (unshiftL (leafCount G + 1) y')) :
    emitRlab W G H ma m (.content f y) = emitRlab W G H ma m (.content f' y') := by
  simp only [emitRlab, show ¬ y.1 < leafCount G by omega, show ¬ y'.1 < leafCount G by omega,
    show ¬ y.1 = leafCount G by omega, show ¬ y'.1 = leafCount G by omega, hyl, hyl', ite_true, ite_false]
  have e1 : (fun j => j < ma ∧ LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (j, 0)) =
      (fun j => j < ma ∧ LinkedAt W H 0 (unshiftL (leafCount G + 1) y') (j, 0)) :=
    funext fun j => propext ⟨fun ⟨a, b⟩ => ⟨a, hl.symm'.trans' b⟩, fun ⟨a, b⟩ => ⟨a, hl.trans' b⟩⟩
  have e2 : (fun j => j < ma ∧ LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (tgtLetter W H j)) =
      (fun j => j < ma ∧ LinkedAt W H 0 (unshiftL (leafCount G + 1) y') (tgtLetter W H j)) :=
    funext fun j => propext ⟨fun ⟨a, b⟩ => ⟨a, hl.symm'.trans' b⟩, fun ⟨a, b⟩ => ⟨a, hl.trans' b⟩⟩
  rw [e1, e2]

end Labels

/-! ## The joins between the pieces -/

section Zips

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool} {ma m : ℕ} {oG cG oH cH : ℕ → ℕ}
  (hG : GatherShape W G 0 ma oG cG) (hH : GatherShape W H ma ma oH cH)
  (hc : (portWordAt W pc).length = m) (hd : (portWordAt W pd).length = m)
  (hJ : (runSrc W J 0).length = m + ma)

theorem emitR_shift2 (z : ℕ × ℕ) : shiftL (leafCount G)
    (shiftL (leafCount (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H)) (shiftL 1 z)) =
      shiftL (leafCount G + leafCount H + 2) z :=
  Prod.ext (by simp only [shiftL, leafCount]; omega) rfl

include hG hH in
/-- An output of `G` with the input of `H` at its place. -/
theorem emitR_zipG {j : ℕ} (hj : j < ma) :
    LinkedAt W (emitRE G H J pc pd) 0 (tgtLetter W G j) (j + (leafCount G + 1), 0) := by
  have h1 := getElem?_tgt (W := W) (E := G) (k := j) (by rw [hG.tgtLen]; exact hj)
  have h2 : (runSrc W (CExpr.comp (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H)
      (CExpr.tensor (CExpr.identity pd) J)) 0)[j]? = some ((j + 1, 0), false) := by
    rw [emitR_srcQT, List.getElem?_map, hH.src j hj]; rfl
  have := linkedAt_comp_zip0 h1 h2
  rw [show shiftL (leafCount G) (j + 1, 0) = (j + (leafCount G + 1), 0) from
    Prod.ext (by simp only [shiftL]; omega) rfl] at this
  exact this

include hH hc hd hJ in
/-- An output of `H` with the source letter of `J` at its place, after the places of the exposed wire. -/
theorem emitR_zipH {k : ℕ} (hk : k < ma) :
    LinkedAt W (emitRE G H J pc pd) 0 (shiftL (leafCount G + 1) (tgtLetter W H k))
      (shiftL (leafCount G + leafCount H + 2) (srcLetter W J (m + k))) := by
  have h1 : (runTgt W (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H) 0)[m + m + k]? =
      some (shiftL 1 (tgtLetter W H k), ((runTgt W H 0).getD k ((0, 0), false)).2) := by
    rw [emitR_tgtQ hc, List.getElem?_append_right (by simp [lettersAt]),
      show m + m + k - (lettersAt 0 m false ++ (lettersAt 0 m true).reverse).length = k by simp [lettersAt],
      List.getElem?_map, getElem?_tgt (by rw [hH.tgtLen]; exact hk)]
    rfl
  have h2 : (runSrc W (CExpr.tensor (CExpr.identity (S := P.R.signature) pd) J) 0)[m + m + k]? =
      some (shiftL 1 (srcLetter W J (m + k)), ((runSrc W J 0).getD (m + k) ((0, 0), false)).2) := by
    rw [emitR_srcT hd, List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt',
      show m + m + k - m = m + k by omega, List.getElem?_map, getElem?_src (by rw [hJ]; omega)]
    rfl
  have := linkedAt_comp_right0 (f := G) (linkedAt_comp_zip0 h1 h2)
  rw [emitR_shift2, show shiftL (leafCount G) (shiftL 1 (tgtLetter W H k)) =
    shiftL (leafCount G + 1) (tgtLetter W H k) from Prod.ext (by simp only [shiftL]; omega) rfl] at this
  exact this

include hc hd hJ in
/-- A letter of the second half of the cup with the source letter of `J` at its place. -/
theorem emitR_zipCupJ {i : ℕ} (hi : i < m) :
    LinkedAt W (emitRE G H J pc pd) 0 (leafCount G, m - 1 - i)
      (shiftL (leafCount G + leafCount H + 2) (srcLetter W J i)) := by
  have h1 : (runTgt W (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H) 0)[m + i]? =
      some ((0, m - 1 - i), true) := by
    rw [emitR_tgtQ hc, List.getElem?_append_left (by simp [lettersAt]; omega),
      List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt',
      show m + i - m = i by omega, List.getElem?_reverse (by rw [length_lettersAt']; omega)]
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (show m - 1 - i < m by omega), Option.map_some]
  have h2 : (runSrc W (CExpr.tensor (CExpr.identity (S := P.R.signature) pd) J) 0)[m + i]? =
      some (shiftL 1 (srcLetter W J i), ((runSrc W J 0).getD i ((0, 0), false)).2) := by
    rw [emitR_srcT hd, List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt',
      show m + i - m = i by omega, List.getElem?_map, getElem?_src (by rw [hJ]; omega)]
    rfl
  have := linkedAt_comp_right0 (f := G) (linkedAt_comp_zip0 h1 h2)
  rw [emitR_shift2, show shiftL (leafCount G) (0, m - 1 - i) = (leafCount G, m - 1 - i) from
    Prod.ext (by simp only [shiftL]; omega) rfl] at this
  exact this

include hc hd in
/-- A letter of the first half of the cup with the letter of `I` at its place. -/
theorem emitR_zipCupI {t : ℕ} (ht : t < m) :
    LinkedAt W (emitRE G H J pc pd) 0 (leafCount G, t) (leafCount G + leafCount H + 1, t) := by
  have h1 : (runTgt W (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H) 0)[t]? = some ((0, t), false) := by
    rw [emitR_tgtQ hc, List.getElem?_append_left (by simp [lettersAt]; omega),
      List.getElem?_append_left (by rw [length_lettersAt']; omega)]
    exact lettersAt_get' ht
  have h2 : (runSrc W (CExpr.tensor (CExpr.identity (S := P.R.signature) pd) J) 0)[t]? = some ((0, t), false) := by
    rw [emitR_srcT hd, List.getElem?_append_left (by rw [length_lettersAt']; omega)]
    exact lettersAt_get' ht
  have := linkedAt_comp_right0 (f := G) (linkedAt_comp_zip0 h1 h2)
  rw [show shiftL (leafCount G) (0, t) = (leafCount G, t) from Prod.ext (by simp only [shiftL]; omega) rfl,
    show shiftL (leafCount G) (shiftL (leafCount (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H)) (0, t)) =
      (leafCount G + leafCount H + 1, t) from Prod.ext (by simp only [shiftL, leafCount]; omega) rfl] at this
  exact this

end Zips

/-! ## The regions of the outer letters -/

section Region

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool} {ma m : ℕ} {oG cG oH cH : ℕ → ℕ}
  (hG : GatherShape W G 0 ma oG cG) (hH : GatherShape W H ma ma oH cH)
  (hc : (portWordAt W pc).length = m) (hd : (portWordAt W pd).length = m)

include hG hH hc hd in
/-- **The region of an outer letter or marker of the emitted vector on the right side.** -/
theorem emitR_region {y : ℕ × ℕ}
    (h : RunLetter W (emitRE G H J pc pd) y ∨ ∃ e ∈ markers (emitRE G H J pc pd), y = (e.1, 0))
    (hout : ¬ EmbIn (leafCount G + leafCount H + 2) (leafCount J) y) :
    (y.1 < leafCount G ∧ ∃ j < ma, LinkedAt W G 0 y (tgtLetter W G j)) ∨
    (y.1 = leafCount G ∧ y.2 < m) ∨
    (leafCount G + 1 ≤ y.1 ∧ y.1 < leafCount G + 1 + leafCount H ∧
      ((∃ j < ma, LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (j, 0)) ∨
        (∃ j < ma, LinkedAt W H 0 (unshiftL (leafCount G + 1) y) (tgtLetter W H j)))) ∨
    (y.1 = leafCount G + leafCount H + 1 ∧ y.2 < m) := by
  rcases h with h | ⟨e, he, rfl⟩
  · rcases emitR_letter h with ⟨hy, hl⟩ | ⟨hy, hy'⟩ | ⟨hy, hy', hl⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · rcases hG.cover y hl with ⟨j, hj, -⟩ | ⟨j, hj, hl'⟩
      · omega
      · exact .inl ⟨hy, j, hj, hl'⟩
    · exact .inr (.inl ⟨hy, by rw [← hc]; exact hy'⟩)
    · rcases hH.cover _ hl with ⟨j, hj, hl'⟩ | ⟨j, hj, hl'⟩
      · exact .inr (.inr (.inl ⟨hy, hy', .inl ⟨j, hj, hl'⟩⟩))
      · exact .inr (.inr (.inl ⟨hy, hy', .inr ⟨j, hj, hl'⟩⟩))
    · exact .inr (.inr (.inr ⟨hy, by rw [← hd]; exact hy'⟩))
    · exact absurd ⟨hy, hy'⟩ hout
  · rcases emitR_markers he with he' | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · rcases hG.marks e he' with ⟨j, hj, -⟩ | ⟨j, hj, h1, -⟩
      · omega
      · refine .inl ⟨by rw [h1]; exact hG.oO_lt hj, j, hj, ?_⟩
        rw [h1]; exact (hG.linkO j hj).symm'
    · have hlt : e'.1 < leafCount H := markers_lt he'
      rcases hH.marks e' he' with ⟨j, hj, h1⟩ | ⟨j, hj, h1, -⟩
      · refine .inr (.inr (.inl ⟨by simp, by simp only; omega, .inl ⟨j, hj, ?_⟩⟩))
        simp only [unshiftL, Nat.add_sub_cancel, h1]; exact Relation.EqvGen.refl _
      · refine .inr (.inr (.inl ⟨by simp, by simp only; omega, .inr ⟨j, hj, ?_⟩⟩))
        simp only [unshiftL, Nat.add_sub_cancel, h1]; exact (hH.linkO j hj).symm'
    · have hlt : e'.1 < leafCount J := markers_lt he'
      exact absurd ⟨by simp, by simp only; omega⟩ hout

end Region

/-! ## The outer part on the right side -/

section Outer

variable {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The outer part of the emitted vector on the right side** (see the head of the file). -/
theorem Record.SwapContent.emitR_outer {s s' : Record} {fi κ₀ pD : ℕ} {G H J C : CExpr P.R.signature}
    {pc pd : ℕ × Bool} {ma m : ℕ} {oG cG oH cH : ℕ → ℕ} {NewM NewC : ℕ × ℕ → Prop} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {srcL v : ℕ → Letter}
    (Hs : Record.SwapContent Cat K s s' fi κ₀ pD true (emitRE G H J pc pd) C
      (embNew (leafCount G + leafCount H + 2) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount G + leafCount H + 2) x))
      (fun y => shiftL (leafCount G + leafCount H + 2) (fwd y))
      (lettersAt (leafCount G + leafCount H + 1) m false)
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount G + leafCount H + 2))))
    (hG : GatherShape (Cat.plusProgram s.program) G 0 ma oG cG)
    (hH : GatherShape (Cat.plusProgram s.program) H ma ma oH cH)
    (hc : (portWordAt (Cat.plusProgram s.program) pc).length = m)
    (hd : (portWordAt (Cat.plusProgram s.program) pd).length = m)
    (hJ : (runSrc (Cat.plusProgram s.program) J 0).length = m + ma)
    (hGf : ∀ j < ma, ∀ e ∈ markers G, e.1 = oG j → Record.markerAux Cat K s e = !Cat.isColour (v j) ∧
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        (!(v j).2 && !Cat.isColour (v j)))
    (hHi : ∀ j < ma, ∀ e ∈ markers H, e.1 = j → Record.markerAux Cat K s e = !Cat.isColour (v j) ∧
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        ((v j).2 && !Cat.isColour (v j)))
    (hHo : ∀ j < ma, ∀ e ∈ markers H, e.1 = oH j → Record.markerAux Cat K s e = !Cat.isColour (v j) ∧
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        (!(v j).2 && !Cat.isColour (v j)))
    (hsA : ∀ j < ma, srcL (m + j) = v j)
    (hsM : ∀ i < m, ∃ a, (Cat.flatW (s.program.word pD))[m - 1 - i]? = some a ∧ a.1 = (srcL i).1 ∧
      a.2 = !(srcL i).2) :
    Record.EmitOuter Cat K s' fi κ₀ (leafCount G + leafCount H + 2) (Cat.plusProgram s.program) J srcL
      (emitRoEnd fi κ₀ (leafCount G) oH m) (emitRlab (Cat.plusProgram s.program) G H ma m)
      (fun j => .content fi (oG j, 0)) (fun j => .content fi (j + (leafCount G + 1), 0)) := by
  have hm : Record.itemLen Cat s pD = m := by rw [← Hs.tgtLenT]; simp [lettersAt]
  have hfl : fi < s'.faces.length := by rw [Hs.length]; exact Hs.fi_lt
  have wl : ∀ u w, LinkedAt (Cat.plusProgram s.program) (emitRE G H J pc pd) 0 u w →
      Record.WLinked Cat K s' (.content fi u) (.content fi w) := by
    intro u w h
    rw [← Hs.content_fi, ← Hs.plusProgram] at h
    exact linkedAt_wLinked Cat K hfl h
  have joinE : ∀ {f f' : ℕ} {x y : ℕ × ℕ}, Record.WJoin Cat K s' (.content f x) (.content f' y) → f = fi →
      JoinsAt (Cat.plusProgram s.program) (emitRE G H J pc pd) 0 x y ∧ f' = fi := by
    intro f f' x y h hf
    obtain ⟨rfl, -, φ, hj⟩ := h
    subst hf
    rw [Hs.plusProgram, Hs.content_fi] at hj
    exact ⟨⟨φ, hj⟩, rfl⟩
  have lettE : ∀ {x : WPos}, (Record.WLetter Cat K s' x ∨ Record.WEnd Cat K s' x) → ∀ y, x = .content fi y →
      RunLetter (Cat.plusProgram s.program) (emitRE G H J pc pd) y ∨
        ∃ e ∈ markers (emitRE G H J pc pd), y = (e.1, 0) := by
    rintro x (hx | hx) y rfl
    · have := hx.2; rw [Hs.plusProgram, Hs.content_fi] at this; exact .inl this
    · obtain ⟨-, e, he, hy⟩ := hx; rw [Hs.content_fi] at he; exact .inr ⟨e, he, hy⟩
  -- the readout letters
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
  -- the readout letter `t` lies on the run of the letter of `I` at its place
  have readLink : ∀ {t : ℕ}, t < m → Record.WLinked Cat K s'
      (.content fi (leafCount G + leafCount H + 1, t)) (.side κ₀ 2 t) := by
    intro t ht
    exact Relation.EqvGen.rel _ _ (Hs.slot_join (lettersAt_get' ht))
  -- the letter `t` of `I` lies on the run of the source letter of `J` at the place `m - 1 - t`
  have iLink : ∀ {t : ℕ}, t < m → LinkedAt (Cat.plusProgram s.program) (emitRE G H J pc pd) 0
      (leafCount G + leafCount H + 1, t)
      (shiftL (leafCount G + leafCount H + 2) (srcLetter (Cat.plusProgram s.program) J (m - 1 - t))) := by
    intro t ht
    have h1 := emitR_zipCupI (G := G) (H := H) (J := J) hc hd ht
    have h2 := emitR_zipCupJ (G := G) (H := H) hc hd hJ (show m - 1 - t < m by omega)
    rw [show m - 1 - (m - 1 - t) = t by omega] at h2
    exact h1.symm'.trans' h2
  -- the classes of the outer letters
  have labG := fun {f : ℕ} {y : ℕ × ℕ} (hy : y.1 < leafCount G) {j : ℕ} (hj : j < ma)
      (hl : LinkedAt (Cat.plusProgram s.program) G 0 y (tgtLetter (Cat.plusProgram s.program) G j)) =>
    emitRlab_G (H := H) (m := m) (f := f) hG hy hj hl
  have labHi := fun {f : ℕ} {y : ℕ × ℕ} (hy : leafCount G + 1 ≤ y.1) (hy' : y.1 < leafCount G + 1 + leafCount H)
      {j : ℕ} (hj : j < ma)
      (hl : LinkedAt (Cat.plusProgram s.program) H 0 (unshiftL (leafCount G + 1) y) (j, 0)) =>
    emitRlab_Hin (m := m) (f := f) hH hy hy' hj hl
  have labHo := fun {f : ℕ} {y : ℕ × ℕ} (hy : leafCount G + 1 ≤ y.1) (hy' : y.1 < leafCount G + 1 + leafCount H)
      {j : ℕ} (hj : j < ma)
      (hl : LinkedAt (Cat.plusProgram s.program) H 0 (unshiftL (leafCount G + 1) y)
        (tgtLetter (Cat.plusProgram s.program) H j)) =>
    emitRlab_Hout (m := m) (f := f) hH hy hy' hj hl
  have srcEq : ∀ k, srcAt (Cat.plusProgram s.program) J k = srcLetter (Cat.plusProgram s.program) J k :=
    fun k => rfl
  have unH : ∀ z : ℕ × ℕ, unshiftL (leafCount G + 1) (shiftL (leafCount G + 1) z) = z := fun z => unshift_shift_emb _ _
  refine
    { end_ := ?_, out := ?_, label := ?_, link := ?_, join := ?_, joinJ := ?_, attached := ?_, attachEnd := ?_,
      inner := ?_, innerEnds := ?_, innerStart := ?_, aux := ?_, start := ?_ }
  · -- end_
    intro k hk
    rw [hJ] at hk
    unfold emitRoEnd
    split
    · exact Hs.readout_end (by rw [hm]; omega)
    · rename_i hk'
      obtain ⟨e, he, h1, -⟩ := hH.mkO (k - m) (by omega)
      refine ⟨hfl, (e.1 + (leafCount G + 1), e.2), ?_, by rw [h1]⟩
      rw [Hs.content_fi]; exact emitR_marker_H he
  · -- out
    intro k hk
    rw [hJ] at hk
    unfold emitRoEnd
    split
    · rfl
    · rename_i hk'
      have := hH.oO_lt (show k - m < ma by omega)
      exact ⟨rfl, fun h => by have := h.1; simp only at this; omega⟩
  · -- label
    intro k hk
    rw [hJ] at hk
    unfold emitRoEnd
    split
    · rename_i hk'
      simp only [emitRlab]; congr 1; omega
    · rename_i hk'
      have hk2 : k - m < ma := by omega
      have := hH.oO_lt hk2
      rw [labHo (by simp) (by simp only; omega) hk2 (by
        simp only [unshiftL, Nat.add_sub_cancel]; exact (hH.linkO (k - m) hk2).symm')]
      congr 1; omega
  · -- link
    intro k hk
    rw [hJ] at hk
    unfold emitRoEnd
    split
    · rename_i hk'
      have ht : m - 1 - k < m := by omega
      have h1 := iLink ht
      rw [show m - 1 - (m - 1 - k) = k by omega] at h1
      rw [srcEq]
      exact (wl _ _ h1.symm').trans _ _ _ (readLink ht)
    · rename_i hk'
      have hk2 : k - m < ma := by omega
      have h1 := (emitR_zipH (G := G) (pc := pc) (pd := pd) hH hc hd hJ hk2).symm'
      rw [show m + (k - m) = k by omega] at h1
      have h2 := emitR_linked_H (G := G) (J := J) (pc := pc) (pd := pd) (hH.linkO (k - m) hk2)
      rw [srcEq]
      refine wl _ _ (h1.trans' ?_)
      simpa [shiftL] using h2
  · -- join
    intro a b h ha hb
    cases a with
    | content f x =>
      obtain ⟨hf, hx⟩ := ha
      subst f
      cases b with
      | content f' y =>
        obtain ⟨hj, rfl⟩ := joinE h rfl
        have hy : ¬ EmbIn (leafCount G + leafCount H + 2) (leafCount J) y := hb.2
        rcases emitR_joins hH hc hd hJ hj with ⟨h1, h2, hj'⟩ | ⟨h1, h1', h2, h2', hj'⟩ | ⟨j, hj', rfl, rfl⟩ |
            ⟨h1, -, hjJ⟩ | ⟨k, hk, -, rfl⟩ | ⟨i, hi, -, rfl⟩ | ⟨t, ht, rfl, rfl⟩
        · exact emitRlab_G_eq h1 h2 (Relation.EqvGen.rel _ _ hj')
        · exact emitRlab_H_eq h1 h1' h2 h2' (Relation.EqvGen.rel _ _ hj')
        · rw [labG (hG.tgt_lt hj') hj' (Relation.EqvGen.refl _),
            labHi (by simp) (by have := hH.src_lt hj'; simp only; omega) hj' (by
              rw [show unshiftL (leafCount G + 1) (leafCount G + 1 + j, 0) = (j, 0) from
                Prod.ext (by simp only [unshiftL]; omega) rfl]
              exact Relation.EqvGen.refl _)]
        · exact absurd ⟨h1, by
            have := (joinsAt_range (ws := (Cat.plusProgram s.program)) _ 0 hjJ).1.2
            simp only [unshiftL] at this; omega⟩ hx
        · exact absurd (embIn_shift (oJ := leafCount G + leafCount H + 2)
            (srcLetter_lt_leaf (W := (Cat.plusProgram s.program)) (by rw [hJ]; omega))) hy
        · exact absurd (embIn_shift (oJ := leafCount G + leafCount H + 2)
            (srcLetter_lt_leaf (W := (Cat.plusProgram s.program)) (by rw [hJ]; omega))) hy
        · rw [emitRlab_cup, emitRlab_far (by simp only; omega)]
      | side κ c k =>
        have hκ : κ = κ₀ := hb
        rcases Hs.slot_cases h with ⟨-, -, b', hb'⟩ | ⟨hne, -⟩
        · obtain ⟨rfl, hk⟩ := lettersAt_get hb'
          rw [emitRlab_far (by simp only; omega)]; rfl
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
        rcases emitR_joins hH hc hd hJ hj with ⟨-, h2, -⟩ | ⟨-, -, -, h2', -⟩ | ⟨j, hj', -, rfl⟩ |
            ⟨h1, -, hjJ⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨t, -, -, rfl⟩
        · exact absurd hy.1 (by omega)
        · exact absurd hy.1 (by omega)
        · exact absurd hy.1 (by have := hH.src_lt hj'; simp only; omega)
        · exact absurd ⟨h1, by
            have := (joinsAt_range (ws := (Cat.plusProgram s.program)) _ 0 hjJ).1.2
            simp only [unshiftL] at this; omega⟩ hx
        · refine ⟨m + k, by rw [hJ]; omega, by rw [srcEq, unshift_shift_emb], ?_⟩
          have := hH.tgt_lt (show k < ma from hk)
          exact labHo (by simp [shiftL]) (by simp only [shiftL]; omega) hk (by
            rw [unH]; exact Relation.EqvGen.refl _)
        · refine ⟨i, by rw [hJ]; omega, by rw [srcEq, unshift_shift_emb], ?_⟩
          rw [emitRlab_cup]; congr 1; omega
        · exact absurd hy.1 (by simp only; omega)
      · obtain ⟨hj, -⟩ := joinE hj rfl
        rcases emitR_joins hH hc hd hJ hj with ⟨h1, -, -⟩ | ⟨-, h1', -, -, -⟩ | ⟨j, hj', rfl, -⟩ |
            ⟨-, h2, hjJ⟩ | ⟨k, hk, rfl, -⟩ | ⟨i, -, rfl, -⟩ | ⟨t, -, rfl, -⟩
        · exact absurd hy.1 (by omega)
        · exact absurd hy.1 (by omega)
        · exact absurd hy.1 (by have := hG.tgt_lt hj'; omega)
        · exact absurd ⟨h2, by
            have := (joinsAt_range (ws := (Cat.plusProgram s.program)) _ 0 hjJ).2.2
            simp only [unshiftL] at this; omega⟩ hx
        · exact absurd hy.1 (by have := hH.tgt_lt (show k < ma from hk); simp only [shiftL]; omega)
        · exact absurd hy.1 (by simp only; omega)
        · exact absurd hy.1 (by simp only; omega)
    | side κ c k =>
      have hκ : κ = κ₀ := ha
      rcases hj with hj | hj
      · exact absurd hj id
      · rcases Hs.slot_cases hj with ⟨-, -, b', hb'⟩ | ⟨hne, -⟩
        · obtain ⟨rfl, -⟩ := lettersAt_get hb'
          exact absurd hy (fun h => by have := h.1; simp only at this; omega)
        · exact absurd hκ hne
  · -- attached
    intro x k hx ha hlab
    cases x with
    | content f y =>
      obtain ⟨hf, hy⟩ := ha
      subst f
      rcases emitR_region hG hH hc hd (lettE hx y rfl) hy with ⟨h1, j, hj, hl⟩ | ⟨h1, h2⟩ |
          ⟨h1, h1', ⟨j, hj, hl⟩ | ⟨j, hj, hl⟩⟩ | ⟨h1, h2⟩
      · rw [labG h1 hj hl] at hlab; cases hlab
      · have hy' : y = (leafCount G, y.2) := Prod.ext h1 rfl
        rw [hy', emitRlab_cup] at hlab
        cases hlab
        refine ⟨by rw [hJ]; omega, ?_⟩
        have h3 := emitR_zipCupJ (G := G) (H := H) hc hd hJ (show m - 1 - y.2 < m by omega)
        rw [show m - 1 - (m - 1 - y.2) = y.2 by omega, ← hy'] at h3
        rw [srcEq]
        exact wl _ _ h3
      · rw [labHi h1 h1' hj hl] at hlab; cases hlab
      · rw [labHo h1 h1' hj hl] at hlab
        cases hlab
        refine ⟨by rw [hJ]; omega, ?_⟩
        have h3 := emitR_linked_H (G := G) (J := J) (pc := pc) (pd := pd) hl
        rw [shiftL_unshiftL h1] at h3
        rw [srcEq]
        exact wl _ _ (h3.trans' (emitR_zipH (G := G) (pc := pc) (pd := pd) hH hc hd hJ hj))
      · have hy' : y = (leafCount G + leafCount H + 1, y.2) := Prod.ext h1 rfl
        rw [hy', emitRlab_far (by simp only; omega)] at hlab
        cases hlab
        refine ⟨by rw [hJ]; omega, ?_⟩
        rw [hy', srcEq]
        exact wl _ _ (iLink h2)
    | side κ c t =>
      have hκ : κ = κ₀ := ha
      obtain ⟨rfl, ht⟩ := readLt rfl hκ hx
      subst hκ
      simp only [emitRlab] at hlab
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
      rcases emitR_markers he with he' | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · rcases hG.marks e he' with ⟨j, hj, -⟩ | ⟨j, hj, h1, -⟩
        · omega
        · rw [labG (by rw [h1]; exact hG.oO_lt hj) hj (by rw [h1]; exact (hG.linkO j hj).symm')] at hlab
          cases hlab
      · have hlt : e'.1 < leafCount H := markers_lt he'
        rcases hH.marks e' he' with ⟨j, hj, h1⟩ | ⟨j, hj, h1, -⟩
        · rw [labHi (by simp) (by simp only; omega) hj (by
            simp only [unshiftL, Nat.add_sub_cancel, h1]; exact Relation.EqvGen.refl _)] at hlab
          cases hlab
        · rw [labHo (by simp) (by simp only; omega) hj (by
            simp only [unshiftL, Nat.add_sub_cancel, h1]; exact (hH.linkO j hj).symm')] at hlab
          cases hlab
          simp only [emitRoEnd, show ¬ m + j < m by omega, ite_false, h1, show m + j - m = j by omega]
      · have hlt : e'.1 < leafCount J := markers_lt he'
        exact absurd ⟨by simp, by simp only; omega⟩ hy
    | side κ c' t =>
      have hκ : κ = κ₀ := ha
      obtain ⟨rfl, ht⟩ := readLt rfl hκ (.inr hc')
      subst hκ
      simp only [emitRlab] at hlab
      cases hlab
      simp only [emitRoEnd, show m - 1 - t < m by omega, ite_true]
      congr 1; omega
  · -- inner
    intro x j hx ha hlab
    cases x with
    | content f y =>
      obtain ⟨hf, hy⟩ := ha
      subst f
      have hz : ∀ {j : ℕ}, j < ma → oG j < leafCount G := fun hj => hG.oO_lt hj
      have ends : j < ma → (fun j => WPos.content fi (oG j, 0)) j ≠
          (fun j => WPos.content fi (j + (leafCount G + 1), 0)) j ∧
          Record.WEnd Cat K s' (.content fi (oG j, 0)) ∧
          Record.WEnd Cat K s' (.content fi (j + (leafCount G + 1), 0)) ∧
          Record.WLinked Cat K s' (.content fi (oG j, 0)) (.content fi (j + (leafCount G + 1), 0)) := by
        intro hj
        obtain ⟨e₁, he₁, h₁, -⟩ := hG.mkO j hj
        obtain ⟨e₂, he₂, h₂⟩ := hH.mkI j hj
        refine ⟨fun h => by have := hz hj; simp only [WPos.content.injEq, Prod.mk.injEq] at h; omega,
          ⟨hfl, e₁, by rw [Hs.content_fi]; exact emitR_marker_G he₁, by rw [h₁]⟩,
          ⟨hfl, (e₂.1 + (leafCount G + 1), e₂.2), by rw [Hs.content_fi]; exact emitR_marker_H he₂, by rw [h₂]⟩, ?_⟩
        exact wl _ _ ((hG.linkO j hj).symm'.comp_left.trans' (emitR_zipG (J := J) (pc := pc) (pd := pd) hG hH hj))
      rcases emitR_region hG hH hc hd (lettE (.inl hx) y rfl) hy with ⟨h1, j', hj', hl⟩ | ⟨h1, h2⟩ |
          ⟨h1, h1', ⟨j', hj', hl⟩ | ⟨j', hj', hl⟩⟩ | ⟨h1, h2⟩
      · rw [labG h1 hj' hl] at hlab
        cases hlab
        obtain ⟨hne, he1, he2, hl12⟩ := ends hj'
        have hl1 : Record.WLinked Cat K s' (.content fi y) (.content fi (oG j, 0)) :=
          wl _ _ (hl.trans' (hG.linkO j hj')).comp_left
        exact ⟨hne, he1, he2, hl1, hl1.trans _ _ _ hl12⟩
      · have hy' : y = (leafCount G, y.2) := Prod.ext h1 rfl
        rw [hy', emitRlab_cup] at hlab; cases hlab
      · rw [labHi h1 h1' hj' hl] at hlab
        cases hlab
        obtain ⟨hne, he1, he2, hl12⟩ := ends hj'
        have h3 := emitR_linked_H (G := G) (J := J) (pc := pc) (pd := pd) hl
        rw [shiftL_unshiftL h1] at h3
        have hl2 : Record.WLinked Cat K s' (.content fi y) (.content fi (j + (leafCount G + 1), 0)) := by
          refine wl _ _ ?_; simpa [shiftL] using h3
        exact ⟨hne, he1, he2, hl2.trans _ _ _ hl12.symm, hl2⟩
      · rw [labHo h1 h1' hj' hl] at hlab; cases hlab
      · have hy' : y = (leafCount G + leafCount H + 1, y.2) := Prod.ext h1 rfl
        rw [hy', emitRlab_far (by simp only; omega)] at hlab; cases hlab
    | side κ c t => simp only [emitRlab] at hlab; cases hlab
  · -- innerEnds
    intro c j hc' ha hlab
    cases c with
    | content f y =>
      obtain ⟨hf, hy⟩ := ha
      subst f
      obtain ⟨-, e, he, rfl⟩ := hc'
      rw [Hs.content_fi] at he
      rcases emitR_markers he with he' | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · rcases hG.marks e he' with ⟨j', hj', -⟩ | ⟨j', hj', h1, -⟩
        · omega
        · rw [labG (by rw [h1]; exact hG.oO_lt hj') hj' (by rw [h1]; exact (hG.linkO j' hj').symm')] at hlab
          cases hlab
          left; rw [h1]
      · have hlt : e'.1 < leafCount H := markers_lt he'
        rcases hH.marks e' he' with ⟨j', hj', h1⟩ | ⟨j', hj', h1, -⟩
        · rw [labHi (by simp) (by simp only; omega) hj' (by
            simp only [unshiftL, Nat.add_sub_cancel, h1]; exact Relation.EqvGen.refl _)] at hlab
          cases hlab
          right; simp only [h1]
        · rw [labHo (by simp) (by simp only; omega) hj' (by
            simp only [unshiftL, Nat.add_sub_cancel, h1]; exact (hH.linkO j' hj').symm')] at hlab
          cases hlab
      · have hlt : e'.1 < leafCount J := markers_lt he'
        exact absurd ⟨by simp, by simp only; omega⟩ hy
    | side κ c' t => simp only [emitRlab] at hlab; cases hlab
  · -- innerStart
    intro x j hx ha hlab hax
    have hj : j < ma := by
      cases x with
      | content f y =>
        obtain ⟨hf, hy⟩ := ha
        subst f
        rcases emitR_region hG hH hc hd (lettE (.inl hx) y rfl) hy with ⟨h1, j', hj', hl⟩ | ⟨h1, h2⟩ |
            ⟨h1, h1', ⟨j', hj', hl⟩ | ⟨j', hj', hl⟩⟩ | ⟨h1, h2⟩
        · rw [labG h1 hj' hl] at hlab; cases hlab; exact hj'
        · have hy' : y = (leafCount G, y.2) := Prod.ext h1 rfl
          rw [hy', emitRlab_cup] at hlab; cases hlab
        · rw [labHi h1 h1' hj' hl] at hlab; cases hlab; exact hj'
        · rw [labHo h1 h1' hj' hl] at hlab; cases hlab
        · have hy' : y = (leafCount G + leafCount H + 1, y.2) := Prod.ext h1 rfl
          rw [hy', emitRlab_far (by simp only; omega)] at hlab; cases hlab
      | side κ c t => simp only [emitRlab] at hlab; cases hlab
    obtain ⟨e₁, he₁, h₁, -⟩ := hG.mkO j hj
    obtain ⟨e₂, he₂, h₂⟩ := hH.mkI j hj
    have f1 := Hs.marker_flags (emitR_marker_G (H := H) (J := J) (pc := pc) (pd := pd) he₁)
    have f2 := Hs.marker_flags (emitR_marker_H (G := G) (J := J) (pc := pc) (pd := pd) he₂)
    simp only [h₁] at f1
    simp only [h₂] at f2
    obtain ⟨a1, s1⟩ := hGf j hj e₁ he₁ h₁
    obtain ⟨a2, s2⟩ := hHi j hj e₂ he₂ h₂
    rw [f1.1, f2.1, show Record.markerAux Cat K s (j + (leafCount G + 1), e₂.2) = Record.markerAux Cat K s e₂ from rfl,
      a1, a2] at hax
    show (Record.StartAt Cat K s' (.content fi (oG j, 0)) ∧
        ¬ Record.StartAt Cat K s' (.content fi (j + (leafCount G + 1), 0))) ∨
      (¬ Record.StartAt Cat K s' (.content fi (oG j, 0)) ∧
        Record.StartAt Cat K s' (.content fi (j + (leafCount G + 1), 0)))
    rw [f1.2, f2.2, show (legOfCode (j + (leafCount G + 1), e₂.2).2.1) = legOfCode e₂.2.1 from rfl, s1, s2]
    have hcol : Cat.isColour (v j) = false := by
      rcases hax with h | h <;> simpa using h
    rw [hcol]
    cases (v j).2 <;> simp
  · -- aux
    intro k hk
    rw [hJ] at hk
    unfold emitRoEnd
    split
    · rename_i hk'
      have ht : m - 1 - k < m := by omega
      rw [(Hs.readout_flags (by rw [hm]; exact ht)).1]
      obtain ⟨a, ha, h1, -⟩ := hsM k hk'
      constructor
      · rintro ⟨a', ha', hc'⟩
        rw [ha] at ha'; cases ha'
        rw [← isColour_congr_fst Cat h1]; exact hc'
      · intro hc'
        exact ⟨a, ha, by rw [isColour_congr_fst Cat h1]; exact hc'⟩
    · rename_i hk'
      have hk2 : k - m < ma := by omega
      obtain ⟨e, he, h1, -⟩ := hH.mkO (k - m) hk2
      have f := Hs.marker_flags (emitR_marker_H (G := G) (J := J) (pc := pc) (pd := pd) he)
      simp only [h1] at f
      have hs : srcL k = v (k - m) := by rw [← hsA (k - m) hk2]; congr 1; omega
      rw [f.1, show Record.markerAux Cat K s (oH (k - m) + (leafCount G + 1), e.2) = Record.markerAux Cat K s e from rfl,
        (hHo (k - m) hk2 e he h1).1, hs]
      simp
  · -- start
    intro k hk
    rw [hJ] at hk
    unfold emitRoEnd
    split
    · rename_i hk'
      have ht : m - 1 - k < m := by omega
      rw [(Hs.readout_flags (by rw [hm]; exact ht)).2]
      obtain ⟨a, ha, h1, h2⟩ := hsM k hk'
      constructor
      · rintro ⟨a', ha', hc', hd'⟩
        rw [ha] at ha'; cases ha'
        refine ⟨?_, by rw [← isColour_congr_fst Cat h1]; exact hc'⟩
        rw [h2] at hd'; simpa using hd'
      · rintro ⟨hd', hc'⟩
        exact ⟨a, ha, by rw [isColour_congr_fst Cat h1]; exact hc', by rw [h2, hd']; rfl⟩
    · rename_i hk'
      have hk2 : k - m < ma := by omega
      obtain ⟨e, he, h1, -⟩ := hH.mkO (k - m) hk2
      have f := Hs.marker_flags (emitR_marker_H (G := G) (J := J) (pc := pc) (pd := pd) he)
      simp only [h1] at f
      have hs : srcL k = v (k - m) := by rw [← hsA (k - m) hk2]; congr 1; omega
      rw [f.2, show (legOfCode (oH (k - m) + (leafCount G + 1), e.2).2.1) = legOfCode e.2.1 from rfl,
        (hHo (k - m) hk2 e he h1).2, hs]
      cases (v (k - m)).2 <;> cases Cat.isColour (v (k - m)) <;> simp

end Outer

end SymPlGH.Paper.Section14Record
