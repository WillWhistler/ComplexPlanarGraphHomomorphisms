module

public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.Cut.CutRunData
public import SymPlGH.Even.Direct.Elim.ElimTurnsLetters
public import SymPlGH.Even.Direct.SharedPositions

/-!
# Values over two programs with the same decorated letters select one typed word

Lemmas 14.23 and 14.37 (the compilation reads the words of the replay at the
addresses of a compressed program carrying the same decorated words) and Lemmas 14.22 and 14.36 (the rails are
summed), at the typed datum of Lemmas 13.25, 13.27 and 14.37.

A term along one path reads, letter by letter, the decorated letters of its references under their members
(`expandM_eq_refs`); its slots are these letters with their values (`slotDataM_eq_expandM`). At lifts running along
its letters, the data of a term along one path are its letters with their values at their running lifts, whatever
the way the term cuts them into references. So two terms along one path over two programs whose letters with their
values agree select one typed word, the first typed (`den_typedSelL_of_letterValues`). A strip value split at its
letter midpoint keeps its references in order, hence its letters (`expandM_stripNorm`, `expandM_normAt`).

Two typed values whose slots are the same off the rails, read at the same lifts, select words with the same letters,
equal off any set of summed letters containing the rails (`SelAgreesOff`, `selAgreesOff_of_slotsOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Terms along one path and their references -/

section Paths

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram)

/-- **A term along one path expands to the words of its references**, in order, every letter under the member of its
reference. -/
theorem expandM_eq_refs : ∀ σ : DecoSel R G, PathTerm σ →
    expandM P σ = σ.refs.flatMap fun r => (decoWordAt P r.1 r.2.2).map fun u => (u, r.2.1)
  | .lit s, h => by
      change s = [] at h
      subst h
      rfl
  | .ref _ _ _, _ => by simp [expandM, DecoSel.refs]
  | .cat x y, h => by
      simp only [expandM, DecoSel.refs, List.flatMap_append, expandM_eq_refs x h.1, expandM_eq_refs y h.2]
  | .dupRef _ _ _ _, h => h.elim

/-- A concatenation of references lies along one path. -/
theorem refsCat_pathTerm : ∀ rs : List (ℕ × G × Bool), PathTerm (refsCat (R := R) rs)
  | [] => rfl
  | _ :: rs => ⟨trivial, refsCat_pathTerm rs⟩

/-- **A strip value along one path split at its letter midpoint lies along one path.** -/
theorem stripNorm_pathTerm (len : ℕ → ℕ) {σ : DecoSel R G} (hp : PathTerm σ) : PathTerm (stripNorm len σ) := by
  unfold stripNorm
  split_ifs
  · exact hp
  · exact ⟨refsCat_pathTerm _, refsCat_pathTerm _⟩

/-- **A strip value along one path split at its letter midpoint reads the same decorated letters.** -/
theorem expandM_stripNorm (len : ℕ → ℕ) {σ : DecoSel R G} (hp : PathTerm σ) :
    expandM P (stripNorm len σ) = expandM P σ := by
  rw [expandM_eq_refs P _ (stripNorm_pathTerm len hp), expandM_eq_refs P σ hp, refs_stripNorm]

/-- **A value split by a kind other than a read cup or a read cap** lies along one path and reads the same decorated
letters, when the value does. -/
theorem expandM_normAt (len : ℕ → ℕ) {k : ℕ} (h1 : k ≠ 1) (h2 : k ≠ 2) {σ : DecoSel R G} (hp : PathTerm σ) :
    PathTerm (normAt len k σ) ∧ expandM P (normAt len k σ) = expandM P σ := by
  by_cases h3 : k = 3
  · subst h3
    exact ⟨stripNorm_pathTerm len hp, expandM_stripNorm P len hp⟩
  · rw [normAt_of_ne len h1 h2 h3]
    exact ⟨hp, rfl⟩

end Paths

/-! ## The slots of a term along one path -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram)

omit [RT.PrincipalReaders] in
/-- **The slots of a term along one path are its decorated letters with their values.** -/
theorem slotDataM_eq_expandM : ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H), PathTerm σ →
    CutGraph.slotDataM hτ pv P σ = (expandM P σ).map fun p => Sum.inl (letterValue pv p)
  | .lit s, h => by
      change s = [] at h
      subst h
      rfl
  | .ref j x b, _ => by
      simp only [CutGraph.slotDataM, expandM, List.map_map]
      rfl
  | .cat x y, h => by
      simp only [CutGraph.slotDataM, expandM, List.map_append, slotDataM_eq_expandM x h.1,
        slotDataM_eq_expandM y h.2]
  | .dupRef _ _ _ _, h => h.elim

omit [RT.PrincipalReaders] in
/-- **Two terms along one path with the same slots read the same decorated letters with values**, over any two
programs. -/
theorem letterValues_of_slotDataM {P' : DecoProgram} {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (hp : PathTerm σ) (hp' : PathTerm σ')
    (h : CutGraph.slotDataM hτ pv P' σ' = CutGraph.slotDataM hτ pv P σ) :
    (expandM P' σ').map (letterValue pv) = (expandM P σ).map (letterValue pv) := by
  rw [slotDataM_eq_expandM hτ pv P' σ' hp', slotDataM_eq_expandM hτ pv P σ hp] at h
  have h2 : ((expandM P' σ').map (letterValue pv)).map
        (Sum.inl : _ → _ ⊕ (Σ a : Fin R₀.letters, Fin (R₀.readerCount a))) =
      ((expandM P σ).map (letterValue pv)).map Sum.inl := by
    simpa only [List.map_map, Function.comp_def] using h
  exact List.map_injective_iff.mpr Sum.inl_injective h2

end Slots

/-! ## Two values with the same decorated letters -/

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **Two values along one path over two programs reading the same decorated letters with values select one word**
(Lemmas 14.23 and 14.37 at the typed datum, Lemmas 13.25, 13.27 and 14.37): at lifts running along
the letters of the first
value, typed over its program, the data of both values are these letters with their values at their running lifts,
so the second value, typed with the first, selects the same word. -/
theorem den_typedSelL_of_letterValues (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (hp : PathTerm σ) (hp' : PathTerm σ')
    (hlv : (expandM P' σ').map (letterValue pv) = (expandM P σ).map (letterValue pv)) {ls : List H}
    (hrun : RunsAlong T ls (decoSelLetters lo P σ)) (hty : TypedSelM hτ pv lo P st σ ls) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) := by
  have hrun0 : RunsAlong T ls ((expandM P σ).map fun p => lo p.1.1) := by
    rw [← decoSelLetters_eq_expandM P lo σ hp]
    exact hrun
  have hlet := congrArg (List.map fun v : (Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) => lo v.1.1) hlv
  rw [map_letter_letterValue, map_letter_letterValue] at hlet
  have hrun1 : RunsAlong T ls ((expandM P' σ').map fun p => lo p.1.1) := by
    rw [hlet]
    exact hrun0
  have e1 := map_eraseDatum_selDataM_path hτ pv lo tl P hmate hdual σ ls hp hrun0
  have e2 := map_eraseDatum_selDataM_path hτ pv lo tl P' hmate hdual σ' ls hp' hrun1
  have hd : List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P σ ls)
      (selDataM hτ pv lo tl P' σ' ls) :=
    forall₂_sameDatum_of_map_eraseDatum hτ (by rw [e1, e2, hlv])
  exact den_typedSelL_of_sameData hτ pv st hpos hlo hdual hsd D₀ untyped hcount hκ hκ' hty hd

/-- **Two values along one path over two programs with the same slots select one word** (as
`den_typedSelL_of_letterValues`). -/
theorem den_typedSelL_of_slotDataM (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (hp : PathTerm σ) (hp' : PathTerm σ')
    (hsl : CutGraph.slotDataM hτ pv P' σ' = CutGraph.slotDataM hτ pv P σ) {ls : List H}
    (hrun : RunsAlong T ls (decoSelLetters lo P σ)) (hty : TypedSelM hτ pv lo P st σ ls) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) :=
  den_typedSelL_of_letterValues hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκ hκ' hp hp'
    (letterValues_of_slotDataM hτ pv P hp hp' hsl) hrun hty

end Den

end SymPlGH.Record.Direct
