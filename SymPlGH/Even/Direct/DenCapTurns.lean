module

public import SymPlGH.Even.Direct.DenLetterValues
public import SymPlGH.Even.Direct.DenCapCompat
public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.RailCap
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# The turn slots of a read cap: two diagonal words with one second half

Lemmas 14.23 and 14.37 and the diagonal rule of Section 14 (moving a selection
through the bend gives the dual selection at the same slot): the selection at a read cap is diagonal.

Two selected words of `2m` letters with one second half whose slots are diagonal have the same slots
(`selTurns_eq_of_capHalves`). A read cap value split at an aligned letter midpoint reads the values of the letters
after the midpoint backwards and dualized, then forward (`letterVals_capNorm`), so it has the letter values of the
value after the midpoint (`letterVals_capNorm_drop`). Typed at lifts running along their letters, a split read cap
value and a value with the slots of the unsplit value select words of `2m` letters with one second half, the first
diagonal (`capHalves_den`): the data of the letters after the midpoint agree, and the data of mirrored letters of the
split value are a letter and its dual with one label and one value, which read one slot when the dual letters keep
the starts of their letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Two words of two halves -/

section Halves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)

/-- The position at `j` after dropping `m` is the position at `m + j`. -/
theorem posOf_drop (s : SelWord R) (m j : ℕ) : R.posOf (s.drop m) j = R.posOf s (m + j) := by
  unfold RecordDatum.posOf
  rw [List.getElem?_drop]

/-- The position at an index in range is the value of the entry there. -/
theorem posOf_getElem (s : SelWord R) {k : ℕ} (hk : k < s.length) : R.posOf s k = (s[k]).2.val := by
  unfold RecordDatum.posOf
  rw [List.getElem?_eq_getElem hk]
  rfl

/-- **Two selected words with the same slots have the same turn slots.** -/
theorem selTurns_eq_of_posOf {W W' : SelWord R} (hl : W.length = W'.length)
    (hp : ∀ k < W.length, R.posOf W k = R.posOf W' k) : selTurns hr W = selTurns hr W' := by
  refine List.ext_getElem (by simp [hl]) fun k h₁ h₂ => ?_
  have hk : k < W.length := by simpa using h₁
  have hk' : k < W'.length := by rw [← hl]; exact hk
  have e := hp k hk
  rw [posOf_getElem W hk, posOf_getElem W' hk'] at e
  simp only [selTurns, List.getElem_map]
  exact Fin.ext e

/-- **Two selected words of two halves of `m` letters with one second half and diagonal slots have the same turn
slots** (the diagonal rule of Section 14). -/
theorem selTurns_eq_of_capHalves {W W' : SelWord R} {m : ℕ} (hW : W.length = m + m) (hW' : W'.length = m + m)
    (hd : W.drop m = W'.drop m) (hdW : TurnDiag m (R.posOf W)) (hdW' : TurnDiag m (R.posOf W')) :
    selTurns hr W = selTurns hr W' := by
  have hhi : ∀ k, m ≤ k → R.posOf W k = R.posOf W' k := fun k hk => by
    have e := congrArg (fun s => R.posOf s (k - m)) hd
    simp only [posOf_drop, Nat.add_sub_cancel' hk] at e
    exact e
  refine selTurns_eq_of_posOf hr (hW.trans hW'.symm) fun k hk => ?_
  by_cases hkm : m ≤ k
  · exact hhi k hkm
  · have hkm' : k < m := Nat.lt_of_not_le hkm
    rw [hdW k hkm', hdW' k hkm']
    exact hhi _ (by omega)

/-- **A word whose turn slots read a layer of readers with diagonal positions has diagonal slots.** -/
theorem turnDiag_posOf_of_readsSel {n : ℕ} {readers : Fin n → ℕ} {ls : List (Fin n)} {W : SelWord R}
    {tw : TSel readers} {m : ℕ} (h : readsSel (readers := readers) ls (selTurns hr W) = some tw)
    (hl : ls.length = m + m)
    (hdiag : TurnDiag m tw.pos) : TurnDiag m (R.posOf W) := by
  have hpos : ∀ k < m + m, tw.pos k = R.posOf W k := fun k hk => by
    rw [pos_of_readsSel ls (selTurns hr W) tw h k (by omega)]
    unfold LiftedLetters.slotPos RecordDatum.posOf
    simp only [selTurns, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases W[k]? <;> rfl
  intro k hk
  rw [← hpos k (by omega), ← hpos _ (by omega)]
  exact hdiag k hk

end Halves

/-! ## The letter values of a split read cap -/

section Values

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **The letter values of a list of references**: the decorated words of their nodes in their orientations, each
letter under the member of its reference, read through the values of the decorations. -/
def refLetterVals (rs : List (ℕ × G × Bool)) : List ((Letter × (ℕ × ℕ)) × G) :=
  (rs.flatMap fun r => (decoWordAt P r.1 r.2.2).map fun u => (u, r.2.1)).map (letterValue dv)

/-- The reference letter values of a concatenation are the concatenated values. -/
theorem refLetterVals_append (xs ys : List (ℕ × G × Bool)) :
    refLetterVals P dv (xs ++ ys) = refLetterVals P dv xs ++ refLetterVals P dv ys := by
  simp only [refLetterVals, List.flatMap_append, List.map_append]

/-- There are as many reference letter values as the total length of the references. -/
theorem length_refLetterVals (rs : List (ℕ × G × Bool)) :
    (refLetterVals P dv rs).length = (rs.map fun r => P.len r.1).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [refLetterVals, List.flatMap_cons, List.map_append, List.length_append, List.length_map,
        length_decoWordAt, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

omit [Group G] in
/-- **The dual of a letter value**: the dual letter with the same label and value. -/
def dualVal (t : (Letter × (ℕ × ℕ)) × G) : (Letter × (ℕ × ℕ)) × G := (dualLabelled t.1, t.2)

omit [Group G] in
/-- Dualizing a value twice gives it back. -/
theorem dualVal_dualVal (t : (Letter × (ℕ × ℕ)) × G) : dualVal (dualVal t) = t := by
  obtain ⟨⟨⟨a, b⟩, lab⟩, g⟩ := t
  simp [dualVal, dualLabelled]

/-- **A reference read in the other orientation reads the letter values of the reference backwards and dualized.** -/
theorem refLetterVals_flip (r : ℕ × G × Bool) :
    refLetterVals P dv [(r.1, r.2.1, !r.2.2)] = (refLetterVals P dv [r]).reverse.map dualVal := by
  obtain ⟨i, g, b⟩ := r
  have key : ∀ w : DecoWord, ((w.reverse.map DecoLetter.dual).map fun u => (u, g)).map (letterValue dv) =
      (((w.map fun u => (u, g)).map (letterValue dv)).reverse.map dualVal) := by
    intro w
    simp only [List.map_map, List.map_reverse]
    congr 1
  cases b
  · simp only [refLetterVals, List.flatMap_singleton, decoWordAt, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true]
    rw [key, ← List.map_reverse, List.reverse_reverse, List.map_map, List.map_map]
    simp only [Function.comp_def, dualVal_dualVal, List.map_id']
  · simp only [refLetterVals, List.flatMap_singleton, decoWordAt, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true]
    exact key _

/-- **References read backwards in the other orientations read the letter values backwards and dualized.** -/
theorem refLetterVals_reverse_flip (rs : List (ℕ × G × Bool)) :
    refLetterVals P dv (rs.reverse.map fun r => (r.1, r.2.1, !r.2.2)) =
      (refLetterVals P dv rs).reverse.map dualVal := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      rw [List.reverse_cons, List.map_append, refLetterVals_append, ih, List.map_singleton]
      rw [show r :: rs = [r] ++ rs from rfl, refLetterVals_append, List.reverse_append, List.map_append,
        refLetterVals_flip]

omit [Group G] in
/-- A concatenation of terms along one path is a term along one path. -/
theorem pathTerm_catAll_of_mem : ∀ l : List (DecoSel R₀ G), (∀ x ∈ l, PathTerm x) → PathTerm (DecoSel.catAll l)
  | [], _ => by simp only [DecoSel.catAll, PathTerm]
  | x :: rest, h => by
      simp only [DecoSel.catAll, PathTerm]
      exact ⟨h x List.mem_cons_self, pathTerm_catAll_of_mem rest fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

omit [Group G] in
/-- The references of a split read cap: those after the letter midpoint backwards in the other orientations, then the
same in order. -/
theorem refs_capNorm (len : ℕ → ℕ) (σ : DecoSel R₀ G) :
    (capNorm len σ).refs = (σ.refs.drop (midRefs len σ)).reverse.map (fun r => (r.1, r.2.1, !r.2.2)) ++
      σ.refs.drop (midRefs len σ) := by
  simp [capNorm, refs_capSegs, capMidKeys, Function.comp_def]

omit [Group G] in
/-- A split read cap is a term along one path. -/
theorem pathTerm_capNorm (len : ℕ → ℕ) (σ : DecoSel R₀ G) : PathTerm (capNorm len σ) := by
  unfold capNorm capSegs
  refine pathTerm_catAll_of_mem _ fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx <;> exact trivial

/-- The letter values of a term along one path are those of its references. -/
theorem letterVals_eq_refs {σ : DecoSel R₀ G} (hσ : PathTerm σ) :
    (expandM P σ).map (letterValue dv) = refLetterVals P dv σ.refs := by
  rw [expandM_eq_refs P σ hσ]
  rfl

/-- **A split read cap reads the letter values after the midpoint backwards and dualized, then forward.** -/
theorem letterVals_capNorm (σ : DecoSel R₀ G) :
    (expandM P (capNorm P.len σ)).map (letterValue dv) =
      (refLetterVals P dv (σ.refs.drop (midRefs P.len σ))).reverse.map dualVal ++
        refLetterVals P dv (σ.refs.drop (midRefs P.len σ)) := by
  rw [letterVals_eq_refs P dv (pathTerm_capNorm _ σ), refs_capNorm, refLetterVals_append,
    refLetterVals_reverse_flip]

/-- **A term along one path whose letter midpoint is aligned reads the letter values after the midpoint after half of
its letters.** -/
theorem letterVals_aligned {σ : DecoSel R₀ G} (hσ : PathTerm σ)
    (hmid : 2 * ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum = (σ.refs.map fun r => P.len r.1).sum) :
    (expandM P σ).map (letterValue dv) =
      refLetterVals P dv (σ.refs.take (midRefs P.len σ)) ++ refLetterVals P dv (σ.refs.drop (midRefs P.len σ)) ∧
    (refLetterVals P dv (σ.refs.take (midRefs P.len σ))).length =
      (refLetterVals P dv (σ.refs.drop (midRefs P.len σ))).length := by
  refine ⟨by rw [letterVals_eq_refs P dv hσ, ← refLetterVals_append, List.take_append_drop], ?_⟩
  have hall : (σ.refs.map fun r => P.len r.1).sum = ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum +
      ((σ.refs.drop (midRefs P.len σ)).map fun r => P.len r.1).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [length_refLetterVals, length_refLetterVals]
  omega

omit [Group G] in
/-- **A term with its midpoint aligned stays aligned with its nodes shifted and its members mapped**, the shifted nodes
having the lengths of the nodes. -/
theorem aligned_shiftRefs_map {G' : Type} {len len' : ℕ → ℕ} (n : ℕ) (hlen : ∀ i, len' (i + n) = len i)
    (f : G → G') (τ : DecoSel R₀ G)
    (h : 2 * ((τ.refs.take (midRefs len τ)).map fun r => len r.1).sum = (τ.refs.map fun r => len r.1).sum) :
    2 * ((((τ.shiftRefs n).map f).refs.take (midRefs len' ((τ.shiftRefs n).map f))).map fun r => len' r.1).sum =
      ((((τ.shiftRefs n).map f).refs).map fun r => len' r.1).sum := by
  rw [midRefs_map, midRefs_shiftRefs n hlen, refs_map_members, refs_shiftRefs_nodes, List.map_map, ← List.map_take,
    List.map_map, List.map_map]
  simpa [Function.comp_def, hlen] using h

omit [Group G] in
/-- **A term whose nodes shifted and members mapped have an aligned midpoint has an aligned midpoint.** -/
theorem aligned_of_shiftRefs_map {G' : Type} {len len' : ℕ → ℕ} (n : ℕ) (hlen : ∀ i, len' (i + n) = len i)
    (f : G → G') (τ : DecoSel R₀ G)
    (h : 2 * ((((τ.shiftRefs n).map f).refs.take (midRefs len' ((τ.shiftRefs n).map f))).map fun r => len' r.1).sum =
      ((((τ.shiftRefs n).map f).refs).map fun r => len' r.1).sum) :
    2 * ((τ.refs.take (midRefs len τ)).map fun r => len r.1).sum = (τ.refs.map fun r => len r.1).sum := by
  rw [midRefs_map, midRefs_shiftRefs n hlen, refs_map_members, refs_shiftRefs_nodes, List.map_map, ← List.map_take,
    List.map_map, List.map_map] at h
  simpa [Function.comp_def, hlen] using h

end Values

/-! ## The selected words of a split read cap and of a value with its slots -/

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

omit [Fintype H] in
omit [RT.PrincipalReaders] in
/-- There is one run datum per entry. -/
theorem length_runDataV {M : Type} : ∀ (E : List ((Letter × (ℕ × ℕ)) × M)) (l : H),
    (runDataV T lo tl E l).length = E.length
  | [], _ => rfl
  | _ :: E, _ => by simp only [runDataV, List.length_cons, length_runDataV E]

omit [Fintype H] in
omit [RT.PrincipalReaders] in
/-- **Every datum of letters with values at their running lifts is the letter typed at some lift**, with its label and
value. -/
theorem runDataV_getElem? {M : Type} : ∀ (E : List ((Letter × (ℕ × ℕ)) × M)) (l : H) (k : ℕ) (hk : k < E.length),
    ∃ l' : H, (runDataV T lo tl E l)[k]? = some (.inl ((tl E[k].1.1 l', E[k].1.2), E[k].2))
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | v :: E, l, 0, _ => ⟨l, rfl⟩
  | v :: E, l, k + 1, hk => by
      obtain ⟨l', h⟩ := runDataV_getElem? E (T.σ (lo v.1.1) * l) k (by simpa using hk)
      exact ⟨l', by simpa [runDataV] using h⟩

variable (st : ℕ × ℕ → H × Fin R₀.letters) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)

omit [Fintype H] in
/-- **A typed letter and the typed dual letter with one label and one value read one slot**, when the dual letters keep
the starts of their letters. -/
theorem slotAtD_val_dual (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (huntyped : ∀ l a, untyped (T.lo l a) = a)
    (hstart : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    {e e' : Σ a : Fin RT.letters, Fin (RT.readerCount a)} {δ δ' : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (h : SlotAtD hτ st D₀ untyped (loT := loT) e δ) (h' : SlotAtD hτ st D₀ untyped (loT := loT) e' δ')
    {a : Letter} {l₁ l₂ : H} {lab : ℕ × ℕ} {x : RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (hδ : eraseDatum δ = .inl ((tl (dualLetter a) l₁, lab), x)) (hδ' : eraseDatum δ' = .inl ((tl a l₂, lab), x)) :
    e.2.val = e'.2.val := by
  cases δ with
  | inr _ => simp [eraseDatum] at hδ
  | inl d =>
      cases δ' with
      | inr _ => simp [eraseDatum] at hδ'
      | inl d' =>
          obtain ⟨⟨c, lb, ds⟩, y⟩ := d
          obtain ⟨⟨c', lb', ds'⟩, y'⟩ := d'
          simp only [eraseDatum, DecoLetter.erase, Sum.inl.injEq, Prod.mk.injEq] at hδ hδ'
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hδ
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hδ'
          obtain ⟨-, is, his, hg⟩ := h
          obtain ⟨-, is', his', hg'⟩ := h'
          have hii : is = is' := by
            refine Fin.ext ?_
            rw [his, his']
            dsimp only
            rw [hlo, hlo, huntyped, huntyped]
            exact hstart _ a
          simp only at hg hg'
          rw [← hii] at hg'
          have hgg := hg.trans hg'.symm
          have key : ∀ {s s' : RT.sorts} {i : Fin (RT.slots s)} {i' : Fin (RT.slots s')},
              (⟨s, i⟩ : Σ s, Fin (RT.slots s)) = ⟨s', i'⟩ → i.val = i'.val := by
            intro s s' i i' hss
            cases hss
            rfl
          exact (RT.readerSlot_val _ _).symm.trans ((key hgg).trans (RT.readerSlot_val _ _))

variable (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **A split read cap and a value with the slots of the unsplit value select words of two halves with one second half,
the first with diagonal slots** (Lemmas 14.23 and 14.37, the diagonal rule of Section 14): the
unsplit value along one path with
its letter midpoint aligned, both values typed at lifts running along their letters, the dual letters keeping the
starts of their letters. The letter values of the split value are those after the midpoint backwards and dualized,
then forward; those of the second value are those of the unsplit value. So the data after half of the letters agree,
and the data of mirrored letters of the split value are a letter and its dual with one label and one value. -/
theorem capHalves_den (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (huntyped : ∀ l a, untyped (T.lo l a) = a)
    (hstart : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls : List H} (hp : PathTerm σ)
    (hmid : 2 * ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum = (σ.refs.map fun r => P.len r.1).sum)
    (hp' : PathTerm σ') (hsl : CutGraph.slotDataM hτ pv P' σ' = CutGraph.slotDataM hτ pv P σ)
    (hrunN : RunsAlong T ls (decoSelLetters lo P (capNorm P.len σ))) (hrunM : RunsAlong T ls (decoSelLetters lo P σ))
    (hty : TypedSelM hτ pv lo P st (capNorm P.len σ) ls) (hty' : TypedSelM hτ pv lo P' st σ' ls) :
    ∃ m, (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P ((capNorm P.len σ).map fun x => x.left) ls)).length = m + m ∧
      (DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls)).length = m + m ∧
      (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P ((capNorm P.len σ).map fun x => x.left) ls)).drop m =
      (DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls)).drop m ∧
      TurnDiag m (RT.posOf (DecoSel.den (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P ((capNorm P.len σ).map fun x => x.left) ls))) := by
  set W := DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
    (typedSelL T lo hreaders P ((capNorm P.len σ).map fun x => x.left) ls) with hWdef
  set Rw := DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
    (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) with hRdef
  set B := refLetterVals P pv (σ.refs.drop (midRefs P.len σ)) with hB
  have hNp := pathTerm_capNorm P.len σ
  have hWlv := letterVals_capNorm P pv σ
  obtain ⟨hMlv, hlenA⟩ := letterVals_aligned P pv hp hmid
  have hRlv : (expandM P' σ').map (letterValue pv) = (expandM P σ).map (letterValue pv) :=
    letterValues_of_slotDataM hτ pv P hp hp' hsl
  -- the letters of the three values
  have hletN : decoSelLetters lo P (capNorm P.len σ) =
      ((expandM P (capNorm P.len σ)).map (letterValue pv)).map fun v => lo v.1.1 := by
    rw [decoSelLetters_eq_expandM P lo _ hNp, map_letter_letterValue]
  have hletM : decoSelLetters lo P σ = ((expandM P σ).map (letterValue pv)).map fun v => lo v.1.1 := by
    rw [decoSelLetters_eq_expandM P lo _ hp, map_letter_letterValue]
  have hrunN' : RunsAlong T ls ((expandM P (capNorm P.len σ)).map fun p => lo p.1.1) := by
    rw [← decoSelLetters_eq_expandM P lo _ hNp]; exact hrunN
  have hrunR' : RunsAlong T ls ((expandM P' σ').map fun p => lo p.1.1) := by
    rw [← map_letter_letterValue (dv := pv), hRlv, map_letter_letterValue, ← decoSelLetters_eq_expandM P lo _ hp]
    exact hrunM
  -- the data at the lifts
  have hdW := den_typedSelM_slotAtD hτ pv lo tl P st hpos hlo hdual hsd D₀ untyped hcount κ hκ _ ls hty
  have hdR := den_typedSelM_slotAtD hτ pv lo tl P' st hpos hlo hdual hsd D₀ untyped hcount κ' hκ' σ' ls hty'
  have heW := map_eraseDatum_selDataM_path hτ pv lo tl P hmate hdual _ ls hNp hrunN'
  have heR := map_eraseDatum_selDataM_path hτ pv lo tl P' hmate hdual σ' ls hp' hrunR'
  rw [← hWdef] at hdW
  rw [← hRdef] at hdR
  set dW := selDataM hτ pv lo tl P (capNorm P.len σ) ls with hdWdef
  set dR := selDataM hτ pv lo tl P' σ' ls with hdRdef
  set m := B.length with hm
  have hlW : (expandM P (capNorm P.len σ)).map (letterValue pv) = B.reverse.map dualVal ++ B := hWlv
  have hlR : (expandM P' σ').map (letterValue pv) =
      refLetterVals P pv (σ.refs.take (midRefs P.len σ)) ++ B := hRlv.trans hMlv
  have hdWl : dW.length = m + m := by
    have e := congrArg List.length heW
    rw [List.length_map, length_runDataV, hlW, List.length_append, List.length_map, List.length_reverse] at e
    exact e
  have hdRl : dR.length = m + m := by
    have e := congrArg List.length heR
    rw [List.length_map, length_runDataV, hlR, List.length_append, hlenA] at e
    exact e
  have hMl : ((expandM P σ).map (letterValue pv)).length = m + m := by
    rw [hMlv, List.length_append, hlenA]
  have hNl : ((expandM P (capNorm P.len σ)).map (letterValue pv)).length = m + m := by
    rw [hlW, List.length_append, List.length_map, List.length_reverse]
  have hWlen : W.length = m + m := by rw [hdW.length_eq, hdWl]
  have hRlen : Rw.length = m + m := by rw [hdR.length_eq, hdRl]
  refine ⟨m, hWlen, hRlen, ?_, ?_⟩
  · -- the second halves
    have hlift : wordPerm T.σ ((((expandM P (capNorm P.len σ)).map (letterValue pv)).take m).map
          fun v => lo v.1.1) * ls.headD 1 =
        wordPerm T.σ ((((expandM P' σ').map (letterValue pv)).take m).map fun v => lo v.1.1) * ls.headD 1 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, List.take_zero, List.take_zero]
      · have hN := hrunN m (by rw [hletN, List.length_map, hNl]; omega)
        have hM := hrunM m (by rw [hletM, List.length_map, hMl]; omega)
        rw [hletN, ← List.map_take] at hN
        rw [hletM, ← List.map_take, ← hRlv] at hM
        rw [← hN, ← hM]
    have hdrop : (dW.drop m).map eraseDatum = (dR.drop m).map eraseDatum := by
      rw [List.map_drop, List.map_drop, heW, heR, runDataV_drop, runDataV_drop, hlift]
      congr 1
      rw [hlW, hlR, List.drop_left' (by simp [hm]), List.drop_left' hlenA]
    exact eq_of_data hτ st D₀ untyped (List.forall₂_drop m hdW) (List.forall₂_drop m hdR)
      (forall₂_sameDatum_of_map_eraseDatum hτ hdrop)
  · -- the mirror of the split value
    intro k hk
    have hk' : m + m - 1 - k < m + m := by omega
    have hkW : k < W.length := by omega
    have hk'W : m + m - 1 - k < W.length := by omega
    have hkd : k < dW.length := by rw [← hdW.length_eq]; exact hkW
    have hk'd : m + m - 1 - k < dW.length := by rw [← hdW.length_eq]; exact hk'W
    have hEl : (B.reverse.map dualVal ++ B).length = dW.length := by
      rw [hdWl, List.length_append, List.length_map, List.length_reverse]
    have hE : ∀ j (hj : j < dW.length), ∃ l' : H, eraseDatum dW[j] =
        .inl ((tl ((B.reverse.map dualVal ++ B)[j]'(hEl ▸ hj)).1.1 l',
          ((B.reverse.map dualVal ++ B)[j]'(hEl ▸ hj)).1.2), ((B.reverse.map dualVal ++ B)[j]'(hEl ▸ hj)).2) := by
      intro j hj
      obtain ⟨l', hl'⟩ := runDataV_getElem? (T := T) (lo := lo) (tl := tl) _ (ls.headD 1) j (hEl ▸ hj)
      refine ⟨l', ?_⟩
      have e := congrArg (fun z => z[j]?) heW
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at e
      rw [hlW] at e
      rw [← e] at hl'
      exact Option.some.inj hl'
    obtain ⟨l₁, h₁⟩ := hE k hkd
    obtain ⟨l₂, h₂⟩ := hE _ hk'd
    have hBk : m - 1 - k < B.length := by omega
    have g₁ : (B.reverse.map dualVal ++ B)[k]'(by simp; omega) = dualVal B[m - 1 - k] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse]
    have g₂ : (B.reverse.map dualVal ++ B)[m + m - 1 - k]'(by simp; omega) = B[m - 1 - k] := by
      rw [List.getElem_append_right (by simp; omega)]
      congr 1
      simp
      omega
    simp only [g₁, g₂, dualVal, dualLabelled] at h₁ h₂
    have hs := hdW.get hkW hkd
    have hs' := hdW.get hk'W hk'd
    simp only [List.get_eq_getElem] at hs hs'
    rw [posOf_getElem W hkW, posOf_getElem W hk'W]
    exact slotAtD_val_dual hτ st D₀ untyped hlo huntyped hstart hs hs' h₁ h₂

end Den

/-! ## The turn tuples of a walk and of a compatible replay -/

section Assembly

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {RA : RecordDatum L} {d : ℕ} (hr : ∀ a, RA.readerCount a ≤ d)

/-- **An oracle whose words at the word nodes have as many letters as their turn coordinates fits.** -/
theorem oracleFits_of_wordLengths {AR : SelAlg RA} {OR : ℕ → AR.Sel} : ∀ (c : CExpr R₀.signature) (off : ℕ),
    (∀ k J, CutGraph.WordNodeAt c k J → (AR.den (OR (off + k))).length = (turnCoords X letterCup ws J).length) →
      OracleFits (turnCoords X letterCup ws) AR OR (fun _ _ => True) c off
  | .comp f g, off, h => ⟨oracleFits_of_wordLengths f off fun k J hJ => h k J (Or.inl hJ),
      oracleFits_of_wordLengths g (off + nWord f) fun k J hJ => by
        have e := h (wordCount f + k) J (Or.inr ⟨by omega, by simpa using hJ⟩)
        rwa [← nWord_eq_wordCount, ← Nat.add_assoc] at e⟩
  | .tensor f g, off, h => ⟨oracleFits_of_wordLengths f off fun k J hJ => h k J (Or.inl hJ),
      oracleFits_of_wordLengths g (off + nWord f) fun k J hJ => by
        have e := h (wordCount f + k) J (Or.inr ⟨by omega, by simpa using hJ⟩)
        rwa [← nWord_eq_wordCount, ← Nat.add_assoc] at e⟩
  | .table l s t, off, h => ⟨by simpa using h 0 _ ⟨rfl, rfl⟩, trivial⟩
  | .identity q, off, h => ⟨by simpa using h 0 _ ⟨rfl, rfl⟩, trivial⟩
  | .cup q, off, h => ⟨by simpa using h 0 _ ⟨rfl, rfl⟩, trivial⟩
  | .cap q, off, h => ⟨by simpa using h 0 _ ⟨rfl, rfl⟩, trivial⟩
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial

/-- **An oracle fitting the moved text has at every word node of the text as many letters as its turn coordinates**,
the ports moved to ports carrying the same words. -/
theorem wordLengths_of_oracleFits_mapAddr {ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} {A : SelAlg RA}
    {O : ℕ → A.Sel} {Q : CExpr R₀.signature → A.Sel → Prop} : ∀ (c : CExpr R₀.signature) (off : ℕ),
    c.PortsMoved ws ws' f → OracleFits (turnCoords X letterCup ws') A O Q (c.mapAddr f) off →
      ∀ k J, CutGraph.WordNodeAt c k J → (A.den (O (off + k))).length = (turnCoords X letterCup ws J).length
  | .comp g h, off, hm, hf, k, J, hJ => by
      simp only [CExpr.mapAddr, OracleFits, nWord_mapAddr] at hf
      rcases hJ with hJ | ⟨hle, hJ⟩
      · exact wordLengths_of_oracleFits_mapAddr g off hm.1 hf.1 k J hJ
      · have e := wordLengths_of_oracleFits_mapAddr h (off + nWord g) hm.2 hf.2 (k - wordCount g) J hJ
        rwa [nWord_eq_wordCount, Nat.add_assoc, Nat.add_sub_cancel' hle] at e
  | .tensor g h, off, hm, hf, k, J, hJ => by
      simp only [CExpr.mapAddr, OracleFits, nWord_mapAddr] at hf
      rcases hJ with hJ | ⟨hle, hJ⟩
      · exact wordLengths_of_oracleFits_mapAddr g off hm.1 hf.1 k J hJ
      · have e := wordLengths_of_oracleFits_mapAddr h (off + nWord g) hm.2 hf.2 (k - wordCount g) J hJ
        rwa [nWord_eq_wordCount, Nat.add_assoc, Nat.add_sub_cancel' hle] at e
  | .table l s t, off, hm, hf, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      rw [Nat.add_zero, ← turnCoords_mapAddr X letterCup (.table l s t) hm]
      exact hf.1
  | .identity q, off, hm, hf, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      rw [Nat.add_zero, ← turnCoords_mapAddr X letterCup (.identity q) hm]
      exact hf.1
  | .cup q, off, hm, hf, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      rw [Nat.add_zero, ← turnCoords_mapAddr X letterCup (.cup q) hm]
      exact hf.1
  | .cap q, off, hm, hf, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      rw [Nat.add_zero, ← turnCoords_mapAddr X letterCup (.cap q) hm]
      exact hf.1
  | .occ _, _, _, _, _, _, hJ => hJ.elim
  | .read _, _, _, _, _, _, hJ => hJ.elim
  | .select _, _, _, _, _, _, hJ => hJ.elim


/-- **A word node of an expression is the node at its offset.** -/
theorem wordNodeAt_unique : ∀ (c : CExpr R₀.signature) (k : ℕ) {J J' : CExpr R₀.signature},
    CutGraph.WordNodeAt c k J → CutGraph.WordNodeAt c k J' → J = J'
  | .comp f g, k, J, J', h, h' => by
      rcases h with h | ⟨hle, h⟩ <;> rcases h' with h' | ⟨hle', h'⟩
      · exact wordNodeAt_unique f k h h'
      · exact absurd hle' (Nat.not_le.mpr (CutGraph.wordNodeAt_lt f k J h))
      · exact absurd hle (Nat.not_le.mpr (CutGraph.wordNodeAt_lt f k J' h'))
      · exact wordNodeAt_unique g _ h h'
  | .tensor f g, k, J, J', h, h' => by
      rcases h with h | ⟨hle, h⟩ <;> rcases h' with h' | ⟨hle', h'⟩
      · exact wordNodeAt_unique f k h h'
      · exact absurd hle' (Nat.not_le.mpr (CutGraph.wordNodeAt_lt f k J h))
      · exact absurd hle (Nat.not_le.mpr (CutGraph.wordNodeAt_lt f k J' h'))
      · exact wordNodeAt_unique g _ h h'
  | .table _ _ _, _, _, _, h, h' => h.2.trans h'.2.symm
  | .identity _, _, _, _, h, h' => h.2.trans h'.2.symm
  | .cup _, _, _, _, h, h' => h.2.trans h'.2.symm
  | .cap _, _, _, _, h, h' => h.2.trans h'.2.symm
  | .occ _, _, _, _, h, _ => h.elim
  | .read _, _, _, _, h, _ => h.elim
  | .select _, _, _, _, h, _ => h.elim

/-- **A cap word node of an expression has kind `2`.** -/
theorem kind_of_wordNodeAt_cap (stripL : ℕ → Bool) (trLabel : ℕ) : ∀ (c : CExpr R₀.signature) (k : ℕ) {q : ℕ × Bool},
    CutGraph.WordNodeAt c k (.cap q) → (wordKinds stripL trLabel c).getD k 0 = 2
  | .comp f g, k, q, h => by
      simp only [wordKinds]
      rcases h with h | ⟨hle, h⟩
      · have hk := CutGraph.wordNodeAt_lt f k _ h
        rw [List.getD_append _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hk)]
        exact kind_of_wordNodeAt_cap stripL trLabel f k h
      · rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hle),
          length_wordKinds, nWord_eq_wordCount]
        exact kind_of_wordNodeAt_cap stripL trLabel g _ h
  | .tensor f g, k, q, h => by
      simp only [wordKinds]
      rcases h with h | ⟨hle, h⟩
      · have hk := CutGraph.wordNodeAt_lt f k _ h
        rw [List.getD_append _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hk)]
        exact kind_of_wordNodeAt_cap stripL trLabel f k h
      · rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hle),
          length_wordKinds, nWord_eq_wordCount]
        exact kind_of_wordNodeAt_cap stripL trLabel g _ h
  | .cap _, _, _, h => by
      obtain ⟨rfl, -⟩ := h
      rfl
  | .table _ _ _, _, _, h => by cases h.2
  | .identity _, _, _, h => by cases h.2
  | .cup _, _, _, h => by cases h.2
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim

/-- **A read cap of an expansion whose caps are the caps of their words has two turn slots per letter of its word**,
the caps of the letters reading no slot. -/
theorem length_turnCoords_wordCapAt
    (letterCap' : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
    (rail : Letter → Bool) (hL : ∀ a, readSlots (letterCap' a) = [])
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap' rail w)) (q : ℕ × Bool)
    (hne : turnCoords X letterCup ws (.cap q) ≠ []) :
    (turnCoords X letterCup ws (.cap q)).length = (portWordAt ws q).length + (portWordAt ws q).length := by
  simp only [turnCoords, hcapX] at hne ⊢
  by_cases hr : railWord rail (portWordAt ws q) = true
  · rw [wordCapAt_of_railWord hr, readSlots_wordCap_of hL] at hne
    exact absurd rfl hne
  · rw [wordCapAt_of_not_railWord (by simpa using hr), readSlots_readCap_of hL]
    simp [length_readsSlots, length_dualWord]

variable {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

omit [RT.PrincipalReaders] in
/-- **A walk oracle and a replay oracle have one turn tuple where the replay tuple is compatible**
(Lemmas 14.23 and 14.37, the
diagonal rule of Section 14): the walk words with as many letters as the turn coordinates, equal to the replay words
off the caps, and at every cap equal to them or two words of two halves with one second half, the walk word
diagonal, every read cap having two turn slots per letter of its word. The replay oracle then fits, so its compatible
tuple is diagonal at every read cap (`capDiag_of_compat`), and the two words at a cap have the same slots. -/
theorem oracleTurns_eq_of_capHalves {A AR : SelAlg RA} {O : ℕ → A.Sel} {OR : ℕ → AR.Sel} (ρ : H)
    (c : CExpr R₀.signature) (y : List (Fin d)) (σ : TSel R₀.readerCount) (off : ℕ)
    (hlenA : ∀ k J, CutGraph.WordNodeAt c k J → (A.den (O (off + k))).length = (turnCoords X letterCup ws J).length)
    (hcap2 : ∀ k q, CutGraph.WordNodeAt c k (.cap q) → turnCoords X letterCup ws (.cap q) ≠ [] →
      (turnCoords X letterCup ws (.cap q)).length = (portWordAt ws q).length + (portWordAt ws q).length)
    (hoff : ∀ k J, CutGraph.WordNodeAt c k J → (∀ q, J ≠ .cap q) → A.den (O (off + k)) = AR.den (OR (off + k)))
    (hcapH : ∀ k q, CutGraph.WordNodeAt c k (.cap q) → A.den (O (off + k)) = AR.den (OR (off + k)) ∨
      ∃ m, (A.den (O (off + k))).length = m + m ∧
      (AR.den (OR (off + k))).length = m + m ∧ (A.den (O (off + k))).drop m = (AR.den (OR (off + k))).drop m ∧
      TurnDiag m (RA.posOf (A.den (O (off + k)))))
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y
      (oracleTurns hr AR OR c off) σ) :
    oracleTurns hr A O c off = oracleTurns hr AR OR c off := by
  have hfitR : OracleFits (turnCoords X letterCup ws) AR OR (fun _ _ => True) c off :=
    oracleFits_of_wordLengths X ws letterCup c off fun k J hJ => by
      by_cases hJc : ∃ q, J = .cap q
      · obtain ⟨q, rfl⟩ := hJc
        rcases hcapH k q hJ with he | ⟨m, h1, h2, -⟩
        · rw [← he]
          exact hlenA k _ hJ
        · rw [h2, ← h1]
          exact hlenA k _ hJ
      · rw [← hoff k J hJ fun q h => hJc ⟨q, h⟩]
        exact hlenA k J hJ
  refine oracleTurns_selTurns_congr hr c off fun k J hJ => ?_
  by_cases hJc : ∃ q, J = .cap q
  · obtain ⟨q, rfl⟩ := hJc
    rcases hcapH k q hJ with he | ⟨m, h1, h2, hd, hdW⟩
    · rw [he]
    have hlA := hlenA k _ hJ
    by_cases hne : turnCoords X letterCup ws (.cap q) = []
    · rw [hne, List.length_nil] at hlA
      have hm : m = 0 := by omega
      subst hm
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
    · obtain ⟨tw, htw, hdiag⟩ := capDiag_of_compat T hreaders code act inProgram outP X ws letterCup couponOutL carries
        tabC tabF hr AR OR (fun _ _ => True) ρ c y σ off hfitR hc k q hJ hne
      have hl2 := hcap2 k q hJ hne
      have hmn : m = (portWordAt ws q).length := by omega
      subst hmn
      have hdR := turnDiag_posOf_of_readsSel hr htw (by simp [length_dualWord]) hdiag
      exact selTurns_eq_of_capHalves hr h1 h2 hd hdW hdR
  · rw [hoff k J hJ fun q h => hJc ⟨q, h⟩]

end Assembly

end SymPlGH.Record.Direct
