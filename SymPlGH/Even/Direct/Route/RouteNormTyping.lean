module

public import SymPlGH.Even.Direct.SplitTyping
public import SymPlGH.Even.Direct.DenLetterValues

/-!
# The typing of the turn table split by the kinds of the word nodes

Lemma 14.37 (decision of the split at the letter midpoint), read at the typed datum
of Section 13 and Lemma 14.37.

A strip value split at its letter midpoint keeps its references in order, so a typed strip value along one path stays
typed (`typedSelM_stripNorm`). With the read cups and read caps (`typedSelM_cupNorm`, `typedSelM_capNorm`), a typed
value split by any kind stays typed when it is a term along one path, its references are two halves with one number of
letters at a read cap, and the lifts run along the letters of the split value at a read cup or read cap
(`typedSelM_normAt`). Hence a typed table split by a list of kinds is typed at the same lifts
(`typedRefsL_normTurns`); at the lifts of the turn coordinates of an expression, split by the kinds of its word nodes,
the conditions are read at the word nodes, the halves from a midpoint on a reference boundary and the lifts from the
running lifts of the left lift of the output (`typedRefsL_normTurns_slotLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The split of a strip value -/

section Strip

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type}

/-- A concatenation of references is a term along one path. -/
theorem pathTerm_refsCat (rs : List (ℕ × G × Bool)) : PathTerm (refsCat (R := R₀) rs) := by
  unfold refsCat
  refine CutGraph.pathTerm_catAll _ fun x hx => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  trivial

/-- **A strip value along one path split at its letter midpoint is a term along one path.** -/
alias pathTerm_stripNorm := SymPlGH.Record.Direct.stripNorm_pathTerm

end Strip

/-! ## The word nodes of a split kind -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]

/-- A condition at every word node gives every condition it implies at the word nodes. -/
theorem wordNodesFit_mono_wordNode (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
    (ws : WordProgram) {Qa Qb : H → CExpr R₀.signature → ℕ → Prop}
    (h : ∀ ρ J off, IsWordNode J → Qa ρ J off → Qb ρ J off) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Qa ρ c off → WordNodesFit T X ws Qb ρ c off
  | ρ, .comp f g, off, hc =>
      ⟨wordNodesFit_mono_wordNode T X ws h ρ f off hc.1, wordNodesFit_mono_wordNode T X ws h ρ g _ hc.2⟩
  | ρ, .tensor f g, off, hc =>
      ⟨wordNodesFit_mono_wordNode T X ws h _ f off hc.1, wordNodesFit_mono_wordNode T X ws h ρ g _ hc.2⟩
  | ρ, .table _ _ _, off, hc => h ρ _ off trivial hc
  | ρ, .identity _, off, hc => h ρ _ off trivial hc
  | ρ, .cup _, off, hc => h ρ _ off trivial hc
  | ρ, .cap _, off, hc => h ρ _ off trivial hc
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

/-- **A word node of kind `1` or `2` is a read cup or a read cap.** -/
theorem exists_cup_cap_of_wordKinds (stripL : ℕ → Bool) (trLabel : ℕ) :
    ∀ J : CExpr R₀.signature, IsWordNode J →
      (wordKinds stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds stripL trLabel J).getD 0 0 = 2 →
        ∃ q, J = .cup q ∨ J = .cap q
  | .cup q, _, _ => ⟨q, Or.inl rfl⟩
  | .cap q, _, _ => ⟨q, Or.inr rfl⟩
  | .table l _ _, _, h => by
      by_cases hl : (stripL l && l != trLabel) = true
      · simp [wordKinds, hl] at h
      · simp [wordKinds, hl] at h
  | .identity _, _, h => by simp [wordKinds] at h
  | .comp _ _, hw, _ => False.elim hw
  | .tensor _ _, hw, _ => False.elim hw
  | .occ _, hw, _ => False.elim hw
  | .read _, hw, _ => False.elim hw
  | .select _, hw, _ => False.elim hw

end Nodes

/-! ## Typed split values -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (Q : DecoProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A typed strip value along one path split at its letter midpoint is typed** at the same lifts: the split keeps
the references in order. -/
theorem typedSelM_stripNorm {σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (hp : PathTerm σ) {ls : List H}
    (hty : TypedSelM hτ pv lo Q st σ ls) : TypedSelM hτ pv lo Q st (stripNorm Q.len σ) ls := by
  rw [typedSelM_iff_refsTypedAt hτ pv lo Q st _ ls (pathTerm_stripNorm Q.len hp), refs_stripNorm]
  exact (typedSelM_iff_refsTypedAt hτ pv lo Q st σ ls hp).mp hty

/-- **A typed value split by a kind is typed** (Lemma 14.37 at the typed datum): a value of kind `0` is
kept; a value of another kind is split along one path; at a read cap its references are two halves with one number of
letters, and at a read cup or read cap the lifts run along the letters of the split value. -/
theorem typedSelM_normAt (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (k : ℕ)
    {σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls : List H} (hp : k ≠ 0 → PathTerm σ)
    (hal : k = 2 → ∃ xs ys : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool), σ.refs = xs ++ ys ∧
      (xs.map fun r => Q.len r.1).sum = (ys.map fun r => Q.len r.1).sum)
    (hrun : k = 1 ∨ k = 2 → RunsAlong T ls (decoSelLetters lo Q (normAt Q.len k σ)))
    (hty : TypedSelM hτ pv lo Q st σ ls) : TypedSelM hτ pv lo Q st (normAt Q.len k σ) ls := by
  by_cases h1 : k = 1
  · subst h1
    have h := hrun (Or.inl rfl)
    rw [normAt_cup] at h ⊢
    exact typedSelM_cupNorm hτ pv lo Q st hmate (hp one_ne_zero) hty h
  by_cases h2 : k = 2
  · subst h2
    have h := hrun (Or.inr rfl)
    rw [normAt_cap] at h ⊢
    obtain ⟨xs, ys, he, hs⟩ := hal rfl
    exact typedSelM_capNorm hτ pv lo Q st hmate (hp two_ne_zero) he hs hty h
  by_cases h3 : k = 3
  · subst h3
    rw [normAt_strip]
    exact typedSelM_stripNorm hτ pv lo Q st (hp (by decide)) hty
  · have e : normAt Q.len k σ = σ := by
      unfold normAt
      simp only [h1, h2, h3, ↓reduceIte]
    rw [e]
    exact hty

/-- **A typed table split by a list of kinds is typed at the same lifts** (Lemma 14.37): at every word node of the
expression the listed value is a term along one path when its kind is not `0`, its references are two halves with one
number of letters when its kind is `2`, and the lifts at its key run along the letters of the split value when its
kind is `1` or `2`. -/
theorem typedRefsL_normTurns (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (kinds : List ℕ)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature)
    (h : TypedRefsL T lo st (fun g => (pv g).right) Q turns lifts c)
    (hsplit : ∀ off < nWord c, ∀ σ, turns.lookup off = some σ →
      (kinds.getD off 0 ≠ 0 → PathTerm σ) ∧
      (kinds.getD off 0 = 2 → ∃ xs ys : List (ℕ × ℕ × Bool), σ.refs = xs ++ ys ∧
        (xs.map fun r => Q.len r.1).sum = (ys.map fun r => Q.len r.1).sum) ∧
      (kinds.getD off 0 = 1 ∨ kinds.getD off 0 = 2 →
        RunsAlong T (lifts.getD off []) (decoSelLetters lo Q (normAt Q.len (kinds.getD off 0) σ)))) :
    TypedRefsL T lo st (fun g => (pv g).right) Q (normTurns Q.len kinds turns) lifts c := by
  intro off hoff σ' hσ'
  rw [lookup_normTurns] at hσ'
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hσ'
  obtain ⟨hp, hal, hrun⟩ := hsplit off hoff σ hσ
  have hty := (typedSelLM_iff_typedSelM hτ pv lo Q st _ _).mp
    ((typedSelL_iff_typedSelLM hτ st pv Q σ _).mp (h off hoff σ hσ))
  refine (typedSelL_iff_typedSelLM hτ st pv Q _ _).mpr ((typedSelLM_iff_typedSelM hτ pv lo Q st _ _).mpr ?_)
  rw [← normAt_map]
  refine typedSelM_normAt hτ pv lo Q st hmate _ (fun hk => CutGraph.pathTerm_map pv σ (hp hk)) (fun hk => ?_)
    (fun hk => ?_) hty
  · obtain ⟨xs, ys, he, hs⟩ := hal hk
    refine ⟨xs.map fun r => (r.1, pv r.2.1, r.2.2), ys.map fun r => (r.1, pv r.2.1, r.2.2), ?_, ?_⟩
    · rw [refs_map_members, he, List.map_append]
    · simpa only [List.map_map, Function.comp_def] using hs
  · rw [normAt_map, decoSelLetters_map]
    exact hrun hk

/-- **The turn table split by the kinds of the word nodes is typed at the lifts of the turn coordinates**
(Section 13 and Lemma 14.37): when the table is typed there, at every word node of a split
kind its value is a term along one path, at a read cup or read cap with its midpoint on a reference boundary, and at
a read cup or read cap the lifts of the turn coordinates run along the letters of the split value from the left lift
of the output. -/
theorem typedRefsL_normTurns_slotLifts (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (wp : CExpr R₀.signature → List ℕ) (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (stripL : ℕ → Bool) (trLabel : ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (c : CExpr R₀.signature)
    (h : TypedRefsL T X.letterOf st (fun g => (pv g).right) Q turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c)
    (hsplit : WordNodesFit T X ws (fun _ J off =>
      ((wordKinds stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((turns.lookup off).getD (.lit []))) ∧
      ((wordKinds stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds stripL trLabel J).getD 0 0 = 2 →
        2 * ((((turns.lookup off).getD (.lit [])).refs.take (midRefs Q.len ((turns.lookup off).getD (.lit [])))).map
          fun r => Q.len r.1).sum = (((turns.lookup off).getD (.lit [])).refs.map fun r => Q.len r.1).sum)) 1 c 0)
    (hlifts : WordNodesFit T X ws (fun ρ J off => ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts T X ws wp ρ J).take
          (decoSelLetters X.letterOf Q (normAt Q.len ((wordKinds stripL trLabel c).getD off 0)
            ((turns.lookup off).getD (.lit [])))).length =
        runLifts (leftLift T.σ (outLettersC X ws J) ρ)
          ((decoSelLetters X.letterOf Q (normAt Q.len ((wordKinds stripL trLabel c).getD off 0)
            ((turns.lookup off).getD (.lit [])))).map T.σ)) 1 c 0) :
    TypedRefsL T X.letterOf st (fun g => (pv g).right) Q (normTurns Q.len (wordKinds stripL trLabel c) turns)
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c := by
  have hkind := wordNodesFit_kinds_self stripL trLabel T X ws 1 c
  have key : WordNodesFit T X ws (fun ρ J o => ∀ σ, turns.lookup o = some σ →
      ((wordKinds stripL trLabel c).getD o 0 ≠ 0 → PathTerm σ) ∧
      ((wordKinds stripL trLabel c).getD o 0 = 2 → ∃ xs ys : List (ℕ × ℕ × Bool), σ.refs = xs ++ ys ∧
        (xs.map fun r => Q.len r.1).sum = (ys.map fun r => Q.len r.1).sum) ∧
      ((wordKinds stripL trLabel c).getD o 0 = 1 ∨ (wordKinds stripL trLabel c).getD o 0 = 2 →
        RunsAlong T (nodeSlotLifts T X ws wp ρ J)
          (decoSelLetters X.letterOf Q (normAt Q.len ((wordKinds stripL trLabel c).getD o 0) σ)))) 1 c 0 := by
    refine wordNodesFit_mono_wordNode T X ws (fun ρ J o hw hJ => ?_) 1 c 0
      (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hsplit hlifts) hkind)
    obtain ⟨⟨hs, hl⟩, hk⟩ := hJ
    intro σ hσ
    rw [hσ, Option.getD_some] at hs hl
    rw [← hk] at hs
    refine ⟨hs.1, fun h2 => ?_, fun h12 => ?_⟩
    · have ha := hs.2 (Or.inr h2)
      have e : (σ.refs.map fun r => Q.len r.1).sum = ((σ.refs.take (midRefs Q.len σ)).map fun r => Q.len r.1).sum +
          ((σ.refs.drop (midRefs Q.len σ)).map fun r => Q.len r.1).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      exact ⟨σ.refs.take (midRefs Q.len σ), σ.refs.drop (midRefs Q.len σ), (List.take_append_drop _ _).symm,
        by omega⟩
    · obtain ⟨q, hq⟩ := exists_cup_cap_of_wordKinds stripL trLabel J hw (hk ▸ h12)
      exact runsAlong_of_runLifts T (hl q hq)
  intro off hoff
  have hQ := slotLifts_of_wordNodesFit (fun o ls => ∀ σ, turns.lookup o = some σ →
      ((wordKinds stripL trLabel c).getD o 0 ≠ 0 → PathTerm σ) ∧
      ((wordKinds stripL trLabel c).getD o 0 = 2 → ∃ xs ys : List (ℕ × ℕ × Bool), σ.refs = xs ++ ys ∧
        (xs.map fun r => Q.len r.1).sum = (ys.map fun r => Q.len r.1).sum) ∧
      ((wordKinds stripL trLabel c).getD o 0 = 1 ∨ (wordKinds stripL trLabel c).getD o 0 = 2 →
        RunsAlong T ls (decoSelLetters X.letterOf Q (normAt Q.len ((wordKinds stripL trLabel c).getD o 0) σ))))
    c 1 0 key
  exact typedRefsL_normTurns hτ pv X.letterOf Q st hmate (wordKinds stripL trLabel c) turns _ c h
    (fun o ho => by simpa only [Nat.zero_add] using hQ o ho) off hoff

end Typed

end SymPlGH.Record.Direct
