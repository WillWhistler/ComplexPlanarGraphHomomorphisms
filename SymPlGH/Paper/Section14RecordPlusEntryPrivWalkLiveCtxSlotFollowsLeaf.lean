module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHsvRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesFlow

/-!
# The letter of a turn slot of a leaf of an island core and the walk of its letter (Section 14.10,
Lemma 14.47; Lemma 14.37)

The walk of the letter `k` of an island entry reaches the letter from a typed letter of its start along a chain
following the value of the chain found, and ends at a typed letter of the letter itself (`islWalk_follows_ends`). A
concatenation of references to nodes of one letter reads each node at its own lift (`slotLetter_selDataL_catAll_refs`).
The four lifts of a letter of the target of a leaf entry read its typed letter and the dual of it, so all four have the
sort of the typed letter of the target (`leafLiftsL_sort`). A typed letter of a target letter of a table is the typed
letter of the target at the lift of its word node (`leafEntry_table_tgt`). Appending nodes to the program keeps the
output letters and the right lifts of the word nodes of an expression whose ports stand below
(`outLettersC_append_below`, `wordLiftsC_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The walk keeps its end -/

section Follow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (slL dlL : ℕ → Bool)

/-- **The letter `k` of an island entry is reached from its start along a chain following the value of the chain
found, from a typed letter of the start to a typed letter of the letter** (Lemma 14.47): `islWalk_follows`
with the typed letter of the end. -/
theorem islWalk_follows_ends [RT.PrincipalReaders] (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      pass l s t j = true → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    (y : List (Fin d)) {o : ℕ} {J : CExpr R₀.signature} {k v : ℕ} {s : List (Option FlowStep × Bool)}
    (hJ : (o, J) ∈ leavesFrom c 0)
    (hk : ∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
      k < (portWordAt ws t).length ∧ pass l s' t k = true)
    (h : islWalk ws slL dlL c o J k = some (v, s)) :
    ∃ (x₀ : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters), (x₀, v) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x₀ s' (islLetter ws o J k) ∧
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a ∧
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 (islLetter ws o J k) a' ∧
      Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s')
        (listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s)) a a' := by
  obtain ⟨x₀, hv, hch⟩ := islWalk_sound X ws sm letterCup pass tabTurns slL dlL hJ hk h
  obtain ⟨s', hs', a, a', ha, ha', -, hf⟩ := pairChainS_steps hτ (sm := sm) (letterCup := letterCup)
    (tabTurns := tabTurns) (code := code) c htyp hσ hdualL hds hcross hshare y s x₀ _ hch
    (leafEntry_of_varLettersX T X ws c hv)
  exact ⟨x₀, s', a, a', hv, hs', ha, ha', hf⟩

end Follow

/-! ## The letters of a concatenation of references to nodes of one letter -/

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)
  (loT : Letter → Fin RT.letters)

/-- **The typed letter of the datum `n` of a concatenation of references to nodes of one letter** is the letter of the
node read, in the orientation of the reference, at the lift `n`. -/
theorem slotLetter_selDataL_catAll_refs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) :
    ∀ (rs : List (ℕ × ℕ × Bool)) (ls : List H) (n : ℕ) (hn : n < rs.length), (∀ r ∈ rs, P.len r.1 = 1) →
      ∀ (a : ℕ) (t : DecoLetter),
        (selDataL T lo tl hreaders₀ P (DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2)) ls)[n]? =
          some (.inl (a, t)) →
        loT t.1 = T.lo (ls.getD n 1) (lo ((decoWordAt P rs[n].1 rs[n].2.2).getD 0 portDflt).1)
  | [], _, n, hn, _, _, _, _ => absurd hn (by simp)
  | r :: rs, ls, n, hn, h1, a, t, h => by
      have hr : P.len r.1 = 1 := h1 r (List.mem_cons_self ..)
      have hl1 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P r.1 r.2.1 r.2.2 ls
      rw [hr] at hl1
      have hdl : (decoSelLetters lo P (DecoSel.ref r.1 r.2.1 r.2.2 : DecoSel R₀ ℕ)).length = 1 := by
        simp only [decoSelLetters, List.length_map, length_decoWordAt, hr]
      change (selDataL T lo tl hreaders₀ P (.ref r.1 r.2.1 r.2.2) ls ++
        selDataL T lo tl hreaders₀ P (DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2))
          (ls.drop (decoSelLetters lo P (DecoSel.ref r.1 r.2.1 r.2.2 : DecoSel R₀ ℕ)).length))[n]? = _ at h
      rw [hdl] at h
      cases n with
      | zero =>
          rw [List.getElem?_append_left (by omega)] at h
          obtain ⟨w₀, hw₀⟩ : ∃ w₀, decoWordAt P r.1 r.2.2 = [w₀] := by
            have := length_decoWordAt P r.1 r.2.2
            rw [hr] at this
            exact List.length_eq_one_iff.mp this
          have hf := map_fst_typedDecoPortWord (T := T) (lo := lo) (tl := tl) hmate hdual P r.1 r.2.2 (ls.headD 1)
          rw [hw₀] at hf
          simp only [List.map_cons, List.map_nil, typedWordAt_cons, typedWordAt_nil] at hf
          simp only [selDataL, List.getElem?_map] at h
          obtain ⟨t', ht', he⟩ := Option.map_eq_some_iff.mp h
          simp only [Sum.inl.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          have h2 := congrArg (fun l => l[0]?) hf
          simp only [List.getElem?_map, ht', Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h2
          show loT t'.1 = T.lo (ls.getD 0 1) (lo ((decoWordAt P r.1 r.2.2).getD 0 portDflt).1)
          rw [h2, hlo, hw₀]
          cases ls <;> rfl
      | succ n =>
          rw [List.getElem?_append_right (by omega), hl1, show n + 1 - 1 = n by omega] at h
          have ih := slotLetter_selDataL_catAll_refs hmate hdual hlo rs _ n (by simpa using hn)
            (fun r' hr' => h1 r' (List.mem_cons_of_mem _ hr')) a t h
          rw [ih]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem_cons_succ]
          rw [show 1 + n = n + 1 by omega]

end Letters

/-! ## The lifts of a leaf entry -/

section LeafLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)

/-- **The four lifts of a letter of the target of a leaf entry read letters of the sort of its typed letter**: at the
place `4 k + i` the lifts of a leaf on the target `Z` read the letter `k` of `Z` (at `i = 0, 3`) or its dual (at `i = 1,
2`) at a typed letter of the sort of the letter `k` of the typed target. -/
theorem leafLiftsL_sort
    (hdualL : ∀ (l : H) (y : Letter), T.lo (T.σ (lo y) * l) (lo (dualLetter y)) = RT.dual (T.lo l (lo y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) :
    ∀ (Z : Word) (m : H) (k i : ℕ), k < Z.length → i < 4 →
      ∃ b, (T.word (Z.map lo) m)[k]? = some b ∧
        RT.letterSort (T.lo ((leafLiftsL m (Z.map fun y => T.σ (lo y))).getD (4 * k + i) 1)
          (lo (if i = 1 ∨ i = 2 then dualLetter (Z.getD k (0, false)) else Z.getD k (0, false)))) =
        RT.letterSort b
  | [], _, k, _, hk, _ => absurd hk (by simp)
  | y :: Z, m, k, i, hk, hi => by
      simp only [List.map_cons, leafLiftsL, LiftedLetters.word]
      cases k with
      | zero =>
          refine ⟨T.lo m (lo y), rfl, ?_⟩
          simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
          interval_cases i <;> simp [hdualL, hds]
      | succ k =>
          obtain ⟨b, hb, hs⟩ := leafLiftsL_sort hdualL hds Z (T.σ (lo y) * m) k i (by simpa using hk) hi
          refine ⟨b, by simpa using hb, ?_⟩
          have e : 4 * (k + 1) + i = 4 + (4 * k + i) := by omega
          rw [e]
          simp only [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
            show 4 + (4 * k + i) = (4 * k + i) + 1 + 1 + 1 + 1 by omega] at hs ⊢
          exact hs

end LeafLifts

/-! ## The typed letter of a target letter of a table -/

section TableTgt

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The typed letter of the letter `k` of the target of a table** at a reading from the right lift `1` is the letter
`k` of the typed target at the left lift of the output of the table from the right lift of its word node. -/
theorem leafEntry_table_tgt {c : CExpr R₀.signature} {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0) {k : ℕ} {a : Fin RT.letters}
    (ha : LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 (o, (portWordAt ws s).length + k) a) :
    (T.word (outLettersC X ws (.table l s t))
      (permLift (outPC T X ws (.table l s t)) ((wordLiftsC (outPC T X ws) 1 c).getD u 1)))[k]? = some a := by
  have hm := mem_leafInfo_of_wordNodes (outP := outPC T X ws) 1 c 0 0 _ he
  simp only [Nat.sub_zero] at hm
  obtain ⟨e, he', k', hk'⟩ := ha
  have hoff := leafEntry_offset (RT := RT) (a := a) (outP := outPC T X ws) ws he' (hk'.imp And.left And.left)
  have heq := leafInfo_unique (outP := outPC T X ws) 1 c 0 e _ he' hm hoff.symm
  subst heq
  rcases hk' with ⟨hx, -⟩ | ⟨hx, ha⟩
  · obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hx
    have hm' := List.mem_of_getElem? hy
    simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at hm'
    obtain ⟨i, hi, rfl⟩ := hm'
    simp only [Prod.mk.injEq] at hyx
    omega
  · obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hlt, hye⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [runTgt, List.getElem_map, List.getElem_range] at hye
    subst hye
    simp only [Prod.mk.injEq] at hyx
    have : k' = k := by omega
    subst this
    exact ha

end TableTgt

/-! ## Appending nodes to the program -/

section Append

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws more : WordProgram)

/-- **Appending nodes to the program keeps the output letters** of an expression whose ports stand below. -/
theorem outLettersC_append_below :
    ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → outLettersC X (ws ++ more) c = outLettersC X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .cap _, _ => rfl
  | .table _ _ t, h => by
      simp only [outLettersC]
      rw [portWordAt_append ws more h.2]
  | .identity w, h => by
      simp only [outLettersC]
      rw [portWordAt_append ws more h]
  | .cup w, h => by
      simp only [outLettersC]
      rw [portWordAt_append ws more h]
  | .comp f g, h => by
      simp only [outLettersC]
      exact outLettersC_append_below g h.2
  | .tensor f g, h => by
      simp only [outLettersC]
      rw [outLettersC_append_below f h.1, outLettersC_append_below g h.2]

/-- **Appending nodes to the program keeps the right lifts of the word nodes** of an expression whose ports stand
below. -/
theorem wordLiftsC_append :
    ∀ (ρ : H) (c : CExpr R₀.signature), c.PortsBelow ws.length →
      wordLiftsC (outPC T X (ws ++ more)) ρ c = wordLiftsC (outPC T X ws) ρ c
  | ρ, .comp f g, h => by
      simp only [wordLiftsC]
      rw [wordLiftsC_append ρ f h.1, wordLiftsC_append ρ g h.2]
  | ρ, .tensor f g, h => by
      simp only [wordLiftsC]
      have ho : outPC T X (ws ++ more) g = outPC T X ws g := by
        unfold outPC
        rw [outLettersC_append_below X ws more g h.2]
      rw [ho, wordLiftsC_append _ f h.1, wordLiftsC_append ρ g h.2]
  | _, .table _ _ _, _ => rfl
  | _, .identity _, _ => rfl
  | _, .cup _, _ => rfl
  | _, .cap _, _ => rfl
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl

end Append

end SymPlGH.Paper.Section14Record
