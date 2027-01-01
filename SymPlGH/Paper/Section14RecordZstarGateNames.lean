module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChainsShare

/-!
# The gate of the carried positions as a test of the names of the readers (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.47; Lemma 14.23)

The gate of the carried positions tests every reader of the text against the name of its run: each text variable `v`
is given a start, a text variable `(W v).1`, and a chain of letters with share steps `(W v).2` from the letter of the
reader of the start to the letter of the reader of `v` (`ReaderChainsOKS`); the gate asks that the slot of `v` is the
slot of the start moved along the chain (`ReadersNamedS`). The test reads polynomially many slots and one move per
variable, and no selected word.

At a reading whose leaves have their facts the positions move along every chain (`chain_valS`), so the gate holds
(`readersNamedS_of_lettersOK`); in particular it holds at every text tuple in range at which some turn tuple is
compatible (`readersNamedS_of_compatible`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Gate

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A family of chains of the readers from their starts**: for every text variable `v`, `(W v).2` is a chain of
letters with share steps from the letter of a reader of the start `(W v).1` to the letter of a reader of `v`. -/
def ReaderChainsOKS (c : CExpr R₀.signature) (W : ℕ → ℕ × List (Option FlowStep × Bool)) : Prop :=
  ∀ v, (∃ x, (x, v) ∈ varLetters c 0 0) → ∃ x₀ x₁, (x₀, (W v).1) ∈ varLetters c 0 0 ∧
    LetterChainS sm X ws letterCup passes tabTurns c x₀ (W v).2 x₁ ∧ (x₁, v) ∈ varLetters c 0 0

/-- **The gate of the carried positions: every reader carries the name of its run** (Lemma
14.46): at the right lift `ρ` and the text tuple `y`, the slot of every text variable `v` is the slot of its start
moved along its chain. -/
def ReadersNamedS (ρ : H) (c : CExpr R₀.signature) (W : ℕ → ℕ × List (Option FlowStep × Bool)) (y : List (Fin d)) :
    Prop :=
  ∀ v, (∃ x, (x, v) ∈ varLetters c 0 0) → slotVal y v = chainTransportS T code act inProgram outP X ws ρ c y (W v).2 (slotVal y (W v).1)

end Gate

section Bound

theorem varLetters_bound {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o → vb ≤ v ∧ v < vb + nVars c
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have hn : nVars (CExpr.comp f g) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
      rcases h with h | h
      · have := varLetters_bound f vb o x v h; omega
      · have := varLetters_bound g _ _ x v h; omega
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have hn : nVars (CExpr.tensor f g) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
      rcases h with h | h
      · have := varLetters_bound f vb o x v h; omega
      · have := varLetters_bound g _ _ x v h; omega
  | .read _, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [nVars, CExpr.varKinds]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, -, rfl⟩ := h
      simp [nVars, CExpr.varKinds]; omega
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h

end Bound

section Sound

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool}

/-- **At a reading whose leaves have their facts every reader carries the name of its run.** -/
theorem readersNamedS_of_lettersOK (ρ : H) (c : CExpr R₀.signature) (W : ℕ → ℕ × List (Option FlowStep × Bool))
    (hW : ReaderChainsOKS sm X ws letterCup passes tabTurns c W) (y t : List (Fin d))
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t []) :
    ReadersNamedS T code act inProgram outP X ws ρ c W y := by
  intro v hv
  obtain ⟨x₀, x₁, h0, hc, h1⟩ := hW v hv
  have hv0 := var_mem ρ c 0 0 0 y t [] h x₀ (W v).1 h0
  have hv1 := chain_valS ρ c y t h hS (W v).2 x₀ x₁ _ hc hv0
  have hv2 := var_mem ρ c 0 0 0 y t [] h x₁ v h1
  exact letterVal_unique ρ c 0 0 0 y t [] h x₁ _ _ hv2 hv1

/-- **At a compatible reading every reader carries the name of its run**: at a text tuple in range and a turn tuple
of the right length compatible with it at the right lift `ρ`, of a closed compressed expression typed by letters whose
tables have their values, pass the letters they continue and carry their turn slots, and whose caps read their slots,
the gate of the carried positions holds. -/
theorem readersNamedS_of_compatible (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (W : ℕ → ℕ × List (Option FlowStep × Bool))
    (hW : ReaderChainsOKS sm X ws letterCup passes tabTurns c W) (y t : List (Fin d)) (hy : ReadsRange c y)
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    ReadersNamedS T code act inProgram outP X ws ρ c W y := by
  have ht' : t.length = nTurns X ws letterCup c := ht
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    intro v ⟨x, hx⟩
    have hv : v < nVars c := by have := varLetters_bound c 0 0 x v hx; omega
    have hyl : y.length = nVars c := hy.1
    rcases y with _ | ⟨a, _⟩
    · simp only [List.length_nil] at hyl
      omega
    · exact a.elim0
  let occVal : ℕ → Fin d := fun i => y.getD i ⟨0, hd⟩
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, ← ht', List.take_length]
  have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t
      [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht']; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hc
  have hL := lettersOK_of_hyps (passes := passes) (tabTurns := tabTurns) couponLettersL y t c ρ 0 0 0 [] htyp hV hP hC hH
  have hS := selsOK_of_hyps couponLettersL y t c ρ 0 0 [] htyp hV hH
  exact readersNamedS_of_lettersOK ρ c W hW y t hL hS

end Sound

end SymPlGH.Paper.Section14Record
