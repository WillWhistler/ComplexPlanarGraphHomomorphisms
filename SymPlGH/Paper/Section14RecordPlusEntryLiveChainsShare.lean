module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare

/-!
# Compatible turn tuples along chains with share steps (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a reading whose leaves have their facts, a letter has at most one position, and the letters carrying one turn
coordinate all carry its turn slot. So the position moves along every chain with share steps (`chain_valS`), and the
turn tuple of such a reading is the turn tuple of a family of chains with share steps of the turn coordinates
(`eq_flowTurnsS_of_lettersOK`). For a closed compressed expression typed by letters, whose tables have their values,
pass the letters they continue and carry their turn slots, and whose caps read their slots, every turn tuple compatible
at a right lift with a text tuple in range is the turn tuple of the chains (`eq_flowTurnsS_of_compatible`), so at most
one turn tuple is compatible (`anchoredCL_of_chainsS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ChainValuesS

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool}

/-- **The position moves along a chain with share steps**, at a reading whose leaves have their facts. -/
theorem chain_valS (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d))
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t []) :
    ∀ (steps : List (Option FlowStep × Bool)) (x x' : ℕ × ℕ) (v : ℕ),
      LetterChainS sm X ws letterCup passes tabTurns c x steps x' →
      (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] →
      (x', chainTransportS T code act inProgram outP X ws ρ c y steps v) ∈
        letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []
  | [], x, x', v, hc, hv => by
      have e : x = x' := hc
      subst e
      exact hv
  | (some st, true) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have hz := chain_val ρ c y t h hS [(st, true)] x z v ⟨z, hs, rfl⟩ hv
      exact chain_valS ρ c y t h hS rest z x' _ hr hz
  | (some st, false) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have hz := chain_val ρ c y t h hS [(st, false)] x z v ⟨z, hs, rfl⟩ hv
      exact chain_valS ρ c y t h hS rest z x' _ hr hz
  | (none, b) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, ⟨k, hxk, hzk, -, -⟩, hr⟩ := hc
      have h1 := turn_mem ρ c 0 0 0 y t [] h x k hxk
      have h2 := turn_mem ρ c 0 0 0 y t [] h z k hzk
      have e := letterVal_unique ρ c 0 0 0 y t [] h x v _ hv h1
      have hz : (z, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] := by
        rw [e]
        exact h2
      exact chain_valS ρ c y t h hS rest z x' _ hr hz

/-- **Every turn tuple whose reading has the facts of its leaves is the flow of chains with share steps.** -/
theorem eq_flowTurnsS_of_lettersOK (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch) (y t : List (Fin d))
    (ht : t.length = nTurns X ws letterCup c)
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t []) :
    flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsS]
    · exact a.elim0
  simp only [flowTurnsS, hd, ↓reduceDIte]
  refine List.ext_get (by rw [List.length_map, List.length_range, ht]) fun k h₁ h₂ => Fin.ext ?_
  have hk : k < nTurns X ws letterCup c := by simpa using h₁
  obtain ⟨x₀, x₁, h0, hc, h1⟩ := hCh k hk
  have hv0 := var_mem ρ c 0 0 0 y t [] h x₀ (Ch k).1 h0
  have hv1 := chain_valS ρ c y t h hS (Ch k).2 x₀ x₁ _ hc hv0
  have hv2 := turn_mem ρ c 0 0 0 y t [] h x₁ k h1
  have e := letterVal_unique ρ c 0 0 0 y t [] h x₁ _ _ hv1 hv2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [e]
  have hv : slotVal t k = (t[k]).val := by simp [slotVal, List.getElem?_eq_getElem h₂]
  rw [hv]
  exact Nat.mod_eq_of_lt (t[k]).isLt

end ChainValuesS

section AnchoredS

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

/-- **Every compatible turn tuple is the turn tuple of the chains with share steps**: at a text tuple in range and a
turn tuple of the right length compatible with it at the right lift `ρ`, the turn tuple is `flowTurnsS Ch y`. -/
theorem eq_flowTurnsS_of_compatible (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch) (y t : List (Fin d)) (hy : ReadsRange c y)
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  have ht' : t.length = nTurns X ws letterCup c := ht
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsS]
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
  exact eq_flowTurnsS_of_lettersOK ρ c Ch hCh y t ht' hL hS

/-- **The turn slots are anchored along chains with share steps** (Lemma 14.46): as
`anchoredCL_of_chains`, with a family of chains with share steps of the turn coordinates. -/
theorem anchoredCL_of_chainsS (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF (fun _ _ _ => []) ρ c := by
  intro y t t' ht ht' hy hc hc' _
  rw [← eq_flowTurnsS_of_compatible couponLettersL c htyp hV hP hC hin ρ Ch hCh y t hy ht hc,
    ← eq_flowTurnsS_of_compatible couponLettersL c htyp hV hP hC hin ρ Ch hCh y t' hy ht' hc']

end AnchoredS

end SymPlGH.Paper.Section14Record
