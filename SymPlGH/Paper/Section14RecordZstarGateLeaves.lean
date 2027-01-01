module

public import SymPlGH.Paper.Section14RecordZstarGateSound

/-!
# The hypotheses of the tests of the leaves at a reached turn tuple (Section 14.10, Lemma 14.47;
Lemma 14.37)

At a turn tuple read by a labelling of the expansion consistent at a right lift (a reached turn tuple), the read cups
and the read caps read slots of their letters (`readsSel_of_agrees` at their reader layers), so the hypotheses of the
tests of the leaves (`LeafHypsC`) hold once they hold at the tables (`leafHypsC_of_agrees`): the descent of the
labelling to the arms of the composites and tensor products, the first arm of a tensor product at the left lift of the
output of the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {inProgram outP : CExpr R₀.signature → H}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y t : List (Fin d)}

/-- **The hypotheses of the tests of the leaves hold at a reached turn tuple** when they hold at its tables: at a
labelling of the expansion consistent at the right lift `ρ` whose turn slots are the turn tuple at the coordinates of
the expression, its read cups and read caps read slots of their letters. -/
theorem leafHypsC_of_agrees (Q : ℕ × (ℕ × Bool) × (ℕ × Bool) → Prop) (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htab : ∀ (l : ℕ) (s t' : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      Q (l, s, t') → CExpr.expandVars X ws (.table l s t') = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (tb o : ℕ), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) →
      LeafHypsC T sm code act inProgram outP X ws letterCup passes tabTurns tabC c₀ ρ₀ y t (.table l s t') ρ tb o) :
    ∀ (S : CExpr R₀.signature), (∀ x ∈ CExpr.tableNodesT S, Q x) → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws S = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (tb o : ℕ),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) S)
        ((t.drop tb).take (nTurns X ws letterCup S)) →
      LeafHypsC T sm code act inProgram outP X ws letterCup passes tabTurns tabC c₀ ρ₀ y t S ρ tb o
  | .occ _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .table l s t', hQ, E, ps, hE, ρ, ℓ, tb, o, hc, hw => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE'
      obtain ⟨e, he, rfl, rfl⟩ := hE'
      have hw' := hw
      simp only [wordCoords, turnCoords, he] at hw'
      exact htab l s t' (hQ _ (by simp [CExpr.tableNodesT])) hE ρ ℓ tb o hc hw'
  | .cup q, _, E, ps, hE, ρ, ℓ, tb, o, hc, hw => by
      simp only [CExpr.expandVars, hcupX, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact ⟨_, readsSel_of_agrees code hr _ ℓ.2.2 _ (agrees_readCupG code hr _ ℓ _ hw)⟩
  | .cap q, _, E, ps, hE, ρ, ℓ, tb, o, hc, hw => by
      intro h0
      by_cases hrw : railWord rail (portWordAt ws q) = true
      · exact absurd (by rw [turnCoords_cap_of (letterCup := letterCup) (hcapX _),
          SymPlGH.Record.Direct.wordCapAt_of_railWord hrw, readSlots_wordCap_of hcapS]) h0
      have hcap := cap_eq_readCap_of hcapX (by simpa using hrw)
      simp only [CExpr.expandVars, hcap, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have hq : wordCoords ws X (turnCoords X letterCup ws) (.cap q) =
          (readsSlots ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)).map (· + 1) := by
        show turnCoords X letterCup ws (.cap q) = _
        rw [turnCoords_cap_of (letterCup := letterCup) hcap, readSlots_readCap_of hcapS]
      rw [hq] at hw
      exact ⟨_, readsSel_of_agrees code hr _ ℓ.2.1 _ (agrees_readCapG code hr _ ℓ _ hw)⟩
  | .comp f g, hQ, E, ps, hE, ρ, ℓ, tb, o, hc, hw => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs] at hE
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have hnt := nTurns_comp X ws letterCup f g
        have e1 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
            (wordCoords ws X (turnCoords X letterCup ws) f).length = (t.drop tb).take (nTurns X ws letterCup f) := by
          rw [hnt, take_loc]
        have e2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
            (wordCoords ws X (turnCoords X letterCup ws) f).length =
            (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
          rw [hnt, drop_loc]
        rw [e1] at hwf
        rw [e2] at hwg
        exact ⟨leafHypsC_of_agrees Q hcupX hcapX hcapS houtP htab f (fun x hx => hQ x (by simp [CExpr.tableNodesT, hx])) hf ρ ℓ.2.1 tb o hc.1 hwf,
          leafHypsC_of_agrees Q hcupX hcapX hcapS houtP htab g (fun x hx => hQ x (by simp [CExpr.tableNodesT, hx])) hg ρ ℓ.2.2 _ _ hc.2.1 hwg⟩
      · exact absurd hE (by simp)
  | .tensor f g, hQ, E, ps, hE, ρ, ℓ, tb, o, hc, hw => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have hnt := nTurns_tensor X ws letterCup f g
        have e1 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
            (wordCoords ws X (turnCoords X letterCup ws) f).length = (t.drop tb).take (nTurns X ws letterCup f) := by
          rw [hnt, take_loc]
        have e2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
            (wordCoords ws X (turnCoords X letterCup ws) f).length =
            (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
          rw [hnt, drop_loc]
        rw [e1] at hwf
        rw [e2] at hwg
        have hl : permLift (outP g) ρ = leftLift T.σ v' ρ := by rw [houtP g hg, permLift_wordPerm]
        refine ⟨?_, leafHypsC_of_agrees Q hcupX hcapX hcapS houtP htab g (fun x hx => hQ x (by simp [CExpr.tableNodesT, hx])) hg ρ ℓ.2.2 _ _ hc.2.1 hwg⟩
        rw [hl]
        exact leafHypsC_of_agrees Q hcupX hcapX hcapS houtP htab f (fun x hx => hQ x (by simp [CExpr.tableNodesT, hx])) hf _ ℓ.2.1 tb o hc.1 hwf
      · exact absurd hE (by simp)

end SymPlGH.Paper.Section14Record
