module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowInputs
public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLinks

/-!
# The inputs of the root inside the gate of the carried positions (Section 14.10, Lemma 14.46;
Lemma 14.37)

Inside the gate of the carried positions (`ZStarCL`: some turn tuple is compatible with the text tuple), when every
compatible turn tuple is a given tuple `F`, that tuple is compatible (`compat_of_zstar`). A compatible reading of a
whole expression reading no input carries into every transport node the given input words, when they have the
letters of the sources and the positions at the letters of the expression there (`flowInputsL_root_of_compat`, by
`flowInputsL_root` at `flowHypsL_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- **Inside the gate of the carried positions the unique compatible turn tuple is compatible**: some turn tuple of
the length of the turn coordinates is compatible with the text tuple, and every such tuple is `F`. -/
theorem compat_of_zstar (F : List (Fin d)) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))
    (hZ : T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y)
    (huniq : ∀ t : List (Fin d), t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] → t = F) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y F [] := by
  obtain ⟨t, hl, hc⟩ := hZ
  rwa [huniq t hl hc] at hc

/-- **Inside the gate the turn tuple of the oracle is compatible** when it is the flow `F` of the turn slots and every
compatible turn tuple is that flow (the uniqueness of the compatible turn tuple at chains). -/
theorem compat_turns_of_zstar (F t₀ : List (Fin d)) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))
    (hO : t₀ = F) (hZ : T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y)
    (heq : ∀ t : List (Fin d), t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] → F = t) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t₀ [] :=
  hO ▸ compat_of_zstar F ρ c y hZ fun t hl hc => (heq t hl hc).symm

variable {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **A compatible reading of a whole expression reading no input carries the given inputs into its transports**
(Lemma 14.46): `flowInputsL_root` at the hypotheses of a compatible reading (`flowHypsL_self`). -/
theorem flowInputsL_root_of_compat (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c) (ρ : H)
    (y t : List (Fin d)) (hin : inLen ws c = 0) (hR : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [])
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom c 0 0 → l = trLabel →
      TSel.letters (inp u) = (portWordAt ws s).map X.letterOf ∧
        ∀ k < (portWordAt ws s).length, ((o, k), (inp u).pos k) ∈
          letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t 0 [] :=
  flowInputsL_root couponLettersL trLabel inp c htyp hV hP hC ρ y t hR.1 ht
    (LiftedLetters.flowHypsL_self ρ c hin hR ht hc) hI

/-- **A marginal vanishes off a gate implied by every nonzero agreeing term**: when every agreeing index with a
nonzero term gives the gate `G` and the gate fails, the sum of the agreeing terms is zero (the vanishing of the record
off the carried positions, `offZ`). -/
theorem sum_ite_eq_zero_of_gate {ι K : Type} [Fintype ι] [AddCommMonoid K] (agree : ι → Prop) [DecidablePred agree]
    (rec : ι → K) {G : Prop} (hG : ¬ G) (hcompat : ∀ ℓ, agree ℓ → rec ℓ ≠ 0 → G) :
    (∑ ℓ, if agree ℓ then rec ℓ else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  by_cases ha : agree ℓ
  · rw [if_pos ha]
    by_contra hne
    exact hG (hcompat ℓ ha hne)
  · rw [if_neg ha]

end SymPlGH.Paper.Section14Record
