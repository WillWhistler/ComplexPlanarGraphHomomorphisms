module

public import SymPlGH.Paper.Section14RecordZstarGateSound
public import SymPlGH.Paper.Section14RecordZstarGatePrivate

/-!
# The gate of the private expression names every reader from the start of its class (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The readers of the private expression are kept readers, at the sites `src[j] = some i`, and added readers, at the
sites `src[j] = none`. When every added reader is reached from a kept reader by a chain of letters whose move takes the
slot of the kept reader to the printed value `w[j]` (`hadd`), and no two kept readers are joined by a chain (`hone`),
the gate `ZsGateOK src w y` names every reader from one start per class of chains: there is a family `W` of chains from
kept readers (`ReaderChainsOKS`), the kept readers starting their own, along which every reader carries the name of its
class (`ReadersNamedS`), and two readers joined by a chain have one start (`exists_readerChains_of_zsGate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The gate names every reader from the start of its class**: at the private tuple `y` passing the gate
`ZsGateOK src w y`, every added reader is reached from a kept reader
by a chain moving the slot of the kept reader to the printed value, and no two distinct kept readers are joined by a
chain with share steps, some family of chains from kept readers names every reader, two readers joined by a chain
having one start. -/
theorem exists_readerChains_of_zsGate (ρ : H) (c : CExpr R₀.signature) (src : List (Option ℕ))
    (w y : List (Fin d)) (hgate : ZsGateOK src w y)
    (hadd : ∀ j, (∃ x, (x, j) ∈ varLetters c 0 0) → src[j]? = some none → ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
      src[j₀]? ≠ some none ∧ (x₀, j₀) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup passes tabTurns c x₀ s x₁ ∧ (x₁, j) ∈ varLetters c 0 0 ∧
      (w[j]?).map Fin.val = some (chainTransportS T code act inProgram outP X ws ρ c y s (slotVal y j₀)))
    (hone : ∀ (j₀ j₁ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)), src[j₀]? ≠ some none → src[j₁]? ≠ some none →
      (x₀, j₀) ∈ varLetters c 0 0 → (x₁, j₁) ∈ varLetters c 0 0 →
      LetterChainS sm X ws letterCup passes tabTurns c x₀ s x₁ → j₀ = j₁) :
    ∃ W : ℕ → ℕ × List (Option FlowStep × Bool),
      ReaderChainsOKS sm X ws letterCup passes tabTurns c W ∧ ReadersNamedS T code act inProgram outP X ws ρ c W y ∧
      (∀ x x' v v' p, (x, v) ∈ varLetters c 0 0 → (x', v') ∈ varLetters c 0 0 →
        LetterChainS sm X ws letterCup passes tabTurns c x p x' → (W v).1 = (W v').1) ∧
      ∀ v, (∃ x, (x, v) ∈ varLetters c 0 0) → src[(W v).1]? ≠ some none := by
  classical
  let W : ℕ → ℕ × List (Option FlowStep × Bool) := fun j =>
    if h : (∃ x, (x, j) ∈ varLetters c 0 0) ∧ src[j]? = some none then
      ((hadd j h.1 h.2).choose, (hadd j h.1 h.2).choose_spec.choose_spec.choose_spec.choose)
    else (j, [])
  have hWk : ∀ j, ¬ ((∃ x, (x, j) ∈ varLetters c 0 0) ∧ src[j]? = some none) → W j = (j, []) := fun j h => by simp only [W, dif_neg h]
  have hWa : ∀ j (h : (∃ x, (x, j) ∈ varLetters c 0 0) ∧ src[j]? = some none), ∃ x₀ x₁, src[(W j).1]? ≠ some none ∧
      ((x₀, (W j).1) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c x₀ (W j).2 x₁ ∧
        (x₁, j) ∈ varLetters c 0 0) ∧
      (w[j]?).map Fin.val = some (chainTransportS T code act inProgram outP X ws ρ c y (W j).2 (slotVal y (W j).1)) := by
    intro j h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hadd j h.1 h.2).choose_spec.choose_spec.choose_spec.choose_spec
    simp only [W, dif_pos h]
    exact ⟨_, _, h1, ⟨h2, h3, h4⟩, h5⟩
  -- every reader has a chain from its start, a kept reader
  have hch : ∀ v, (∃ x, (x, v) ∈ varLetters c 0 0) → src[(W v).1]? ≠ some none ∧ ∃ x₀ x₁, (x₀, (W v).1) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup passes tabTurns c x₀ (W v).2 x₁ ∧ (x₁, v) ∈ varLetters c 0 0 := by
    intro v hv
    by_cases h : (∃ x, (x, v) ∈ varLetters c 0 0) ∧ src[v]? = some none
    · obtain ⟨x₀, x₁, h1, h2, -⟩ := hWa v h
      exact ⟨h1, x₀, x₁, h2⟩
    · rw [hWk v h]
      obtain ⟨x, hx⟩ := hv
      exact ⟨fun h' => h ⟨⟨x, hx⟩, h'⟩, x, x, hx, rfl, hx⟩
  refine ⟨W, fun v hv => (hch v hv).2, fun v hv => ?_, fun x x' v v' p hx hx' hp => ?_, fun v hv => (hch v hv).1⟩
  · by_cases h : (∃ x, (x, v) ∈ varLetters c 0 0) ∧ src[v]? = some none
    · obtain ⟨-, -, -, -, h5⟩ := hWa v h
      have hy := hgate v h.2
      unfold slotVal
      rw [hy, h5]
      rfl
    · rw [hWk v h]
      rfl
  · obtain ⟨k₀, a₀, b₀, ha₀, hc₀, hb₀⟩ := hch v ⟨x, hx⟩
    obtain ⟨k₁, a₁, b₁, ha₁, hc₁, hb₁⟩ := hch v' ⟨x', hx'⟩
    have e₀ := varLetters_letter_eq c 0 0 _ _ v hb₀ hx
    have e₁ := varLetters_letter_eq c 0 0 _ _ v' hb₁ hx'
    subst e₀ e₁
    have hc := letterChainS_append sm X ws letterCup passes tabTurns c _ _ _ _ _ hc₀
      (letterChainS_append sm X ws letterCup passes tabTurns c _ _ _ _ _ hp
        (letterChainS_rev X ws sm letterCup tabTurns _ _ _ hc₁))
    exact hone _ _ _ _ _ k₀ k₁ ha₀ ha₁ hc

section Compat

variable {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

/-- **The gate of the private expression gives a compatible reading** (Lemmas 14.46 and
14.47; Lemma 14.37): for a closed compressed expression typed by letters, whose tables have their values and
pass their letters, whose occurrences are read at their outputs (none carries positions), blind to the summed letters,
whose free selections read at most one letter, with the hypotheses of the tests of its leaves, at a text tuple in range
passing the gate `ZsGateOK src w y` and a turn tuple of the right length whose slots are names of the letters
carrying them, when every added reader is reached from a kept reader by a chain moving its slot to the printed value,
no two kept readers are joined by a chain, and chains from a kept reader move positions alike, the turn tuple is
compatible with the text tuple at the lift `ρ`. -/
theorem compatible_of_zsGate (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcar : ∀ k, carries k = false) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hOR : CExpr.OccReadS carries c)
    (hSB : CExpr.SumBlindC X ws carries isStrip sm c) (hin : inLettersC X ws c = []) (ρ : H) (y t : List (Fin d))
    (hy : ReadsRange c y) (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hSel : ∀ o ls, (o, CExpr.select ls) ∈ freeSelects c 0 → ls.length ≤ 1)
    (hL : LeafHypsC T sm code act inProgram outP X ws letterCup passes tabTurns tabC c ρ y t c ρ 0 0)
    (hO : TurnsNamed T sm code act inProgram outP X ws letterCup passes tabTurns c ρ y t)
    (src : List (Option ℕ)) (w : List (Fin d)) (hgate : ZsGateOK src w y)
    (hadd : ∀ j, (∃ x, (x, j) ∈ varLetters c 0 0) → src[j]? = some none → ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
      src[j₀]? ≠ some none ∧ (x₀, j₀) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup passes tabTurns c x₀ s x₁ ∧ (x₁, j) ∈ varLetters c 0 0 ∧
      (w[j]?).map Fin.val = some (chainTransportS T code act inProgram outP X ws ρ c y s (slotVal y j₀)))
    (hone : ∀ (j₀ j₁ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)), src[j₀]? ≠ some none →
      src[j₁]? ≠ some none → (x₀, j₀) ∈ varLetters c 0 0 → (x₁, j₁) ∈ varLetters c 0 0 →
      LetterChainS sm X ws letterCup passes tabTurns c x₀ s x₁ → j₀ = j₁)
    (hpi : ∀ (j₀ : ℕ) (xs x : ℕ × ℕ) (p q : List (Option FlowStep × Bool)), src[j₀]? ≠ some none →
      (xs, j₀) ∈ varLetters c 0 0 → LetterChainS sm X ws letterCup passes tabTurns c xs p x →
      LetterChainS sm X ws letterCup passes tabTurns c xs q x →
      chainTransportS T code act inProgram outP X ws ρ c y p = chainTransportS T code act inProgram outP X ws ρ c y q) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] := by
  obtain ⟨W, hW, hg, hst, hkept⟩ := exists_readerChains_of_zsGate ρ c src w y hgate hadd hone
  exact compatible_of_readersNamed couponLettersL hcar c htyp hV hP hOR hSB hin ρ y t hy ht hSel hL hO W hW hg hst
    (fun v xs x p q hv hxs hp hq => hpi _ xs x p q (hkept v hv) hxs hp hq)

end Compat

end SymPlGH.Paper.Section14Record
