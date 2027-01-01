module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterSteps

/-!
# Chains of letters with their pairs (Section 14.10, Lemma 14.47; Lemma 14.37)

A chain of letters from `x` to `x'` (`LetterChainOK`) moves the position of the letter by its transport (`chainTransport`).
`PairChainOK x x' Φ` says that there is such a chain whose transport follows the bijection `Φ` of the global slots,
from a typed letter of `x` to a typed letter of `x'` (of the same number of slots). It is reflexive, symmetric with the
inverse bijection and transitive with the product (`PairChainOK.refl`, `.symm`, `.trans`): at the letter where two
chains meet, its typed letters have one sort (`leafEntry_sort`). A band and a crossing give it with their pairs
(`pairChainOK_band`, `pairChainOK_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-! ## Chains -/

theorem chainTransport_append (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ (s₁ s₂ : List (FlowStep × Bool)), chainTransport T code act inProgram outP X ws ρ c y (s₁ ++ s₂) =
      chainTransport T code act inProgram outP X ws ρ c y s₂ * chainTransport T code act inProgram outP X ws ρ c y s₁
  | [], s₂ => by simp [chainTransport]
  | (st, dir) :: s₁, s₂ => by
      simp only [List.cons_append, chainTransport, chainTransport_append ρ c y s₁ s₂, mul_assoc]

theorem letterChainOK_append (c : CExpr R₀.signature) :
    ∀ (s₁ s₂ : List (FlowStep × Bool)) (x y z : ℕ × ℕ), LetterChainOK ws passes c x s₁ y →
      LetterChainOK ws passes c y s₂ z →
      LetterChainOK ws passes c x (s₁ ++ s₂) z
  | [], s₂, x, y, z, h, h' => by
      have e : x = y := h
      subst e
      exact h'
  | (st, true) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainOK_append c s₁ s₂ w y z hr h'⟩
  | (st, false) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainOK_append c s₁ s₂ w y z hr h'⟩

/-- A chain traversed the other way. -/
def revSteps (s : List (FlowStep × Bool)) : List (FlowStep × Bool) := (s.map fun st => (st.1, !st.2)).reverse

theorem letterChainOK_rev (c : CExpr R₀.signature) :
    ∀ (s : List (FlowStep × Bool)) (x y : ℕ × ℕ), LetterChainOK ws passes c x s y →
      LetterChainOK ws passes c y (revSteps s) x
  | [], x, y, h => by
      have e : x = y := h
      subst e
      rfl
  | (st, true) :: s, x, y, h => by
      obtain ⟨w, hw, hr⟩ := h
      have := letterChainOK_rev c s w y hr
      simp only [revSteps, List.map_cons, List.reverse_cons, Bool.not_true] at this ⊢
      exact letterChainOK_append passes c _ _ y w x this ⟨x, hw, rfl⟩
  | (st, false) :: s, x, y, h => by
      obtain ⟨w, hw, hr⟩ := h
      have := letterChainOK_rev c s w y hr
      simp only [revSteps, List.map_cons, List.reverse_cons, Bool.not_false] at this ⊢
      exact letterChainOK_append passes c _ _ y w x this ⟨x, hw, rfl⟩

theorem chainTransport_rev (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ s : List (FlowStep × Bool), chainTransport T code act inProgram outP X ws ρ c y (revSteps s) =
      (chainTransport T code act inProgram outP X ws ρ c y s)⁻¹
  | [] => by simp [revSteps, chainTransport]
  | (st, dir) :: s => by
      have h := chainTransport_rev ρ c y s
      simp only [revSteps, List.map_cons, List.reverse_cons] at h ⊢
      rw [chainTransport_append, h]
      simp only [chainTransport, one_mul, mul_inv_rev]
      congr 1
      cases dir <;> simp [stepPerm]

/-! ## Chains with their pairs -/

variable (T inProgram outP X ws) in
/-- **A chain of letters from `x` to `x'` whose transport follows `Φ`**, from a typed letter of `x` to a typed letter
of `x'` of as many slots. -/
def PairChainOK (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (x x' : ℕ × ℕ)
    (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))) : Prop :=
  ∃ s : List (FlowStep × Bool), LetterChainOK ws passes c x s x' ∧ ∃ a a',
    LeafEntry T inProgram outP X ws ρ c 0 x a ∧ LeafEntry T inProgram outP X ws ρ c 0 x' a' ∧
    RT.slots (RT.letterSort a) = RT.slots (RT.letterSort a') ∧
    Follows (chainTransport T code act inProgram outP X ws ρ c y s) Φ a a'

theorem PairChainOK.refl (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) {x : ℕ × ℕ} {a : Fin RT.letters}
    (ha : LeafEntry T inProgram outP X ws ρ c 0 x a) : PairChainOK T code act inProgram outP X ws passes ρ c y x x 1 :=
  ⟨[], rfl, a, a, ha, ha, rfl, Follows.one a⟩

theorem PairChainOK.symm {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)} {x x' : ℕ × ℕ}
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} (h : PairChainOK T code act inProgram outP X ws passes ρ c y x x' Φ) :
    PairChainOK T code act inProgram outP X ws passes ρ c y x' x Φ⁻¹ := by
  obtain ⟨s, hs, a, a', ha, ha', hsl, hf⟩ := h
  refine ⟨revSteps s, letterChainOK_rev passes c s x x' hs, a', a, ha', ha, hsl.symm, ?_⟩
  rw [chainTransport_rev]
  exact hf.inv hsl

theorem PairChainOK.trans (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)}
    {x x' x'' : ℕ × ℕ} {Φ Ψ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : PairChainOK T code act inProgram outP X ws passes ρ c y x x' Φ)
    (h' : PairChainOK T code act inProgram outP X ws passes ρ c y x' x'' Ψ) :
    PairChainOK T code act inProgram outP X ws passes ρ c y x x'' (Ψ * Φ) := by
  obtain ⟨s, hs, a, b, ha, hb, hsl, hf⟩ := h
  obtain ⟨s', hs', b', a', hb', ha', hsl', hf'⟩ := h'
  have hbb := leafEntry_sort hin hout hσ hdualL hds ρ c 0 hb hb'
  refine ⟨s ++ s', letterChainOK_append passes c s s' x x' x'' hs hs', a, a', ha, ha', ?_, ?_⟩
  · rw [hsl, hbb, hsl']
  · rw [chainTransport_append]
    exact hf.mul (hf'.congr_sort hbb.symm rfl)

/-! ## One step -/

variable {A : H → Matrix RT.Reg RT.Reg L.K}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ)

theorem chainTransport_single (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (st : FlowStep) (dir : Bool) :
    chainTransport T code act inProgram outP X ws ρ c y [(st, dir)] = stepPerm T code act inProgram outP X ws ρ c y st dir := by
  simp [chainTransport]

/-- **A band of a chain of occurrences gives every letter of the block a chain with the pair of the band.** -/
theorem pairChainOK_band [RT.PrincipalReaders] (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s)) (ρ : H) (c : CExpr R₀.signature)
    (htyp : LetTyped X ws c) (y : List (Fin d)) {Q i k : ℕ} {B B' : OccBlock}
    (hs : ∃ Tl Sr, (compPairs ws c 0)[i]? = some (Tl, Sr) ∧
      Tl[k]? = some (blockLetter ws Q B 0) ∧ Sr[k]? = some (blockLetter ws Q B' 0) ∧
      ∀ p < (ws.word Q).length, ∃ kp : ℕ, Tl[kp]? = some (blockLetter ws Q B p) ∧ Sr[kp]? = some (blockLetter ws Q B' p))
    {p : ℕ} (hp : p < (ws.word Q).length) :
    PairChainOK T code act inProgram outP X ws passes ρ c y (blockLetter ws Q B p) (blockLetter ws Q B' p)
      (listHom hτ.act hτ.mul (bandPair hτ code (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ρ c y i k)) := by
  obtain ⟨k', a, a', ⟨Tl, Sr, hi, h1, h2⟩, ha, ha', hsl, hf⟩ :=
    follows_bandStep hτ code hin hout ρ c htyp y hs hp
  refine ⟨[(.band i k', true)], ⟨_, ⟨Tl, Sr, hi, h1, h2⟩, rfl⟩, a, a', ha, ha', hsl, ?_⟩
  rw [chainTransport_single]
  exact hf

/-- **A crossing gives every letter of the block passed a chain with the change of lift of the first letter.** -/
theorem pairChainOK_cross [RT.PrincipalReaders] (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) {o l : ℕ}
    {s t : ℕ × Bool} {ρo : H} (hleaf : (o, CExpr.table l s t, ρo) ∈ leafInfo (outP := outP) ρ c 0) {L js₀ j₀ : ℕ}
    (hj : j₀ + L ≤ (portWordAt ws t).length) (hjs : js₀ + L ≤ (portWordAt ws s).length)
    (hlet : ∀ q < L, (portWordAt ws t)[j₀ + q]? = (portWordAt ws s)[js₀ + q]?)
    (hcont : ∀ q < L, tableCont ws s (portWordAt ws s).length (j₀ + q) = js₀ + q)
    (hpass : ∀ q < L, passes l s t (j₀ + q)) {q : ℕ} (hq : q < L) :
    PairChainOK T code act inProgram outP X ws passes ρ c y (o, js₀ + q) (o, (portWordAt ws s).length + (j₀ + q))
      (listHom hτ.act hτ.mul (liftPair hτ
          (wordPerm T.σ ((inLettersC X ws (.table l s t)).take js₀) * permLift (inProgram (.table l s t)) ρo)
          (wordPerm T.σ ((outLettersC X ws (.table l s t)).take j₀) * permLift (outP (.table l s t)) ρo))) := by
  obtain ⟨a, a', hj', ha, ha', hsl, hf⟩ :=
    follows_crossStep hτ code passes ρ c y hleaf hj hjs hlet hcont hpass hq
  refine ⟨[(.cross o (j₀ + q), true)], ⟨_, hj', rfl⟩, a, a', ha, ha', hsl, ?_⟩
  rw [chainTransport_single]
  exact hf

end SymPlGH.Paper.Section14Record
