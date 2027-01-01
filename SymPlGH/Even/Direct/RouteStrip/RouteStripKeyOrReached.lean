module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.StripSplitTerms
public import SymPlGH.Even.Direct.WordNodesOffsets
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyOr
public import SymPlGH.Even.Direct.Core.CoreRootWordFits
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithOf
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall

/-!
# The split strip values, their typing and their lifts at the reached word subdivisions

See Lemmas 14.36 and 14.37, read along the embedding of the coupons into the datum with mirrors.

At every strip table of the text other than the transports whose listed value reads one node `n` forward and then as
its dual, the typed oracle over the split table is, on a nonempty `n`, a run of the typed copy of `n` and then the
reference under the unit to the typed copy of `n` at the right lift (`wordNodesFit_stripKeyOracle`), the split value is
typed at the lifts of its turn coordinates (`TypedRefsL`, `typedSelL_split`; on an empty `n` by every twist), its
letters have the trivial permutation (`wordPerm_stripPair`), and the lifts run from the right lift along its letters:
`wordNodesFit_stripKeyRelift`, the
premises `hOr`, `hT`, `hperm`, `hrun` of `RouteStripRows.routeStripWord_key_relift` at `x₀ := .cat (.ref n 0 true)
(.lit [])`, `m₀ := 0`, `π := 1`. Carried to the root of a core of the walk with mirrors and to its reached word
subdivisions (`wordNodesFit_mapSig`, `wordNodesFit_coreRoot`, `wordNodesFit_strip_coreReached`), they hold at every
reached word subdivision: `stripKeyRelift_reached_mirror`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (stripL : ℕ → Bool) (trLabel : ℕ)
  (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (c : CExpr R₀.signature)

/-- The facts of the split strip value at a strip table read at the right lift `ρ` and the offset `off`: the typed
oracle over the split table, the typing of the split value at the lifts of its turn coordinates, the trivial permutation
of its letters and the lifts along its letters. -/
def StripKeyRelift (ρ : H) (off n : ℕ) : Prop :=
  (P.len n ≠ 0 → ∃ (l₁ : H) (g₁ : RT.Perms), tdOracleL T X.letterOf hreaders₀ P
      (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val)
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off =
        .cat (.cat (.ref (typedAddr n l₁) g₁ true) (.lit []))
          (.cat (.ref (typedAddr n (stripLift T X.letterOf P n false ρ)) 1 false) (.lit []))) ∧
  TypedSelL T X.letterOf st tw P (.cat (.cat (.ref n 0 true) (.lit [])) (.ref n 0 false))
    ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []) ∧
  wordPerm T.σ (decoSelLetters X.letterOf P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) n 0 true) (.lit []))
    (.ref n 0 false))) = 1 ∧
  ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
      (decoSelLetters X.letterOf P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) n 0 true) (.lit []))
        (.ref n 0 false))).length =
    runLifts (1⁻¹ * ρ) ((decoSelLetters X.letterOf P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) n 0 true)
      (.lit [])) (.ref n 0 false))).map T.σ)

/-- **The facts of the split strip values at the strip tables of an expression** (Lemma 14.37): at
every strip table of the
expression other than the transports whose listed value reads one node `n` forward and then as its dual under the
address `0` (`hkey`), when the lifts of the turn coordinates run from the right lift along the letters of the value
(`hpre`), the split values are typed at those lifts (`hTR`) and `val 0 = 1`, the typed oracle over the split table, the
typing of the split value (a node of the empty word being typed by every twist), the permutation of its letters and its
lifts are those of `StripKeyRelift`. -/
theorem wordNodesFit_stripKeyRelift (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hval : val 0 = 1)
    (hkey : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false)) 1 c 0)
    (hpre : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
          (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).map T.σ) ∧
      (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length + (portWordAt ws a).length =
        (portWordAt ws b).length) 1 c 0)
    (hTR : TypedRefsL T X.letterOf st tw P (normTurns P.len (wordKinds stripL trLabel c) Tm)
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c) :
    WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → ∀ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
        StripKeyRelift T X ws wp hreaders₀ P st tw stripL trLabel Tm val c ρ off n) 1 c 0 := by
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0
      (WordNodesFit.and 1 c 0
        (wordNodesFit_stripKeyOracle T hreaders₀ P X stripL trLabel htr hmate ws wp Tm val hval c hkey hpre) hpre)
      (WordNodesFit.and 1 c 0 (wordNodesFit_offsets T X ws 1 c 0) (wordNodesFit_kinds_self stripL trLabel T X ws 1 c)))
  obtain ⟨⟨hor, hpre'⟩, hoff, hk⟩ := h
  intro l a b hJ hsl n hn
  subst hJ
  obtain ⟨n', hn', hO⟩ := hor l a b rfl hsl
  obtain rfl : n = n' := by
    rw [hn] at hn'
    cases hn'
    rfl
  have hk3 : (wordKinds stripL trLabel c).getD off 0 = 3 := by
    rw [hk]
    simp [wordKinds, hsl, htr l hsl]
  have hlt : off < nWord c := by
    have := hoff.2
    simp only [nWord] at this
    omega
  have hsome : Tm.lookup off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tm.lookup off with
    | none => rw [h] at hn; simp at hn
    | some σ => rw [h] at hn; exact congrArg some hn
  refine ⟨hO, ?_, ?_, ?_⟩
  · by_cases hlen : P.len n = 0
    · simp only [TypedSelL, TypesPort, ite_true, Bool.false_eq_true, ite_false, and_true]
      exact ⟨typesNode_of_len_zero T X.letterOf st tw P n _ hlen, typesNode_of_len_zero T X.letterOf st tw P n _ hlen⟩
    · have hlk' : (normTurns P.len (wordKinds stripL trLabel c) Tm).lookup off =
          some (.cat (.cat (.ref n 0 true) (.lit [])) (.cat (.ref n 0 false) (.lit []))) := by
        rw [lookup_normTurns, hsome, hk3, Option.map_some, normAt_strip, stripNorm_pair P.len n 0 hlen]
      exact (typedSelL_split T X.letterOf st tw P (.cat (.ref n 0 true) (.lit [])) (.ref n 0 false) _).mp
        (hTR off hlt _ hlk')
  · have h1 := wordPerm_stripPair T X.letterOf P hmate n (0 : ℕ)
    simpa [decoSelLetters] using h1
  · have h2 := (hpre' l a b rfl hsl).1
    rw [hn] at h2
    simpa [decoSelLetters] using h2

end Root

section Mirror

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (X' : CompressedExpansion R₀.withMirrors.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (stripL : ℕ → Bool) (trLabel : ℕ)
  (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (c : CExpr R₀.signature)

set_option hygiene false in
/-- The walk of a core with its coupons mapped into the signature with mirrors, at the output permutations of the
expressions with mirrors. -/
local notation "𝕎ₘ" => CoreWalk.mapSigWith R₀.embedIdx Wk i (EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws)

set_option hygiene false in
/-- Its probe evaluator. -/
local notation "𝔼ₘ" => CoreEval.mapSigWith (f := R₀.embedIdx) Ev i (EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws)

set_option hygiene false in
/-- The output permutations of the expressions with mirrors. -/
local notation "𝕠ₘ" => EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws

end Mirror

end SymPlGH.Record.Direct
