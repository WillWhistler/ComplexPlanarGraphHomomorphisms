module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey

/-!
# The two runs of a strip value of the typed oracle read one typed copy

See Lemma 14.37, at the lifts of the letters (Lemma 14.37).

At a strip key whose listed value reads a nonempty node `n` forward and then as its dual under the unit, split at its
letter midpoint, the lifts of the turn coordinates run along the letters of the value from the left lift `π⁻¹ ρ` of
the output. The first run is then the typed copy of `n` at `π⁻¹ ρ` under the unit (`tdOracleL_tableOracle_stripAt`),
and the second the typed copy of `n` at `stripLift … false ρ = ρ`. The letters of the value have the trivial
permutation, so both runs read the same typed copy of `n`, the second as the genuine dual of the first
(`tdOracleL_normTurns_stripAt`), at every strip table of an expression (`wordNodesFit_stripKeyOracleAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The first run of a strip value of the typed oracle is the typed copy of its node at the left lift**
(Lemma 14.37): as `tdOracleL_tableOracle_strip`, the listed value at the strip key reading
the nonempty node `j` forward and then as its dual under the address `0`, split at its letter midpoint, and the lifts
running along its letters from the left lift `π⁻¹ ρ` of the output: the typed value is the typed copy of `j` at
`π⁻¹ ρ` under the unit and then the typed copy of `j` at `stripLift … false ρ` under the unit, read as its dual, each
followed by the empty word. -/
theorem tdOracleL_tableOracle_stripAt (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (hval : val 0 = 1) (lifts : List (List H)) (off j : ℕ)
    (hlk : turns.lookup off = some (.cat (.cat (.ref j 0 true) (.lit [])) (.cat (.ref j 0 false) (.lit []))))
    (ρ π : H)
    (hperm : wordPerm T.σ (decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 true) (.lit []))
      (.cat (.ref j 0 false) (.lit [])))) = π)
    (hrun : (lifts.getD off []).take (decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 true)
        (.lit [])) (.cat (.ref j 0 false) (.lit [])))).length =
      runLifts (π⁻¹ * ρ) ((decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 true) (.lit []))
        (.cat (.ref j 0 false) (.lit [])))).map T.σ))
    (hj : P.len j ≠ 0) :
    tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off =
      .cat (.cat (.ref (typedAddr j (π⁻¹ * ρ)) 1 true) (.lit []))
        (.cat (.ref (typedAddr j (stripLift T lo P j false ρ)) 1 false) (.lit [])) := by
  obtain ⟨l₁, g₁, h⟩ := tdOracleL_tableOracle_strip T lo hreaders₀ P hmate turns val hval lifts off j true false hlk
    ρ π hperm hrun hj
  have hOb : tableOracle turns val off = .cat (.cat (.ref j 1 true) (.lit [])) (.cat (.ref j 1 false) (.lit [])) := by
    unfold tableOracle
    rw [hlk]
    simp [DecoSel.map, hval]
  have hz : decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 true) (.lit []))
      (.cat (.ref j 0 false) (.lit []))) ≠ [] := fun h0 => hj (by
    have := congrArg List.length h0
    simpa [decoSelLetters] using this)
  have h0 : (lifts.getD off []).headD 1 = π⁻¹ * ρ := by
    have := headD_drop_runLifts T [] _ (lifts.getD off []) (π⁻¹ * ρ) hz hrun
    simpa using this
  have hl : (decoWordAt P j true).length ≠ 0 := by rw [length_decoWordAt]; exact hj
  have h1 : ∃ w y, tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off =
      .cat (.cat (.ref (typedAddr j (π⁻¹ * ρ)) 1 true) w) y := by
    unfold tdOracleL
    rw [hOb]
    simp only [typedSelL, refLiftL, hl, ↓reduceIte, h0, typedDecoPort]
    exact ⟨_, _, rfl⟩
  obtain ⟨w, y, h1⟩ := h1
  rw [h] at h1
  obtain ⟨h1, -⟩ := DecoSel.cat.inj h1
  obtain ⟨h1, -⟩ := DecoSel.cat.inj h1
  obtain ⟨ha, hg, -⟩ := DecoSel.ref.inj h1
  rw [h, ha, hg]

/-- **The two runs of a strip value of the typed oracle over the split table read one typed copy** (Lemma 14.37): as
`tdOracleL_normTurns_strip`, when the listed value at a key of kind `3` reads a nonempty node `n` forward and then as
its dual under the address `0`, `val 0 = 1`, and the lifts at the key run from `ρ` along the letters of the value, the
typed value is the typed copy of `n` at `ρ` under the unit and then the same copy under the unit read as its dual, each
followed by the empty word. -/
theorem tdOracleL_normTurns_stripAt (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (val : ℕ → RT.Perms) (hval : val 0 = 1)
    (lifts : List (List H)) (off n : ℕ)
    (hlk : (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false))
    (hk : kinds.getD off 0 = 3) (hn : P.len n ≠ 0) (ρ : H)
    (hrun : (lifts.getD off []).take (decoSelLetters lo P ((Tm.lookup off).getD (.lit []))).length =
      runLifts ρ ((decoSelLetters lo P ((Tm.lookup off).getD (.lit []))).map T.σ)) :
    tdOracleL T lo hreaders₀ P (tableOracle (normTurns P.len kinds Tm) val) lifts off =
      .cat (.cat (.ref (typedAddr n ρ) 1 true) (.lit [])) (.cat (.ref (typedAddr n ρ) 1 false) (.lit [])) := by
  have hsome : Tm.lookup off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tm.lookup off with
    | none => rw [h] at hlk; simp at hlk
    | some σ => rw [h] at hlk; exact congrArg some hlk
  have hlk' : (normTurns P.len kinds Tm).lookup off =
      some (.cat (.cat (.ref n 0 true) (.lit [])) (.cat (.ref n 0 false) (.lit []))) := by
    rw [lookup_normTurns, hsome, hk, Option.map_some, normAt_strip, stripNorm_pair P.len n 0 hn]
  rw [hlk] at hrun
  have e := tdOracleL_tableOracle_stripAt T lo hreaders₀ P hmate (normTurns P.len kinds Tm) val hval lifts off n hlk'
    ρ 1 (by simpa [decoSelLetters] using wordPerm_stripPair T lo P hmate n (0 : ℕ))
    (by simpa [decoSelLetters] using hrun) hn
  simp only [e, inv_one, one_mul, stripLift, Bool.false_eq_true, ↓reduceIte]

/-- **At every strip table the two runs of the typed oracle over the split table read the typed copy of its node at
its right lift** (Lemma 14.37): as `wordNodesFit_stripKeyOracle`, the typed
oracle at every strip table on a nonempty node `n` is the typed copy of `n` at the right lift of the table under the
unit and then the same copy under the unit read as its dual, each followed by the empty word. -/
theorem wordNodesFit_stripKeyOracleAt (X : CompressedExpansion R₀.signature) (stripL : ℕ → Bool) (trLabel : ℕ)
    (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (ws : WordProgram)
    (wp : CExpr R₀.signature → List ℕ) (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (hval : val 0 = 1)
    (c : CExpr R₀.signature)
    (hkey : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false)) 1 c 0)
    (hpre : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
          (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).map T.σ) ∧
      (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length + (portWordAt ws a).length =
        (portWordAt ws b).length) 1 c 0) :
    WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → ∃ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧ (P.len n ≠ 0 →
        tdOracleL T X.letterOf hreaders₀ P (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off =
            .cat (.cat (.ref (typedAddr n ρ) 1 true) (.lit [])) (.cat (.ref (typedAddr n ρ) 1 false) (.lit []))))
      1 c 0 := by
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hkey hpre) (wordNodesFit_kinds_self stripL trLabel T X ws 1 c))
  obtain ⟨⟨hkey', hpre'⟩, hk⟩ := h
  intro l a b hJ hsl
  subst hJ
  obtain ⟨n, hn⟩ := hkey' l a b rfl hsl
  refine ⟨n, hn, fun hlen => ?_⟩
  have hk3 : (wordKinds stripL trLabel c).getD off 0 = 3 := by
    rw [hk]
    simp [wordKinds, hsl, htr l hsl]
  exact tdOracleL_normTurns_stripAt T X.letterOf hreaders₀ P hmate Tm _ val hval _ off n hn hk3 hlen ρ
    (hpre' l a b rfl hsl).1

end Oracle

end SymPlGH.Record.Direct
