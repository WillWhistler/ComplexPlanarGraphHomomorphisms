module

public import SymPlGH.Even.Direct.Route.RouteCapDiag
public import SymPlGH.Even.Direct.TD.TDOracleRuns

/-!
# The turns of a strip at its oracle value are diagonal

Lemmas 14.32 and 14.37 (the strip reads the far word and the reversed dual word,
and the cup of a letter is nonzero only on the pairs of its bijection), the diagonal rule (moving a selection
through the bend gives the dual selection at the same slot), Lemma 14.36 at a word subdivision, at the lifts of
the letters (Lemmas 14.24, 14.34 and 14.37).

The oracle value of a strip is one node read forward and then as its genuine dual under one member. A letter and its
genuine dual have one slot when the dual letters keep the sorts and the starts of their letters (`DualStarts`), so
the slots of the value are a list followed by its reverse (`slotVals_den_stripPair`) and the turns read at positions
`k` and `2·m − 1 − k` agree (`selTurns_diag_of_slotVals`). This holds at every tuple, not only on the support.

Typed at the running lifts of its letters from a right lift `ρ`, the value stays one typed node read forward and
then backward under the same member: the lift after the forward reading is the right lift moved by the permutation of
the node, which the typed port of the genuine dual moves back (`typedSelL_stripPair`).

* `selTurns_diag_of_slotVals`, `slotVals_den_stripPair`, `selTurns_den_stripPair_diag`: the diagonal at one value;
* `stripTurnsDiag_of_pairs`: the diagonal of the turns at every strip visit of a walk, from the oracle values of its
  strips (the premise of the strip diagonal at the core walk);
* `typedSelL_stripPair`: the typed value of a strip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The diagonal at one value -/

section Value

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)

/-- **The turns of a selected word whose slots are a list followed by its reverse agree at positions `k` and
`2·m − 1 − k`**, `m` the length of the list. -/
theorem selTurns_diag_of_slotVals {s : SelWord R} {Ls : List ℕ} (h : slotVals s = Ls ++ Ls.reverse) :
    ∀ k < Ls.length, ∃ t, (selTurns hr s)[k]? = some t ∧ (selTurns hr s)[2 * Ls.length - 1 - k]? = some t := by
  intro k hk
  have hs : (selTurns hr s).length = 2 * Ls.length := by
    rw [length_selTurns, ← length_slotVals, h, List.length_append, List.length_reverse]
    omega
  have hv : ∀ i, ((selTurns hr s)[i]?).map Fin.val = (slotVals s)[i]? := fun i => by
    unfold selTurns slotVals
    rw [List.getElem?_map, List.getElem?_map, Option.map_map]
    rfl
  obtain ⟨t, ht⟩ : ∃ t, (selTurns hr s)[k]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨t', ht'⟩ : ∃ t, (selTurns hr s)[2 * Ls.length - 1 - k]? = some t :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨t, ht, ?_⟩
  rw [ht']
  have h1 := hv k
  have h2 := hv (2 * Ls.length - 1 - k)
  rw [ht, h, List.getElem?_append_left hk] at h1
  rw [ht', h, List.getElem?_append_right (by omega), List.getElem?_reverse (by omega)] at h2
  have e : Ls.length - 1 - (2 * Ls.length - 1 - k - Ls.length) = k := by omega
  rw [e] at h2
  rw [Option.map_some] at h1 h2
  exact congrArg some (Fin.ext (Option.some_injective _ (h2.trans h1.symm)))

variable (P : DecoProgram) {D : DecoReading R}

/-- **The slots of a node read forward and then as its genuine dual under one member are a list followed by its
reverse** (the diagonal rule: moving a selection through a bend gives the dual selection at the same slot). -/
theorem slotVals_den_stripPair [R.PrincipalReaders] (hD : DualStarts D) (i : ℕ) (g : R.Perms) :
    slotVals (DecoSel.den P D (.cat (.ref i g true) (.ref i g false))) =
      slotVals (DecoSel.den P D (.ref i g true)) ++ (slotVals (DecoSel.den P D (.ref i g true))).reverse := by
  have h := slotVals_den_ref_not P hD i g true
  rw [Bool.not_true] at h
  rw [DecoSel.den_cat, slotVals_append, h]

/-- **The turns of a node read forward and then as its genuine dual under one member agree at positions `k` and
`2·m − 1 − k`**, `m` the length of the node (Lemma 14.32; the diagonal rule: moving a selection through a
bend gives the dual selection at the same slot). -/
theorem selTurns_den_stripPair_diag [R.PrincipalReaders] (hD : DualStarts D) (i : ℕ) (g : R.Perms) :
    ∀ k < P.len i, ∃ t, (selTurns hr (DecoSel.den P D (.cat (.ref i g true) (.ref i g false))))[k]? = some t ∧
      (selTurns hr (DecoSel.den P D (.cat (.ref i g true) (.ref i g false))))[2 * P.len i - 1 - k]? = some t := by
  have hl : (slotVals (DecoSel.den P D (.ref i g true))).length = P.len i := by
    rw [length_slotVals, length_den_ref]
  rw [← hl]
  exact selTurns_diag_of_slotVals hr (slotVals_den_stripPair P hD i g)

end Value

/-! ## The diagonal at the strip visits of a walk -/

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  {n : ℕ} {S : CouponSignature n} {Z V : Type} (A : Z → SelAlg R) (O : ∀ z, ℕ → (A z).Sel) (Dz : Z → Prop)
  (reach : V → Prop) (node : V → CExpr S) (off : V → ℕ) (ws : WordProgram) (stripL : ℕ → Bool)

/-- **The turns of every strip visit of a walk agree at positions `k` and `2·m − 1 − k`** (Lemma 14.32; Lemma 14.36 at a
word subdivision), `m` the length of the right outer word `w₂` of the strip, at every tuple of the domain: at
every reached strip
visit and tuple of the domain the oracle value of the strip reads, as a selected word, one node of length `m` forward
and then as its genuine dual under one member, in a reading whose dual letters keep the sorts and the starts of their
letters (`hpair`). -/
theorem stripTurnsDiag_of_pairs [R.PrincipalReaders]
    (hpair : ∀ w, reach w → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S),
      node w = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, Dz z → ∃ (P : DecoProgram) (D : DecoReading R) (i : ℕ) (g : R.Perms), DualStarts D ∧
        (A z).den (O z (off w)) = DecoSel.den P D (.cat (.ref i g true) (.ref i g false)) ∧
        P.len i = (portWordAt ws w₂).length) :
    ∀ w, reach w → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S),
      node w = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, Dz z → ∀ k < (portWordAt ws w₂).length, ∃ t,
        (selTurns hr ((A z).den (O z (off w))))[k]? = some t ∧
        (selTurns hr ((A z).den (O z (off w))))[2 * (portWordAt ws w₂).length - 1 - k]? = some t := by
  intro w hw l a b w₁ w₂ Cc hn hs z hz k hk
  obtain ⟨P, D, i, g, hD, hden, hlen⟩ := hpair w hw l a b w₁ w₂ Cc hn hs z hz
  rw [hden, ← hlen]
  exact selTurns_den_stripPair_diag hr P hD i g k (hlen ▸ hk)

/-- **The strip condition on the selected words of an oracle** (Lemma 14.37; a selection moved through a bend is the
dual selection at the same slot): at a strip table `l : a → b` the selected word is one node read forward and then
as its genuine dual under one member, in a reading whose dual letters keep the sorts and the starts of their
letters,
the two readings filling the target around the source. -/
def StripPairW (ws : WordProgram) (stripL : ℕ → Bool) : CExpr S → SelWord R → Prop
  | .table l a b, s => stripL l = true → ∃ (P : DecoProgram) (D : DecoReading R) (i : ℕ) (g : R.Perms), DualStarts D ∧
      s = DecoSel.den P D (.cat (.ref i g true) (.ref i g false)) ∧
      2 * P.len i + (portWordAt ws a).length = (portWordAt ws b).length
  | _, _ => True

/-- **The turns of every strip visit of a walk agree at positions `k` and `2·m − 1 − k`** (Lemma 14.32; Lemma 14.36 at a
word subdivision), `m` the length of the right outer word `w₂` of the strip, at every tuple of the domain, when
the oracle fits every
reached visit under the strip condition (`StripPairW`) and the outer words of every reached strip have equal lengths
around the source in the target (`StripWords`). -/
theorem stripTurnsDiag_of_fits [R.PrincipalReaders] (wp : CExpr S → List ℕ)
    (hfitS : ∀ w, reach w → ∀ z, Dz z →
      OracleFits wp (A z) (O z) (fun J σ => StripPairW ws stripL J ((A z).den σ)) (node w) (off w))
    (hsw : ∀ w, reach w → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S),
      node w = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      StripWords ws (node w)) :
    ∀ w, reach w → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S),
      node w = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, Dz z → ∀ k < (portWordAt ws w₂).length, ∃ t,
        (selTurns hr ((A z).den (O z (off w))))[k]? = some t ∧
        (selTurns hr ((A z).den (O z (off w))))[2 * (portWordAt ws w₂).length - 1 - k]? = some t := by
  refine stripTurnsDiag_of_pairs hr A O Dz reach node off ws stripL ?_
  intro w hw l a b w₁ w₂ Cc hn hs z hz
  have hf := hfitS w hw z hz
  rw [hn] at hf
  obtain ⟨P, D, i, g, hD, hden, hlen⟩ := hf.1.2 hs
  have hW := hsw w hw l a b w₁ w₂ Cc hn hs
  rw [hn] at hW
  obtain ⟨ht, h12⟩ := hW
  refine ⟨P, D, i, g, hD, hden, ?_⟩
  rw [ht, List.length_append, List.length_append] at hlen
  omega

end Walk

/-! ## The typed value of a strip -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **A node read forward and then as its genuine dual under one member, typed at the running lifts of its letters
from a lift `ρ`, is one typed node read forward and then backward under that member** (Lemmas 14.24 and 14.37):
the copy of the node at `ρ`, or at `1` when the node has no letter. -/
theorem typedSelL_stripPair (n : ℕ) (v : RT.Perms) (ls : List H) (ρ : H)
    (hls : ls.take (decoSelLetters lo P (DecoSel.cat (R := R₀) (.ref n v true) (.ref n v false))).length =
      runLifts ρ ((decoSelLetters lo P (DecoSel.cat (R := R₀) (.ref n v true) (.ref n v false))).map T.σ)) :
    ∃ l : H, typedSelL T lo hreaders P (.cat (.ref n v true) (.ref n v false)) ls =
      .cat (.ref (typedAddr n l) v true) (.ref (typedAddr n l) v false) := by
  rw [typedSelL_eq_typedSelZ T lo hreaders P _ ls ρ hls]
  by_cases h0 : P.len n = 0
  · have hw : P.word n = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨1, ?_⟩
    simp only [typedSelZ, refLiftZ, length_decoWordAt, h0, ↓reduceIte, typedDecoPort, hw, List.map_nil,
      wordPerm_nil, inv_one, one_mul, ite_self]
  · have h1 : (P.word n).length ≠ 0 := h0
    have h2 : (List.map DecoLetter.dual (List.reverse (P.word n))).length ≠ 0 := by simpa using h1
    refine ⟨ρ, ?_⟩
    simp only [typedSelZ, refLiftZ, typedDecoPort, decoSelLetters, decoWordAt, Bool.false_eq_true, ↓reduceIte, h1,
      h2, inv_mul_cancel_left]

end Typed

end SymPlGH.Record.Direct
