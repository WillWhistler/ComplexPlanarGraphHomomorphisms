module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyOrReached
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleNil
public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# The split strip values at the root of a text from its strip shapes and the lifts of its word nodes

See Lemmas 14.36 and 14.37.

At a strip table `l : a → b` of a text whose listed value reads one node `n` forward and then as its dual, with the
source port the enlarged leg of trivial permutation and the target port that leg between a word `F` and its dual, `F`
having the letters of `n`, the output of the table has the trivial permutation, so its left lift is the right lift;
the lifts of the turn coordinates of the table, which run along the letters of the value split by the kinds from the
left lift of the output (`RouteNodeLifts`), run along the letters of the listed value from the right lift, and the
letters of the value with the source port are as many as the target port. With the typing of the split table
(`TypedRefsL`) these are the premises of `wordNodesFit_stripKeyRelift`: `wordNodesFit_stripKeyRelift_of_shapes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (stripL : ℕ → Bool) (trLabel : ℕ)
  (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (c : CExpr R₀.signature)

/-- **The letters of a strip value kept by its split.** -/
theorem decoSelLetters_stripNorm_pair (n : ℕ) :
    decoSelLetters X.letterOf P (stripNorm P.len (DecoSel.cat (R := R₀) (.ref n (0 : ℕ) true) (.ref n 0 false))) =
      decoSelLetters X.letterOf P (DecoSel.cat (R := R₀) (.ref n (0 : ℕ) true) (.ref n 0 false)) := by
  by_cases hn : P.len n = 0
  · rw [stripNorm_pair_nil P n (0 : ℕ) hn]
    simp [decoSelLetters]
  · rw [stripNorm_pair P.len n (0 : ℕ) hn]
    simp [decoSelLetters]

/-- **The split strip values at the root of a text from its strip shapes and the lifts of its word nodes**
(Lemmas 14.36 and 14.37): at every strip table of the text other than the
transports whose listed value reads one node `n` forward and then as its dual, with the source port the enlarged leg
`A` of trivial permutation and the target port `F` then the leg then the dual of `F`, `F` having the letters of `n`
(`hshape`), when the lifts of the word nodes run along the letters of the split values from the left lifts of their
outputs (`hnl`, the strips being no leaves, `hleaf`) and the split table is typed (`hTR`), the facts of
`StripKeyRelift` hold (`wordNodesFit_stripKeyRelift`). -/
theorem wordNodesFit_stripKeyRelift_of_shapes (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hval : val 0 = 1)
    (isLeaf : ℕ → Bool) (hleaf : ∀ l, isLeaf l = true → stripL l = false) (val' : ℕ → RT.Perms)
    (hshape : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧ ∃ (A : ℕ) (F : Word),
        portWordAt ws a = enlargedLegWord A ∧ wordPerm T.σ ((enlargedLegWord A).map X.letterOf) = 1 ∧
        portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
        ((P.word n).map Prod.fst).map X.letterOf = F.map X.letterOf) 1 c 0)
    (hnl : WordNodesFit T X ws (RouteNodeLifts T X ws wp P (normTurns P.len (wordKinds stripL trLabel c) Tm) val'
      isLeaf) 1 c 0)
    (hTR : TypedRefsL T X.letterOf st tw P (normTurns P.len (wordKinds stripL trLabel c) Tm)
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c) :
    WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → ∀ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
        StripKeyRelift T X ws wp hreaders₀ P st tw stripL trLabel Tm val c ρ off n) 1 c 0 := by
  have hkey : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false)) 1 c 0 :=
    WordNodesFit.mono (fun _ _ _ h l a b hJ hs => (h l a b hJ hs).imp fun _ hn => hn.1) 1 c 0 hshape
  have hpos := wordNodesFit_nodeSlotLifts T X ws wp (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  have hpre : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
          (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).map T.σ) ∧
      (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length + (portWordAt ws a).length =
        (portWordAt ws b).length) 1 c 0 := by
    refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
      (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hpos hnl)
        (WordNodesFit.and 1 c 0 (wordNodesFit_kinds_self stripL trLabel T X ws 1 c) hshape))
    obtain ⟨⟨⟨hl, -⟩, -, hrun⟩, hk, hsh⟩ := h
    intro l a b hJ hs
    subst hJ
    obtain ⟨n, hn, A, F, ha, hA, hb, hF⟩ := hsh l a b rfl hs
    have hk3 : (wordKinds stripL trLabel c).getD off 0 = 3 := by
      rw [hk]
      simp [wordKinds, hs, htr l hs]
    have hsome : Tm.lookup off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
      cases h : Tm.lookup off with
      | none => rw [h] at hn; simp at hn
      | some σ => rw [h] at hn; exact congrArg some hn
    have hnorm : ((normTurns P.len (wordKinds stripL trLabel c) Tm).lookup off).getD (.lit []) =
        stripNorm P.len (DecoSel.cat (R := R₀) (.ref n (0 : ℕ) true) (.ref n 0 false)) := by
      rw [lookup_normTurns, hsome, hk3, Option.map_some, Option.getD_some, normAt_strip]
    have hflag : leafFlagOf isLeaf (.table (S := R₀.signature) l a b) = false := by
      show isLeaf l = false
      cases hi : isLeaf l
      · rfl
      · exact absurd (hleaf l hi) (by rw [hs]; decide)
    have hr := hrun hflag
    rw [hnorm, decoSelLetters_stripNorm_pair] at hr
    have hlenF : (P.word n).length = F.length := by
      have := congrArg List.length hF
      simpa using this
    have hPlen : P.len n = (P.word n).length := by
      simpa [decoWordAt] using (length_decoWordAt P n true).symm
    have hout : leftLift T.σ (outLettersC X ws (.table (S := R₀.signature) l a b)) ρ = ρ := by
      show (wordPerm T.σ ((portWordAt ws b).map X.letterOf))⁻¹ * ρ = ρ
      rw [hb, List.map_append, List.map_append, wordPerm_append, wordPerm_append, hA,
        wordPerm_dualWord (T := T) (lo := X.letterOf) hmate F]
      simp
    rw [hout] at hr
    refine ⟨?_, ?_⟩
    · rw [hn, hl]
      exact hr
    · rw [hn, ha, hb]
      simp only [decoSelLetters, List.length_append, List.length_map, length_decoWordAt, length_dualWord]
      omega
  exact wordNodesFit_stripKeyRelift (T := T) (X := X) (ws := ws) (wp := wp) (hreaders₀ := hreaders₀) (P := P)
    (st := st) (tw := tw) (stripL := stripL) (trLabel := trLabel) (Tm := Tm) (val := val) (c := c) htr hmate hval
    hkey hpre hTR

end Root

end SymPlGH.Record.Direct
