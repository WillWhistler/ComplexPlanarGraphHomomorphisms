module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracle
public import SymPlGH.Even.Direct.Route.RouteNormP

/-!
# The oracle of the walk at the strips of the route

See Lemma 14.37 (decision of the strip split at the letter midpoint), at the lifts of
the letters (Lemma 14.37).

The table of the walk split by the kinds of its word nodes (`normTurns`) splits the value of a strip at its letter
midpoint (`stripNorm`). Where that value is made of references with a reference boundary at the far word, its letters
are the far word and the reversed dual word and its lifts run from the right lift, the typed oracle at the strip is a
concatenation of the typed far word and the reversed duals (`wordNodesFit_stripOracle`, the hypothesis `hOrS` of
`routeStrips_keep` at the genuine node positions).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The value of a strip read from one run node in both orientations -/

section TwoRuns

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type}

/-- **A strip value of one node read forward then backward splits at its letter midpoint after the first reading**
(Lemma 14.37): with the letters of a word `W` followed by its reversed dual word, the value is a term along one path,
has references, and its references within the letter midpoint carry `|W|` letters. -/
theorem strip_split_two (lo : Letter → Fin R₀.letters) (P : DecoProgram) {dualL : Fin R₀.letters → Fin R₀.letters}
    (n : ℕ) (x y : G) (W : List (Fin R₀.letters))
    (hLu : decoSelLetters lo P (DecoSel.cat (R := R₀) (.ref n x true) (.ref n y false)) = W ++ (W.map dualL).reverse) :
    PathTerm (DecoSel.cat (R := R₀) (.ref n x true) (.ref n y false)) ∧
      (DecoSel.cat (R := R₀) (.ref n x true) (.ref n y false)).refs ≠ [] ∧
      (((DecoSel.cat (R := R₀) (.ref n x true) (.ref n y false)).refs.take
          (midRefs P.len (DecoSel.cat (R := R₀) (.ref n x true) (.ref n y false)))).map
        fun r => (decoWordAt P r.1 r.2.2).length).sum = W.length := by
  have hl := congrArg List.length hLu
  simp only [decoSelLetters, List.length_append, List.length_map, List.length_reverse, length_decoWordAt] at hl
  have hn : P.len n = W.length := by omega
  have hrefs : (DecoSel.cat (R := R₀) (.ref n x true) (.ref n y false)).refs = [(n, x, true), (n, y, false)] := rfl
  refine ⟨⟨trivial, trivial⟩, by rw [hrefs]; simp, ?_⟩
  unfold midRefs
  rw [hrefs]
  have hh : (([(n, x, true), (n, y, false)] : List (ℕ × G × Bool)).map fun r => P.len r.1).sum / 2 = P.len n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  rw [hh]
  by_cases h0 : P.len n = 0
  · simp [refsWithin, h0, ← hn]
  · have hW0 : W ≠ [] := fun h => h0 (by rw [hn, h]; rfl)
    simp [refsWithin, hn, hW0]

end TwoRuns

/-! ## The oracle of the walk at the strips -/

section Walk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The oracle of the walk splits the value of every strip at its letter midpoint into the far word and the
reversed dual word** (Lemma 14.37; the hypothesis `hOrS` of `routeStrips_keep` at the
genuine node positions): at every strip node of the expression, of a strip word `W`, the typed oracle over the table
split by the kinds of the word nodes (`normTurns`) is a concatenation `x z` reading the typed far word of `W` at the
right lift of the node followed by the reversed duals of its typed letters, `x` of `|W|` letters, when at that node
the value of the table reads one run node forward and then backward (`hkey`, the shape of the strip keys of the
route), its letters are `W` followed by its reversed dual word, `W` of good letters, and the lifts of its turn
coordinates run from the right lift along its letters (`hpre`). -/
theorem wordNodesFit_stripOracle (stripL : ℕ → Bool) (trLabel : ℕ)
    (strips : ℕ → Word → Word → Option (List (Fin R₀.letters))) {leg : List (Fin R₀.letters) → Prop}
    {good : Fin R₀.letters → Prop} {lineT : Fin RT.letters → Bool} (ℓ₀T : Fin RT.letters)
    {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) (D : DecoReading RT)
    (hlo : ∀ x l, D.lo (tl x l) = T.lo l (X.letterOf x)) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (c : CExpr R₀.signature)
    (hkey : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → l ≠ trLabel →
      ∃ n x y, (Tm.lookup off).getD (.lit []) = .cat (.ref n x true) (.ref n y false)) 1 c 0)
    (hpre : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → l ≠ trLabel →
      ∀ W, strips l (portWordAt ws a) (portWordAt ws b) = some W →
        (∀ x ∈ W, good x) ∧
        decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit [])) = W ++ (W.map dualL).reverse ∧
        ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
            (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length =
          runLifts ρ ((decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).map T.σ)) 1 c 0) :
    WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → l ≠ trLabel →
      ∀ W, strips l (portWordAt ws a) (portWordAt ws b) = some W →
        ∃ x z, tdOracleL T X.letterOf hreaders P
            (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val)
            (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off = .cat x z ∧
          SelWord.letters (DecoSel.den (typedDecoProgram T X.letterOf tl P) D (.cat x z)) =
            (T.word W ρ).map (farOf lineT ℓ₀T) ++ ((T.word W ρ).map (dualOf RT lineT ℓ₀T)).reverse ∧
          DecoSel.len (typedDecoProgram T X.letterOf tl P) x = W.length) 1 c 0 := by
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hkey hpre) (wordNodesFit_kinds_self stripL trLabel T X ws 1 c))
  intro l a b hJ hsl htr W hW
  obtain ⟨⟨hkey', hpre'⟩, hk⟩ := h
  obtain ⟨hgood, hLu, hls⟩ := hpre' l a b hJ hsl htr W hW
  obtain ⟨n, x, y, hnxy⟩ := hkey' l a b hJ hsl htr
  obtain ⟨hσ, hne, hmid⟩ := strip_split_two X.letterOf P n x y W (by rw [← hnxy]; exact hLu)
  rw [← hnxy] at hσ hne hmid
  subst hJ
  have hk3 : (wordKinds stripL trLabel c).getD off 0 = 3 := by
    rw [hk]
    simp [wordKinds, hsl, htr]
  have hval : tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val off =
      (DecoSel.cat (DecoSel.catAll ((((Tm.lookup off).getD (.lit [])).refs.take
          (midRefs P.len ((Tm.lookup off).getD (.lit [])))).map fun r => .ref r.1 r.2.1 r.2.2))
        (DecoSel.catAll ((((Tm.lookup off).getD (.lit [])).refs.drop
          (midRefs P.len ((Tm.lookup off).getD (.lit [])))).map fun r => .ref r.1 r.2.1 r.2.2))).map val := by
    unfold tableOracle
    rw [getD_lookup_normTurns, hk3, normAt_strip]
    unfold stripNorm
    simp only [hne, ↓reduceIte]
    rfl
  unfold tdOracleL
  rw [hval]
  exact stripOracle_at T X.letterOf hreaders P ℓ₀T laws hmate tl hdual D hlo _ hσ _ val _ ρ W hgood hmid hLu hls

end Walk

end SymPlGH.Record.Direct
