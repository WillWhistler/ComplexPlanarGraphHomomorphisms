module

public import SymPlGH.Even.Direct.StripTurnsDiag
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracle
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps

/-!
# The strip condition of the oracle of the walk at the strips of the route

See Lemmas 14.32 and 14.37, the diagonal rule, Lemma 14.36, at the lifts
of the letters (Lemmas 13.25 and 14.37).

The table of the walk split by the kinds of its word nodes (`normTurns`) splits the value of a strip at its letter
midpoint (`stripNorm`), which keeps its selected word (`typedSelL_split_map`). Where the value of a strip key is one
node read forward and then backward under one member and the lifts of its turn coordinates run from the right lift,
the typed oracle at the strip reads one typed node forward and then as its genuine dual under that member
(`typedSelL_stripPair`). In a reading whose dual letters keep the sorts and the starts of their letters, the oracle of
the walk therefore satisfies the strip condition `StripPairW` at every word node of the expression
(`wordNodesFit_stripPairW`): the condition `Qw` of the oracle fit of the walk from which the diagonal of the turns at
every strip visit follows (`stripTurnsDiag_of_fits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lengths

end Lengths

section Walk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The oracle of the walk satisfies the strip condition at every word node** (Lemmas 14.32 and 14.37, the
diagonal rule; the condition `Qw` of the oracle fit of the walk for the diagonal of the strip turns): at
every strip table `l : a → b` of the expression, the typed oracle over the table split by the kinds of the word nodes
reads, in a reading `D` whose dual letters keep the sorts and the starts of their letters, one typed node forward and
then as its genuine dual under one member, the two readings filling the target around the source, when at that table
the value of the table reads one node forward and then backward under one member (`hkey`, the shape of the strip keys
of the route), the lifts of its turn coordinates run from the right lift along its letters and its letters fill the
target around the source (`hpre`), and the transport label is no strip label (`htr`). -/
theorem wordNodesFit_stripPairW (stripL : ℕ → Bool) (trLabel : ℕ) (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) {D : DecoReading RT}
    (hD : DualStarts D) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (Tm : List (ℕ × DecoSel R₀ ℕ))
    (val : ℕ → RT.Perms) (c : CExpr R₀.signature)
    (hkey : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n x, (Tm.lookup off).getD (.lit []) = .cat (.ref n x true) (.ref n x false)) 1 c 0)
    (hpre : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
          (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).map T.σ) ∧
      (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length + (portWordAt ws a).length =
        (portWordAt ws b).length) 1 c 0) :
    WordNodesFit T X ws (fun _ J off => StripPairW ws stripL J
      (DecoSel.den (typedDecoProgram T X.letterOf tl P) D
        (tdOracleL T X.letterOf hreaders P (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off))) 1 c 0 := by
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hkey hpre) (wordNodesFit_kinds_self stripL trLabel T X ws 1 c))
  obtain ⟨⟨hkey', hpre'⟩, hk⟩ := h
  cases J with
  | table l a b =>
    intro hsl
    obtain ⟨n, x, hnx⟩ := hkey' l a b rfl hsl
    obtain ⟨hls, hlen⟩ := hpre' l a b rfl hsl
    rw [hnx] at hls hlen
    have htr' := htr l hsl
    have hk3 : (wordKinds stripL trLabel c).getD off 0 = 3 := by
      rw [hk]
      simp [wordKinds, hsl, htr']
    set σ : DecoSel R₀ ℕ := .cat (.ref n x true) (.ref n x false) with hσdef
    have hσ : PathTerm σ := ⟨trivial, trivial⟩
    have hne : σ.refs ≠ [] := by simp [hσdef, DecoSel.refs]
    have hval : tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val off =
        (DecoSel.cat (DecoSel.catAll ((σ.refs.take (midRefs P.len σ)).map fun r => .ref r.1 r.2.1 r.2.2))
          (DecoSel.catAll ((σ.refs.drop (midRefs P.len σ)).map fun r => .ref r.1 r.2.1 r.2.2))).map val := by
      unfold tableOracle
      rw [getD_lookup_normTurns, hk3, normAt_strip, hnx]
      unfold stripNorm
      simp only [hne, ↓reduceIte]
      rfl
    obtain ⟨y, z, hyz, hden, -⟩ := typedSelL_split_map T X.letterOf hreaders P hmate tl hdual D σ hσ
      (midRefs P.len σ) val ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off [])
    have hmap : σ.map val = .cat (.ref n (val x) true) (.ref n (val x) false) := rfl
    have hls' : ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
        (decoSelLetters X.letterOf P (DecoSel.cat (R := R₀) (.ref n (val x) true) (.ref n (val x) false))).length =
        runLifts ρ ((decoSelLetters X.letterOf P
          (DecoSel.cat (R := R₀) (.ref n (val x) true) (.ref n (val x) false))).map T.σ) := hls
    obtain ⟨l₀, hl₀⟩ := typedSelL_stripPair T X.letterOf hreaders P n (val x) _ ρ hls'
    refine ⟨typedDecoProgram T X.letterOf tl P, D, typedAddr n l₀, val x, hD, ?_, ?_⟩
    · unfold tdOracleL
      rw [hval, hyz, hden, hmap, hl₀]
    · rw [len_typedAddr_deco T X.letterOf tl P hmate hdual n l₀, ← hlen]
      simp only [hσdef, decoSelLetters, List.length_append, List.length_map, length_decoWordAt]
      omega
  | _ => trivial

end Walk

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The transport label of the route is no strip label** (Lemmas 14.34 and 14.37): a strip label of the route is the
label of an island strip, and the transport label is no island label. -/
theorem routeStripL_ne_transportLabel {l : ℕ} (h : routeStripL X l = true) :
    l ≠ (routeTable X (routeTyping X)).transportLabel := by
  obtain ⟨s, hs⟩ := routeStripL_sl X l h
  obtain ⟨hl, hk⟩ := routeCoreOf_mem hs
  obtain ⟨b, hb⟩ := coreLabel_mem_islandLabels hk
  intro he
  rw [← hl, he] at hb
  exact ReplayTable.transportLabel_not_mem_islandLabels _ b hb

end Route

end SymPlGH.Record.Direct
