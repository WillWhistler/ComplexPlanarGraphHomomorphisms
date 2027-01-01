module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsTyped
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootTyped
public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# The input references of the transports of the evaluation expression at every word node (Section 14.10, proof of
Lemma 14.23)

After a decorated program `P'` of the expression, the input nodes of its transports (`inSuffix`) carry at every
transport whose source node is the concatenation of the node of a travelling word and the leaf of a current the input
word of the table. The input oracle (`mixSel` of the input table `inTurns`, at the relative lifts of the inputs of the
word nodes) is then one reference to the typed copy of that word (`mixSel_inTurns_cat`, `pw_mixSel_inTurns_cat`,
`pw_inSuffix_cat`), read at the lift of the input of the node (`inLiftsC_eq`, `wordNodesFit_inLifts`): the input
shape of the transports at every word node (`inputs_htrI`, the premise `htrI` of the oracle facts of the walk).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (tl : Letter → H → Letter)
  (P' : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (trL : ℕ) (c : CExpr R₀.signature)

set_option hygiene false in
local notation "𝐏" => P' ++ inSuffix (eraseDecorated P') trL P'.length lab c
set_option hygiene false in
local notation "𝐄" => eraseDecorated (P' ++ inSuffix (eraseDecorated P') trL P'.length lab c)

/-- **The input oracle reads at every transport the typed copy of the input word of the table** (the premise `htrI` of the oracle facts of the walk): at every transport of the expression whose source is read
forwards, its node the concatenation of a node `x` of the program and the leaf `y` of one letter, the input oracle is a
reference whose port word is the typed source word at the lift of the input of the node. -/
theorem inputs_htrI [RT.PrincipalReaders] (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) (v : ℕ → RT.Perms)
    (hnode : ∀ u o s t, (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0 → s.2 = false ∧
      s.1 < (eraseDecorated P').length ∧ ∃ x y, (eraseDecorated P').getD s.1 .empty = .cat x y ∧ x < P'.length ∧
        (eraseDecorated P').word y = [((eraseDecorated P').word y).headD (0, false)] ∧
        (eraseDecorated P').word s.1 = (eraseDecorated P').word x ++ (eraseDecorated P').word y) :
    WordNodesFit T X (𝐄) (fun ρ J off => ∀ l s t, J = .table l s t → l = trL →
      ∃ i g fb, mixSel T X.letterOf hreaders (𝐏)
          ((inTurns (eraseDecorated P') trL P'.length c).map fun p => (p.1, p.2.map v))
          (wordInOffsets T X (𝐄) c) [] off = .ref i g fb ∧
        pw (eraseDecorated (typedDecoProgram T X.letterOf tl (𝐏))) i (!fb) =
          typedWordAt T X.letterOf tl (portWordAt (𝐄) s)
            (leftLift T.σ ((portWordAt (𝐄) s).map X.letterOf) ρ)) 1 c 0 := by
  have hA : WordNodesFit T X (𝐄) (fun _ J off => ∀ l s t, J = .table l s t → l = trL →
      mixSel T X.letterOf hreaders (𝐏) ((inTurns (eraseDecorated P') trL P'.length c).map fun p => (p.1, p.2.map v))
          (wordInOffsets T X (𝐄) c) [] off =
        .ref (typedDecoPort T X.letterOf (𝐏) (P'.length + 5 * off + 4, true)
          (refLiftZ (𝐏) (P'.length + 5 * off + 4) true ((wordInOffsets T X (𝐄) c).getD off 1))).1 (v 0) true ∧
      pw (eraseDecorated (typedDecoProgram T X.letterOf tl (𝐏)))
          (typedDecoPort T X.letterOf (𝐏) (P'.length + 5 * off + 4, true)
            (refLiftZ (𝐏) (P'.length + 5 * off + 4) true ((wordInOffsets T X (𝐄) c).getD off 1))).1 false =
        typedWordAt T X.letterOf tl (portWordAt (𝐄) s) ((wordInOffsets T X (𝐄) c).getD off 1)) 1 c 0 := by
    apply wordNodesFit_of_shapesAt T X _ _ 1 c 0
    apply shapesAt_of_wordNodes _ c 0 0
    rintro ⟨u, o, J⟩ he l s t hJ hl
    dsimp only at hJ ⊢
    subst hJ
    rw [hl] at he
    obtain ⟨hs2, hs1, x, y, hs, hx, hy, hcat⟩ := hnode u o s t he
    refine ⟨mixSel_inTurns_cat T X.letterOf hreaders (𝐏) (eraseDecorated P') trL P'.length c v _ he hs, ?_⟩
    have hPx : (P'.word x).map Prod.fst = (eraseDecorated P').word x := word_eraseDecorated P' x
    have hw := word_inSuffix_cat P' lab c he hs hx hPx
    have hne : (decoWordAt (𝐏) (P'.length + 5 * u + 4) true).length ≠ 0 := by
      have h := congrArg List.length hw
      simp only [List.length_map, List.length_append, List.length_singleton] at h
      simp only [length_decoWordAt]
      show ((𝐏).word (P'.length + 5 * u + 4)).length ≠ 0
      omega
    rw [pw_mixSel_inTurns_cat T X.letterOf (𝐏) hmate hdual P'.length u _ hne,
      pw_inSuffix_cat P' lab c he hs hx hPx hy hcat]
    congr 1
    have hpw : portWordAt (𝐄) s = (eraseDecorated P').word s.1 := by
      rw [eraseDecorated_inSuffix, portWordAt_append (eraseDecorated P') _ hs1]
      simp [portWordAt, hs2]
    rw [hpw]
  have hB := wordNodesFit_inLifts (T := T) X (𝐄) (inLiftsC (EvenProg.inPC T X (𝐄)) (EvenProg.outPC T X (𝐄)) 1 c)
    (nWord c) c 1 0 (fun k _ => by rw [Nat.zero_add]) (by omega)
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0 (WordNodesFit.and 1 c 0 hA hB)
  obtain ⟨hA', hB1, hB2⟩ := h
  intro l s t hJ hl
  obtain ⟨h1, h2⟩ := hA' l s t hJ hl
  refine ⟨_, _, _, h1, ?_⟩
  rw [Bool.not_true, h2]
  rw [inLiftsC_eq] at hB1
  have hlen : off < (wordInOffsets T X (𝐄) c).length := by rw [length_wordInOffsets]; exact hB2
  rw [List.getD_eq_getElem _ _ (by simpa using hlen)] at hB1
  simp only [List.getElem_map, mul_one, List.cons.injEq, and_true] at hB1
  rw [List.getD_eq_getElem _ _ hlen, hB1, hJ]
  rfl

end SymPlGH.Paper.Section14Record
