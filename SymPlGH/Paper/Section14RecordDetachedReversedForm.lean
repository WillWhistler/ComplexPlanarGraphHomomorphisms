module

public import SymPlGH.Paper.Section14RecordDetachedReversed
public import SymPlGH.Paper.Section14RecordKitCorrespondNatural

/-!
# The box of a detached tree seen from the face is a map of the system (Lemma 14.22, proof of Lemma 14.23)

The form of the box of a detached tree is the box itself, read as the map `φ_ψ` with its scalar applied to the base
vector of its displacement wire (proof of Lemma 14.23, `Boxes`). Read on the wire types of the kit, the scaled map
seen from the face (`detachedMapR` times `detachedScale`) commutes with the passages of both colours
(`detachedMapR_scaled_natural`): it is the candidate of the completion of the island, natural on the wires
(`detachedMap_natural`), at the expansion of the index lists.

Lemma 14.22, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Exist
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)

attribute [local instance] Classical.propDecidable

/-- **The wire returned by the test is a bank wire of the side**, the block of a vacuum of the table. -/
theorem detachedTest_bank {s : Bool} {t : RTree} {ws : WordProgram} {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) :
    ∃ ω, ω ∈ (𝕋).vacua s ∧ N = bankBlock s ω := by
  unfold detachedTest at hN
  obtain ⟨ω, hω, e⟩ := Option.map_eq_some_iff.mp hN
  obtain ⟨hvac, -, -⟩ := GTree.chooseWire_spec (𝕋) s (routeLetters X).K.complexEmbedding
    (routeLetters X).star_emb (routeIslands X s) _ hω
  exact ⟨ω, hvac, e.symm⟩

/-- **The box seen from the face, with its scalar, is a map of the system** at the kit: it commutes with the passages
of both colours. -/
theorem detachedMapR_scaled_natural (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) (s' : Bool) :
    IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s')
      (detachedMapR X t ws N).src (detachedMapR X t ws N).tgt
      (NVal.smul (detachedScale X N) (detachedMapR X t ws N)).f := by
  obtain ⟨ω, hω, rfl⟩ := detachedTest_bank hN
  obtain ⟨-, -, -, eW⟩ := detached_setup s t ws nm letters hw hd hl
  have hG := detachedMap_natural s t ws nm letters hw hd hl hN s'
  set W := (t.toCTree ws nm0).word (Ks (routeBlocks X) s) with hW
  have eW' : (t.toCTree ws nm).word (Ks (routeBlocks X) s) = W := by
    rw [hW, toCTree_word]
  have hU : expandW (routeBlocks X).wl [(bankBlock s ω, false)] = [((routeExtraction X).vacLetter ω, true)] := by
    show wholeWord (routeBlocks X).wl (bankBlock s ω, false) ++ [] = _
    rw [List.append_nil]
    exact routeWl_bank hω
  have hV : expandW (routeBlocks X).wl (WordNode.dualWord W) = (detachedG X s t ws).word := by
    rw [expandW_dualWord, eW, eW']
  rw [← hU, ← hV] at hG
  have hk := kit_natural_of_table (routeBlocks X) s' hG
  have htgt : (detachedMapR X t ws (bankBlock s ω)).tgt = WordNode.dualWord W := by
    simp only [detachedMapR, NVal.revOut, detachedMap, (bankBlock_digits s ω).2.2, hW]
  rw [detachedMapR_src, htgt]
  refine IsNaturalMap.congr_valid (fun y x vy vx => ?_) hk
  have ly : y.length = W.length := by
    have := valid_length vy
    rw [SymPlGH.Record.Direct.length_dualWord] at this
    exact this
  obtain ⟨x₀, rfl⟩ : ∃ x₀, x = [x₀] := by
    have := valid_length vx
    match x, this with
    | [x₀], _ => exact ⟨x₀, rfl⟩
  have ex : (expandI (routeLetters X).dim (routeBlocks X).wl [(bankBlock s ω, false)] [x₀]).headD 0 = x₀ := by
    show (wholeIdx (routeLetters X).dim (routeBlocks X).wl (bankBlock s ω, false) x₀ ++ []).headD 0 = x₀
    simp only [wholeIdx, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    show (unflat (SymPlGH.Decision.Even.Cert.dimsOf (routeLetters X).dim (routeWl X (bankBlock s ω))) x₀).headD 0 = x₀
    rw [routeWl_bank hω]
    simp [unflat, SymPlGH.Decision.Even.Cert.dimsOf]
  have ey : wireIdx (routeBlocks X) W y.reverse =
      expandI (routeLetters X).dim (routeBlocks X).wl (WordNode.dualWord W) y := by
    rw [wireIdx, ← expandI_dualWord W y.reverse (by simpa using ly), List.reverse_reverse]
  simp only [NVal.smul, detachedMapR, NVal.revOut, detachedMap, detachedScale, ex, ← ey]
  rw [islandCandidate_scale (c := ((routeIslands X s).candidateScale ω : (routeLetters X).K.K)), map_mul]
  rw [hV]
  have h2 := (bankBlock_digits s ω).2.1
  have h3 := (bankBlock_digits s ω).2.2
  rw [h3, ← hW, ey, h2]
  rfl
