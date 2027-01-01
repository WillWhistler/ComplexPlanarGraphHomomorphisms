module

public import SymPlGH.Paper.Section14RecordDetachedItems

/-!
# The box of a detached tree seen from the face (Lemma 14.22, proof of Lemma 14.23)

The box of a closed tree is closed against the legs that stood at its items in the reading of the face in which it
lies. The face and the tree lie side by side in the plane, so the box reads its legs in the order opposite to the
reading: the box of the kit is the map `φ_ψ` with its string reversed (`NVal.revOut`, `detachedMapR`), on the dual of
the contour string, and its value at the reversed index list of the legs of the tree is the value of the tree.

* `NVal.comp_revOut`: a vector followed by the reversed map, at the reversed index list, is the vector followed by
  the map.
* `detachedMapR_value`: when the test returns a wire `N`, the scalar of `N` times the reversed box applied to the base
  vector of `N`, at the reversed index list of the legs, is the value of the closed tree.
* `detachedMapR_tgt_items`: the reversed box goes to the dual of the string of the items of the tree.

Lemma 14.22, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

namespace NVal

/-- **The output string reversed**: the dual of the output string, the entries at the reversed index lists. -/
def revOut (x : NVal) : NVal := ⟨x.src, WordNode.dualWord x.tgt, fun o i => x.f o.reverse i⟩

theorem revOut_src (x : NVal) : x.revOut.src = x.src := rfl

theorem revOut_tgt (x : NVal) : x.revOut.tgt = WordNode.dualWord x.tgt := rfl

/-- **A vector followed by the reversed map, at the reversed index list**, is the vector followed by the map. -/
theorem comp_revOut (dim : ℕ → ℕ) (b m : NVal) (o i : List ℕ) :
    (comp dim b m.revOut).f o.reverse i = (comp dim b m).f o i := by
  simp [comp, revOut]

end NVal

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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- **The box of a detached tree seen from the face**: the map `φ_ψ` on the displacement wire `N` with its string
reversed. -/
def detachedMapR (t : RTree) (ws : WordProgram) (N : ℕ) : NVal := (detachedMap X t ws N).revOut

variable {X}

theorem detachedMapR_src (t : RTree) (ws : WordProgram) (w : ℕ) : (detachedMapR X t ws w).src = [(w, false)] :=
  rfl

/-- **The reversed box goes to the dual of the string of the items**, when the readout leaves spell their nodes. -/
theorem detachedMapR_tgt_items (t : RTree) (ws : WordProgram) (w : ℕ) (l : List Item) (h : t.items = some l)
    (hs : t.ReadoutsSpell (Ks (routeBlocks X) (sideOf (w / 4))) ws nm0) :
    (detachedMapR X t ws w).src = [(w, false)] ∧
      (detachedMapR X t ws w).tgt = WordNode.dualWord (itemsWord ws l) := by
  obtain ⟨h₁, h₂⟩ := detachedMap_tgt_items t ws w l h hs
  exact ⟨h₁, by rw [detachedMapR, NVal.revOut_tgt, h₂]⟩

attribute [local instance] Classical.propDecidable

/-- **Lemma 14.22, the box seen from the face**: when the test returns a wire `N`, the fixed scalar of `N` times the
reversed box applied to the base vector of `N`, at the reversed index list of the legs, has the value of the closed
tree. -/
theorem detachedMapR_value (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) (ℓ : ℕ → ℕ)
    (vℓ : Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word (Ks (routeBlocks X) s))
      ((t.toCTree ws nm).legs.map ℓ)) :
    detachedScale X N * (NVal.comp (kit (routeBlocks X)).dim (detachedBase X N) (detachedMapR X t ws N)).f
        ((t.toCTree ws nm).legs.map ℓ).reverse [] =
      ∑ p : Fin (kit (routeBlocks X)).q, CTree.val (Ks (routeBlocks X) s) (t.toCTree ws nm) p.val (fun _ => 0) ℓ := by
  rw [detachedMapR, NVal.comp_revOut]
  exact detachedMap_value s t ws nm letters hw hd hl hN ℓ vℓ

end Route

end SymPlGH.Paper.Section14Record
