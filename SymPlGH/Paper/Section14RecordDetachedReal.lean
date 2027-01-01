module

public import SymPlGH.Paper.Section14RecordDetachedWire
public import SymPlGH.Paper.Section14RecordKitClosedRail

/-!
# The vector of a detached tree is realisable (Lemma 14.22)

A tree is a plane tree, so a thin neighbourhood of it is a disc, and its vector is a realisable vector on the string of
the wires that cross the boundary of the disc (proof of Lemma 14.22). At the matrix of the datum this is read node by
node through the gadgets of the closed trees (`real_unit`, `real_mul`, `real_strip`, `real_dec`): the vector of every
tree with its open leg is realisable on its contour string followed by the strand of its side (`GTree.state_real`),
and closing the leg gives the vector of the closed tree (`GTree.psi_real`).

Lemma 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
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

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

theorem dualWord_dualWord_eq (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

namespace GTree

/-- **The vector of a tree with its open leg is realisable** on its contour string followed by the strand of its
side. -/
theorem state_real (s : Bool) : ∀ g : GTree, g.Good (𝕋) s →
    ∃ χ, IsRealisable X (g.word ++ [((𝕋).L.strand s, false)]) χ ∧ ∀ u p, Valid (𝕋).alphabet.dim g.word u →
      p < (𝕋).q → χ (u ++ [p]) = g.state (𝕋) s u p
  | unit, _ => by
      obtain ⟨χ, h, e⟩ := real_unit (X := X) s
      refine ⟨χ, real_cast h (by simp [word]), fun u p vu _ => ?_⟩
      have : u = [] := List.forall₂_nil_left_iff.mp vu
      subst this
      simpa [state] using e p
  | prod a b, ⟨ha, hb⟩ => by
      obtain ⟨χa, ra, ea⟩ := state_real s a ha
      obtain ⟨χb, rb, eb⟩ := state_real s b hb
      obtain ⟨χ, r, e⟩ := real_mul s (onRail_old (a.good_word (𝕋) s ha)) (onRail_old (b.good_word (𝕋) s hb)) ra rb
      refine ⟨χ, real_cast r (by simp [word]), fun w p vw hp => ?_⟩
      obtain ⟨u, v, rfl, vu, vv⟩ := valid_append_iff.mp vw
      have lu : u.length = a.word.length := valid_length vu
      rw [e u v p vu vv hp, ea u p vu hp, eb v p vv hp]
      simp only [state, List.take_left' lu, List.drop_left' lu]
  | strip Y c, ⟨hY, _, hc⟩ => by
      obtain ⟨χc, rc, ec⟩ := state_real s c hc
      have hdY : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ (𝕋).oldLetters := forall_dualWord_fst hY
      obtain ⟨χ, r, e⟩ := real_strip s (WordNode.dualWord Y) hdY (onRail_old (c.good_word (𝕋) s hc)) rc
      refine ⟨χ, real_cast r (by simp [word, dualWord_dualWord_eq]), fun w p vw hp => ?_⟩
      obtain ⟨y', r', rfl, vy', vr⟩ := valid_append_iff.mp vw
      obtain ⟨z, y, rfl, vz, vy⟩ := valid_append_iff.mp vr
      have ly' : y'.length = Y.length := valid_length vy'
      have ly : y.length = Y.length := (valid_length vy).trans (length_dualWord Y)
      have vy'' : Valid (𝕋).alphabet.dim (WordNode.dualWord (WordNode.dualWord Y)) y' := by
        rw [dualWord_dualWord_eq]; exact vy'
      rw [show y' ++ (z ++ y) ++ [p] = y' ++ z ++ y ++ [p] by simp, e y' z y p vy'' vz vy hp]
      obtain ⟨e₁, e₂, e₃⟩ := strip_parts y' z y ly' ly
      simp only [state, ReplayTable.stripLeg, e₁, e₂, e₃]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ec z i vz i.isLt]
      congr 1
      have mate : ∀ x ∈ Y, ∀ j i a b, (𝕋).pass s (x.1, !x.2) j i a b = (𝕋).pass s x i j b a :=
        fun x hx => (𝕋).mate s x (hY x hx)
      have := wordBlock_dualWord (𝕋).q ((𝕋).pass s) Y mate p i.val y.reverse y' hp i.isLt
        (by rw [List.length_reverse, ly]) ly'
      rw [List.reverse_reverse] at this
      exact this
  | dec l Z, ⟨hl, hZ⟩ => by
      refine ⟨_, real_dec s hl Z hZ, fun u p _ _ => rfl⟩

/-- **The vector of a closed tree is realisable** on its contour string. -/
theorem psi_real (s : Bool) (g : GTree) (good : g.Good (𝕋) s) : IsRealisable X g.word (g.psi (𝕋) s) := by
  obtain ⟨χ, r, e⟩ := state_real s g good
  obtain ⟨χ₁, r₁, e₁⟩ := real_unit (X := X) s
  have r₁' : IsRealisable X ([((𝕋).L.strand s, true)] ++ []) χ₁ :=
    real_cast (real_flipFirst s false (U := []) (real_cast r₁ (by simp))) (by simp)
  obtain ⟨χ₂, r₂, e₂⟩ := real_glue s (onRail_old (g.good_word (𝕋) s good)) onRail_nil r r₁'
  refine IsRealisable.congr_valid (real_cast r₂ (by simp)) fun u vu => ?_
  have vu' : Valid (𝕋).alphabet.dim g.word u := vu
  rw [show u = u ++ [] by simp, e₂ u [] vu']
  simp only [List.append_nil, psi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [e u x.val vu' x.isLt, e₁ x.val, mul_one]

end GTree

end Route

end SymPlGH.Paper.Section14Record
