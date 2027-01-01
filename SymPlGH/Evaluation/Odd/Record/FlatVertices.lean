module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat

/-!
# The vertices of a tree state without grows

Theorem 15.20 (inside the perimeter every coupon is a state; its block is
the group of its external positions, in perimeter order).

Every vertex of a tree state built from states inserted in gaps, readers and juxtaposition has all
its outputs external, one for each output letter of its coupon, at increasing positions, with one
twist list for each output (`FlatVertex`, `flatVertex_treeVertices`). For a sorted list, the entries
before a bound are its first entries (`getElem_lt_iff_lt_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
variable (act : G → Fin n → ℕ → ℕ)

/-- **A vertex of a tree state without grows**: one external output for each output letter of its
coupon, at increasing positions, and one twist list for each output. -/
def FlatVertex (x : TreeVertex S G) : Prop :=
  x.outputs.length = (S.output x.coupon).length ∧ x.twists.length = x.outputs.length ∧
    (∀ o ∈ x.outputs, o.isSome) ∧ x.positions.Pairwise (· < ·)

/-- A fresh vertex has no grows. -/
theorem flatVertex_freshVertex (k : Fin S.coupons) (labels : List G) (p : ℕ) :
    FlatVertex (freshVertex k labels p (S.output k).length : TreeVertex S G) := by
  refine ⟨by simp [freshVertex], by simp [freshVertex], ?_, ?_⟩
  · intro o ho
    simp only [freshVertex, List.mem_map] at ho
    obtain ⟨j, _, rfl⟩ := ho
    rfl
  · rw [positions_freshVertex]
    exact List.pairwise_lt_range'

/-- Moving the positions of a vertex without grows by a strictly increasing map gives a vertex without grows. -/
theorem flatVertex_movePositions (f : ℕ → ℕ) (hf : ∀ a b, a < b → f a < f b) (x : TreeVertex S G)
    (hx : FlatVertex x) : FlatVertex (x.movePositions f) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨by simpa [TreeVertex.movePositions] using h1, by simpa [TreeVertex.movePositions] using h2,
    ?_, ?_⟩
  · intro o ho
    simp only [TreeVertex.movePositions, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    have := h3 o' ho'
    cases o' <;> simp_all
  · rw [positions_movePositions]
    exact List.Pairwise.map _ (fun a b h => hf a b h) h4

/-- Transporting a vertex without grows before a position gives a vertex without grows. -/
theorem flatVertex_transportBefore (L : ℕ) (g : G) (x : TreeVertex S G) (hx : FlatVertex x) :
    FlatVertex (x.transportBefore act L g) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨by simpa [TreeVertex.transportBefore] using h1, by simpa [TreeVertex.transportBefore] using h2,
    ?_, ?_⟩
  · intro o ho
    simp only [TreeVertex.transportBefore, List.mem_mapIdx] at ho
    obtain ⟨j, hj, rfl⟩ := ho
    have := h3 _ (List.getElem_mem hj)
    cases h : x.outputs[j] <;> simp_all
  · rw [positions_transportBefore]
    exact h4

/-- Reading at a position of a vertex without grows gives a vertex without grows. -/
theorem flatVertex_readAt (p i : ℕ) (x : TreeVertex S G) (hx : FlatVertex x) :
    FlatVertex (x.readAt p i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨by simpa [TreeVertex.readAt] using h1, by simpa [TreeVertex.readAt] using h2, ?_, ?_⟩
  · intro o ho
    simp only [TreeVertex.readAt, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    have := h3 o' ho'
    cases o' <;> simp_all
  · rw [positions_readAt]
    exact h4

/-- **The vertices of a tree state without grows are flat.** -/
theorem flatVertex_treeVertices {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) :
    ∀ ℓ : Expr.Labels G readers t, ∀ x ∈ treeVertices act t ℓ, FlatVertex x := by
  induction ht with
  | state k h =>
    intro ℓ x hx
    obtain ⟨ℓ₀, he⟩ := treeVertices_cast act h (Expr.coupon k) ℓ
    rw [he] at hx
    simp only [treeVertices, List.mem_singleton] at hx
    subst hx
    exact flatVertex_freshVertex k _ 0
  | @insert l r s k h _ ih =>
    intro ℓ x hx
    obtain ⟨ℓB, he⟩ := stepVertices_cast act (treeVertices act s ℓ.2.1) ℓ.1 h (Expr.coupon k) ℓ.2.2
    change x ∈ stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 _ ℓ.2.2 at hx
    rw [he, stepVertices_insert act _ _ k h] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact flatVertex_movePositions _ (fun a b hab => by split_ifs <;> omega) _
        (flatVertex_transportBefore act _ _ y (ih ℓ.2.1 y hy))
    · rw [List.mem_singleton] at hx
      subst hx
      exact flatVertex_freshVertex k _ _
  | @read l r a s _ ih =>
    intro ℓ x hx
    change x ∈ (treeVertices act s ℓ.2.1).map (fun y => y.readAt l.length ℓ.2.2.2.1.2.2.2.val) at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact flatVertex_readAt _ _ y (ih ℓ.2.1 y hy)
  | @juxtapose w w' s s' _ _ ih ih' =>
    intro ℓ x hx
    change x ∈ treeVertices act s ℓ.2.1 ++ (treeVertices act s' ℓ.2.2).map
      (fun y => y.movePositions fun q => q + w.length) at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih ℓ.2.1 x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact flatVertex_movePositions _ (fun a b hab => by omega) _ (ih' ℓ.2.2 y hy)

end SymPlGH.Evaluation.Odd.Record
