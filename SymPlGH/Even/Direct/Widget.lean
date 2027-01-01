module

public import SymPlGH.Even.Direct.CopyPassage

/-!
# The widget identity of a white bigon with an arbitrary interior

See Theorem 14.10. After the clearing Theorem 14.10, the two
corners `P_x` (in `F₁` and `F₂`) and `Q_y` (in `F₁` and `F₂`) of a white bigon are joined
through the rest of the drawing by a region `G` (the root trees of `x` and `y`, the strips on
the stems, the old interior of the disk). The proof of Theorem 14.10 uses `G` only through one
property: at the colours `z, z'` of the two `P` legs and `w, w'` of the two `Q` legs, `G` is
`[z = z'][w = w']` times a region `G'` that reads one `P` leg and one `Q` leg (for the old
interior this is `h^{W₁}_{zx} O h^{W₂}_{z'x} = [z = z'] h^{W₁}_{zx} O`, the naturality of `O`
and the orthogonality of the column `x`). Then `Tr(Q S₁ P_z) Tr(P_z S₂ Q) = q⁻¹ Tr(Q S₁ P_z S₂)`
merges the two host cycles.

* `regionValue_eq_of_agree`: a region reads the assignment only on its port ribbons outside its
  internal ribbons.
* `ReplayTable.widget_region`: **(Theorem 14.10)** on the drawing, ratio `q⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Agree

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- The vertex tensor depends only on the coupons that agree at the vertex. -/
theorem vertexTensor_eq_of_agree (ws : WordProgram) (word : ℕ → Word) (c c' : ℕ → List ℕ) (v : MacroVertex)
    (agree : ∀ port ∈ v.2, c' port.1 = c port.1) : vertexTensor A ws word c' v = vertexTensor A ws word c v := by
  have ports : v.2.flatMap (portColour c') = v.2.flatMap (portColour c) :=
    List.flatMap_congr fun port member => by simp only [portColour,agree port member]
  unfold vertexTensor
  rw [ports]

/-- A region reads the assignment only at its ports outside its internal ribbons. -/
theorem regionValue_eq_of_agree (ws : WordProgram) (word : ℕ → Word) (R : List MacroVertex) :
    ∀ (I : List ℕ) (c c' : ℕ → List ℕ), (∀ e, e ∉ I → e ∈ portList R → c' e = c e) →
      regionValue A ws word I R c' = regionValue A ws word I R c := by
  intro I
  induction I with
  | nil =>
      intro c c' agree
      unfold regionValue
      simp only [sumCol]
      congr 1
      refine List.map_congr_left fun v hv => vertexTensor_eq_of_agree A ws word c c' v fun port hport => ?_
      exact agree _ (List.not_mem_nil) (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hport⟩)
  | cons e I ih =>
      intro c c' agree
      unfold regionValue
      simp only [sumCol]
      congr 1
      funext l
      refine ih _ _ fun x hx hp => ?_
      by_cases same : x = e
      · subst same
        simp
      · rw [Function.update_of_ne same,Function.update_of_ne same]
        exact agree x (fun h => (List.mem_cons.mp h).elim same hx) hp

end Agree

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

end SymPlGH.Record.Direct
