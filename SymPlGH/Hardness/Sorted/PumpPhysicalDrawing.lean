module

public import SymPlGH.Hardness.Sorted.PumpDrawnValue

/-!
# (Section 28): drawn atoms over masked physical labels

See Section 28. The physical labels of the Pump are read on all
native colours and masked to their shores: the label of an edge vanishes
unless its ends lie on the shores the drawing assigns to them. Then the
untyped boundary value of a drawing, every private vertex of which meets an
edge, is the value with every private vertex restricted to its shore
(`boundaryGraphValue_masked`); with the charged reading of the labels, it is
the class-level weighted value of the drawing with the normalized phase
moments, up to the widths (`drawnPhysical_eq_typedWeightedValue`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open Finset PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement SymPlGH.Hardness.Sorted.Thread
open scoped BigOperators Classical

/-- **Masked labels**: if every label vanishes off the shores of the ends
of its edge and every private vertex meets an edge, the untyped boundary
value restricts every private vertex to its shore. -/
theorem boundaryGraphValue_masked {K : Type} [CommRing K] {I V E C : Type} [Fintype V]
    [Fintype E] [Fintype C] (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (tagC : C → Fin 2) (side : I ⊕ V → Fin 2) (z : I → C)
    (hW : ∀ (f : V → C) ε, W ε (Sum.elim z f (G.src ε)) (Sum.elim z f (G.dst ε)) ≠ 0 →
      tagC (Sum.elim z f (G.src ε)) = side (G.src ε) ∧
        tagC (Sum.elim z f (G.dst ε)) = side (G.dst ε))
    (hinc : ∀ v : V, ∃ ε, G.src ε = .inr v ∨ G.dst ε = .inr v) :
    boundaryGraphValue G W (fun _ => 1) z =
      ∑ f : V → C, (∏ v, if tagC (f v) = side (.inr v) then (1 : K) else 0) *
        ∏ ε, W ε (Sum.elim z f (G.src ε)) (Sum.elim z f (G.dst ε)) := by
  unfold boundaryGraphValue
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_const_one, one_mul]
  by_cases good : ∀ v, tagC (f v) = side (.inr v)
  · simp [good]
  · obtain ⟨v, hv⟩ := not_forall.mp good
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
    obtain ⟨ε, hε⟩ := hinc v
    refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
    by_contra hne
    obtain ⟨hs, hd⟩ := hW f ε hne
    rcases hε with h | h
    · rw [h] at hs
      exact hv hs
    · rw [h] at hd
      exact hv hd

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- **The physical value of a drawn atom over masked labels** (Theorem 28.6):
when every label reads, on the ends of its edges, as the shore mask times
the charged class table, the untyped boundary value of the drawing, times
`w (1 - side v)` at every private vertex, is the class-level weighted value
with the normalized phase moments at the classes of the ports. -/
theorem drawnPhysical_eq_typedWeightedValue (w : Fin 2 → ℕ) {I V E : Type} [Fintype I]
    [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (I ⊕ V) E) {b : ℕ} (kind : E → Fin b)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (side : I ⊕ V → Fin 2)
    (hM : ∀ ε x y, F.complexEmbedding (M (kind ε) x y) =
      (if nativeColourTag x = side (G.src ε) ∧ nativeColourTag y = side (G.dst ε) then 1 else 0) *
        (((nativeAmplitude D x / nativeAmplitude D y) ^ charge (kind ε) : ℂˣ) : ℂ) *
          tables (kind ε) (D.quotientClass x) (D.quotientClass y))
    (hinc : ∀ v : V, ∃ ε, G.src ε = .inr v ∨ G.dst ε = .inr v)
    (z : I → Fin (l + r)) (hz : ∀ i, nativeColourTag (z i) = side (.inl i))
    (hbal : ∀ i, (D.period : ℤ) ∣ MultiGraph.chargeDivergence G (fun ε => charge (kind ε)) (.inl i))
    {S : Type} (tag : Fin q → S) (sort : I ⊕ V → S) (s₀ : S) (htag : ∀ c, tag c = s₀)
    (hsort : ∀ v, sort v = s₀) :
    (∏ v, (w (1 - side (.inr v)) : ℂ)) *
        F.complexEmbedding (boundaryGraphValue G (fun ε => M (kind ε)) (fun _ => 1) z) =
      typedWeightedValue G (fun ε => tables (kind ε)) tag sort
        (fun v => phaseMoment D w (side (.inr v))
          (MultiGraph.chargeDivergence G (fun ε => charge (kind ε)) (.inr v)))
        (D.quotientClass ∘ z) := by
  rw [← physical_eq_typedWeightedValue D w G kind tables charge (fun v => side (.inr v)) z hbal tag
    sort s₀ htag hsort]
  congr 1
  have hW : ∀ (f : V → Fin (l + r)) ε,
      F.complexEmbedding (M (kind ε) (Sum.elim z f (G.src ε)) (Sum.elim z f (G.dst ε))) ≠ 0 →
        nativeColourTag (Sum.elim z f (G.src ε)) = side (G.src ε) ∧
          nativeColourTag (Sum.elim z f (G.dst ε)) = side (G.dst ε) := by
    intro f ε hne
    rw [hM] at hne
    by_contra hcon
    exact hne (by simp [hcon])
  have hval : F.complexEmbedding (boundaryGraphValue G (fun ε => M (kind ε)) (fun _ => 1) z) =
      boundaryGraphValue G (fun ε x y => F.complexEmbedding (M (kind ε) x y)) (fun _ => 1) z := by
    unfold boundaryGraphValue
    simp [map_sum, map_prod]
  rw [hval]
  refine (boundaryGraphValue_masked (K := ℂ) G (fun ε x y => F.complexEmbedding (M (kind ε) x y))
    nativeColourTag side z hW hinc).trans ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases good : ∀ v, nativeColourTag (f v) = side (.inr v)
  · have htag' : ∀ u, nativeColourTag (Sum.elim z f u) = side u := by
      intro u
      rcases u with i | v
      · exact hz i
      · exact good v
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [hM]
    simp [htag']
  · obtain ⟨v, hv⟩ := not_forall.mp good
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul, zero_mul]

end SymPlGH.Hardness.Sorted.Pump
