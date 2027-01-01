module

public import SymPlGH.Paper.LiftingGadgetsHost

/-!
# The piece of one occurrence of a weight (Lemma 11.5)

For a side `s`, a degree `d ≥ 1` and a multiplicity `J ≥ 1`, at a period `N`, the piece
`occurrencePiece` is the hub `u` joined to the root by a link (bundles `J`, `(N - 1) J`) and a second
path (bundles `a = J (d + N - 1)`, `(N - 1) a`), with `J` new vertices at `u`, each joined to `u` by
`d` equality paths. The hub, the middle vertices and the vertices of the equality paths are neutral;
the new vertices have the degree `d`.

`exists_occurrencePiece`: the piece exists, its root has the degree `(N - 1) J + (N - 1) a`, and its
value at the index `b` of the root is
`t_s ∑_c L(c, b) S(c, b) ((m t')^d μ_c(d))^J`, with `L` and `S` the sums over the middle vertices of
the link and of the second path.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **The piece of one occurrence.** -/
theorem exists_occurrencePiece {N : ℕ} (hN : T.IsPeriod N) (s : Fin 2) {d : ℕ} (hd : 1 ≤ d) (J : ℕ) :
    ∃ P : RootedPiece s, P.rootDegree = (N - 1) * J + (N - 1) * (J * (d + N - 1)) ∧
      ∀ b, P.occurrenceValue T b = (T.sideSize s : Qbar) * ∑ c : Fin T.order,
        ((∑ w, (T.sideSize (swapSide s) : Qbar) * readSides T.core s (swapSide s) c w ^ J *
            readSides T.core s (swapSide s) b w ^ ((N - 1) * J)) *
          ∑ w, (T.sideSize (swapSide s) : Qbar) * readSides T.core s (swapSide s) c w ^ (J * (d + N - 1)) *
            readSides T.core s (swapSide s) b w ^ ((N - 1) * (J * (d + N - 1)))) *
          (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d * T.sideMoment s c d) ^ J := by
  have Npos := hN.pos
  have h₁ : N ∣ J + (N - 1) * J := ⟨J, by
    rcases N with _ | N; · omega
    simp only [Nat.add_sub_cancel]; ring⟩
  have h₂ : N ∣ J * (d + N - 1) + (N - 1) * (J * (d + N - 1)) := ⟨J * (d + N - 1), by
    rcases N with _ | N; · omega
    simp only [Nat.add_sub_cancel]; ring⟩
  obtain ⟨V, E, iV, iE, G, sort, draw, sides, bip, deg0, deg1, inner, val⟩ :=
    T.exists_hubThetas hN s hd J ((N - 1) * J) (J * (d + N - 1)) ((N - 1) * (J * (d + N - 1))) h₁ h₂ J
  have hs : ∀ u : Fin 2 ⊕ V, Sum.elim (fun _ => s)
      (Sum.elim (fun _ => s) (fun v => sort (.inr v))) (twoToRootedVertex u) = sort u := by
    rintro (i | v)
    · rw [sides i]; fin_cases i <;> simp [twoToRootedVertex]
    · rfl
  let P : RootedPiece s :=
    { W := Unit ⊕ V
      F := E
      graph := twoToRooted G
      sort := Sum.elim (fun _ => s) (fun v => sort (.inr v))
      drawing := twoToRooted_drawing G draw
      bipartite := fun f => by
        change Sum.elim (fun _ => s) _ (twoToRootedVertex (G.src f)) ≠
          Sum.elim (fun _ => s) _ (twoToRootedVertex (G.dst f))
        rw [hs, hs]; exact bip f }
  have neutralU : N ∣ vertexDegree G (.inl 0) := by
    rw [deg0]
    refine ⟨J * (d + 1), ?_⟩
    rcases N with _ | N; · omega
    rcases d with _ | d; · omega
    have e1 : d + 1 + (N + 1) - 1 = d + 1 + N := by omega
    have e2 : N + 1 - 1 = N := by omega
    rw [e1, e2]
    ring
  refine ⟨P, ?_, fun b => ?_⟩
  · show vertexDegree (twoToRooted G) (twoToRootedVertex (.inl 1)) = _
    rw [vertexDegree_twoToRooted, deg1]
  · have hw : P.weights T = Sum.elim (fun _ c => T.sideMoment s c (vertexDegree G (.inl 0)))
        (fun v i => T.sideMoment (sort (.inr v)) i (vertexDegree G (.inr v))) := by
      funext w i
      rcases w with u | v
      · show T.sideMoment s i (vertexDegree (twoToRooted G) (twoToRootedVertex (.inl 0))) = _
        rw [vertexDegree_twoToRooted]; rfl
      · show T.sideMoment (sort (.inr v)) i (vertexDegree (twoToRooted G) (twoToRootedVertex (.inr v))) = _
        rw [vertexDegree_twoToRooted]; rfl
    have v1 : P.occurrenceValue T b = sidedRootValue T.core (twoToRooted G) (sort (.inl 1))
        (Sum.elim (fun _ => sort (.inl 0)) (fun v => sort (.inr v)))
        (Sum.elim (fun _ c => T.sideMoment s c (vertexDegree G (.inl 0)))
          (fun v i => T.sideMoment (sort (.inr v)) i (vertexDegree G (.inr v)))) b := by
      unfold RootedPiece.occurrenceValue
      rw [hw, sides 1, sides 0]
    rw [v1, sidedRootValue_twoToRooted, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [T.sideMoment_of_period_dvd hN s c neutralU, ← sidedClassValue_eq_gadgetInstanceValue, val,
      sidedClassValue_eq_gadgetInstanceValue, gadgetInstanceValue_hub]
    simp only [hubSort, Sum.elim_inr, hub_degree_mid₁, hub_degree_mid₂,
      T.sideMoment_of_period_dvd hN (swapSide s) _ h₁, T.sideMoment_of_period_dvd hN (swapSide s) _ h₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]

end TwinnedHadamardBlock

end SymPlGH.Paper
