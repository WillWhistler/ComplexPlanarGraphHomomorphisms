module

public import SymPlGH.Paper.Classification.Theorems

/-!
# Lemma 25.8 (value form), for every normal form and every Hadamard part

The problem of a nonbipartite block is `#P`-hard, or the block has a normal form. For every
normal form of a nonbipartite block and every Hadamard part `D` of that normal form, the
problems of the block and of `D` reduce to each other, and
`Z(G) = c^{|E|} ∏_v r(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)` for every finite multigraph `G`,
planar or not, with couplings `κ_j` different from `0`, `±1`, `±i`. For a bipartite block the
same holds, with the formula on every bipartite multigraph with named sides. The statement is
Theorem 25.7 (Theorem B (1)) with Theorem B (2) and Theorem B (3).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-- **Lemma 25.8**, nonbipartite blocks: the problem of the block is `#P`-hard or the block has
a normal form; and for every normal form `F` and every Hadamard part `D` of `F` (the matrix of
a presentation `Q`), the problems of the block and of `D` reduce to each other, the couplings
are different from `0`, `±1`, `±i`, and the value formula holds on every finite multigraph. -/
theorem lemma25_8_nonbipartite (q : ℕ) (P : Presentation q) (hq : 0 < q)
    (hz : ∀ x y, P.denotation.table x y ≠ 0) :
    (IsTuringHard P ∨ HasNormalForm P.denotation.table) ∧
    ∀ (F : NormalForm P.denotation.table) (n : ℕ) (Q : Presentation n)
      (S : HadamardPart F Q.denotation.table),
      Reduces P Q ∧ Reduces Q P ∧
      (∀ j, F.coupling j ≠ 0 ∧ F.coupling j ^ 4 ≠ 1) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E),
        graphValue G P.denotation.table =
          F.scale ^ Fintype.card E *
            (∏ v, F.twins.localFactor S.factor (degree G v)) *
            (∏ j, signedIsingSum G
              (fun v => F.twins.signVector (degree G v) j) (F.coupling j)) *
            graphValue G Q.denotation.table := by
  refine ⟨?_, fun F n Q S => ?_⟩
  · by_cases hard : IsTuringHard P
    · exact .inl hard
    · exact .inr (by
        by_contra hno
        exact hard (theorem_b1.1 q P hq hz hno))
  · obtain ⟨h1, h2⟩ := theorem_b3.1 q P hq hz F n Q ⟨S⟩
    exact ⟨h1, h2, fun j => ⟨F.coupling_ne_zero j, F.coupling_pow_four_ne_one j⟩,
      fun V E _ _ G => value_formula F S G⟩

/-- **Lemma 25.8**, bipartite blocks: the problem of the block (that of `double B`) is
`#P`-hard or `B` has a normal form; and for every normal form `F` of `B` and every Hadamard
part `D` of `F` (its problem that of a presentation `Q` of `double D`), the problems reduce to
each other, the couplings are different from `0`, `±1`, `±i`, and the value formula holds on
every bipartite multigraph with named sides, with the local factors and sign vectors of the
rows at the left vertices and those of the columns at the right vertices. -/
theorem lemma25_8_bipartite (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r))
    (hl : 0 < l) (hr : 0 < r) (hz : ∀ x y, B x y ≠ 0) (h : P.denotation.table = double B) :
    (IsTuringHard P ∨ HasBipartiteNormalForm B) ∧
    ∀ (F : BipartiteNormalForm B) (l' r' : ℕ) (D : Fin l' → Fin r' → Qbar)
      (Q : Presentation (l' + r')) (S : BipartiteHadamardPart F D),
      Q.denotation.table = double D →
      Reduces P Q ∧ Reduces Q P ∧
      (∀ j, F.coupling j ≠ 0 ∧ F.coupling j ^ 4 ≠ 1) ∧
      ∀ (VL VR E : Type) [Fintype VL] [Fintype VR] [Fintype E]
        (left : E → VL) (right : E → VR),
        sidedValue left right B =
          F.scale ^ Fintype.card E *
            (∏ u, F.rows.localFactor S.rowFactor
              (degree (sidedGraph left right) (.inl u))) *
            (∏ w, F.cols.localFactor S.colFactor
              (degree (sidedGraph left right) (.inr w))) *
            (∏ j, signedIsingSum (sidedGraph left right)
              (fun v => Sum.elim
                (fun _ => F.rows.signVector (degree (sidedGraph left right) v) j)
                (fun _ => F.cols.signVector (degree (sidedGraph left right) v) j)
                v)
              (F.coupling j)) *
            sidedValue left right D := by
  refine ⟨?_, fun F l' r' D Q S hQ => ?_⟩
  · by_cases hard : IsTuringHard P
    · exact .inl hard
    · exact .inr (by
        by_contra hno
        exact hard (theorem_b1.2 l r B P hl hr hz h hno))
  · obtain ⟨h1, h2⟩ := theorem_b3.2 l r B P hl hr hz h F l' r' D Q hQ ⟨S⟩
    exact ⟨h1, h2, fun j => ⟨F.coupling_ne_zero j, F.coupling_pow_four_ne_one j⟩,
      fun VL VR E _ _ _ left right => value_formula_bipartite F S left right⟩

/-- **Lemma 25.8**, both kinds of block. -/
theorem lemma25_8 :
    (∀ (q : ℕ) (P : Presentation q), 0 < q → (∀ x y, P.denotation.table x y ≠ 0) →
      (IsTuringHard P ∨ HasNormalForm P.denotation.table) ∧
      ∀ (F : NormalForm P.denotation.table) (n : ℕ) (Q : Presentation n)
        (S : HadamardPart F Q.denotation.table),
        Reduces P Q ∧ Reduces Q P ∧
        (∀ j, F.coupling j ≠ 0 ∧ F.coupling j ^ 4 ≠ 1) ∧
        ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E),
          graphValue G P.denotation.table =
            F.scale ^ Fintype.card E *
              (∏ v, F.twins.localFactor S.factor (degree G v)) *
              (∏ j, signedIsingSum G
                (fun v => F.twins.signVector (degree G v) j) (F.coupling j)) *
              graphValue G Q.denotation.table) ∧
    (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
      0 < l → 0 < r → (∀ x y, B x y ≠ 0) → P.denotation.table = double B →
      (IsTuringHard P ∨ HasBipartiteNormalForm B) ∧
      ∀ (F : BipartiteNormalForm B) (l' r' : ℕ) (D : Fin l' → Fin r' → Qbar)
        (Q : Presentation (l' + r')) (S : BipartiteHadamardPart F D),
        Q.denotation.table = double D →
        Reduces P Q ∧ Reduces Q P ∧
        (∀ j, F.coupling j ≠ 0 ∧ F.coupling j ^ 4 ≠ 1) ∧
        ∀ (VL VR E : Type) [Fintype VL] [Fintype VR] [Fintype E]
          (left : E → VL) (right : E → VR),
          sidedValue left right B =
            F.scale ^ Fintype.card E *
              (∏ u, F.rows.localFactor S.rowFactor
                (degree (sidedGraph left right) (.inl u))) *
              (∏ w, F.cols.localFactor S.colFactor
                (degree (sidedGraph left right) (.inr w))) *
              (∏ j, signedIsingSum (sidedGraph left right)
                (fun v => Sum.elim
                  (fun _ => F.rows.signVector (degree (sidedGraph left right) v) j)
                  (fun _ => F.cols.signVector (degree (sidedGraph left right) v) j)
                  v)
                (F.coupling j)) *
              sidedValue left right D) :=
  ⟨lemma25_8_nonbipartite, lemma25_8_bipartite⟩

end SymPlGH.Classification
