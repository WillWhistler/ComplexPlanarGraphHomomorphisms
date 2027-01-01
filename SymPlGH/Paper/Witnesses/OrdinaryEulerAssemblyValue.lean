module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerAssemblyFactor
public import SymPlGH.Paper.Witnesses.OrdinaryEulerFormula
public import SymPlGH.Paper.Witnesses.OrdinaryEulerAssemblyOddFree

/-!
# The pinned ordinary value from the sorted value, in one field

Ordinary sheets with all odd moments zero, for Theorem 48.2. Let `I` be a pinned plane input
with consistent pins and every free vertex of even degree, and let `J` be `I` with the paths
through the pins of odd degree (all degrees of `J` are even). In a field `E` into which both
coefficient fields embed compatibly with their complex embeddings, the pinned ordinary value of
`I` is

  `Z_M(I) = c^{|E_J|} · √n^{-l₂} · payment^{l₃} · Z_B(sortedInput J) / (C · (n / payment)^{l₁} · ∏
  κ)`,

where `C` is the product of the entries of the new edges at the prescribed colours, and every
scalar is read from the plain data of `I` and `J` (`iota_pinnedValue_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix

variable {q : ℕ}

namespace PinnedFaceInput

theorem ne_zero_of_torsion {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨n, hn, h1⟩ := h
  rw [zero_pow hn.ne'] at h1
  exact zero_ne_one h1

theorem table_ne_zero (P : Presentation q) (L : OrdLift P) (x y : Fin q) :
    P.field.complexEmbedding (P.interaction.table x y) ≠ 0 := by
  rw [L.entry]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero L.scale_ne_zero ?_) ?_) ?_
  · exact ne_zero_of_torsion (L.rowPhase_torsion x)
  · exact ne_zero_of_torsion (L.colPhase_torsion y)
  · exact ne_zero_of_torsion (L.core_torsion _ _)

theorem edgeListProd_ne_zero (P : Presentation q) (L : OrdLift P) [Inhabited (Fin q)] {N : ℕ}
    (σ : Fin N → Fin q) (l : List (ℕ × ℕ)) :
    P.field.complexEmbedding (edgeListProd (Matrix.of P.interaction.table) σ l) ≠ 0 := by
  unfold edgeListProd
  rw [map_list_prod, List.map_map]
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨e, -, he⟩ := List.mem_map.mp h
  exact table_ne_zero P L _ _ he

theorem sortedFactor_ne_zero (P : Presentation q) (L : OrdLift P) (J : PinnedFaceInput q)
    (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) (period T₂ : ℕ)
    (v : Fin (J.queryJ even period).val.leftVertices) : J.sortedFactor P L even period T₂ v ≠
        0 := by
  have hs : (Real.sqrt L.order : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt L.order := Real.sqrt_pos.mpr (by exact_mod_cast L.order_pos)
    exact_mod_cast this.ne'
  unfold sortedFactor
  rcases (J.readJ even).left.symm v with u | b
  · simp only [Sum.elim_inl]
    cases J.pinOf u with
    | none => exact pow_ne_zero _ hs
    | some y => exact pow_ne_zero _ (ne_zero_of_torsion (L.rowPhase_torsion y))
  · exact mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') (pow_ne_zero _ hs)

theorem half_period_pos {P : Presentation q} (L : OrdLift P) : 0 < L.period / 2 := by
  have := (L.toPeriodicLift).period_pos
  obtain ⟨k, hk⟩ := lift_period_even L
  omega

/-- **The pinned ordinary value in the common field** (for Theorem 48.2): for consistent pins,
pins present and every free vertex of even degree, the pinned ordinary value of `I` is the
sorted value on the sorted input of `I` with its paths, times the scalars read from the plain
data. -/
theorem iota_pinnedValue_eq (P : Presentation q) {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order) (frt : (EdgeProblem.ordinary P).FRT)
    (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
    (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) (tri : TriangleLaw L.core G)
    (period : ℕ) (hp : 2 ≤ period) (payment : ℂ) (live : payment ≠ 0)
    (bundle : ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1))
    (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
    {Ek : Type} [Field Ek] (emb : Ek →+* ℂ) (ιP : P.field.K →+* Ek) (ιF : F.K →+* Ek)
    (readP : ∀ x, emb (ιP x) = P.field.complexEmbedding x)
        (readF : ∀ x, emb (ιF x) = F.complexEmbedding x)
    (cE sqE payE nE rsE : Ek) (hcE : emb cE = L.scale) (hsqE : emb sqE = (Real.sqrt L.order : ℂ))
    (hpayE : emb payE = payment) (hnE : emb nE = (L.order : ℂ)) (hrsE : emb rsE = (L.rowSize : ℂ))
    (phasePow : ℕ → ℕ → Ek) (sqPow : ℕ → Ek)
    (hphase : ∀ y (hy : y < q) k, emb (phasePow y k) = L.rowPhase ⟨y, hy⟩ ^ k)
    (hsq : ∀ k < L.period / 2, emb (sqPow k) = (Real.sqrt L.order : ℂ) ^ k)
    (table : ℕ → ℕ → Ek)
    (htable : ∀ a b (ha : a < q) (hb : b < q), table a b = ιP (P.interaction.table ⟨a, ha⟩ ⟨b, hb⟩))
    (I : PinnedFaceInput q) (hc : I.Consistent)
    (hfree : ∀ v, I.pinOf v = none → ¬ Odd ((codeGraph I.graph I.valid).degree v))
        (hpin : I.pins ≠ []) :
    ιP (pinnedValue P I) =
      (cE ^ (QueryRaw.graphOf (I.pathInput (oddMarks I)).pathsData).edges.length *
          (sqE⁻¹ ^ (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.2.1 *
            payE ^ (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.2.2) *
          ιF (pinnedValue (EdgeProblem.sorted F B).member.2
            ((I.pathInput (oddMarks I)).sortedInput (I.even_pathInput hfree) period
                (L.period / 2) hp hpin
              L.order))) /
        (EulerRaw.pathProd table I.graph.edges.length (I.pathInput (oddMarks I)).pathsData *
          ((nE / payE) ^ (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.1 *
            EulerRaw.factorProd phasePow sqPow rsE L.period period (L.period / 2)
              (I.pathInput (oddMarks I)).pathsData)) := by
  obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hpin
  let _ : Inhabited (Fin q) := ⟨p.2⟩
  have evenJ := I.even_pathInput hfree
  have hJI := I.pinnedValue_pathInput (oddMarks I) P hc
  have hform := pinnedValue_formula P hdiag h2 frt G Λ hΛ hGu hcol tri period hp payment live bundle
      F B hB
    (I.pathInput (oddMarks I)) evenJ hc hpin
  have hled := (I.pathInput (oddMarks I)).emitted_pathsData evenJ
  have hfac := factorProd_pathsData emb P L phasePow sqPow rsE hphase (L.period / 2)
      (half_period_pos L)
    hsq hrsE (I.pathInput (oddMarks I)) evenJ period
  have hpath := I.pathProd_pathsData P ιP table htable
  have hE := (I.pathInput (oddMarks I)).graphOf_pathsData
  have hs : (Real.sqrt L.order : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt L.order := Real.sqrt_pos.mpr (by exact_mod_cast L.order_pos)
    exact_mod_cast this.ne'
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have hC := edgeListProd_ne_zero P L I.pinColour (I.newEdges (oddMarks I))
  have hK : (∏ v, (I.pathInput (oddMarks I)).sortedFactor P L evenJ period (L.period / 2) v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ =>
    sortedFactor_ne_zero P L (I.pathInput (oddMarks I)) evenJ period (L.period / 2) v
  have hD : EulerRaw.pathProd table I.graph.edges.length (I.pathInput (oddMarks I)).pathsData *
      ((nE / payE) ^ (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.1 *
        EulerRaw.factorProd phasePow sqPow rsE L.period period (L.period / 2)
          (I.pathInput (oddMarks I)).pathsData) ≠ 0 := by
    intro h0
    have := congrArg emb h0
    rw [map_zero, map_mul, map_mul, map_pow, map_div₀, hpath, readP, hnE, hpayE, hfac] at this
    exact mul_ne_zero hC (mul_ne_zero (pow_ne_zero _ (div_ne_zero hn live)) hK) this
  rw [eq_div_iff hD]
  apply emb.injective
  simp only [map_mul, map_pow, map_div₀, map_inv₀, hpath, readP, hcE, hsqE, hpayE, hnE, hfac]
  erw [readF]
  rw [hled, hE]
  dsimp only at hform
  rw [hJI, map_mul] at hform
  linear_combination hform

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
