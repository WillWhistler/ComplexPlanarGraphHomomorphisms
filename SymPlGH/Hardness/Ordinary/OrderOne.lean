module

public import SymPlGH.FiniteType.SheetCriterion
public import SymPlGH.FiniteType.OrdinaryReadings

/-!
# The boundary criterion at any lift, and order one

Section 6 (at `q = 1` the edge has
rank one, giving finite type directly); order one needs no further proof.

* `ordinary_frt_iff_exactFlat_lift`: the boundary criterion
  Section 7 at the period of an arbitrary ordinary lift of the
  edge, not only the chosen one.
* `ordinary_sheet_pos`: an ordinary sheet has a colour.
* `ordinary_frt_of_order_one`: an ordinary sheet with a lift of core
  order one has FRT. Every exact-degree table is constant: by the phase
  factorization its complex image is `c^{|E|}` times the terminal phases
  to the period, which are one, times a class tensor on the single
  class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH

/-- The complex lift data of an ordinary presentation. -/
abbrev OrdLift {q : ℕ} (P : Presentation q) :=
  OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)

/-- A periodic lift on an empty shore is impossible, so an ordinary
sheet has a colour. -/
theorem ordinary_sheet_pos {q : ℕ} (P : Presentation q) (L : OrdLift P) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h := L.row_card ⟨0, L.order_pos⟩
    have : Fintype.card {x : Fin 0 // L.rowClass x = ⟨0, L.order_pos⟩} = 0 :=
      Fintype.card_eq_zero
    have := L.rowSize_pos
    omega
  · exact hq

/-- **The boundary criterion at the period of any ordinary lift**
(for Lemma 6.4). -/
theorem ordinary_frt_iff_exactFlat_lift {q : ℕ} (P : Presentation q) (L : OrdLift P) :
    (EdgeProblem.ordinary P).FRT ↔
      OrdinaryExactFlat (Matrix.of P.interaction.table) L.period :=
  EdgeProblem.frt_iff_exactFlat (.ordinary P) L.period (ordinary_sheet_pos P L)
    ⟨ordinaryEncoding_of_lift (M := Matrix.of P.interaction.table) L,
      ordinaryReadings_of_lift (M := Matrix.of P.interaction.table) L⟩

/-- At the period of a lift, the complex image of an exact-degree table
is the class tensor of the two class labels times `c^{|E|}`. -/
theorem exactTable_image {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ}
    {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y))
    {t : Matrix (Fin q) (Fin q) K} (ht : t ∈ ordinaryExactTables M L.period) :
    ∃ (c : ℂ) (T : Fin L.order → Fin L.order → ℂ),
      ∀ x y, ι (t x y) = c * T (L.rowClass x) (L.rowClass y) := by
  obtain ⟨V, E, _, _, G, -, -, hdeg, rfl⟩ := ht
  refine ⟨L.scale ^ Fintype.card E, fun a b => ordinaryClassValue ι L G ![a, b], ?_⟩
  intro x y
  simp only [Matrix.of_apply]
  rw [ordinary_phase_factorization ι L G ![x, y]]
  have hph : ∏ i : Fin 2, L.rowPhase (![x, y] i) ^ G.degree (.inl i) = 1 := by
    rw [Fin.prod_univ_two, hdeg 0, hdeg 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [L.rowPhase_torsion' x, L.rowPhase_torsion' y, one_mul]
  rw [hph, mul_one]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- **Order one** (Lemma 6.4, Neutral opening): an ordinary sheet with a
lift of core order one has FRT. -/
theorem ordinary_frt_of_order_one {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (hord : L.order = 1) : (EdgeProblem.ordinary P).FRT := by
  rw [ordinary_frt_iff_exactFlat_lift P L]
  intro t ht p p' hp hp'
  obtain ⟨c, T, hT⟩ := exactTable_image L ht
  have hcl : ∀ x, L.rowClass x = ⟨0, by omega⟩ := fun x => Fin.ext (by
    have := (L.rowClass x).isLt
    omega)
  have heq : t p.1 p.2 = t p'.1 p'.2 := by
    apply P.field.complexEmbedding.injective
    rw [hT, hT, hcl, hcl p.2, hcl p'.1, hcl p'.2]
  have hval : t p.1 p.2 / t p'.1 p'.2 = 1 := by rw [heq]; exact div_self hp'
  beta_reduce
  rw [hval]
  exact IsOfFinOrder.one

end SymPlGH.Hardness.Ordinary
