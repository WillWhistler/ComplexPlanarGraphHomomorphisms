module

public import SymPlGH.Paper.OddPartTypePrinted
public import SymPlGH.Paper.LinesLemmas
public import SymPlGH.Paper.TypeGivesConditionF

/-!
# Finite type of the two-power part gives finite type of `Ψ` (Theorem 11.1(b), "if")

In the standing hypothesis of Section 11 (the splitting `H = χ ⊗ C`, the moments in
product form `μ_d = c_d g_d f_d` with `g_d` of the form (Q) and `f_d` taking the values
`0` and `2^t`th roots of unity), the value of a gadget of `Ψ` at colours `x` of its
terminals is a number times the phases of the terminals to their degrees times the
value of the gadget of the odd part at the odd coordinates of the classes of `x`
times the value of the gadget of `𝒲` at their two-power coordinates (Lemmas 6.1 and
11.2). The odd part has finite type (Lemma 11.3); so finite type of `𝒲` gives finite
type of `Ψ`.

* `TwinnedHadamardBlock.finiteTypeBlock_of_twoPart`: the "if" half of
  Theorem 11.1(b).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

private theorem blockGadgetValue_eq_zero_of_not_fits'' {a b : ℕ} {B : Fin a → Fin b → Qbar} {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin a ⊕ Fin b)
    (hx : ¬ ∀ i, SymPlGH.FiniteType.shoreOf (x i) = sort (.inl i)) :
    blockGadgetValue (Matrix.of B) G sort x = 0 := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  unfold blockGadgetValue
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  split_ifs with hfi
  · refine absurd ?_ hi
    rw [← hfi]
    have := f.2 (.inl i)
    rcases h : f.val (.inl i) <;> rw [h] at this <;> exact this
  · rfl

/-- The linear map of repeated terminals. -/
def identifyLin {K D : Type} [Field K] [Fintype D] {n m : ℕ} (occ : Fin n → Fin m) :
    ((Fin m → D) → K) →ₗ[K] ((Fin n → D) → K) where
  toFun := identifyTerminals occ
  map_add' T T' := by
    funext x; simp only [identifyTerminals, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    funext x; simp only [identifyTerminals, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **Theorem 11.1(b), "if".** In the standing hypothesis of Section 11, if the
two-power part `𝒲` has finite type, then `Ψ` has finite type. -/
theorem finiteTypeBlock_of_twoPart {N : ℕ} (hN : T.IsPeriod N) {oddPeriod t : ℕ}
    (period : N = oddPeriod * 2 ^ t) (ht : 0 < t) {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    {G : Type} [CommGroup G] [Fintype G] (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ x y, Cm x y ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (hW : (twoPart Cm ht hadC innerRoots f froot).FiniteType) :
    FiniteTypeBlock (Matrix.of Ψ) := by
  intro k p occ _ word
  refine lines_finite_image (identifyLin occ) ?_
  apply lines_finite_of_map SymPlGH.Bridge.qbarComplexEmbedding
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  let W := twoPart Cm ht hadC innerRoots f froot
  let eT : Fin p → (Fin T.order ≃ Fin m × Fin n) := fun i => if word i = 0 then row else column
  -- the two coordinates of the classes of the terminals
  let Θ : ((Fin p → Fin m) → ℂ) →ₗ[ℂ] ((Fin p → Fin n) → ℂ) →ₗ[ℂ] ((Fin p → Fin T.order) → ℂ) :=
    LinearMap.mk₂ ℂ (fun a b γ => a (fun i => (eT i (γ i)).1) * b (fun i => (eT i (γ i)).2))
      (fun a a' b => by funext γ; simp [add_mul]) (fun s a b => by funext γ; simp [mul_assoc])
      (fun a b b' => by funext γ; simp [mul_add]) (fun s a b => by funext γ; simp; ring)
  -- the phases of the terminals at the degrees `δ` and the classes of the colours
  let L : (Fin p → Fin N) → ((Fin p → Fin T.order) → ℂ) →ₗ[ℂ] ((Fin p → Fin l ⊕ Fin r) → ℂ) :=
    fun δ =>
    { toFun := fun F x => (if ∀ i, SymPlGH.FiniteType.shoreOf (x i) = word i then (1 : ℂ) else 0) *
        (∏ i, φ (T.colourPhase (x i)) ^ (δ i : ℕ)) * F (fun i => T.colourClass (x i))
      map_add' := fun F F' => by funext x; simp [mul_add]
      map_smul' := fun s F => by funext x; simp; ring }
  let Odd := {F : (Fin p → Fin m) → ℂ | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (Gr : MultiGraph (Fin p ⊕ V) E) (sort : V → Fin 2) (w : V → Fin m → Qbar),
    (∀ e, Sum.elim word sort (Gr.src e) ≠ Sum.elim word sort (Gr.dst e)) ∧
    (∀ v, IsQuadraticMark (fun h : OddPair G => φ (w v (oddIndex oddRows oddColumns (sort v) h)))) ∧
    F = fun αT => φ (gadgetInstanceValue χ Gr (Sum.elim word sort) w αT)}
  have hOdd := oddGadget_lines_finite χ (oddRows := oddRows) (oddColumns := oddColumns) read word
  let Two : (Fin p → Fin N) → Set ((Fin p → Fin n) → ℂ) := fun δ =>
    {T' | ∃ Γ : WeightedGadget W p, (∀ e, Γ.side (Γ.graph.src e) ≠ Γ.side (Γ.graph.dst e)) ∧
      (∀ i, Γ.side (.inl i) = word i) ∧
      (∀ i, ((vertexDegree Γ.graph (.inl i) : ℕ) : ZMod (2 ^ t)) = ((δ i : ℕ) : ZMod (2 ^ t))) ∧
      T' = Γ.value}
  have hTwo (δ : Fin p → Fin N) := hW p word (fun i => ((δ i : ℕ) : ZMod (2 ^ t)))
  have hδ (δ : Fin p → Fin N) := lines_finite_image (L δ) (lines_finite_mul Θ hOdd (hTwo δ))
  refine ((Set.finite_iUnion hδ).insert ⊥).subset ?_
  rintro _ ⟨_, ⟨_, ⟨V, E, _, _, Gr, ⟨dr⟩, sort, rfl⟩, rfl⟩, rfl⟩
  by_cases bip : ∀ e, Sum.elim word sort (Gr.src e) ≠ Sum.elim word sort (Gr.dst e)
  · let deg : Fin p ⊕ V → ℕ := fun u => vertexDegree Gr u
    let δ : Fin p → Fin N := fun i => ⟨deg (.inl i) % N, Nat.mod_lt _ hN.pos⟩
    let cv : V → Qbar := fun v => if sort v = 0 then c (deg (.inr v)) else c' (deg (.inr v))
    let gv : V → Fin m → Qbar := fun v => if sort v = 0 then g (deg (.inr v)) else g' (deg (.inr v))
    let fv : V → Fin n → Qbar := fun v => if sort v = 0 then f 0 (deg (.inr v)) else f 1 (deg (.inr v))
    let a : (Fin p → Fin m) → ℂ := fun αT => φ (gadgetInstanceValue χ Gr (Sum.elim word sort) gv αT)
    let b : (Fin p → Fin n) → ℂ := fun xT => φ (gadgetInstanceValue Cm Gr (Sum.elim word sort) fv xT)
    let κ : ℂ := φ T.scale ^ Fintype.card E * φ (∏ v, cv v)
    have key : (fun x => φ (blockGadgetValue (Matrix.of Ψ) Gr (Sum.elim word sort) x)) =
        κ • L δ (Θ a b) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, L, Θ, LinearMap.mk₂_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases fits : ∀ i, SymPlGH.FiniteType.shoreOf (x i) = word i
      · rw [T.blockGadgetValue_eq_sidedClassValue Gr _ x fits,
          T.sidedClassValue_factor χ Cm row column tensor c c' g g' (f 0) (f 1) left right Gr _ _,
          ite_eq_left fits]
        have hph (i : Fin p) : φ (T.colourPhase (x i)) ^ deg (.inl i) =
            φ (T.colourPhase (x i)) ^ ((δ i : ℕ)) := by
          rw [← map_pow, ← map_pow]
          congr 1
          conv_lhs => rw [← Nat.mod_add_div (deg (.inl i)) N]
          rw [pow_add, pow_mul, T.colourPhase_pow_period hN, one_pow, mul_one]
        simp only [map_mul, map_pow, map_prod, ← hph]
        simp only [a, b, cv, gv, fv, eT, deg, κ, Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
          map_prod]
        ring_nf
        rfl
      · rw [blockGadgetValue_eq_zero_of_not_fits'' Gr _ x fits, ite_eq_right fits]
        simp
    have aOdd : a ∈ Odd := by
      refine ⟨V, E, inferInstance, inferInstance, Gr, sort, gv, bip, fun v => ?_, rfl⟩
      by_cases hs : sort v = 0
      · have : (fun h : OddPair G => φ (gv v (oddIndex oddRows oddColumns (sort v) h))) =
            fun h => φ (g (deg (.inr v)) (oddRows.symm h.1.toMul)) := by
          funext h; simp [gv, oddIndex, hs]
        rw [this]
        exact (gq _).comp (AddMonoidHom.mk' (fun h : OddPair G => h.1) fun _ _ => rfl)
      · have : (fun h : OddPair G => φ (gv v (oddIndex oddRows oddColumns (sort v) h))) =
            fun h => φ (g' (deg (.inr v)) (oddColumns.symm h.2.toMul)) := by
          funext h; simp [gv, oddIndex, hs]
        rw [this]
        exact (gq' _).comp (AddMonoidHom.mk' (fun h : OddPair G => h.2) fun _ _ => rfl)
    have bTwo : b ∈ {T' | ∃ Γ : WeightedGadget W p,
        (∀ e, Γ.side (Γ.graph.src e) ≠ Γ.side (Γ.graph.dst e)) ∧ (∀ i, Γ.side (.inl i) = word i) ∧
        (∀ i, ((vertexDegree Γ.graph (.inl i) : ℕ) : ZMod (2 ^ t)) = ((δ i : ℕ) : ZMod (2 ^ t))) ∧
        T' = Γ.value} := by
      let Γ : WeightedGadget W p :=
        { V := V, E := E, graph := Gr, drawing := ⟨dr⟩, side := Sum.elim word sort
          weight := fun v => wordWeight f (sort v) [deg (.inr v)]
          weight_mem := fun v => ⟨[deg (.inr v)], by simp [deg], rfl⟩ }
      refine ⟨Γ, bip, fun i => rfl, fun i => ?_, ?_⟩
      · rw [ZMod.natCast_eq_natCast_iff']
        show deg (.inl i) % 2 ^ t = deg (.inl i) % N % 2 ^ t
        rw [Nat.mod_mod_of_dvd _ (by rw [period]; exact dvd_mul_left _ _)]
      · funext α
        simp only [WeightedGadget.value, b, gadgetInstanceValue, map_sum, map_mul, map_prod]
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 1
        · refine Finset.prod_congr rfl fun v _ => ?_
          simp only [Γ, wordWeight, fv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one]
          by_cases hs : sort v = 0
          · simp [hs, φ]
          · have h1 : sort v = 1 := by omega
            simp [hs, h1, φ]
        · refine Finset.prod_congr rfl fun e _ => ?_
          have hb := bip e
          simp only [Γ, WeightedHadamard.read, readSides, W, twoPart, Matrix.map_apply, φ]
          rcases Fin.exists_fin_two.mp ⟨Sum.elim word sort (Gr.src e), rfl⟩ with h1 | h1 <;>
            rcases Fin.exists_fin_two.mp ⟨Sum.elim word sort (Gr.dst e), rfl⟩ with h2 | h2 <;>
            simp only [h1, h2] at hb ⊢ <;> simp at hb ⊢
    by_cases hκ : κ = 0
    · left
      show Submodule.span ℂ {fun x => φ (blockGadgetValue (Matrix.of Ψ) Gr (Sum.elim word sort) x)} = ⊥
      rw [key, hκ, zero_smul]
      exact Submodule.span_singleton_eq_bot.mpr rfl
    · right
      refine Set.mem_iUnion.mpr ⟨δ, L δ (Θ a b), ⟨Θ a b, ⟨a, aOdd, b, bTwo, rfl⟩, rfl⟩, ?_⟩
      show _ = Submodule.span ℂ {fun x => φ (blockGadgetValue (Matrix.of Ψ) Gr (Sum.elim word sort) x)}
      rw [key]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 κ hκ) _).symm
  · left
    push Not at bip
    obtain ⟨e, he⟩ := bip
    have : blockGadgetValue (Matrix.of Ψ) Gr (Sum.elim word sort) = 0 := by
      rw [← blockWeightedGadgetValue_one]
      exact blockWeightedGadgetValue_eq_zero _ Gr _ _ e he
    show Submodule.span ℂ {fun x => φ (blockGadgetValue (Matrix.of Ψ) Gr (Sum.elim word sort) x)} = ⊥
    rw [this]
    exact Submodule.span_singleton_eq_bot.mpr (funext fun x => by simp [φ])

end TwinnedHadamardBlock

end SymPlGH.Paper
