module

public import SymPlGH.Paper.PrintedFirstA2S11
public import SymPlGH.Paper.OddPartTypePrinted
public import SymPlGH.Paper.ReductionTypePrinted
public import SymPlGH.Paper.GaussSumNamedBipartite

/-!
# Lemmas 11.2, 11.3 and 11.4 at the printed objects

In the standing hypothesis of Section 11 for a bipartite twinned Hadamard matrix `Ψ`
with a choice `T`:

* `SymPlGH.Decision.Primary.tensor_eq_oddValue_mul_full`: Lemma 11.2. The value of a
  gadget of `(H; g ⊗ f)`, with a list of degrees at each inner vertex, at the classes of
  its terminals is the product of its value in `𝒲_odd` at the coordinates in `Ξ`, `Ξ^`
  and its value in `𝒲` at the coordinates in `[n]`.
* `SymPlGH.Paper.lemma_11_3_printed_full`: Lemma 11.3. (i) The value of every gadget of
  `𝒲_odd` is torsion; (ii) and (iii) as printed.
* `SymPlGH.TwoSorted.QuadraticTypeEvaluation.residueValue_polytime_of_quadraticType_odd_full`:
  Lemma 11.4, on every bipartite graph with named sides, planar or not, and all lists of
  weights.
-/

@[expose] public section

noncomputable section

universe u v

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open SymPlGH.Bridge
open scoped BigOperators Classical

/-- The product of a list of functions `w_d`, `d` in the list, at an index. -/
def degreeListWeight {k : ℕ} (w : ℕ → Fin k → Qbar) (ds : List ℕ) (a : Fin k) : Qbar :=
  (ds.map fun d => w d a).prod

/-- **The weights of a gadget of the odd part `𝒲_odd`** with the list of degrees `lst v`
at the inner vertex `v`: the product of the `g_d` on the left, of the `g'_d` on the right. -/
def oddListWeights {m p : ℕ} {V : Type} (g g' : ℕ → Fin m → Qbar) (sort : Fin p ⊕ V → Fin 2)
    (lst : V → List ℕ) (v : V) : Fin m → Qbar :=
  if sort (.inr v) = 0 then degreeListWeight g (lst v) else degreeListWeight g' (lst v)

/-- **The weights of a gadget of the two-power part `𝒲`** with the list of degrees `lst v`
at the inner vertex `v`: the product of the `f_d` on the left, of the `f'_d` on the right. -/
def twoListWeights {n p : ℕ} {V : Type} (f : Fin 2 → ℕ → Fin n → Qbar) (sort : Fin p ⊕ V → Fin 2)
    (lst : V → List ℕ) (v : V) : Fin n → Qbar :=
  if sort (.inr v) = 0 then degreeListWeight (f 0) (lst v) else degreeListWeight (f 1) (lst v)

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **The weights of a gadget of `(H; g ⊗ f)`** with the list of degrees `lst v` at the
inner vertex `v`: the product of the `g_d ⊗ f_d` on the left, read through `row`, and of
the `g'_d ⊗ f'_d` on the right, read through `column`. -/
def tensorListWeights {m n p : ℕ} {V : Type} (row column : Fin T.order ≃ Fin m × Fin n)
    (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar) (sort : Fin p ⊕ V → Fin 2)
    (lst : V → List ℕ) (v : V) (i : Fin T.order) : Qbar :=
  if sort (.inr v) = 0 then ((lst v).map fun d => g d (row i).1 * f 0 d (row i).2).prod
  else ((lst v).map fun d => g' d (column i).1 * f 1 d (column i).2).prod

/-- The value of a gadget of the Hadamard factor `χ ⊗ C` with product weights separates. -/
theorem gadgetInstanceValue_tensor {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    {p : ℕ} {V E : Type} [Fintype V] [Fintype E] (Gr : MultiGraph (Fin p ⊕ V) E)
    (sort : Fin p ⊕ V → Fin 2) (wo : V → Fin m → Qbar) (wt : V → Fin n → Qbar)
    (γ : Fin p → Fin T.order) :
    gadgetInstanceValue T.core Gr sort (fun v i =>
        wo v ((if sort (.inr v) = 0 then row else column) i).1 *
        wt v ((if sort (.inr v) = 0 then row else column) i).2) γ =
      gadgetInstanceValue χ Gr sort wo
          (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) *
        gadgetInstanceValue Cm Gr sort wt
          (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) := by
  unfold gadgetInstanceValue
  let e : V → (Fin T.order ≃ Fin m × Fin n) := fun v => if sort (.inr v) = 0 then row else column
  let Φ : (V → Fin T.order) ≃ (V → Fin m) × (V → Fin n) :=
    (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← Φ.symm.sum_comp, Fintype.sum_prod_type]
  have hΦ (α : V → Fin m) (x : V → Fin n) (v : V) : Φ.symm (α, x) v = (e v).symm (α v, x v) := rfl
  have wt' (α : V → Fin m) (x : V → Fin n) (v : V) :
      wo v ((if sort (.inr v) = 0 then row else column) (Φ.symm (α, x) v)).1 *
        wt v ((if sort (.inr v) = 0 then row else column) (Φ.symm (α, x) v)).2 =
      wo v (α v) * wt v (x v) := by
    rw [hΦ]
    show wo v ((e v) ((e v).symm (α v, x v))).1 * wt v ((e v) ((e v).symm (α v, x v))).2 = _
    rw [Equiv.apply_symm_apply]
  have edge (α : V → Fin m) (x : V → Fin n) (u w : Fin p ⊕ V) :
      readSides T.core (sort u) (sort w) (Sum.elim γ (Φ.symm (α, x)) u)
          (Sum.elim γ (Φ.symm (α, x)) w) =
      readSides χ (sort u) (sort w)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) α u)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) α w) *
        readSides Cm (sort u) (sort w)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) x u)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) x w) := by
    show T.sideRead _ _ _ _ = _
    rw [T.sideRead_split χ Cm row column tensor]
    have pt (z : Fin p ⊕ V) :
        (if sort z = 0 then row else column) (Sum.elim γ (Φ.symm (α, x)) z) =
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) α z,
           Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) x z) := by
      rcases z with i | v
      · rfl
      · simp only [Sum.elim_inr, hΦ, e]
        split_ifs <;> simp
    rw [pt u, pt w]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [wt', edge, Finset.prod_mul_distrib]
  ring

end TwinnedHadamardBlock

end SymPlGH.Paper

namespace SymPlGH.Decision.Primary

open PlanarCounting.Statement SymPlGH SymPlGH.Paper SymPlGH.Paper.QuadraticPhase
open SymPlGH.Paper.TwinnedHadamardBlock
open scoped BigOperators Classical

set_option linter.unusedVariables false in
/-- **Lemma 11.2, the value separates.** In the standing hypothesis of Section 11 (`Ψ`
with scalar `1`, an even period `N = N_odd 2^t`, the Hadamard factor `χ ⊗ C` with `χ` the
character table of an abelian group `Ξ` of odd order and `C` a Hadamard matrix with `2^t`th
roots of unity as entries, the moments `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`,
`μ'_{(β,y)}(d) = c'_d g'_d(β) f'_d(y)` with `g_d`, `g'_d` of the form (Q), `f_d`, `f'_d` with
the values `0` and `2^t`th roots of unity, `f_d = 0` (`f'_d = 0`) when the moment is zero):
the value of a gadget of `(H; g ⊗ f)`, every inner vertex carrying a list of the weights
`g_d ⊗ f_d` (on the right `g'_d ⊗ f'_d`), at the classes `(α_i, x_i)`, respectively
`(β_i, y_i)`, of its terminals is the product of its value in `𝒲_odd` (the lists of the
`g_d`) at the coordinates `α_i`, `β_i` and its value in `𝒲` (the lists of the `f_d`) at the
coordinates `x_i`, `y_i`. -/
theorem tensor_eq_oddValue_mul_full {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}
    (T : TwinnedHadamardBlock Ψ) (scaleOne : T.scale = 1) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0)
    {p : ℕ} {V E : Type} [Fintype V] [Fintype E] (Gr : MultiGraph (Fin p ⊕ V) E)
    (sort : Fin p ⊕ V → Fin 2) (lst : V → List ℕ) (γ : Fin p → Fin T.order) :
    gadgetInstanceValue T.core Gr sort (T.tensorListWeights row column g g' f sort lst) γ =
      gadgetInstanceValue χ Gr sort (oddListWeights g g' sort lst)
          (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) *
        gadgetInstanceValue Cm Gr sort (twoListWeights f sort lst)
          (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) := by
  rw [← T.gadgetInstanceValue_tensor χ Cm row column tensor Gr sort]
  congr 1
  funext v i
  unfold tensorListWeights oddListWeights twoListWeights degreeListWeight
  by_cases h : sort (.inr v) = 0
  · simp only [h, ite_true, List.prod_map_mul]
  · simp only [h, ite_false, List.prod_map_mul]

/-- **Lemma 11.2 (the value separates).** The printed statement: `tensor_eq_oddValue_mul_full`. -/
alias tensor_eq_oddValue_mul := tensor_eq_oddValue_mul_full

end SymPlGH.Decision.Primary

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open SymPlGH.Bridge SymPlGH.Paper.TwinnedHadamardBlock
open scoped BigOperators Classical

/-- A list product of functions of the form (Q) is of the form (Q). -/
theorem isQuadraticMark_degreeListWeight {A : Type} [AddCommGroup A] {k : ℕ} (w : ℕ → Fin k → Qbar)
    (read : A → Fin k) (hw : ∀ d, IsQuadraticMark (fun a => qbarComplexEmbedding (w d (read a))))
    (ds : List ℕ) : IsQuadraticMark (fun a => qbarComplexEmbedding (degreeListWeight w ds (read a))) := by
  induction ds with
  | nil =>
    simp only [degreeListWeight, List.map_nil, List.prod_nil, map_one]
    exact isQuadraticMark_const one_ne_zero
  | cons d ds ih =>
    simp only [degreeListWeight, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    exact (hw d).mul ih

/-- **The odd part is torsion** (Lemma 11.3(i)): in the setting of Section 11, the value of
every gadget of `𝒲_odd`, with any lists of weights at its inner vertices, is torsion. -/
theorem oddGadget_hasTorsionRatios {m : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) {G : Type}
    [CommGroup G] [Fintype G] (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (read : ∀ i j, qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (g g' : ℕ → Fin m → Qbar)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G => qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    {p : ℕ} {V E : Type} [Fintype V] [Fintype E] (Gr : MultiGraph (Fin p ⊕ V) E)
    (sort : Fin p ⊕ V → Fin 2) (lst : V → List ℕ) :
    SymPlGH.HasTorsionRatios (fun αT : Fin p → Fin m =>
      gadgetInstanceValue χ Gr sort (oddListWeights g g' sort lst) αT) := by
  intro αT αT' h h'
  by_cases bip : ∀ e, sort (Gr.src e) ≠ sort (Gr.dst e)
  swap
  · push Not at bip
    obtain ⟨e, he⟩ := bip
    exfalso; apply h
    unfold gadgetInstanceValue
    refine Finset.sum_eq_zero fun α _ => ?_
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e) ?_)
    unfold readSides
    rw [he]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h1.2) (by decide)
    · exact absurd (h2.1.symm.trans h2.2) (by decide)
    · rfl
  let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
  have hw : ∀ v, IsQuadraticMark (fun h : OddPair G => qbarComplexEmbedding
      (oddListWeights g g' sort lst v (oddIndex oddRows oddColumns (sort (.inr v)) h))) := by
    intro v
    unfold oddListWeights oddIndex
    by_cases hv : sort (.inr v) = 0
    · simp only [hv, ite_true]
      exact (isQuadraticMark_degreeListWeight g (fun a : Additive G => oddRows.symm a.toMul) gq
        (lst v)).comp (AddMonoidHom.mk' (fun h : OddPair G => h.1) fun _ _ => rfl)
    · simp only [hv, ite_false]
      exact (isQuadraticMark_degreeListWeight g' (fun b : Additive (G →* ℂˣ) => oddColumns.symm b.toMul)
        gq' (lst v)).comp (AddMonoidHom.mk' (fun h : OddPair G => h.2) fun _ _ => rfl)
  have hM := oddGadget_isQuadraticMark χ read Gr sort bip _ hw
  let lift : (Fin p → Fin m) → (Fin p → OddPair G) := fun α i =>
    (pairIndex (oddRows := oddRows) (oddColumns := oddColumns) (sort (.inl i))).symm (α i, α i)
  have hlift (α : Fin p → Fin m) :
      (fun i => oddIndex oddRows oddColumns (sort (.inl i)) (lift α i)) = α := funext fun i => by
    show ((pairIndex (sort (.inl i))) ((pairIndex (sort (.inl i))).symm (α i, α i))).1 = α i
    rw [Equiv.apply_symm_apply]
  let N := Fintype.card (Additive G) * Fintype.card (Additive (G →* ℂˣ))
  have hN : 0 < N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have kill : ∀ h : Fin p → OddPair G, N • h = 0 := fun h => funext fun i => Prod.ext
    (SymPlGH.Paper.QuadraticPhase.kill_card_A (h i).1) (SymPlGH.Paper.QuadraticPhase.kill_card_B (h i).2)
  have φne : ∀ {z : Qbar}, z ≠ 0 → qbarComplexEmbedding z ≠ 0 := fun hz => (map_ne_zero _).2 hz
  have e1 := hM.div_pow_eq_one kill (x := lift αT) (x' := lift αT')
    (by simp only [hlift]; exact φne h) (by simp only [hlift]; exact φne h')
  simp only [hlift] at e1
  rw [← map_div₀, ← map_pow] at e1
  have e2 : (gadgetInstanceValue χ Gr sort (oddListWeights g g' sort lst) αT /
      gadgetInstanceValue χ Gr sort (oddListWeights g g' sort lst) αT') ^ (2 * N) = 1 :=
    qbarComplexEmbedding.injective (by rw [e1, map_one])
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * N, by omega, e2⟩

set_option linter.unusedVariables false in
/-- **Lemma 11.3** (quadratic type gives torsion). (i) In the standing hypothesis of
Section 11, the value of every gadget of `𝒲_odd` (the matrix `χ`, the lists of the weights
`g_d` on the left and `g'_d` on the right at the inner vertices) is torsion. (ii) For a
weighted Hadamard matrix of quadratic type on a finite abelian group of exponent `k`, closed
or not, the value of every gadget with sides, plane or not, is of the form (Q), any two of its
nonzero entries differ by a root of unity of order dividing `2k`, and the matrix has finite
type; the first and the third assertion hold for every matrix on `Ξ × Ξ'` of absolute value one
that is a character in each variable. (iii) For `Φ` of the form (Q) on `Ξ × Ξ` (every
`c w(u) w(v) β(u, v)` is one), the values of the multigraphs with terminals whose inner
vertices carry weights of the form (Q) are of the form (Q), with nonzero entries differing by
roots of unity of order dividing `2k`, lie at each number of terminals on finitely many lines,
and `Φ` has finite type; and the same with twins. -/
theorem lemma_11_3_printed_full {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}
    (T : TwinnedHadamardBlock Ψ) (scaleOne : T.scale = 1) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0) :
    (∀ {p : ℕ} {V E : Type} [Fintype V] [Fintype E] (Gr : MultiGraph (Fin p ⊕ V) E)
        (sort : Fin p ⊕ V → Fin 2) (lst : V → List ℕ),
      SymPlGH.HasTorsionRatios (fun αT : Fin p → Fin m =>
        gadgetInstanceValue χ Gr sort (oddListWeights g g' sort lst) αT)) ∧
    (∀ {A' : Type u} [AddCommGroup A'] [Fintype A'] [DecidableEq A'],
      (∀ (W : OpenWeightedHadamard A' (AddChar A' ℂ)), IsQuadraticTypeOpen W →
        (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
          {T : (Fin p → A') × (Fin q → AddChar A' ℂ) → ℂ}, T ∈ openGadgetValues W p q →
            IsQuadraticMark (identifySlots occL occR T) ∧
            ∀ xy xy', identifySlots occL occR T xy ≠ 0 → identifySlots occL occR T xy' ≠ 0 →
              (identifySlots occL occR T xy / identifySlots occL occR T xy') ^
                (2 * AddMonoid.exponent A') = 1) ∧ W.FiniteType) ∧
      ∀ {B : Type v} [AddCommGroup B] [Fintype B] [DecidableEq B]
        (W : OpenWeightedHadamard A' B) (e : A' → B → ℂ), IsUnitBichar e → W.matrix = Matrix.of e →
        (∀ r f, f ∈ W.left r → IsQuadraticMark f) → (∀ r f, f ∈ W.right r → IsQuadraticMark f) →
        (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
          {T : (Fin p → A') × (Fin q → B) → ℂ}, T ∈ openGadgetValues W p q →
            IsQuadraticMark (identifySlots occL occR T)) ∧ W.FiniteType) ∧
    (∀ {Γ : Type} [AddCommGroup Γ] [Fintype Γ],
      (∀ {β : Γ → Γ → ℂ}, IsUnitBichar β → ∀ {w : Γ → ℂ}, IsQuadraticMark w → ∀ c : ℂ,
        IsQuadraticMark (fun u : Γ × Γ => c * w u.1 * w u.2 * β u.1 u.2)) ∧
      (∀ {M : Γ → Γ → ℂ}, IsQuadraticMark (fun u : Γ × Γ => M u.1 u.2) →
        ∀ {W : Set (Γ → ℂ)}, (∀ f ∈ W, IsQuadraticMark f) →
        (∀ {n m : ℕ} (occ : Fin n → Fin m) {T : (Fin m → Γ) → ℂ},
          T ∈ weightedGadgetValuesAll M W m →
          IsQuadraticMark (identifyTerminals occ T) ∧
            ∀ x x', identifyTerminals occ T x ≠ 0 → identifyTerminals occ T x' ≠ 0 →
              (identifyTerminals occ T x / identifyTerminals occ T x') ^
                (2 * AddMonoid.exponent Γ) = 1) ∧
        (∀ (n m : ℕ) (occ : Fin n → Fin m),
          ((fun T => Submodule.span ℂ {T}) ''
            (identifyTerminals occ '' weightedGadgetValuesAll M W m)).Finite) ∧
        FiniteType (M : Matrix Γ Γ ℂ)) ∧
      ∀ {C : Type} [Fintype C] {a : C → Γ} {θ : C → ℂ}, (∀ y, ∃ k : ℕ, 0 < k ∧ θ y ^ k = 1) →
        ∀ {β : Γ → Γ → ℂ}, IsUnitBichar β → (∀ d, IsQuadraticMark (twinMoment a θ d)) →
        ∀ c : ℂ,
        (∀ (n m : ℕ) (occ : Fin n → Fin m),
          ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ ''
            weightedGadgetValuesAll (fun y z => c * θ y * θ z * β (a y) (a z))
              {f | ∃ w : Γ → ℂ, IsQuadraticMark w ∧ f = w ∘ a} m)).Finite) ∧
        FiniteType (Matrix.of fun y z => c * θ y * θ z * β (a y) (a z))) := by
  refine ⟨fun Gr sort lst => oddGadget_hasTorsionRatios χ oddRows oddColumns read g g' gq gq' Gr
    sort lst, ?_, ?_⟩
  · intro A' _ _ _
    exact quadraticType_open
  intro Γ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ w hw c
    exact isQuadraticMark_scale_phase_bichar hβ hw c
  · intro M hM W hW
    exact ⟨fun occ _ hT => weightedGadgetValue_torsion hM hW occ hT,
      fun n m occ => finite_lines_weightedGadgetValuesAll hM hW n m occ,
      finiteType_of_isQuadraticMark hM⟩
  · intro C _ a θ hθ β hβ hμ c
    exact lemma_11_quadType_iii_twins_printed hθ hβ hμ c

/-- **Lemma 11.3 (quadratic type gives torsion).** The printed statement: `lemma_11_3_printed_full`. -/
alias lemma_11_3_printed := lemma_11_3_printed_full

end SymPlGH.Paper

namespace SymPlGH.TwoSorted.QuadraticTypeEvaluation

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.QuadraticPhase

/-- **Lemma 11.4 (the Gauss sum is computable).** Let `W'` be a weighted Hadamard matrix of
quadratic type on a group `Γ` of odd order whose weights take their values in a number field.
Then the value of `W'` is computable in polynomial time for every bipartite graph with named
sides, planar or not, and all lists of weights at its vertices. -/
theorem residueValue_polytime_of_quadraticType_odd_full {q : ℕ} {P : Presentation q q}
    {Γ : Type} [CommGroup Γ] [Fintype Γ] (oddOrder : Odd (Fintype.card Γ)) (row : Fin q ≃ Γ)
    (col : Fin q ≃ (Γ →* ℂˣ))
    (entry : ∀ a b, P.field.complexEmbedding (P.block a b) = (col b (row a) : ℂ))
    (left : ∀ k, IsQuadraticMark (fun α : Additive Γ =>
      P.field.complexEmbedding (P.leftFields.get k (row.symm α.toMul))))
    (right : ∀ k, IsQuadraticMark (fun χ : Additive (Γ →* ℂˣ) =>
      P.field.complexEmbedding (P.rightFields.get k (col.symm χ.toMul)))) :
    PolytimeComputable (namedGraphInputBits P) (valueBitEncoding P.field.toValueCodecPresentation)
      (namedGraphValue P) :=
  namedGraphValue_polytime_of_quadraticType_odd oddOrder row col entry left right

/-- **Lemma 11.4 (the Gauss sum is computable).** The printed statement: `residueValue_polytime_of_quadraticType_odd_full`. -/
alias residueValue_polytime_of_quadraticType_odd := residueValue_polytime_of_quadraticType_odd_full

end SymPlGH.TwoSorted.QuadraticTypeEvaluation
