module

public import SymPlGH.Hardness.Sorted.ThreadFrameInputs
public import SymPlGH.Hardness.Sorted.PumpLines
public import SymPlGH.Paper.Section29OneBit
public import SymPlGH.Hardness.Sorted.PumpClosure
public import SymPlGH.Paper.Standalone.ClosedValueUnits
public import SymPlGH.Paper.Standalone.ClosedValueUnitsConjugate

/-!
# Printed statements of Sections 29 and 30, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_29_5_printed`: Lemma 29.5 (a product of transformed matchgates).
* `lemma_29_6_printed`: Lemma 29.6 (one bit at a time).
* `lemma_29_7_printed`: Lemma 29.7 (the identity).
* `corollary_29_8_printed`: Corollary 29.8 (the lines).
* `lemma_29_9_printed`: Lemma 29.9 (not on the lines).
* `theorem_30_3_printed`: Theorem 30.3 (units).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstPFD2

open scoped ComplexConjugate BigOperators

section Threading

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.PumpOne
open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted

/-- A gadget whose threaded tensor is a nonzero member of a plane class with the hypotheses of
Theorem 28.6, satisfying the identity of Theorem 29.2, has a reading on bit vectors of one of
the two forms of Corollary 29.8. -/
theorem pumpLineForms_of_threadedInClass {e : ℕ} (he : 0 < e)
    {Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ} (h : ThreadedInClass Gl) :
    (∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
        Gl x y = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
      ∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
        Gl x y = c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0)) := by
  obtain ⟨w, c, T, m, grp, C, hw, hc, hT, hnz, hC, hI⟩ := h
  obtain ⟨tt, hprod, hmg⟩ := fourProduct_of_class C he hC hT hnz
  by_cases hG : ∃ x y, Gl x y ≠ 0
  · rcases hI with hI | hI
    · obtain ⟨hS, hlegs⟩ := Thread.threadedSlices_cross hI tt hprod hc hG
      obtain ⟨c', β, β', h'⟩ := hS.cross_lines hw two_ne_zero fun i => by
        rw [hlegs i]; exact hmg i
      exact Or.inl ⟨c', β, β', h'⟩
    · obtain ⟨hS, hlegs⟩ := Thread.threadedSlices_par hI tt hprod hc hG
      obtain ⟨c', β, s, h'⟩ := hS.parallel_lines hw two_ne_zero fun i => by
        rw [hlegs i]; exact hmg i
      exact Or.inr ⟨c', β, s, h'⟩
  · push Not at hG
    exact Or.inl ⟨0, fun _ => false, fun _ => false, fun x y => by rw [hG x y, zero_mul]⟩

/-- **Lemma 29.5 (threaded values: products of transformed matchgates)**, as printed. Suppose that the problem of
the bipartite twinned Hadamard matrix (a lift `P` of `B`) is not `#P`-hard, let
`S = δ (I_k ⊗ W_ρ ⊗ J_a)` be the averaged pump of a pump (a paid quotient pump equal to a
multiple of `cubeR lab ρ`, with the hypothesis on the quotients), and let `F` (a two-terminal
value `t`, read on the classes as `G`), the summand `blk` (with nonzero reading) and `T` be as in
Theorem 29.2: `T` is the threaded tensor, with the identity of Theorem 29.2 in one of the two
orders with `c₀ F_j`. Then there are functions `T_1, …, T_e` of four bits, each a transformed
matchgate, with `T(x₁, x₂, x₃, x₄) = ∏_i T_i(x_{1,i}, x_{2,i}, x_{3,i}, x_{4,i})`. -/
theorem lemma_29_5_printed_core :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
      (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 →
      D.period = P.period → D.couponExponent = P.period →
      D.leftClass = P.rowClass → D.rightClass = P.colClass →
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
        D.rightPhase y)) →
      (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
        ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) →
      ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
      ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k), 0 < e →
        (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
        RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
        RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
        ∀ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order), 0 < S.real_table i₀ i₀ →
        S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ →
        ∀ t ∈ sortedExactTables (Matrix.of B) P.period, ∀ G : Fin P.order × Fin P.order → ℂ,
          (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
          blockComp lab blk G ≠ 0 →
          ∃ (w : Fin e → ℝ) (c : ℂ) (T : Cycles.Tensor e), (∀ i, w i ≠ 0) ∧ c ≠ 0 ∧
            (Thread.CrossIdentity w (fun x t y b => T [x, t, y, b]) c
                (fun x y => blockComp lab blk G (x, y)) ∨
              Thread.ParIdentity w (fun x t t' y => T [x, t, t', y]) c
                (fun x y => blockComp lab blk G (x, y))) ∧
            ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
              (∀ x t y b : PlanarHom.Boolean.Cube e,
                T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
              ∀ i, IsFourMatchgate (walsh4 (tt i)) := by
  intro l r F B P D κ hκ h1 h2 h3 h4 hB hcore notHard k e a lab ρ blk he hρ halg R hfix S i₀
    hS0 hS t ht G hG hblk
  obtain ⟨w, c, T, m, grp, C, hw, hc, hT, hnz, hC, hI⟩ :=
    ThreadClauseProof.threadClause F B P D κ hκ h1 h2 h3 h4 hB hcore notHard k e a lab ρ blk he
      hρ halg R hfix S i₀ hS0 hS t ht G hG hblk
  exact ⟨w, c, T, hw, hc, hI, fourProduct_of_class C he hC hT hnz⟩

/-- **Corollary 29.8 (finitely many lines)**, as printed. Suppose that the problem of the bipartite twinned
Hadamard matrix is not `#P`-hard, and let `S = δ (I_k ⊗ W_ρ ⊗ J_a)` be the averaged pump of a
pump (as in Lemma 29.5). Then for every two-terminal value `F` (a table `t`, read on the classes
as `G`) and every summand `blk` there are a number `c` and bit vectors `β, β', σ` with
`F_j(s₁, s₂) = c χ_β(s₁) χ_β'(s₂)` for all `s₁, s₂`, or
`F_j(s₁, s₂) = c χ_β(s₁) [s₂ = s₁ + σ]` for all `s₁, s₂`. -/
theorem corollary_29_8_printed_core :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
      (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 →
      D.period = P.period → D.couponExponent = P.period →
      D.leftClass = P.rowClass → D.rightClass = P.colClass →
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
        D.rightPhase y)) →
      (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
        ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) →
      ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
      ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k), 0 < e →
        (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
        RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
        RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
        ∀ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order), 0 < S.real_table i₀ i₀ →
        S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ →
        ∀ t ∈ sortedExactTables (Matrix.of B) P.period, ∀ G : Fin P.order × Fin P.order → ℂ,
          (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
          (∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
              blockComp lab blk G (x, y) = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
            ∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
              blockComp lab blk G (x, y) =
                c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0)) := by
  intro l r F B P D κ hκ h1 h2 h3 h4 hB hcore notHard k e a lab ρ blk he hρ halg R hfix S i₀
    hS0 hS t ht G hG
  by_cases hblk : blockComp lab blk G = 0
  · exact Or.inl ⟨0, fun _ => false, fun _ => false, fun x y => by rw [hblk, zero_mul]; rfl⟩
  · exact pumpLineForms_of_threadedInClass he (ThreadClauseProof.threadClause F B P D κ hκ h1 h2 h3
      h4 hB hcore notHard k e a lab ρ blk he hρ halg R hfix S i₀ hS0 hS t ht G hG hblk)

/-- **Lemma 29.6 (one bit of the threaded value)**, as printed. Let `κ_1, …, κ_e` lie strictly between `0` and
`1`, let `T` and `c₀ F_j ≠ 0` satisfy the two clauses of one of the cases of Theorem 29.2, and
let `T` be a product `∏_i T_i` of functions of four bits. Then for each bit `i` there are a
function `h_i` of two bits and a number `ν_i ≠ 0` with `T_i(x,t,y,b) = h_i(x,y) ν_i^{x+t} [t = b]`
in the interleaved case and `T_i(x,t,t',y) = h_i(x,y) ν_i^{x+t} [t' = t + x + y]` in the nested
case, and `∏_i h_i(x_i, y_i) = c₀ F_j(x, y)`. -/
theorem lemma_29_6_printed :
    (∀ {e : ℕ} {ρ : Fin e → ℝ}, (∀ t, 0 < ρ t ∧ ρ t < 1) →
      ∀ {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
        {G : (Fin e → Bool) → (Fin e → Bool) → ℂ}, Thread.CrossIdentity (Thread.logWeight ρ) T C G →
        C ≠ 0 → (∃ x y, G x y ≠ 0) → ∀ (tt : Fin e → Bool → Bool → Bool → Bool → ℂ),
        (∀ x t y b, T x t y b = ∏ i, tt i (x i) (t i) (y i) (b i)) →
        ∃ (h : Fin e → Bool → Bool → ℂ) (ν : Fin e → ℂ), (∀ i, ν i ≠ 0) ∧
          (∀ i x t y b, tt i x t y b =
            h i x y * ν i ^ (if xor x t then 1 else 0) * (if t = b then 1 else 0)) ∧
          ∀ x y, ∏ i, h i (x i) (y i) = C * G x y) ∧
    (∀ {e : ℕ} {ρ : Fin e → ℝ}, (∀ t, 0 < ρ t ∧ ρ t < 1) →
      ∀ {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
        {G : (Fin e → Bool) → (Fin e → Bool) → ℂ}, Thread.ParIdentity (Thread.logWeight ρ) T C G →
        C ≠ 0 → (∃ x y, G x y ≠ 0) → ∀ (tt : Fin e → Bool → Bool → Bool → Bool → ℂ),
        (∀ x t t' y, T x t t' y = ∏ i, tt i (x i) (t i) (t' i) (y i)) →
        ∃ (h : Fin e → Bool → Bool → ℂ) (ν : Fin e → ℂ), (∀ i, ν i ≠ 0) ∧
          (∀ i x t t' y, tt i x t t' y =
            h i x y * ν i ^ (if xor x t then 1 else 0) *
              (if t' = xor (xor t x) y then 1 else 0)) ∧
          ∀ x y, ∏ i, h i (x i) (y i) = C * G x y) := by
  refine ⟨?_, ?_⟩
  · intro e ρ hρ T C G hI hC hG tt hprod
    exact SymPlGH.Paper.OneBit.oneBit_cross hρ hI hC hG tt hprod
  · intro e ρ hρ T C G hI hC hG tt hprod
    exact SymPlGH.Paper.OneBit.oneBit_par hρ hI hC hG tt hprod

/-- **Lemma 29.7 (the matchgate identity)**, as printed. Let `h` be a function of two bits and `ν ≠ 0`.
(i) If `f(x,t,y,b) = h(x,y) ν^{x+t} [t = b]` is a transformed matchgate (its Walsh transform is a
matchgate), then `h(x,y) = c χ_β(x) χ_β'(y)` for a number `c` and bits `β, β'`.
(ii) If `f(x,t,t',y) = h(x,y) ν^{x+t} [t' = t + x + y]` is a transformed matchgate, then
`h(x,y) = c χ_β(x) [y = x + σ]` for a number `c` and bits `β, σ`. -/
theorem lemma_29_7_printed :
    (∀ (h : Bool → Bool → ℂ) {ν : ℂ}, ν ≠ 0 → IsFourMatchgate (walsh4 (crossAxis h ν)) →
      ∃ (c : ℂ) (β β' : Bool), ∀ x y, h x y = c * chi β x * chi β' y) ∧
    (∀ (h : Bool → Bool → ℂ) {ν : ℂ}, ν ≠ 0 → IsFourMatchgate (walsh4 (parallelAxis h ν)) →
      ∃ (c : ℂ) (β σ : Bool), ∀ x y, h x y = c * chi β x * (if y = xor x σ then 1 else 0)) :=
  ⟨fun h _ hν hmg => cross_axis_line two_ne_zero h hν hmg,
    fun h _ hν hmg => parallel_axis_line two_ne_zero h hν hmg⟩

/-- **Lemma 29.9 (an Ising product is on none of them)**, as printed. Let `e ≥ 1`, let `κ_1, …, κ_e` lie strictly
between `0` and `1`, and let `c ≠ 0`. Then `c W_κ` is not of either form of Corollary 29.8, and it
is not a limit of matrices each of which is of one of these forms (it is not in the polynomial
closure of the set of such matrices). -/
theorem lemma_29_9_printed :
    ∀ {e : ℕ}, 1 ≤ e → ∀ {ρ : Fin e → ℝ}, (∀ i, 0 < ρ i ∧ ρ i < 1) → ∀ {c : ℂ}, c ≠ 0 →
      (¬ ∃ (c' : ℂ) (β β' : Fin e → Bool), ∀ x y,
          c * (frameTable ρ x y : ℂ) = c' * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∧
      (¬ ∃ (c' : ℂ) (β s : Fin e → Bool), ∀ x y,
          c * (frameTable ρ x y : ℂ) =
            c' * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0))) ∧
      (fun p : (Fin e → Bool) × (Fin e → Bool) => c * (frameTable ρ p.1 p.2 : ℂ)) ∉
        SymPlGH.polynomialClosure
          {M : (Fin e → Bool) × (Fin e → Bool) → ℂ |
            (∃ (c' : ℂ) (β β' : Fin e → Bool), ∀ x y,
              M (x, y) = c' * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
            ∃ (c' : ℂ) (β s : Fin e → Bool), ∀ x y,
              M (x, y) = c' * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0))} := by
  intro e he ρ hρ c hc
  have i₀ : Fin e := ⟨0, he⟩
  obtain ⟨h1, h2, -⟩ := frame_not_on_lines i₀ hρ hc (fun x y => c * (frameTable ρ x y : ℂ))
    fun _ _ => rfl
  refine ⟨h1, h2, fun hmem => ?_⟩
  refine not_frame_of_onPumpLines LinearMap.id (fun M hM => ?_) hmem i₀ hρ hc fun _ _ => rfl
  rcases hM with hM | hM
  · exact Or.inl hM
  · exact Or.inr (Or.inl hM)

end Threading

/-! ### Theorem 30.3 -/

section Units

open SymPlGH.Paper.Standalone

/-- **Theorem 30.3 (closed values are units)**, as printed. Let `Gen` be a (finite) signature set on a finite set
`A` that is closed under conjugate mirror images and whose gadgets have finite type. Then there
is a subring of `ℂ`, finitely generated and closed under complex conjugation, which contains
every entry of every gadget value of `Gen` and in which every nonzero closed value of `Gen` is a
unit. Furthermore, if the entries of the members of `Gen` lie in a subfield `F` of `ℂ` closed
under complex conjugation, the generators of the ring can be taken in `F`: there is a finite set
`T ⊆ F`, closed under conjugation, whose ring has these properties. -/
theorem theorem_30_3_printed :
    ∀ {A : Type} [Fintype A] {Gen : ℕ → Set (List A → ℂ)}, FiniteSignatureSet Gen →
      ConjReflectClosed Gen → GadgetsFiniteType Gen →
      (∃ R : Subring ℂ, Algebra.FiniteType ℤ R ∧ (∀ z ∈ R, conj z ∈ R) ∧
        (∀ n f, Gadget Gen n f → ∀ l : List A, l.length = n → f l ∈ R) ∧
        ∀ f, Gadget Gen 0 f → f [] ≠ 0 → ∃ u : Rˣ, (u : ℂ) = f []) ∧
      ∀ (F : Subfield ℂ), (∀ z ∈ F, conj z ∈ F) →
        (∀ n, ∀ g ∈ Gen n, ∀ l : List A, l.length = n → g l ∈ F) →
        ∃ T : Set ℂ, T.Finite ∧ T ⊆ F ∧ (∀ z ∈ T, conj z ∈ T) ∧
          (∀ z ∈ Subring.closure T, conj z ∈ Subring.closure T) ∧
          (∀ n f, Gadget Gen n f → ∀ l : List A, l.length = n → f l ∈ Subring.closure T) ∧
          ∀ f, Gadget Gen 0 f → f [] ≠ 0 → ∃ u : (Subring.closure T)ˣ, (u : ℂ) = f [] := by
  intro A _ Gen hfin hconj hft
  exact ⟨exists_subring_isUnit_closedValue hfin hconj hft,
    fun F conjF genF => exists_conjClosed_closedValue_units_in hfin hconj (hft 4) F conjF genF⟩

end Units

end SymPlGH.Paper.PrintedFirstPFD2
