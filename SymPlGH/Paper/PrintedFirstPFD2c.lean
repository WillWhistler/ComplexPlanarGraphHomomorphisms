module

public import SymPlGH.Paper.Section28AnnulusUnitScalar
public import SymPlGH.Paper.Averaging.LimitInsertable
public import SymPlGH.Hardness.Sorted.PumpOneClosure
public import SymPlGH.Hardness.Sorted.PumpOneClassTie
public import SymPlGH.Hardness.Sorted.PumpRatio

/-!
# Printed statements of Section 28, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_28_2_printed`: Lemma 28.2 (averaging).
* `lemma_28_4_printed`: Lemma 28.4 (the limit is available).
* `lemma_28_8_printed`: Lemma 28.8 (the columns).
* `lemma_28_9_printed`: Lemma 28.9 (orthogonality).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstPFD2

open scoped ComplexConjugate BigOperators ComplexOrder

/-! ### Lemma 28.2 -/

section Averaging

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne SymPlGH.Assembly
open SymPlGH.Hardness.Sorted SymPlGH.Paper.AnnulusFree
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 28.2 (the averaging map)**, as printed. For a Hadamard factor `K` of order `m` (the map `Φ` is
`Channel.phi K`):
(i) for every matrix `X` and all `a, a'`,
`Φ(X)(a, a') = m⁻³ ∑_{a₁, a₂} X(a₁, a₂) |∑_c K(a,c) conj K(a₁,c) K(a₂,c) conj K(a',c)|²`;
(ii) `Φ` preserves the trace, sends positive semidefinite matrices to positive semidefinite
matrices, and sends real matrices with nonnegative entries to such matrices;
(iii) every diagonal entry of `Φ(X)` is `trace X / m`, and every row of `Φ(X)` has the sum
`1ᵀ X 1 / m`;
(iv) for a bipartite twinned Hadamard matrix (a periodic lift `P` of `B`, whose entries are roots of
unity of the full period `ℓ = m' + 1`) and a gadget `G` with two terminals on the left whose value
`F` is constant on pairs of twin classes (read on the classes as `Y`): the constant of the
averaging annulus is `t² t'² m³`, the averaging annulus of `G` has two terminals of degree `ℓ` on
the left, its new vertices are neutral except at terminals of `G` that are not neutral, it is
connected if `G` is, and its value on twin classes is `t² t'² m³ Φ(F)`; with the two terminals of
`G` exchanged its value is the same multiple of `Φ(Fᵀ) = Φ(F)ᵀ`. -/
theorem lemma_28_2_printed :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (K : Matrix ι ι ℂ), K.IsHadamard →
      (∀ (X : Matrix ι ι ℂ) (a a' : ι), Channel.phi K X a a' =
        (Fintype.card ι : ℂ)⁻¹ ^ 3 * ∑ a₁, ∑ a₂, X a₁ a₂ *
          (Complex.normSq (∑ c, K a c * conj (K a₁ c) * K a₂ c * conj (K a' c)) : ℂ)) ∧
      ((∀ X : Matrix ι ι ℂ, (Channel.phi K X).trace = X.trace) ∧
        (∀ X : Matrix ι ι ℂ, X.PosSemidef → (Channel.phi K X).PosSemidef) ∧
        (∀ X : Matrix ι ι ℂ, (∀ s s', 0 ≤ X s s') → ∀ r r', 0 ≤ Channel.phi K X r r')) ∧
      ((∀ (X : Matrix ι ι ℂ) (a : ι), Channel.phi K X a a = (Fintype.card ι : ℂ)⁻¹ * X.trace) ∧
        (∀ (X : Matrix ι ι ℂ) (a : ι),
          ∑ a', Channel.phi K X a a' = (Fintype.card ι : ℂ)⁻¹ * ∑ s, ∑ s', X s s'))) ∧
    (∀ {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
      (P : PeriodicLift fun x y => ι (B x y)), (∀ x y, ι (B x y) ^ P.period = 1) →
      ∀ (m : ℕ), P.period = m + 1 →
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (OrderedBoundaryDrawing G) →
        ∀ (sort : V → Fin 2) (Y : Matrix (Fin P.order) (Fin P.order) ℂ),
          (∀ s s', ι (SymPlGH.Paper.AnnulusFree.gadgetValue (B := B) G ![0, 0] sort ![Sum.inl s, Sum.inl s']) =
            Y (P.rowClass s) (P.rowClass s')) →
          annConst ι P m = (P.rowSize : ℂ) ^ 2 * (P.colSize : ℂ) ^ 2 * (P.order : ℂ) ^ 3 ∧
            AnnulusOf ι P m G (Channel.phi P.core Y) ∧
            (∀ s s', ι (SymPlGH.Paper.AnnulusFree.gadgetValue (B := B) (reflectedBoundaryGraph G) ![0, 0] sort
                ![Sum.inl s, Sum.inl s']) = Yᵀ (P.rowClass s) (P.rowClass s')) ∧
            AnnulusOf ι P m (reflectedBoundaryGraph G) (Channel.phi P.core Yᵀ) ∧
            Channel.phi P.core Yᵀ = (Channel.phi P.core Y)ᵀ) := by
  refine ⟨?_, ?_⟩
  · intro ι _ _ _ K hK
    refine ⟨fun X a a' => ?_, ⟨Channel.phi_trace hK, fun X hX => Channel.phi_posSemidef hX,
      fun X hX => Channel.phi_nonneg hX⟩, ⟨Channel.phi_diag hK, Channel.phi_rowSum hK⟩⟩
    rw [Channel.phi_apply]
    congr 1
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Channel.annulus_eq, mul_comm]
  · intro l r K _ ι B P hroot m hm V E _ _ G hD sort Y hY
    exact SymPlGH.Paper.AnnulusValue.lemma_28_2_iv_printed ι P hroot m hm G hD sort Y hY

end Averaging

/-! ### Lemma 28.4 -/

section Available

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Hardness.Sorted
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation

/-- **Lemma 28.4 (the limit is insertable and in the closure)**, as printed. Let `X` be a matrix on the left colours
of the bipartite twinned Hadamard matrix that is constant on pairs of twin classes (read on the
classes), and let `Π` be the limit of the iterates of the averaging map `Φ` (for any Hadamard
matrix `H` with the averaging map of the Hadamard factor).
(i) If `X` is a nonzero multiple of a two-terminal value, then `Π(X)` (and `Π` of every entrywise
power of `X`) is a limit of multiples of two-terminal values.
(ii) If `X` is a member of an insertable list (a paid list of the twinned Hadamard matrix with
constant twin classes), then the list with `Π(X)` added is insertable. -/
theorem lemma_28_4_printed :
    (∀ {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
      (P : PeriodicLift fun x y => ι (B x y)) {t : Matrix (Fin l) (Fin l) K},
      t ∈ sortedExactTables (Matrix.of B) P.period → ∀ {c₀ : ℂ}, c₀ ≠ 0 →
      ∀ (Y : Matrix (Fin P.order) (Fin P.order) ℂ),
        (∀ x y, ι (t x y) = c₀ * Y (P.rowClass x) (P.rowClass y)) →
        ∀ (H : Matrix (Fin P.order) (Fin P.order) ℂ) (hK : H.IsHadamard),
          Channel.phi H = Channel.phi P.core → ∀ (n : ℕ),
          haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
          (fun p : Fin P.order × Fin P.order =>
            Channel.piMat hK (Matrix.of fun a b => Y a b ^ (n + 1)) p.1 p.2) ∈
              SymPlGH.polynomialClosure (PumpOne.actualSet ι P)) ∧
    (∀ {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
      {tag : Fin 2} {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K}
      (paid : D.PaidNativeSchurBinary tag tag A) (X : Matrix (Fin q) (Fin q) F.K),
      (∀ a b : crossDomains l r tag, A a.val b.val =
        X (D.quotientClass a.val) (D.quotientClass b.val)) →
      ∀ (positive : 0 < q) (width : Fin 2 → ℕ), (∀ s, 0 < width s) →
      (∀ s a, Nat.card {i : crossDomains l r s // D.quotientClass i.val = a} = width s) →
      ∀ (scalar : F.Kˣ) (period : ℕ), 0 < period →
      ∀ (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard),
        (∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) →
        ∃ L : Matrix (Fin q) (Fin q) F.K,
          (haveI : NeZero q := ⟨positive.ne'⟩
           L.map F.complexEmbedding =
              Channel.piMat (SymPlGH.Paper.Averaging.coreH_hadamard D scalar hadamard tag)
                (X.map F.complexEmbedding)) ∧
            Nonempty (DomainProductQuery F.planarHomBasis
              (appendOne paid.tables fun i j => L (D.quotientClass i) (D.quotientClass j))
              Fin.elim0 (fun _ => 1) (crossDomains l r)
              (appendOne paid.policy fun s t => s = tag ∧ t = tag) emptyPolicies
              SymPlGH.GHStatement.publicInputBits.toFinEncoding
              (numberFieldEncoding F.planarHomBasis).toFinEncoding
              (SymPlGH.GHStatement.value D.originalPresentation.symmetricBlockPresentation))) := by
  refine ⟨?_, ?_⟩
  · intro l r K _ ι B P t ht c₀ hc₀ Y hY H hK hH n
    exact PumpOne.piMat_mem_closure_actualSet ι P ht hc₀ Y hY H hK hH n
  · intro F l r q D tag A paid X pullback positive width positiveWidth fibres scalar period
      period_pos hadamard torsion
    exact SymPlGH.Paper.Averaging.exists_piMat_insertable D paid X pullback positive width
      positiveWidth fibres scalar period period_pos hadamard torsion

end Available

/-! ### Lemmas 28.8 and 28.9 -/

section Columns

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel Finset
open scoped Classical

/-- **Lemma 28.8 (the columns)**, as printed. Suppose that the Hadamard factor `K`, with row
indices labelled `lab : ι ≃ (D_p × 𝔽₂ᵉ) × D_a`, satisfies the hypothesis on the quotients for
`I_p ⊗ W_κ ⊗ J_a` (`RatioDiagonal`, with `0 < κ_t < 1`), and call two columns `c, c'` equivalent
if `q_{cc'}(j, s, u)` does not depend on `u`.
(i) This is an equivalence relation, with `a` classes (the fibres of `R.cls`) of `m / a` columns
each.
(ii) For each class `γ` there are a function `U_γ` on the row indices and a matrix `V_γ`, with
rows indexed by `D_p × 𝔽₂ᵉ` and columns by `γ`, all of whose values have absolute value `1`, with
`K((j,s,u), c) = U_γ(j,s,u) V_γ((j,s), c)` for `c ∈ γ`; and the square matrix `V_γ` of order
`m / a` has orthogonal rows and orthogonal columns.
(iii) For all columns `c, c'`, `∑_{r,r'} E_pt(r,r') q_{cc'}(r) conj q_{cc'}(r')` is `a m` if `c`
and `c'` are equivalent and `0` otherwise. -/
theorem lemma_28_8_printed :
    ∀ {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (lab : ι ≃ Lab k e × Fin a)
      (ρ : Fin e → ℝ) (K : Matrix ι ι ℂ), K.IsHadamard → ∀ [Nonempty ι],
      (∀ t, 0 < ρ t ∧ ρ t < 1) → RatioDiagonal (cubeR lab ρ) K →
      (Equivalence (Equivalent lab K) ∧
        ∃ R : RatioCube lab ρ K,
          (∀ c d, R.cls c = R.cls d ↔ Equivalent lab K c d) ∧ Fintype.card R.J = a ∧
          (∀ j, (univ.filter fun c => R.cls c = j).card = k * 2 ^ e) ∧
          ((∀ r j, conj (R.U r j) * R.U r j = 1) ∧ (∀ j i c, conj (R.V j i c) * R.V j i c = 1) ∧
            (∀ r c, K r c = R.U r (R.cls c) * R.V (R.cls c) (lab r).1 c) ∧
            (∀ j (i i' : Lab k e), ∑ c ∈ univ.filter (fun c => R.cls c = j),
              R.V j i c * conj (R.V j i' c) = if i = i' then ((k * 2 ^ e : ℕ) : ℂ) else 0) ∧
            (∀ j, ∀ c ∈ univ.filter (fun c => R.cls c = j),
              ∀ c' ∈ univ.filter (fun c => R.cls c = j),
              ∑ i, conj (R.V j i c) * R.V j i c' = if c = c' then ((k * 2 ^ e : ℕ) : ℂ) else 0))) ∧
      ∀ c d, ∑ r, ∑ r', (if (lab r).1 = (lab r').1 then (1 : ℂ) else 0) * w K c d r *
        conj (w K c d r') = if Equivalent lab K c d then (a : ℂ) * Fintype.card ι else 0 := by
  intro k e a ι _ _ lab ρ K hK _ hρ hfix
  obtain ⟨R⟩ := exists_ratioCube (lab := lab) hK hρ hfix
  have iff := RatioCube.cls_eq_iff_equivalent R hK hρ hfix
  have hcard : ∀ j, (univ.filter fun c => R.cls c = j).card = k * 2 ^ e := fun j =>
    (R.data j).choose_spec.card
  refine ⟨⟨⟨fun c => (iff c c).1 rfl, fun h => (iff _ _).1 ((iff _ _).2 h).symm,
      fun h₁ h₂ => (iff _ _).1 (((iff _ _).2 h₁).trans ((iff _ _).2 h₂))⟩,
    R, iff, ?_, hcard, ⟨R.U_unit, fun j i c => (R.data j).choose_spec.unit i c, R.fact,
      fun j => (R.data j).choose_spec.orth_row, fun j => (R.data j).choose_spec.orth_col⟩⟩,
    colTie hK hρ hfix⟩
  have hsum : Fintype.card ι = ∑ j : R.J, (univ.filter fun c => R.cls c = j).card :=
    card_eq_sum_card_fiberwise (f := R.cls) (s := univ) (t := univ) fun _ _ => mem_univ _
  simp only [hcard, sum_const, card_univ, smul_eq_mul] at hsum
  have hι : Fintype.card ι = k * 2 ^ e * a := by
    rw [Fintype.card_congr lab, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hk : 0 < k * 2 ^ e :=
    Nat.mul_pos (R.data (R.cls c₀)).choose_spec.k_pos (Nat.two_pow_pos e)
  have h := hsum.symm.trans hι
  rw [mul_comm (k * 2 ^ e) a] at h
  exact Nat.eq_of_mul_eq_mul_right hk h

/-- **Lemma 28.9 (the orthogonality rule)**, as printed. Under the hypothesis on the quotients for
`I_p ⊗ W_κ ⊗ J_a`, the factorisation of Lemma 28.8 exists, and for every such factorisation and
each class `γ` of columns there is a real symmetric matrix `Λ_γ` indexed by `γ` such that, for
all rows `i, i'` of `V_γ`,
`Λ_γ ρ_{γ,ii'} = (m / a) (I_p ⊗ W_κ)(i', i) ρ_{γ,ii'}`, with `ρ_{γ,ii'}(c) = V_γ(i,c) conj V_γ(i',c)`;
and consequently `∑_{c ∈ γ} ρ_{γ,i₁i₂}(c) ρ_{γ,i₃i₄}(c) = 0` whenever
`(I_p ⊗ W_κ)(i₂, i₁) ≠ (I_p ⊗ W_κ)(i₄, i₃)`. -/
theorem lemma_28_9_printed_core :
    ∀ {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (lab : ι ≃ Lab k e × Fin a)
      (ρ : Fin e → ℝ) (K : Matrix ι ι ℂ), K.IsHadamard → ∀ [Nonempty ι],
      (∀ t, 0 < ρ t ∧ ρ t < 1) → RatioDiagonal (cubeR lab ρ) K →
      Nonempty (RatioCube lab ρ K) ∧
      ∀ (R : RatioCube lab ρ K) (j : R.J), ∃ Λ : ι → ι → ℂ,
        (∀ c ∈ univ.filter (fun c => R.cls c = j), ∀ c' ∈ univ.filter (fun c => R.cls c = j),
          conj (Λ c c') = Λ c c' ∧ Λ c' c = Λ c c') ∧
        (∀ (i i' : Lab k e), ∀ c ∈ univ.filter (fun c => R.cls c = j),
          ∑ c' ∈ univ.filter (fun c => R.cls c = j), Λ c c' * (R.V j i c' * conj (R.V j i' c')) =
            ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i' i * (R.V j i c * conj (R.V j i' c))) ∧
        ∀ {i₁ i₂ i₃ i₄ : Lab k e}, cubeT ρ i₂ i₁ ≠ cubeT ρ i₄ i₃ →
          ∑ c ∈ univ.filter (fun c => R.cls c = j),
            R.V j i₁ c * conj (R.V j i₂ c) * R.V j i₃ c * conj (R.V j i₄ c) = 0 := by
  intro k e a ι _ _ lab ρ K hK _ hρ hfix
  refine ⟨exists_ratioCube (lab := lab) hK hρ hfix, fun R j => ?_⟩
  obtain ⟨Λ, hΛ⟩ := R.data j
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.a_pos.ne'
  refine ⟨fun c c' => (a : ℂ)⁻¹ * Λ c c', fun c hc c' hc' => ⟨?_, ?_⟩, fun i i' c hc => ?_,
    fun hne => hΛ.pairing hne⟩
  · rw [map_mul, map_inv₀, Complex.conj_natCast, hΛ.lam_real hc hc']
  · show (a : ℂ)⁻¹ * Λ c' c = (a : ℂ)⁻¹ * Λ c c'
    rw [hΛ.lam_symm hc hc']
  · have h := hΛ.lam_ratio i i' hc
    have e1 : (∑ c' ∈ univ.filter (fun c => R.cls c = j),
        (a : ℂ)⁻¹ * Λ c c' * (R.V j i c' * conj (R.V j i' c'))) =
        (a : ℂ)⁻¹ * ∑ c' ∈ univ.filter (fun c => R.cls c = j),
          Λ c c' * (R.V j i c' * conj (R.V j i' c')) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    show (∑ c' ∈ univ.filter (fun c => R.cls c = j),
        (a : ℂ)⁻¹ * Λ c c' * (R.V j i c' * conj (R.V j i' c'))) = _
    rw [e1, h]
    field_simp

end Columns

end SymPlGH.Paper.PrintedFirstPFD2
