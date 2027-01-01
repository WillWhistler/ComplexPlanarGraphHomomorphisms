module

public import SymPlGH.Paper.Section35Coordinates
public import SymPlGH.Hardness.Ordinary.Chart.Diagonal
public import SymPlGH.Hardness.Ordinary.Chart.Fusion
public import SymPlGH.Paper.HiddenRenumbering
public import SymPlGH.Hardness.Ordinary.ResidualTorsionProof
public import SymPlGH.Hardness.Ordinary.ResidualUnary
public import SymPlGH.Paper.Section36Residual
public import SymPlGH.Paper.OuterWireReadings
public import SymPlGH.Hardness.Ordinary.Coupon.Gadgets
public import SymPlGH.Hardness.Ordinary.Coupon.Corr
public import SymPlGH.Paper.Section37ModulusPrintedFinal
public import SymPlGH.Paper.Section37MomentCoordinates
public import SymPlGH.Hardness.Ordinary.CompilerHidden
public import SymPlGH.Hardness.Ordinary.ChartBank
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed
public import SymPlGH.Hardness.Ordinary.MomentFormClosed

/-!
# Printed statements of Sections 35 to 38, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_35_5_printed`: Lemma 35.5 (the hidden law).
* `lemma_35_10_printed`: Lemma 35.10 (the ends).
* `lemma_36_2_printed`: Lemma 36.2 (residual unaries).
* `theorem_36_5_printed`: Theorem 36.5 (residual finite type).
* `lemma_37_1_printed`: Lemma 37.1 (the odd shift).
* `lemma_37_3_printed`: Lemma 37.3 (the modulus).
* `lemma_37_4_printed`: Lemma 37.4 (residual constants).
* `lemma_38_1_printed`: Lemma 38.1 (hidden sums).
* `lemma_38_5_printed`: Lemma 38.5 (residual traces).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstE

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-! ### Lemma 35.5 and Lemma 35.10 -/

/-- **Lemma 35.5 (the hidden labels are characters)**: if the problem is not #P-hard and `X` is an extremal pump,
then after a change of signs and a renumbering of the hidden labels the Hadamard factor is
`C_{gg'}(X, X') U_g(k, g') U_{g'}(k', g)` (the field `hidden` of a hidden law), where the middle
matrices have entries of absolute value one, orthogonal rows, `C_{g'g} = C_{gg'}ᵀ` and
`C_{gg}(X, X) = 1`; each `U_g` is the character table of an abelian group law `*_g` with
identity `g`; and `g *_{g'} (g' *_g l) = l`. -/
theorem lemma_35_5_printed (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) :
    ∃ H : HiddenLaw P L X, ∀ i (Z : Fin H.s × Cube H.e), H.C i i Z Z = 1 := by
  obtain ⟨F⟩ := SymPlGH.Paper.Coordinates.factorForm hdiag nh hX
  obtain ⟨H, -⟩ := SymPlGH.Paper.Coordinates.hiddenLaw hdiag nh hX F
  exact ⟨H, fun i Z => H.C_diag hdiag i Z⟩

/-- **Lemma 35.10 (the phases at the two ends)**: let the Hadamard factor have the form (35.offdiagonal) of a
diagonal hidden law `D` with the permutations `perm`, and let its slices commute. Then for all
outer labels `g, j, l` the function `α_{g j, p} α_{g l, p} / α_{g, j *_g l, p}` does not depend on
`p` and is a quadratic phase; and, after a renumbering of the hidden labels inside each position,
the Hadamard factor has the form (35.offdiagonal) with endpoint phases taken at one residual label
`p₀`, that is, not depending on `p`. -/
theorem lemma_35_10_printed (D : DiagonalHiddenLaw P L X)
    {perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e)}
    (hres : ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
      D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
        (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val)
    (sc : ℂ) (hsc : sc ≠ 0)
    (comm : ∀ c d, Commute (SymPlGH.ProjectingSpider.triangleSlice L.core sc c)
      (SymPlGH.ProjectingSpider.triangleSlice L.core sc d)) :
    (∀ i j k : Fin D.h,
      (∀ p p' x, D.fv i j k p x = D.fv i j k p' x) ∧ ∀ p, IsQuadPhase (D.fv i j k p)) ∧
    ∃ σ : (Fin D.h × Fin D.s × Cube D.e × Fin D.h) ≃ (Fin D.h × Fin D.s × Cube D.e × Fin D.h),
      (∀ t, (σ t).1 = t.1 ∧ (σ t).2.1 = t.2.1 ∧ (σ t).2.2.1 = t.2.2.1) ∧
      ∀ u v, D.gauge u * D.gauge v * L.core u v =
        D.C (σ (D.label u)).1 (σ (D.label v)).1 ((σ (D.label u)).2.1, 0) ((σ (D.label v)).2.1, 0) *
          D.endpoint (σ (D.label u)).1 (σ (D.label v)).1 D.p₀ (σ (D.label u)).2.2.1 *
          D.endpoint (σ (D.label v)).1 (σ (D.label u)).1 D.p₀ (σ (D.label v)).2.2.1 *
          (-1 : ℂ) ^ (permPairing (perm (σ (D.label u)).1 (σ (D.label v)).1)
            (σ (D.label u)).2.2.1 (σ (D.label v)).2.2.1).val *
          D.U (σ (D.label u)).1 (σ (D.label u)).2.2.2 (σ (D.label v)).1 *
          D.U (σ (D.label v)).1 (σ (D.label v)).2.2.2 (σ (D.label u)).1 := by
  have fus := fun i j k => DiagonalHiddenLaw.fusion_of_comm D hres sc hsc comm i j k
  exact ⟨fus, SymPlGH.Paper.HiddenRenumbering.exists_hiddenRenumbering D hres
    (fun i j k p p' x => (fus i j k).1 p p' x)⟩

/-! ### Lemma 36.2 and Theorem 36.5 -/

/-- **Lemma 36.2 (one-leg values of `F_res`)**: if the problem is not #P-hard and `X` is an extremal pump,
every member of `Σ(1)` has torsion ratios, and one with nonnegative real entries is constant on
its support. -/
theorem lemma_36_2_printed (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) :
    ResidualTorsion C ι ∧
      ∀ u ∈ (residualCalculus C ι).mem 1, ∀ (α β : Fin C.h × Fin C.s) (ra rb : ℝ),
        u [α] = ra → u [β] = rb → 0 < ra → 0 < rb → ra = rb := by
  refine ⟨residualTorsion nh hX C ι, fun u hu α β ra rb ha hb hra hrb => ?_⟩
  have hlift := residualCalculus_lift C ι (approxEven_fIndicator nh hX C) hu
  have e : ∀ z : Fin C.h × Fin C.s,
      u (List.ofFn fun (_ : Fin 1) => fClass C (fRep C z)) = u [z] := by
    intro z
    simp [List.ofFn_succ, fClass_fRep]
  exact ApproxEven.unary_eq nh hlift (a := fun _ => fRep C α) (b := fun _ => fRep C β)
    (by rw [e]; exact ha) (by rw [e]; exact hb) hra hrb

/-- **Theorem 36.5 (`F_res` has finite type)**: if the problem is not #P-hard and `X` is an extremal
pump, for a number field `K` closed under complex conjugation, for every `n` the members of the
residual signature set `Σ(n)` lie on finitely many lines; and the same holds for the totals of
the limits of even gadget values on wires of which some are outer wires, for every number of legs
and every choice `κ` of the kinds of the wires. -/
theorem theorem_36_5_printed (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z)) :
    (∀ w : ℕ, (projectiveRay ℂ '' {F : (Fin w → Fin C.h × Fin C.s) → ℂ |
      ∃ f ∈ (residualCalculus C ι).mem w, ∀ a, F a = f (List.ofFn a)}).Finite) ∧
    (∀ (w : ℕ) (κ : Fin w → Bool),
      (projectiveRay ℂ '' {G : ((j : Fin w) → SymPlGH.Paper.OuterWires.WireLabel C (κ j)) → ℂ |
        ∃ T ∈ ApproxEven P L w, (∀ x, T x ∈ Set.range ι) ∧
          G = SymPlGH.Paper.OuterWires.wireReading C κ T}).Finite) :=
  ⟨fun w => residualCalculus_finiteRays C ι conjι
      (SymPlGH.Paper.Residual.noResidualPump hdiag nh hX C ι) (residualTorsion nh hX C ι) w,
    fun _ κ => SymPlGH.Paper.OuterWires.wireReadings_finiteRays hdiag nh hX C ι conjι κ⟩

/-! ### Lemmas 37.1, 37.3 and 37.4 -/

/-- **Lemma 37.1 (shift with odd corners)**: in the coordinates `C`, the Hadamard factor is `γ_a γ_{a'}` at
indices that agree in `(g, p, s)`; the shift with one further edge between its open corners has
the value of `qoF_eq`; and, if the indicator of `ann(R)` is a limit of even gadget values, this
tensor is a limit of gadget values whose open corners have the odd degrees `period − 1` and `1`
and whose outer wires are even. -/
theorem lemma_37_1_printed (hdiag : ∀ a, L.core a a = 1) (C : SeparatedChart P L X) :
    (∀ x y : Fin L.order, Coupon.base C x = Coupon.base C y →
      L.core x y = C.gauge x * C.gauge y) ∧
    type_of% (Coupon.GList.qoF_eq (C := C)) ∧
    ((fun x : Fin 2 → Fin L.order => Coupon.GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2 →
      Coupon.GList.qoF C ∈ Coupon.GList P L 4
        (fun j => if j = 1 then L.period - 1 else if j = 3 then 1 else 0)) :=
  ⟨fun _ _ h => Coupon.core_of_base C h, Coupon.GList.qoF_eq (C := C),
    fun hO => Coupon.GList.qoF_mem C hdiag hO⟩

open Classical in
/-- **Lemma 37.3 (the modulus does not depend on the bits)**: if the problem is not #P-hard and `X` is an extremal pump,
(a) a function of two cables supported on triples and realised by a network that is
`(s, s') ↦ u(s) u(s')` on the cables over a triple, for `u` with nonnegative real entries, has
`u` constant; (b) for every `d` and every cable `(g, p, j)` the function `s ↦ |δ_d(g, p, j, s)|²`
is constant. -/
theorem lemma_37_3_printed_core (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    (∀ {F : SymPlGH.Paper.ModulusPrinted.CableArg C →
        SymPlGH.Paper.ModulusPrinted.CableArg C → ℂ},
      SymPlGH.Paper.ModulusPrinted.SupportedOnTriples C F →
      SymPlGH.Paper.ModulusPrinted.PrintedNetwork C F →
      ∀ (b : Moments.Cable C) (u : Cube C.e → ℝ), (∀ s, 0 ≤ u s) →
        (∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') →
        ∀ s s', u s = u s') ∧
    (∀ (d : ℕ) (b : Moments.Cable C) (s s' : Cube C.e),
      Complex.normSq (Moments.cab C d b s) = Complex.normSq (Moments.cab C d b s')) :=
  ⟨fun hF N b u nonneg hu =>
      SymPlGH.Paper.ModulusPrinted.modulus_const_printed hdiag nh hX C hF N b u nonneg hu,
    fun d b s s' => SymPlGH.Paper.MomentCoordinates.normSq_const hdiag nh hX C d b s s'⟩

/-- **Lemma 37.4 (one modulus; the residual label enters by a constant)**: if the problem is not #P-hard and `X` is an extremal
pump, for every degree `d`: (i) there is `c_d > 0` with `|δ_d(g, p, j, s)|² = c_d` for all live
triples and all `s`; (ii) for fixed `g` and `j` and live triples `(g, p, j)`, `(g, p', j)` the
functions `δ_d(g, p, j, ·)` and `δ_d(g, p', j, ·)` are proportional. -/
theorem lemma_37_4_printed (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ b : Moments.Cable C, Moments.Live C d b → ∀ s,
      Complex.normSq (Moments.cab C d b s) = c) ∧
    (∀ {α β : Moments.Cable C}, Moments.Live C d α → Moments.Live C d β → α.1 = β.1 →
      α.2.2 = β.2.2 → ∃ c : ℂ, c ≠ 0 ∧ ∀ s, Moments.cab C d α s = c * Moments.cab C d β s) :=
  ⟨SymPlGH.Paper.MomentCoordinates.one_modulus hdiag nh hX C d,
    fun hα hβ hi hk => SymPlGH.Paper.MomentCoordinates.proportional hdiag nh hX C d hα hβ hi hk⟩

/-! ### Lemma 38.1 and Lemma 38.5 -/

/-- **Lemma 38.1 (hidden sums)**: for the character table `U_g` of the group law `*_g`, the sum
over the hidden labels of `U_g(k, j₁) ⋯ U_g(k, j_n)` is `h` if `j₁ *_g ⋯ *_g j_n = g` and `0`
otherwise; and for several vertices `w`, each with its own outer label `ω w` and its own list,
the sum over all their hidden labels of the product is the product of these numbers. -/
theorem lemma_38_1_printed (C : SeparatedChart P L X) :
    (∀ (i : Fin C.h) {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → Fin C.h),
      ∑ a, ∏ t ∈ s, C.U i a (c t) = if outerProd C i s c = i then (C.h : ℂ) else 0) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W] {ι : Type} [DecidableEq ι] (ω : W → Fin C.h)
      (s : W → Finset ι) (c : W → ι → Fin C.h),
      ∑ A : W → Fin C.h, ∏ w, ∏ t ∈ s w, C.U (ω w) (A w) (c w t) =
        ∏ w, if outerProd C (ω w) (s w) (c w) = ω w then (C.h : ℂ) else 0) := by
  refine ⟨fun i _ _ s c => hidden_sum C i s c, fun {W} _ _ {ι} _ ω s c => ?_⟩
  have hps := Fintype.prod_sum (fun (w : W) (a : Fin C.h) => ∏ t ∈ s w, C.U (ω w) a (c w t))
  rw [← hps]
  exact Finset.prod_congr rfl fun w _ => hidden_sum C (ω w) (s w) (c w)

/-- **Lemma 38.5 (residual traces)**: if the problem is not #P-hard, for an extremal pump `X`,
its coordinates `C`, a reading `M = r X` of the pump over the field of the presentation and the
compiler data `D` of the gadget (Lemma 38.3), there is a finite set `T₁` such that, for every
matching sequence of tags, the trace of the product of the residual matrices is zero or a unit of
the ring generated by `T₁`. -/
theorem lemma_38_5_printed_core (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) (hr : 0 < r)
    (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom)
    (D : CompilerData C M r) :
    ∃ T1 : Finset D.F.K', ∀ k (w : Fin k → D.F.Tag), D.F.Matching w →
      Matrix.trace (CompilerFactorization.wordProd D.F.R k w) ≠ 0 →
        IsRingUnit (Subring.closure (T1 : Set D.F.K'))
          (Matrix.trace (CompilerFactorization.wordProd D.F.R k w)) := by
  have hC := Moments.momentFormTheorem_holds P L hdiag hord nh X hX C
  obtain ⟨rb⟩ := compilerRecordTheorem P L hdiag hord nh X hX C hC M r hr hM D
  obtain ⟨T1, h1, -⟩ := chartUnits_of D.F D.gauss rb
  exact ⟨T1, h1⟩

end SymPlGH.Paper.PrintedFirstE
