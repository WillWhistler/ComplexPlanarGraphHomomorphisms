module

public import SymPlGH.Hardness.Ordinary.CompilerAssemble
public import SymPlGH.Hardness.Ordinary.TaggedCouponInputs
public import SymPlGH.Paper.Section37MomentCoordinates

@[expose] public section

attribute [local simp] Function.swap

/-!
# Expansion by tags (Lemma 38.3)

Lemma 38.3 of the paper, at a host whose problem is not `#P`-hard, for an extremal pump `X` with a
separated chart `C` and for every connected gadget `G` of the pump with two distinct neutral
terminals: the compiler data of `G` (the expansion (i) of the reading `M` of the pump over the
assignments of two outer labels to every vertex, with the Gauss sums of the bits), and the tagged
coupon (ii). The supported form of the moments is a theorem (`Moments.momentFormTheorem_holds`),
and so are the limits of even gadget values that the coupon network uses
(`approxEven_oInd`, `approxEven_eIndF`).

* `compilerData_of_gadget`: Lemma 38.3(i), the compiler data on a given gadget of the pump.
* `tags`: Lemma 38.3(i) and (ii) for every connected gadget with two distinct neutral terminals.
-/

noncomputable section

namespace SymPlGH.Paper.Tags

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **Lemma 38.3(i)** on a given gadget: for every connected gadget `G` of the pump with two
distinct terminals of degree the period (neutral terminals) and a drawing with the terminals on the
outer face, the reading `M` of the pump has compiler data on `G`: the factorization over the
assignments of two outer labels to the vertices of `G`, over a number field closed under
conjugation, with the active matrices sums of a quadratic phase over the inner vertices. -/
theorem compilerData_of_gadget (hC : MomentForm C)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) (hr : 0 < r) (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom)
    (hX : IsExtremalPump P L X) (hord : 2 ≤ L.order)
    {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) (hconn : GraphConnected G)
    (hdeg : ∀ i, G.degree (.inl i) = L.period) (κ0 : ℂ) (hκ0 : κ0 ≠ 0)
    (hXcv : ∀ i j,
      (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j]) :
    ∃ D : CompilerData C M r, ∃ (_ : D.V = V) (_ : D.E = E), HEq D.graph G := by
  obtain ⟨lam, ρn, qn, hsq, hρ, hq, hmom⟩ := exists_momentData C hC
  let T := (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)
  let c0C : ℂ := (r : ℂ) * κ0 / (C.h : ℂ) ^ 2
  let S : Fin L.order → Fin L.order → ℂ := fun u v => ∑ t : T,
    if (C.label u).1 = t.1 (.inl 0) ∧ (C.label v).1 = t.1 (.inl 1) then
      resTag C G lam ρn qn t (C.label u).2.1 (C.label v).2.1 *
        actTag C G qn t (C.label u).2.2.1 (C.label v).2.2.1 else 0
  have hread : ∀ u v, P.field.complexEmbedding (M u v) = c0C * S u v :=
    reading_eq C G lam ρn qn hdeg hmom κ0 hXcv M r hM
  have hh : (C.h : ℂ) ≠ 0 := by
    have := C.two_le_h
    exact_mod_cast (by omega : C.h ≠ 0)
  have hc0ne : c0C ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hκ0) (pow_ne_zero 2 hh)
  have hc0 : IsAlgebraic ℚ c0C := by
    let u : Fin L.order := ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := hX.2.1 u
    have hMuv : P.field.complexEmbedding (M u v) = r * X u v := by
      have := congrFun (congrFun hM u) v
      simpa using this
    have hne : P.field.complexEmbedding (M u v) ≠ 0 := by
      rw [hMuv]
      exact mul_ne_zero (by exact_mod_cast hr.ne') (by exact_mod_cast hv)
    have hS : IsAlgebraic ℚ (S u v) := by
      rw [← mem_alg_iff]
      refine Subalgebra.sum_mem _ fun t _ => ?_
      split_ifs
      · exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (resTag_alg C G lam ρn qn hsq hρ _ _ _))
          (mem_alg_iff.mpr (actTag_alg C G qn hq _ _ _))
      · exact Subalgebra.zero_mem _
    have hSne : S u v ≠ 0 := fun h => hne (by rw [hread u v, h, mul_zero])
    have e : c0C = P.field.complexEmbedding (M u v) * (S u v)⁻¹ := by
      rw [hread u v, mul_assoc, mul_inv_cancel₀ hSne, mul_one]
    rw [e, ← mem_alg_iff]
    exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (P.field.isAlgebraic_complexEmbedding _))
      (mem_alg_iff.mpr (IsAlgebraic.inv_iff.mpr hS))
  let vals : Unit ⊕ Unit ⊕ (T × Fin C.s × Fin C.s) → ℂ :=
    Sum.elim (fun _ => c0C) (Sum.elim (fun _ => Complex.I) (fun x => resTag C G lam ρn qn x.1 x.2.1 x.2.2))
  have halg : ∀ i, IsAlgebraic ℚ (vals i) := by
    rintro (_ | _ | x)
    · exact hc0
    · exact isAlgebraic_I
    · exact resTag_alg C G lam ρn qn hsq hρ _ _ _
  obtain ⟨F₀, old₀, w₀, hold₀, hw₀⟩ := SymPlGH.Record.Direct.exists_overfieldValues P.field vals halg
  let F₁ := F₀.conjugateExtension
  let ι₁ : F₀.K →+* F₁.K := F₀.conjugateExtensionMap.toRingHom
  let old : P.field.K →+* F₁.K := ι₁.comp old₀.toRingHom
  let w : Unit ⊕ Unit ⊕ (T × Fin C.s × Fin C.s) → F₁.K := fun i => ι₁ (w₀ i)
  have hold : ∀ z, F₁.complexEmbedding (old z) = P.field.complexEmbedding z := hold₀
  have hw : ∀ i, F₁.complexEmbedding (w i) = vals i := hw₀
  let σK : F₁.K →+* F₁.K := conjugateClosedExactFieldConj F₀.extensionConstants
  have hσK : ∀ z, F₁.complexEmbedding (σK z) = starRingEnd ℂ (F₁.complexEmbedding z) :=
    fun z => conjugateClosedExactFieldConj_complex F₀.extensionConstants z
  have : NumberField F₁.K := SymPlGH.FiniteType.ExactFieldPresentation.numberField F₁
  let φ : F₁.K →+* ℂ := F₁.complexEmbedding
  have : CharZero F₁.K := RingHom.charZero φ
  let iK : F₁.K := w (Sum.inr (Sum.inl ()))
  have hiK : φ iK = Complex.I := hw _
  let Qt : T → PhaseForm (Fin C.e ⊕ Fin C.e ⊕ V × Fin C.e) := fun t =>
    if hc : IsCurrentTag C G t then Classical.choose (actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq)
    else ⟨0, 0, 0⟩
  have hQt : ∀ t (hc : IsCurrentTag C G t) x0 x1, actMat C G qn t.1 t.2 x0 x1 =
      ∑ z : V × Fin C.e → ZMod 2, ipow ((Qt t).eval (Sum.elim x0 (Sum.elim x1 z))) := by
    intro t hc
    simp only [Qt, hc, ↓reduceDIte]
    exact Classical.choose_spec (actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq)
  let pureK : T → Matrix (Cube C.e) (Cube C.e) F₁.K := fun t x0 x1 =>
    if IsCurrentTag C G t then ∑ z : V × Fin C.e → ZMod 2, kpow iK ((Qt t).eval (Sum.elim x0 (Sum.elim x1 z)))
    else 0
  let constK : T → F₁.K := fun _ => (C.h : F₁.K) ^ Fintype.card (Fin 2 ⊕ V)
  have hG : ∀ t x0 x1, φ ((constK t • pureK t) x0 x1) = actTag C G qn t x0 x1 := by
    intro t x0 x1
    show φ (constK t * pureK t x0 x1) = actTag C G qn t x0 x1
    simp only [constK, pureK, actTag]
    by_cases hc : IsCurrentTag C G t
    · simp only [hc, ↓reduceIte, map_mul, map_pow, map_natCast, map_sum, map_kpow φ hiK, Matrix.smul_apply,
        smul_eq_mul, hQt t hc]
    · simp [hc]
  have hc0K : w (Sum.inl ()) ≠ 0 := by
    intro h
    have := hw (Sum.inl ())
    rw [h, map_zero] at this
    exact hc0ne this.symm
  let Rk : T → Matrix (Fin C.s) (Fin C.s) F₁.K := fun t p p' => w (Sum.inr (Sum.inr (t, p, p')))
  let Gk : T → Matrix (Cube C.e) (Cube C.e) F₁.K := fun t => constK t • pureK t
  have hfactor : M.map old = w (Sum.inl ()) • ∑ t : T,
      (fibreInclusion (K := F₁.K) C.label (t.1 (.inl 0)) *
        Matrix.kroneckerMap (· * ·) (Rk t) (Gk t)) *
        (fibreInclusion (K := F₁.K) C.label (t.1 (.inl 1))).transpose := by
    ext u v
    apply φ.injective
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, map_mul, map_sum]
    simp only [fibre_entry]
    change φ (old (M u v)) = _
    rw [hold, hread u v, hw (Sum.inl ())]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [map_mul, hG]
      congr 1
      exact (hw (Sum.inr (Sum.inr (t, _, _)))).symm
    · rw [map_zero]
  let F : CompilerFactorization C M :=
    { K' := F₁.K
      j := old
      φ := φ
      compat := RingHom.ext hold
      Tag := T
      c0 := w (Sum.inl ())
      c0_ne_zero := hc0K
      inLabel := fun t => t.1 (.inl 1)
      outLabel := fun t => t.1 (.inl 0)
      R := Rk
      G := Gk
      factor := hfactor }
  have hconst : ∀ t, constK t ≠ 0 := fun _ =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := C.two_le_h; omega))
  have hpure : ∀ t, PureCircuit iK (pureK t) := by
    intro t
    by_cases hc : IsCurrentTag C G t
    · exact ⟨V × Fin C.e, inferInstance, inferInstance, Qt t, fun x y => by simp only [pureK, hc, ↓reduceIte]⟩
    · have : pureK t = 0 := by
        ext x0 x1
        simp [pureK, hc]
      rw [this]
      exact pureCircuit_zero φ hiK
  refine ⟨{
    V := V
    E := E
    graph := G
    drawing := hD
    connected := hconn
    degree_mark := hdeg
    κ0 := κ0
    κ0_ne := hκ0
    classValue := hXcv
    lam := lam
    ρn := ρn
    qn := qn
    sqrt_algebraic := hsq
    ρn_algebraic := hρ
    qn_quad := hq
    moment := hmom
    F := F
    gauss := {
      iK := iK
      iK_map := hiK
      const := constK
      const_ne := hconst
      pure := pureK
      G_eq := fun _ => rfl
      pure_circuit := hpure }
    tag := Equiv.refl T
    outLabel_eq := fun _ => rfl
    inLabel_eq := fun _ => rfl
    R_eq := fun t p p' => hw (Sum.inr (Sum.inr (t, p, p')))
    G_eq := hG
    c0_eq := hw (Sum.inl ())
    σ := σK
    σ_conj := hσK }, rfl, rfl, HEq.rfl⟩

/-- **Lemma 38.3** (expansion by tags): for every connected gadget `G` of an extremal pump with two
distinct neutral terminals there are compiler data on `G` (part (i)) with a tagged coupon
(part (ii)): an encoding `enc` of the tags by tuples of outer labels, injective on the admissible
tags, and a limit of even gadget values with two marks and the reader marks whose slice at reader
labels `z` is the sum of the tag matrices of the tags `t` with `enc t` the outer labels of `z`. -/
theorem tags (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) (hr : 0 < r)
    (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom)
    {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) (hconn : GraphConnected G)
    (hdeg : ∀ i, G.degree (.inl i) = L.period) (κ0 : ℂ) (hκ0 : κ0 ≠ 0)
    (hXcv : ∀ i j,
      (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j]) :
    ∃ D : CompilerData C M r, (∃ (_ : D.V = V) (_ : D.E = E), HEq D.graph G) ∧
      HasTaggedCoupon D := by
  have hord := MomentCoordinates.two_le_order C
  have hC : MomentForm C := Moments.momentFormTheorem_holds P L hdiag hord nh X hX C
  obtain ⟨D, hD'⟩ := compilerData_of_gadget C hC M r hr hM hX hord G hD hconn hdeg κ0 hκ0 hXcv
  exact ⟨D, hD', hasTaggedCoupon hdiag hX D⟩

/-- **Lemma 38.3** for the gadget of the pump given by its class value: every extremal pump has a
connected gadget with two distinct neutral terminals, and its compiler data have a tagged
coupon. -/
theorem exists_tags (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ)
    (hr : 0 < r) (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom) :
    ∃ D : CompilerData C M r, HasTaggedCoupon D := by
  obtain ⟨V, E, _, _, G, hD, hconn, hdeg, κ0, hκ0, hXcv⟩ := exists_classValue_of_extremal hX.1
  obtain ⟨D, -, h⟩ := tags C hdiag nh hX M r hr hM G hD hconn hdeg κ0 hκ0 hXcv
  exact ⟨D, h⟩

end SymPlGH.Paper.Tags
