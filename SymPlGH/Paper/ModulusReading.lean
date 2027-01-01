module

public import SymPlGH.Hardness.Ordinary.MomentModulusApprox
public import SymPlGH.Hardness.Ordinary.ClassCodeProjectionGO
public import SymPlGH.Hardness.Ordinary.ClassAdjoinableOps
public import SymPlGH.Hardness.Ordinary.ClassDiamond
public import SymPlGH.Hardness.Ordinary.Chart.SepNetwork

/-!
# A moment split by the characters of the hidden label

Let `C` be a separated chart of the extremal pump, with signs `γ`. For a
degree `d` the term of the gauged moment `γ_a^d W_a(d)` at the character `j`
of the hidden label has the coefficient
`δ_d(g, p, j, s) = h⁻¹ Σ_k conj U_g(k, j) γ_a^d W_a(d)`, `a = (g, p, s, k)`
(`modulusReader`). The matrix `|δ_d|²` on indices has at `(a, a')` the entry
`|δ_d(g, p, j, s)|²` for `a = (g, p, s, k)` and `a'` in the outer part `j`
(`modulusMatrix`).

* `modulusMatrix_approxEven`: it is a limit of even gadget values;
* `modulusMatrix_realAdjoinable`: it is insertable (a positive multiple of
  the reading of an adjoinable class matrix). The physical network is the
  four-mark modulus gadget (the four-cycle with the chord and the two
  moment-carrying pendant fields) with its marks led by the pullbacks of the
  adjoinable code indicators of `F`, `O`, `G` and `O` to two new marks; it is
  built from ordered boundary tensors, so it is plane, and its value on
  physical colours is a nonzero constant times the class matrix;
* `componentOuterReading_modulusBinary`: its reading on a component wire at
  the first argument and an outer wire at the second is
  `((g, p), j) ↦ m Σ_s |δ_d(g, p, j, s)|²`;
* `splitMoment`: the three statements together, under the hypotheses of the
  setting (not hard, unit diagonal, an extremal pump with a separated chart).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ModulusReading

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open scoped BigOperators ComplexConjugate

/-! ### Ordered boundary tensors: change of field and further primitives -/

section Boundary

variable {C' K K' : Type} [Fintype C'] [Field K] [Field K']

theorem obv_map (φ : K →+* K') {tables : Set (Matrix C' C' K)} {tables' : Set (Matrix C' C' K')}
    (ht : ∀ A ∈ tables, A.map φ ∈ tables') {n : ℕ} {f : (Fin n → C') → K}
    (hf : f ∈ orderedBoundaryGraphValues tables n) :
    (fun x => φ (f x)) ∈ orderedBoundaryGraphValues tables' n := by
  obtain ⟨V, E, _, _, G, hD, A, hA, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, G, hD, fun e => (A e).map φ, fun e => ht _ (hA e), ?_⟩
  funext x
  simp only [boundaryGraphValue, map_sum, map_mul, map_prod, map_one, Matrix.map_apply]

variable {tables : Set (Matrix C' C' K)}

theorem t5_adj0 {F : C' → C' → C' → C' → C' → K} (h : Chart.T5 F ∈ orderedBoundaryGraphValues tables 5)
    (A : Matrix C' C' K) (hA : A ∈ tables) :
    Chart.T5 (fun a b c d e => F a b c d e * A a b) ∈ orderedBoundaryGraphValues tables 5 := by
  have := Chart.obv_adj tables h (0 : Fin (5-1)) A hA; convert this using 1; funext p; rfl

theorem t4_adj0 {F : C' → C' → C' → C' → K} (h : Chart.T4 F ∈ orderedBoundaryGraphValues tables 4)
    (A : Matrix C' C' K) (hA : A ∈ tables) :
    Chart.T4 (fun a b c d => F a b c d * A a b) ∈ orderedBoundaryGraphValues tables 4 := by
  have := Chart.obv_adj tables h (0 : Fin (4-1)) A hA; convert this using 1; funext p; rfl

end Boundary

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-! ### The matrix `|δ_d|²` and its reading -/

/-- **The matrix `|δ_d|²`** on indices: at `(a, a')` the squared modulus of
the coefficient of the gauged moment of degree `n` at the position of `a` and
the character given by the outer label of `a'`. -/
def modulusMatrix (n : ℕ) : Matrix (Fin L.order) (Fin L.order) ℝ := fun a a' =>
  Complex.normSq (modulusReader C n (C.label a).1 (C.label a).2.1 (C.label a').1 (C.label a).2.2.1)

theorem modulusBinary_eq_matrix (n : ℕ) (u : Fin 2 → Fin L.order) :
    modulusBinary C n u = (modulusMatrix C n (u 0) (u 1) : ℂ) := rfl

/-- **`|δ_d|²` is a limit of even gadget values.** -/
theorem modulusMatrix_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun u : Fin 2 → Fin L.order => (modulusMatrix C n (u 0) (u 1) : ℂ)) ∈ ApproxEven P L 2 :=
  modulusBinary_approxEven C nh hX hdiag n

/-- **The reading on a component wire and an outer wire** of a class tensor
with two arguments: the sum over the indices `u` of the component `f` and the
indices `w` of the outer part `j`. -/
def componentOuterReading (T : (Fin 2 → Fin L.order) → ℂ) (f : Fin C.h × Fin C.s) (j : Fin C.h) :
    ℂ :=
  ∑ u, ∑ w, (if fClass C u = f then (1 : ℂ) else 0) *
    ((if (C.label w).1 = j then (1 : ℂ) else 0) * T ![u, w])

/-- **The reading of `|δ_d|²`** on a component wire at the first argument and
an outer wire at the second is `((g, p), j) ↦ m Σ_s |δ_d(g, p, j, s)|²`. -/
theorem componentOuterReading_modulusBinary (n : ℕ) (g : Fin C.h) (p : Fin C.s) (j : Fin C.h) :
    componentOuterReading C (modulusBinary C n) (g, p) j =
      (L.order : ℂ) * ((∑ s, Complex.normSq (modulusReader C n g p j s) : ℝ) : ℂ) := by
  unfold componentOuterReading
  have inner : ∀ u, ∑ w, (if (C.label w).1 = j then (1 : ℂ) else 0) * modulusBinary C n ![u, w] =
      ((C.s : ℂ) * 2 ^ C.e * C.h) *
        (Complex.normSq (modulusReader C n (C.label u).1 (C.label u).2.1 j (C.label u).2.2.1) : ℂ) := by
    intro u
    rw [Moments.sum_label C]
    rw [Finset.sum_eq_single j]
    · simp only [label_colour, modulusBinary, Matrix.cons_val_zero, Matrix.cons_val_one,
        ite_true, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Cube, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      ring
    · intro l _ hl
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun b _ => ?_
      simp [label_colour, hl]
    · simp
  have outer : ∀ u, (if fClass C u = (g, p) then (1 : ℂ) else 0) *
      ∑ w, (if (C.label w).1 = j then (1 : ℂ) else 0) * modulusBinary C n ![u, w] =
      ∑ w, (if fClass C u = (g, p) then (1 : ℂ) else 0) *
        ((if (C.label w).1 = j then (1 : ℂ) else 0) * modulusBinary C n ![u, w]) := fun u =>
    Finset.mul_sum _ _ _
  simp only [← outer, inner]
  rw [sum_fClass C _ (g, p)]
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hord : (L.order : ℂ) = (C.h : ℂ) * C.h * C.s * 2 ^ C.e := by exact_mod_cast C.order_eq
  rw [hord]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-! ### The physical network of `|δ_d|²` -/

/-- Summing a function of the class over physical colours. -/
theorem sum_rc (g : Fin L.order → ℂ) :
    ∑ c : Fin q, g (L.rowClass c) = (L.rowSize : ℂ) * ∑ a, g a := by
  rw [sum_rowClass (L := L) g, nsmul_eq_mul]

theorem sum4_rowClass (Φ : Fin L.order → Fin L.order → Fin L.order → Fin L.order → ℂ) :
    ∑ c3 : Fin q, ∑ c2 : Fin q, ∑ c1 : Fin q, ∑ c0 : Fin q,
        Φ (L.rowClass c0) (L.rowClass c1) (L.rowClass c2) (L.rowClass c3) =
      (L.rowSize : ℂ) ^ 4 * ∑ a3, ∑ a2, ∑ a1, ∑ a0, Φ a0 a1 a2 a3 := by
  have e1 : ∀ c1 c2 c3 : Fin q, ∑ c0 : Fin q,
      Φ (L.rowClass c0) (L.rowClass c1) (L.rowClass c2) (L.rowClass c3) =
      (L.rowSize : ℂ) * ∑ a0, Φ a0 (L.rowClass c1) (L.rowClass c2) (L.rowClass c3) :=
    fun c1 c2 c3 => sum_rc (fun a0 => Φ a0 (L.rowClass c1) (L.rowClass c2) (L.rowClass c3))
  have e2 : ∀ c2 c3 : Fin q, ∑ c1 : Fin q,
      (L.rowSize : ℂ) * ∑ a0, Φ a0 (L.rowClass c1) (L.rowClass c2) (L.rowClass c3) =
      (L.rowSize : ℂ) * ((L.rowSize : ℂ) * ∑ a1, ∑ a0, Φ a0 a1 (L.rowClass c2) (L.rowClass c3)) :=
    fun c2 c3 => by
      rw [← Finset.mul_sum]
      congr 1
      exact sum_rc (fun a1 => ∑ a0, Φ a0 a1 (L.rowClass c2) (L.rowClass c3))
  have e3 : ∀ c3 : Fin q, ∑ c2 : Fin q,
      (L.rowSize : ℂ) * ((L.rowSize : ℂ) * ∑ a1, ∑ a0, Φ a0 a1 (L.rowClass c2) (L.rowClass c3)) =
      (L.rowSize : ℂ) * ((L.rowSize : ℂ) * ((L.rowSize : ℂ) *
        ∑ a2, ∑ a1, ∑ a0, Φ a0 a1 a2 (L.rowClass c3))) :=
    fun c3 => by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      exact sum_rc (fun a2 => ∑ a1, ∑ a0, Φ a0 a1 a2 (L.rowClass c3))
  have e4 : ∑ c3 : Fin q, (L.rowSize : ℂ) * ((L.rowSize : ℂ) * ((L.rowSize : ℂ) *
        ∑ a2, ∑ a1, ∑ a0, Φ a0 a1 a2 (L.rowClass c3))) =
      (L.rowSize : ℂ) * ((L.rowSize : ℂ) * ((L.rowSize : ℂ) *
        ((L.rowSize : ℂ) * ∑ a3, ∑ a2, ∑ a1, ∑ a0, Φ a0 a1 a2 a3))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 3
    exact sum_rc (fun a3 => ∑ a2, ∑ a1, ∑ a0, Φ a0 a1 a2 a3)
  simp only [e1, e2, e3, e4]
  ring

section Network

variable (RF RG RO : Matrix (Fin L.order) (Fin L.order) Qbar)

/-- The physical value of the linked modulus network at the physical colours
`u` (first mark) and `w` (second mark). -/
def physModulus (n : ℕ) (u w : Fin q) : Qbar :=
  ∑ c3, (∑ c2, (∑ c1, (∑ c0, P.field.intoQbar (modGadget P L n ![c0, c1, c2, c3]) *
    classPullback L RF u c0) * classPullback L RO u c1) * classPullback L RG u c2) *
      classPullback L RO w c3

/-- The tables of the network: the edge and the pullbacks of the three code
indicators. -/
def netTables : Set (Matrix (Fin q) (Fin q) Qbar) :=
  insert (edgeQbar P) (Set.range fun i => classPullback L (![RF, RG, RO] i))

/-- **The linked modulus network is plane**: it is built from ordered
boundary tensors. -/
theorem physModulus_planar (n : ℕ) :
    PlanarBinaryGraphValue (netTables RF RG RO) (Matrix.of fun u w => physModulus RF RG RO n u w) := by
  set T := netTables RF RG RO with hT
  have hF : classPullback L RF ∈ T := Set.mem_insert_of_mem _ ⟨0, rfl⟩
  have hG : classPullback L RG ∈ T := Set.mem_insert_of_mem _ ⟨1, rfl⟩
  have hO : classPullback L RO ∈ T := Set.mem_insert_of_mem _ ⟨2, rfl⟩
  have h0 : Chart.T4 (fun c0 c1 c2 c3 => P.field.intoQbar (modGadget P L n ![c0, c1, c2, c3])) ∈
      orderedBoundaryGraphValues T 4 := by
    have hm := obv_map (tables' := T) P.field.intoQbar (by
      intro A hA
      rw [Set.mem_singleton_iff.mp hA]
      exact Set.mem_insert _ _) (modGadget_mem P L n)
    convert hm using 1
    funext p
    simp only [Chart.T4]
    congr 2
  have h1 := Chart.t5_bare h0
  have h2 := t5_adj0 h1 _ hF
  have h3 := Chart.t5_rot (Chart.t5_rot (Chart.t5_rot (Chart.t5_rot h2)))
  have h4 := Chart.t5_sum h3
  have h5 := Chart.t4_rot h4
  have h6 := t4_adj0 h5 _ hO
  have h7 := Chart.t4_rot (Chart.t4_rot (Chart.t4_rot h6))
  have h8 := Chart.t4_sum h7
  have h9 := Chart.t3_rot h8
  have h10 := Chart.t3_adj0 h9 _ hG
  have h11 := Chart.t3_rot (Chart.t3_rot h10)
  have h12 := Chart.t3_sum h11
  have h13 := Chart.t3_bare h12
  have h14 := Chart.t3_adj0 h13 _ hO
  have h15 := Chart.t3_rot (Chart.t3_rot h14)
  have h16 := Chart.t3_sum h15
  exact Chart.obv_two T h16

end Network

/-! ### The class matrix of the network -/

section Reading

variable {RF RG RO : Matrix (Fin L.order) (Fin L.order) Qbar}

theorem pullback_read {R : Matrix (Fin L.order) (Fin L.order) Qbar} {S : Fin L.order → Fin L.order → Prop}
    [∀ a b, Decidable (S a b)]
    (read : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = ((if S a b then (1 : ℝ) else 0 : ℝ) : ℂ))
    (x y : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (classPullback L R x y) =
      if S (L.rowClass x) (L.rowClass y) then 1 else 0 := by
  show SymPlGH.Bridge.qbarComplexEmbedding (R _ _) = _
  rw [read]
  split_ifs <;> simp

theorem codeF_eq (a b : Fin L.order) :
    codeF C ![a, b] = if SameF C a b then 1 else 0 := by
  unfold codeF sameF
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1

theorem codeG_eq (a b : Fin L.order) :
    codeG C ![a, b] = if SameG C a b then 1 else 0 := by
  unfold codeG sameG
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1

theorem codeO_eq (a b : Fin L.order) :
    codeO C ![a, b] = if SameO C a b then 1 else 0 := by
  unfold codeO
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1

theorem modLinked_flat (n : ℕ) (u w : Fin L.order) :
    modLinked C n u w = ∑ a3, ∑ a2, ∑ a1, ∑ a0, codeO C ![w, a3] * (codeG C ![u, a2] *
      (codeO C ![u, a1] * (codeF C ![u, a0] * modClass P L n ![a0, a1, a2, a3]))) := by
  unfold modLinked
  simp only [Finset.mul_sum]

/-- **The physical network reads the linked modulus tensor.** -/
theorem physModulus_read
    (readF : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (RF a b) =
      ((if SameF C a b then (1 : ℝ) else 0 : ℝ) : ℂ))
    (readG : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (RG a b) =
      ((if SameG C a b then (1 : ℝ) else 0 : ℝ) : ℂ))
    (readO : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (RO a b) =
      ((if SameO C a b then (1 : ℝ) else 0 : ℝ) : ℂ))
    (n : ℕ) {κ : ℂ} (hκ : ∀ x : Fin 4 → Fin q,
      P.field.complexEmbedding (modGadget P L n x) = κ * modClass P L n (fun t => L.rowClass (x t)))
    (u w : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (physModulus RF RG RO n u w) =
      κ * (L.rowSize : ℂ) ^ 4 * modLinked C n (L.rowClass u) (L.rowClass w) := by
  set Φ : Fin L.order → Fin L.order → Fin L.order → Fin L.order → ℂ := fun a0 a1 a2 a3 =>
    κ * (codeO C ![L.rowClass w, a3] * (codeG C ![L.rowClass u, a2] *
      (codeO C ![L.rowClass u, a1] * (codeF C ![L.rowClass u, a0] *
        modClass P L n ![a0, a1, a2, a3])))) with hΦ
  have hflat : SymPlGH.Bridge.qbarComplexEmbedding (physModulus RF RG RO n u w) =
      ∑ c3 : Fin q, ∑ c2 : Fin q, ∑ c1 : Fin q, ∑ c0 : Fin q,
        Φ (L.rowClass c0) (L.rowClass c1) (L.rowClass c2) (L.rowClass c3) := by
    unfold physModulus
    simp only [map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c2 _ =>
      Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c0 _ => ?_
    rw [pullback_read readF, pullback_read readG, pullback_read readO, pullback_read readO]
    have hm : SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar (modGadget P L n ![c0, c1, c2, c3])) =
        κ * modClass P L n ![L.rowClass c0, L.rowClass c1, L.rowClass c2, L.rowClass c3] := by
      change P.field.complexEmbedding _ = _
      rw [hκ]
      congr 2
      funext t
      fin_cases t <;> rfl
    rw [hm, hΦ]
    simp only [codeF_eq, codeG_eq, codeO_eq]
    ring
  rw [hflat, sum4_rowClass, modLinked_flat]
  simp only [hΦ, ← Finset.mul_sum]
  ring

/-- The class matrix of the network: its value at representatives. -/
def classModulus (RF RG RO : Matrix (Fin L.order) (Fin L.order) Qbar) (n : ℕ) :
    Matrix (Fin L.order) (Fin L.order) Qbar :=
  fun a b => physModulus RF RG RO n (classRep P L a) (classRep P L b)

end Reading

/-- **`|δ_d|²` is insertable**: a positive multiple of the reading of an
adjoinable class matrix. -/
theorem modulusMatrix_realAdjoinable (hX : IsExtremalPump P L X) (hdiag : ∀ a, L.core a a = 1)
    (n : ℕ) : RealAdjoinable L (modulusMatrix C n) := by
  obtain ⟨RF, hRF, readF⟩ := sameF_exactAdjoinable C hX.1
  obtain ⟨RG, hRG, readG⟩ := sameG_exactAdjoinable C hX.1
  obtain ⟨RO, hRO, readO⟩ := sameO_exactAdjoinable C hX.1
  obtain ⟨κ, hκ0, hκ⟩ := modGadget_read P L hdiag n
  have hread : ∀ u w, SymPlGH.Bridge.qbarComplexEmbedding (physModulus RF RG RO n u w) =
      κ * (L.rowSize : ℂ) ^ 4 * modLinked C n (L.rowClass u) (L.rowClass w) :=
    physModulus_read C readF readG readO n hκ
  set R := classModulus RF RG RO n with hRdef
  have hpull : classPullback L R = Matrix.of fun u w => physModulus RF RG RO n u w := by
    ext x y
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    simp only [classPullback, Matrix.of_apply, hRdef, classModulus]
    rw [hread, hread, classRep_spec, classRep_spec]
  have hR : ClassAdjoinable L R := by
    refine .physicalNetwork ![RF, RG, RO] (fun i => by fin_cases i <;> assumption) ?_
    rw [hpull]
    exact physModulus_planar RF RG RO n
  set K0 : ℂ := κ * (L.rowSize : ℂ) ^ 4 * ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e) * C.h) with hK0
  have hK0ne : K0 ≠ 0 := by
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have ho : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    have hr : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
    have hh := h_ne_zero C
    have h2 : (2 : ℂ) ^ C.e ≠ 0 := pow_ne_zero _ two_ne_zero
    simp only [hK0]
    exact mul_ne_zero (mul_ne_zero hκ0 (pow_ne_zero _ hr))
      (mul_ne_zero (mul_ne_zero ho (mul_ne_zero (mul_ne_zero hh hs) h2)) hh)
  have hRread : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) =
      K0 * (modulusMatrix C n a b : ℂ) := by
    intro a b
    simp only [hRdef, classModulus]
    rw [hread, classRep_spec, classRep_spec, modLinked_eq, modulusBinary_eq_matrix]
    simp only [hK0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  by_cases hz : ∀ a b, modulusMatrix C n a b = 0
  · refine ⟨(0 : Qbar) • R, 1, one_pos, hR.smul 0, fun a b => ?_⟩
    simp [hz a b]
  · push Not at hz
    obtain ⟨a₀, b₀, hab⟩ := hz
    have hpos : 0 < modulusMatrix C n a₀ b₀ :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hab)
    refine ⟨(R a₀ b₀)⁻¹ • R, (modulusMatrix C n a₀ b₀)⁻¹, inv_pos.mpr hpos, hR.smul _,
      fun a b => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hRread, hRread]
    have hm : (modulusMatrix C n a₀ b₀ : ℂ) ≠ 0 := by exact_mod_cast hab
    push_cast
    field_simp

/-- **A moment split by characters.** At a sheet that is not hard, with unit
diagonal, let `X` be an extremal pump with a separated chart `C` and let `d`
be a degree. The matrix `|δ_d|²` is a limit of even gadget values, it is
insertable, and its reading on a component wire at the first argument and an
outer wire at the second is `((g, p), j) ↦ m Σ_s |δ_d(g, p, j, s)|²`. -/
theorem splitMoment (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun u : Fin 2 → Fin L.order => (modulusMatrix C n (u 0) (u 1) : ℂ)) ∈ ApproxEven P L 2 ∧
      RealAdjoinable L (modulusMatrix C n) ∧
      ∀ g p j, componentOuterReading C (fun u => (modulusMatrix C n (u 0) (u 1) : ℂ)) (g, p) j =
        (L.order : ℂ) * ((∑ s, Complex.normSq (modulusReader C n g p j s) : ℝ) : ℂ) :=
  ⟨modulusMatrix_approxEven C nh hX hdiag n, modulusMatrix_realAdjoinable C hX hdiag n,
    fun g p j => componentOuterReading_modulusBinary C n g p j⟩

end SymPlGH.Paper.ModulusReading
