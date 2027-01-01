module

public import SymPlGH.FiniteType.TraceFamily
public import SymPlGH.FiniteType.ReturnExtractSheet
public import SymPlGH.Structure.Edge

/-!
# The trace test on the family of a sheet

The trace test of Section 26 in both modes, on the connected tables at two
distinct cofacial marks of the chosen shore, both of degree exactly the
full period `h` (`ordinaryExactTables`, `sortedExactTables`; the row shore
in sorted mode). `q` is the order of the core, the number of twin classes
of the chosen shore.

The closure properties of the family come from the planar operations of
the realization of Section 26 and the reset of Lemma 7.5:

* `ordinary_serialClosed`, `sorted_serialClosed`: the serial join `s t`.
  The second mark of `s` is joined to the first mark of `t` by the seam
  join with the reflected copy of `t` (the joined vertex is an inner
  vertex of the chosen shore of degree `2h`, summed with the empty
  placement), and the reset of `ordinaryConnect`, `sortedConnect`
  restores degree `h` at both ends.
* `ordinary_diagClosed`, `sorted_diagClosed`: a cap attached at an end of
  the class equality. The seam join with the empty two-mark graph closes
  the second mark of the table (a vertex of degree `h`, summed with the
  empty placement) and exposes a new mark; the parallel product with the
  `h` reset paths of Lemma 7.5 (each path with one edge at the first
  mark and `h - 1` at the second sums to a constant times the class
  equality, `ordinary_pathRep_value`, `sorted_pathRep_value`) gives
  `u(x)[cl x = cl x']` up to a nonzero constant; the reset restores the
  degrees. The column cap uses the reflected table.

The theorems:

* `EdgeProblem.frt_iff_spectralTorsion`: FRT holds exactly when every
  exact table has torsion ratios of its nonzero eigenvalues.
* `EdgeProblem.frt_iff_traceTest`: FRT holds exactly when
  `L_m(A) = L₁(A^m) = 0` for every exact table `A`, `m = T(q² b)`, when
  the complex entries of the edge lie in a subfield of `ℂ` of degree at
  most `b` over `ℚ`.

Neither uses a hardness or a unary assumption.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.Algorithm.Pfaffian SymPlGH.Decision.Arithmetic
open scoped BigOperators ComplexConjugate

theorem vec_two_comp_rev {D : Type*} (x y : D) : (![x, y] : Fin 2 → D) ∘ Fin.rev = ![y, x] := by
  funext i
  fin_cases i <;> rfl

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Serial joins, ordinary mode** (Section 26): the product `s t` of two exact tables is
an exact table up to a scalar. The seam join of `s` with the reflected
copy of `t` contracts the second mark of `s` with the first mark of `t`;
the reset of `ordinaryConnect` restores degree `h`. -/
theorem ordinary_serialClosed : SerialClosed ι (ordinaryExactTables M L.period) := by
  intro s hs t ht
  obtain ⟨f, hf, hsf⟩ := ordinary_exact_mem hs
  obtain ⟨g, hg, htg⟩ := ordinary_exact_mem ht
  have hgr := reflectBoundaryTensor_actual ({M} : Set (Matrix (Fin q) (Fin q) K)) hg
  have hc := ordinaryBoundaryGraphValues_joinSeam (a := 1) (b := 1) (c := 1)
    ({M} : Set (Matrix (Fin q) (Fin q) K)) hf hgr
  have hval : ∀ x y, boundarySeamContraction (a := 1) (b := 1) (c := 1) f
      (fun p => g (p ∘ Fin.rev)) ![x, y] = ∑ z, s x z * t z y := by
    intro x y
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq']
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun z => ?_
    rw [hsf, htg]
    refine congrArg₂ (· * ·) rfl (congrArg g ?_)
    funext i
    fin_cases i <;> rfl
  have tws := ordinary_exact_twinConstant L hs
  have twt := ordinary_exact_twinConstant L ht
  have key := ordinaryConnect L _ hc (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply, hval, map_sum, map_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 := tws x x' z z hx rfl
    have e2 := twt z z y y' rfl hy
    simp only [Matrix.of_apply] at e1 e2
    rw [e1, e2])
  convert key using 1
  ext x y
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hval, map_sum, map_mul]

omit [Field K] in
/-- The empty two-mark graph, with value one. -/
theorem ordinary_empty_mem {K : Type} [Field K] (M : Matrix (Fin q) (Fin q) K) :
    (fun _ : Fin 2 → Fin q => (1 : K)) ∈
      orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2 := by
  refine ⟨(Gad.edges 0).I, (Gad.edges 0).E, inferInstance, inferInstance, (Gad.edges 0).toGraph,
    (Gad.edges 0).toGraph_drawing, fun _ => M, fun _ => rfl, ?_⟩
  funext v
  rw [Gad.toGraph_value, Gad.sig_edges, pow_zero]

omit [Field K] in
/-- The `h` reset paths of Lemma 7.5 between two marks. -/
theorem ordinary_resetPaths_mem {K : Type} [Field K] (M : Matrix (Fin q) (Fin q) K) (h : ℕ) :
    (fun v : Fin 2 → Fin q => ((pathGad h).rep (h - 1)).sig M (v 0) (v 1)) ∈
      orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2 := by
  refine ⟨_, _, inferInstance, inferInstance, ((pathGad h).rep (h - 1)).toGraph,
    Gad.toGraph_drawing _, fun _ => M, fun _ => rfl, ?_⟩
  funext v
  rw [Gad.toGraph_value]

/-- **A cap at the class equality, ordinary mode**: for a two-mark value `f`
constant on classes in its first mark, `u(x)[cl x = cl x']` with
`u(x) = ∑_z f(x, z)` is an exact table up to a scalar. -/
theorem ordinary_diag_of_value {f : (Fin 2 → Fin q) → K}
    (hf : f ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2)
    (tw : ∀ x x' z, L.rowClass x = L.rowClass x' → ι (f ![x, z]) = ι (f ![x', z])) :
    RealizedBy ι (ordinaryExactTables M L.period)
      (Matrix.of fun x x' => if L.rowClass x = L.rowClass x' then ι (∑ z, f ![x, z]) else 0) := by
  have hs := ordinaryBoundaryGraphValues_joinSeam (a := 1) (b := 1) (c := 1)
    ({M} : Set (Matrix (Fin q) (Fin q) K)) hf (ordinary_empty_mem M)
  have hp := mul_mem_orderedBoundaryGraphValues_two _ hs (ordinary_resetPaths_mem M L.period)
  have hseam : ∀ x x', boundarySeamContraction (a := 1) (b := 1) (c := 1) f
      (fun _ => (1 : K)) ![x, x'] = ∑ z, f ![x, z] := by
    intro x x'
    simp only [boundarySeamContraction, vec_two_eq, mul_one]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun z => rfl
  set κ : ℂ := (L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ L.period with hκ
  have hκ0 : κ ≠ 0 := by
    have h1 : (L.colSize : ℂ) ≠ 0 := by exact_mod_cast L.colSize_pos.ne'
    have h2 : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ L.scale_ne_zero) (mul_ne_zero h1 h2))
  have hval : ∀ x x', ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f (fun _ => (1 : K))
      ![x, x'] * ((pathGad L.period).rep (L.period - 1)).sig M (![x, x'] 0) (![x, x'] 1)) =
      κ * if L.rowClass x = L.rowClass x' then ι (∑ z, f ![x, z]) else 0 := by
    intro x x'
    rw [map_mul, hseam]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ordinary_pathRep_value L]
    split_ifs <;> ring
  have key := ordinaryConnect L _ hp (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply]
    rw [hval, hval]
    congr 1
    by_cases hxy : L.rowClass x = L.rowClass y
    · have hxy' : L.rowClass x' = L.rowClass y' := hx.symm.trans (hxy.trans hy)
      rw [ite_eq_left hxy, ite_eq_left hxy', map_sum, map_sum]
      exact Finset.sum_congr rfl fun z _ => tw x x' z hx
    · have hxy' : L.rowClass x' ≠ L.rowClass y' := fun h => hxy (hx.trans (h.trans hy.symm))
      rw [ite_eq_right hxy, ite_eq_right hxy'])
  have e : (Matrix.of fun x x' => if L.rowClass x = L.rowClass x' then ι (∑ z, f ![x, z]) else 0) =
      κ⁻¹ • Matrix.of fun x x' => ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f
        (fun _ => (1 : K)) ![x, x'] *
          ((pathGad L.period).rep (L.period - 1)).sig M (![x, x'] 0) (![x, x'] 1)) := by
    ext x x'
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, hval, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hκ0, one_mul]
  rw [e]
  exact realizedBy_smul key _

/-- **The caps at the class equality, ordinary mode** (Section 26). -/
theorem ordinary_diagClosed : DiagClosed ι (ordinaryExactTables M L.period) L.rowClass := by
  intro s hs
  obtain ⟨f, hf, hsf⟩ := ordinary_exact_mem hs
  have tws := ordinary_exact_twinConstant L hs
  constructor
  · have h := ordinary_diag_of_value L hf (fun x x' z hx => by
      have e := tws x x' z z hx rfl
      simp only [Matrix.of_apply] at e
      rw [← hsf, ← hsf]
      exact e)
    simpa only [hsf] using h
  · have hfr := reflectBoundaryTensor_actual ({M} : Set (Matrix (Fin q) (Fin q) K)) hf
    have h := ordinary_diag_of_value L hfr (fun y y' z hy => by
      have e := tws z z y y' rfl hy
      simp only [Matrix.of_apply] at e
      simp only [vec_two_comp_rev]
      rw [← hsf, ← hsf]
      exact e)
    simpa only [vec_two_comp_rev, hsf] using h

end Ordinary

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- **Serial joins, sorted mode**: the product of two exact tables at row
marks is an exact table up to a scalar. The joined vertex is an inner
vertex of the row shore, so the seam sum runs over row colours. -/
theorem sorted_serialClosed : SerialClosed ι (sortedExactTables (Matrix.of B) P.period) := by
  intro s hs t ht
  obtain ⟨f, hf, hsf⟩ := sorted_exact_mem hs
  obtain ⟨g, hg, htg⟩ := sorted_exact_mem ht
  have hgr := rowTensors_reflect (Matrix.of B) hg
  have hc := rowTensors_joinSeam (a := 1) (b := 1) (c := 1) (Matrix.of B) hf hgr
  have hval : ∀ x y, boundarySeamContraction (a := 1) (b := 1) (c := 1) f
      (fun p => g (p ∘ Fin.rev)) ![Sum.inl x, Sum.inl y] = ∑ z, s x z * t z y := by
    intro x y
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq']
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)) _
      (fun w => f ![Sum.inl x, w] * g ![w, Sum.inl y]) fun z => ?_).trans ?_
    · refine congrArg₂ (· * ·) rfl (congrArg g ?_)
      funext i
      fin_cases i <;> rfl
    rw [Fintype.sum_sum_type]
    have hz : ∑ w : Fin r, f ![Sum.inl x, Sum.inr w] * g ![Sum.inr w, Sum.inl y] = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [rowTensors_zero hf _ 1 w rfl, zero_mul]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun z _ => by rw [hsf, htg]
  have tws := sorted_exact_twinConstant P hs
  have twt := sorted_exact_twinConstant P ht
  have key := sortedConnect P _ hc (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply, hval, map_sum, map_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 := tws x x' z z hx rfl
    have e2 := twt z z y y' rfl hy
    simp only [Matrix.of_apply] at e1 e2
    rw [e1, e2])
  convert key using 1
  ext x y
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hval, map_sum, map_mul]

omit [Field K] in
/-- The empty two-mark graph at two row marks, with value one at row
colours. -/
theorem sorted_empty_mem {K : Type} [Field K] (B : Fin l → Fin r → K) :
    ∃ J ∈ rowTensors (Matrix.of B) 2, ∀ x y : Fin l, J ![Sum.inl x, Sum.inl y] = 1 := by
  have rooted : ∀ u, ∃ i, Relation.EqvGen
      (EndpointStep (Gad.edges 0).toGraph.src (Gad.edges 0).toGraph.dst) (.inl i) u := by
    rintro (i | v)
    · exact ⟨i, Relation.EqvGen.refl _⟩
    · exact v.elim
  obtain ⟨sort, hsort⟩ := exists_sort_of_rooted (Matrix.of B) (Gad.edges 0).toGraph rooted
    (fun _ => 0)
  refine ⟨_, ⟨_, _, inferInstance, inferInstance, (Gad.edges 0).toGraph, Gad.toGraph_drawing _,
    sort, rfl⟩, fun x y => ?_⟩
  rw [hsort _ (fun i => by fin_cases i <;> rfl), Gad.toGraph_value, Gad.sig_edges, pow_zero]

/-- The `h` reset paths of Lemma 7.5 between two row marks, through
column middle vertices. -/
theorem sorted_resetPaths_mem : ∃ E ∈ rowTensors (Matrix.of B) 2, ∀ x y : Fin l,
    ι (E ![Sum.inl x, Sum.inl y]) =
      (P.scale ^ P.period * (r : ℂ)) ^ P.period *
        if P.rowClass x = P.rowClass y then 1 else 0 := by
  let P1 := (pathGad P.period).rep (P.period - 1)
  have hconn : P1.Conn := Gad.conn_rep (pathGad_conn P.two_le_period) _
  have rooted : ∀ u, ∃ i, Relation.EqvGen (EndpointStep P1.toGraph.src P1.toGraph.dst) (.inl i) u :=
    fun u => ⟨0, P1.toGraph_connected hconn _ u⟩
  obtain ⟨sort, hsort⟩ := exists_sort_of_rooted (Matrix.of B) P1.toGraph rooted (fun _ => 0)
  refine ⟨_, ⟨_, _, inferInstance, inferInstance, P1.toGraph, Gad.toGraph_drawing _, sort, rfl⟩,
    fun x y => ?_⟩
  rw [hsort _ (fun i => by fin_cases i <;> rfl), Gad.toGraph_value]
  exact sorted_pathRep_value P x y

/-- **A cap at the class equality, sorted mode**: for a row tensor `f` at
two marks, constant on row classes in its first mark, `u(x)[cl x = cl x']`
with `u(x) = ∑_z f(x, z)` over row colours `z` is an exact table up to a
scalar. -/
theorem sorted_diag_of_value {f : (Fin 2 → Fin l ⊕ Fin r) → K}
    (hf : f ∈ rowTensors (Matrix.of B) 2)
    (tw : ∀ x x' z, P.rowClass x = P.rowClass x' →
      ι (f ![Sum.inl x, Sum.inl z]) = ι (f ![Sum.inl x', Sum.inl z])) :
    RealizedBy ι (sortedExactTables (Matrix.of B) P.period)
      (Matrix.of fun x x' =>
        if P.rowClass x = P.rowClass x' then ι (∑ z, f ![Sum.inl x, Sum.inl z]) else 0) := by
  obtain ⟨J, hJ, hJ1⟩ := sorted_empty_mem B
  obtain ⟨E, hE, hEv⟩ := sorted_resetPaths_mem P
  have hs := rowTensors_joinSeam (a := 1) (b := 1) (c := 1) (Matrix.of B) hf hJ
  have hp := rowTensors_mul (Matrix.of B) hs hE
  have hseam : ∀ x x', boundarySeamContraction (a := 1) (b := 1) (c := 1) f J
      ![Sum.inl x, Sum.inl x'] = ∑ z, f ![Sum.inl x, Sum.inl z] := by
    intro x x'
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq']
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)) _
      (fun w => f ![Sum.inl x, w] * J ![Sum.inl x', w]) fun z => rfl).trans ?_
    rw [Fintype.sum_sum_type]
    have hz : ∑ w : Fin r, f ![Sum.inl x, Sum.inr w] * J ![Sum.inl x', Sum.inr w] = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [rowTensors_zero hf _ 1 w rfl, zero_mul]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun z _ => by rw [hJ1, mul_one]
  set κ : ℂ := (P.scale ^ P.period * (r : ℂ)) ^ P.period with hκ
  have hκ0 : κ ≠ 0 := by
    have hr : (r : ℂ) ≠ 0 := by
      rw [sorted_card_col ι P]
      exact mul_ne_zero (by exact_mod_cast P.colSize_pos.ne') (by exact_mod_cast P.order_pos.ne')
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ P.scale_ne_zero) hr)
  have hval : ∀ x x', ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f J
      ![Sum.inl x, Sum.inl x'] * E ![Sum.inl x, Sum.inl x']) =
      κ * if P.rowClass x = P.rowClass x' then ι (∑ z, f ![Sum.inl x, Sum.inl z]) else 0 := by
    intro x x'
    rw [map_mul, hseam, hEv]
    split_ifs <;> ring
  have key := sortedConnect P _ hp (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply]
    rw [hval, hval]
    congr 1
    by_cases hxy : P.rowClass x = P.rowClass y
    · have hxy' : P.rowClass x' = P.rowClass y' := hx.symm.trans (hxy.trans hy)
      rw [ite_eq_left hxy, ite_eq_left hxy', map_sum, map_sum]
      exact Finset.sum_congr rfl fun z _ => tw x x' z hx
    · have hxy' : P.rowClass x' ≠ P.rowClass y' := fun h => hxy (hx.trans (h.trans hy.symm))
      rw [ite_eq_right hxy, ite_eq_right hxy'])
  have e : (Matrix.of fun x x' =>
      if P.rowClass x = P.rowClass x' then ι (∑ z, f ![Sum.inl x, Sum.inl z]) else 0) =
      κ⁻¹ • Matrix.of fun x x' => ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f J
        ![Sum.inl x, Sum.inl x'] * E ![Sum.inl x, Sum.inl x']) := by
    ext x x'
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, hval, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hκ0, one_mul]
  rw [e]
  exact realizedBy_smul key _

/-- **The caps at the class equality, sorted mode** (Section 26), on the
row shore. -/
theorem sorted_diagClosed :
    DiagClosed ι (sortedExactTables (Matrix.of B) P.period) P.rowClass := by
  intro s hs
  obtain ⟨f, hf, hsf⟩ := sorted_exact_mem hs
  have tws := sorted_exact_twinConstant P hs
  constructor
  · have h := sorted_diag_of_value P hf (fun x x' z hx => by
      have e := tws x x' z z hx rfl
      simp only [Matrix.of_apply] at e
      rw [← hsf, ← hsf]
      exact e)
    simpa only [hsf] using h
  · have hfr := rowTensors_reflect (Matrix.of B) hf
    have h := sorted_diag_of_value P hfr (fun y y' z hy => by
      have e := tws z z y y' rfl hy
      simp only [Matrix.of_apply] at e
      simp only [vec_two_comp_rev]
      rw [← hsf, ← hsf]
      exact e)
    simpa only [vec_two_comp_rev, hsf] using h

end Sorted

end SymPlGH.FiniteType

namespace SymPlGH.Assembly

open SymPlGH.FiniteType SymPlGH.Decision.Arithmetic

/-- The order `q` of the core of a sheet, the number of twin classes of
the chosen shore, read off the lift that also gives `sheetPeriod`. -/
def EdgeProblem.sheetOrder : (S : EdgeProblem) → S.IsSheet → ℕ
  | .ordinary _, h => (Classical.choice h).order
  | .sorted _ _, h => (Classical.choice h).order

/-- **The spectral condition of Section 26 on the family**: every
connected table at two distinct cofacial marks of the chosen shore, both
of degree exactly the full period, has torsion ratios of the nonzero
roots of its characteristic polynomial. -/
def EdgeProblem.SpectralTorsion : (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => ∀ t ∈ ordinaryExactTables (Matrix.of P.interaction.table)
        ((EdgeProblem.ordinary P).sheetPeriod h),
      EigenRatiosTorsion (t.map P.field.complexEmbedding)
  | .sorted F B, h => ∀ t ∈ sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h),
      EigenRatiosTorsion (t.map F.complexEmbedding)

/-- **The trace test of Section 26 at the exponent `m`**:
`L_m(A) = L₁(A^m) = 0` for every exact table `A` of the family. -/
def EdgeProblem.TraceTest : (S : EdgeProblem) → S.IsSheet → ℕ → Prop
  | .ordinary P, h, m => ∀ t ∈ ordinaryExactTables (Matrix.of P.interaction.table)
        ((EdgeProblem.ordinary P).sheetPeriod h),
      traceGap ((t.map P.field.complexEmbedding) ^ m) = 0
  | .sorted F B, h, m => ∀ t ∈ sortedExactTables (Matrix.of B)
        ((EdgeProblem.sorted F B).sheetPeriod h),
      traceGap ((t.map F.complexEmbedding) ^ m) = 0

/-- **The trace test of Section 26, first equivalence**: without a hardness or unary
assumption, FRT of a sheet holds exactly when every exact table has
torsion ratios of its nonzero eigenvalues. FRT gives finitely many rays of
the serial powers of a table; conversely the spectral condition makes the
caps and the tables flat (Section 26), and Theorem 7.1
applies. -/
theorem EdgeProblem.frt_iff_spectralTorsion (S : EdgeProblem) (h : S.IsSheet) :
    S.FRT ↔ S.SpectralTorsion h := by
  cases S with
  | ordinary P =>
    let L := Classical.choice h
    constructor
    · intro frt t ht
      apply eigenRatiosTorsion_of_finiteRays (ordinary_serialClosed L) _ ht
      refine ((ordinaryFRT_iff_distinct _).mp frt 2).subset ?_
      rintro _ ⟨_, ⟨t', ht', rfl⟩, rfl⟩
      obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht'
      refine ⟨f, hf, ?_⟩
      congr 1
      funext x
      show f x = t' (x 0) (x 1)
      rw [htf]
      congr 1
      funext i
      fin_cases i <;> rfl
    · intro spec
      rw [EdgeProblem.frt_iff_exactFlat_isSheet _ h]
      exact exactFlat_of_eigenRatiosTorsion L.rowClass (ordinary_diagClosed L)
        (ordinary_powClosed L) (ordinary_conjGramClosed L) (ordinary_schurClosed L)
        (fun t ht x x' y y' hx hy => by
          simpa only [Matrix.of_apply] using ordinary_exact_twinConstant L ht x x' y y' hx hy)
        (fun a b => (L.row_card a).trans (L.row_card b).symm) spec
  | sorted F B =>
    let P := Classical.choice h
    constructor
    · intro frt t ht
      apply eigenRatiosTorsion_of_finiteRays (sorted_serialClosed P) _ ht
      refine (finite_projectiveRay_image F.K restrictRows _
        ((sortedFRT_iff_distinct _).mp frt 2 (fun _ => 0))).subset ?_
      rintro _ ⟨_, ⟨t', ht', rfl⟩, rfl⟩
      obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht'
      refine ⟨restrictRows f, ⟨f, hf, rfl⟩, ?_⟩
      congr 1
      funext x
      show f (fun i => Sum.inl (x i)) = t' (x 0) (x 1)
      rw [htf]
      congr 1
      funext i
      fin_cases i <;> rfl
    · intro spec
      rw [EdgeProblem.frt_iff_exactFlat_isSheet _ h]
      exact exactFlat_of_eigenRatiosTorsion P.rowClass (sorted_diagClosed P)
        (sorted_powClosed P) (sorted_conjGramClosed P) (sorted_schurClosed P)
        (fun t ht x x' y y' hx hy => by
          simpa only [Matrix.of_apply] using sorted_exact_twinConstant P ht x x' y y' hx hy)
        (fun a b => (P.row_card a).trans (P.row_card b).symm) spec

/-- **The trace test of Section 26**: without a hardness or unary
assumption, if the complex entries of the edge of a sheet lie in a
subfield `F` of `ℂ` of degree at most `b` over `ℚ`, FRT holds exactly when
`L_m(A) = L₁(A^m) = 0` for every exact table `A`, with `m = T(q² b)` and
`q` the order of the core. -/
theorem EdgeProblem.frt_iff_traceTest (S : EdgeProblem) (h : S.IsSheet)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {b : ℕ} (hb : Module.finrank ℚ F ≤ b)
    (hF : ∀ x y, S.entry x y ∈ F) :
    S.FRT ↔ S.TraceTest h (torsionExp (S.sheetOrder h ^ 2 * b)) := by
  rw [S.frt_iff_spectralTorsion h]
  cases S with
  | ordinary P =>
    let L := Classical.choice h
    have key := eigenRatiosTorsion_iff_traceGap (ordinary_serialClosed L) F hb
      (fun t ht x y => ordinary_exact_mem_field F (fun a b => hF a b) ht x y) L.rowClass
      (fun t ht x x' y y' hx hy => by
        simpa only [Matrix.of_apply] using ordinary_exact_twinConstant L ht x x' y y' hx hy)
    rw [Fintype.card_fin] at key
    exact key
  | sorted Fp B =>
    let P := Classical.choice h
    have key := eigenRatiosTorsion_iff_traceGap (sorted_serialClosed P) F hb
      (fun t ht x y => sorted_exact_mem_field F (fun a b => hF a b) ht x y) P.rowClass
      (fun t ht x x' y y' hx hy => by
        simpa only [Matrix.of_apply] using sorted_exact_twinConstant P ht x x' y y' hx hy)
    rw [Fintype.card_fin] at key
    exact key

end SymPlGH.Assembly
