module

public import SymPlGH.FiniteType.OrdinaryReadings
public import SymPlGH.FiniteType.TwoMarkGadgets

/-!
# The connection step for an ordinary sheet

See Lemma 7.5: passing to connected tests costs
nothing. Closed components are deleted, with their scalar factors. If the
two marks are in different components, each is joined to one common new
vertex by a bundle of `h` edges. To make the two degrees exactly `h`, each
exposed mark is replaced by a new one in its exterior sector, joined to the
old one by `h` parallel length-two paths, each of which sums to `q` times
equality.

Starting from any two-mark ordered value whose complex image is
constant on twin classes:

1. delete the closed components (`liveGraph`, a factor `s`, possibly
   zero); every remaining vertex reaches a mark;
2. put a bundle of `h` edges between the two marks; in ordinary mode
   each entry of the bundle is `c^h`, so the bundle is constant;
3. reset both marks: `h` parallel paths, one edge at the new mark and
   `h-1` at the old one; each path identifies classes
   (`OrdinaryLift.path_value`), so the reset multiplies a twin-constant
   table by a nonzero constant.

The result is connected and both marks have degree exactly `h`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Classical

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- Summing a twin-constant function over a class. -/
theorem ordinary_class_sum (x : Fin q) (g : Fin q → ℂ)
    (hg : ∀ k, L.rowClass k = L.rowClass x → g k = g x) :
    ∑ k, (if L.rowClass x = L.rowClass k then (1 : ℂ) else 0) * g k = L.rowSize * g x := by
  have : ∀ k, (if L.rowClass x = L.rowClass k then (1 : ℂ) else 0) * g k =
      if L.rowClass k = L.rowClass x then g x else 0 := by
    intro k
    by_cases h : L.rowClass k = L.rowClass x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h.symm), ite_eq_left_of_eq_true _ _ (eq_true h), one_mul,
        hg k h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h)), ite_eq_right_of_eq_false _ _ (eq_false h),
        zero_mul]
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h := L.row_card (L.rowClass x)
  rw [Fintype.card_subtype] at h
  exact_mod_cast h

/-- The path gadget: one edge at the first terminal, `h-1` at the second. -/
def pathGad (h : ℕ) : Gad := (Gad.edges 1).series (Gad.edges (h - 1))

/-- The reversed path gadget. -/
def pathGadRev (h : ℕ) : Gad := (Gad.edges (h - 1)).series (Gad.edges 1)

include L in
/-- The ordinary matrix is symmetric. -/
theorem ordinary_symm_entry (x y : Fin q) : ι (M x y) = ι (M y x) := by
  rw [L.entry', L.entry']
  have hsym := congrFun (congrFun L.core_symmetric (L.rowClass y)) (L.rowClass x)
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]
  ring

/-- The repeated path gadget at `(x, k)` is `(scale ^ period * (colSize * order)) ^ period` when
    `x` and `k` have the same row class, and `0` otherwise. -/
theorem ordinary_pathRep_value (x k : Fin q) :
    ι (((pathGad L.period).rep (L.period - 1)).sig M x k) =
      (L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ L.period *
        if L.rowClass x = L.rowClass k then 1 else 0 := by
  have hp := L.period_pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow]
  have hQ : (pathGad L.period).sig M x k = ∑ m, M x m * M m k ^ (L.period - 1) := by
    simp only [pathGad, Gad.sig_series, Gad.sig_edges, pow_one]
  rw [hQ, L.path_value]
  have hb : (L.rowPhase k ^ (L.period - 1)) ^ L.period = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, L.rowPhase_torsion', one_pow]
  simp only [mul_pow, L.rowPhase_torsion', hb, one_mul, mul_one]
  split_ifs <;> simp [hp.ne']

/-- The reversed repeated path gadget at `(l, y)` is `(scale ^ period * (colSize * order)) ^
    period` when `l` and `y` have the same row class, and `0` otherwise. -/
theorem ordinary_pathRevRep_value (l y : Fin q) :
    ι (((pathGadRev L.period).rep (L.period - 1)).sig M l y) =
      (L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ L.period *
        if L.rowClass l = L.rowClass y then 1 else 0 := by
  have hp := L.period_pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow]
  have hQ : ι ((pathGadRev L.period).sig M l y) = ι (∑ m, M y m * M m l ^ (L.period - 1)) := by
    simp only [pathGadRev, Gad.sig_series, Gad.sig_edges, pow_one, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ordinary_symm_entry L l m, ordinary_symm_entry L m y]
    ring
  rw [hQ, L.path_value]
  have hb : (L.rowPhase l ^ (L.period - 1)) ^ L.period = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, L.rowPhase_torsion', one_pow]
  simp only [mul_pow, L.rowPhase_torsion', hb, one_mul, mul_one]
  by_cases h : L.rowClass y = L.rowClass l
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
    simp [hp.ne']

/-- The path gadget of length at least two is connected. -/
theorem pathGad_conn {h : ℕ} (hh : 2 ≤ h) : (pathGad h).Conn :=
  Gad.conn_series (Gad.conn_edges one_pos) (Gad.conn_edges (by omega))

/-- The reversed path gadget of length at least two is connected. -/
theorem pathGadRev_conn {h : ℕ} (hh : 2 ≤ h) : (pathGadRev h).Conn :=
  Gad.conn_series (Gad.conn_edges (by omega)) (Gad.conn_edges one_pos)

/-- **The connection step, ordinary mode.** -/
theorem ordinaryConnect : OrdinaryConnect M L.period ι L.rowClass := by
  intro t ht tc
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, hA, rfl⟩ := ht
  have hA' : A = fun _ => M := funext fun e => Set.mem_singleton_iff.mp (hA e)
  subst hA'
  have hp := L.period_pos
  have h2 := L.toPeriodicLift.two_le_period
  obtain ⟨s, hs⟩ := boundaryGraphValue_live G (fun _ => M)
  let T1 := Gad.ofOrdered (liveGraph G) (OrderedBoundaryDrawing.live G D)
  have root1 : T1.Rooted := Gad.ofOrdered_rooted _ _ (live_rooted G)
  let P1 := (pathGad L.period).rep (L.period - 1)
  let P2 := (pathGadRev L.period).rep (L.period - 1)
  let T3 := P1.series ((T1.parallel (Gad.edges L.period)).series P2)
  let t3 : Matrix (Fin q) (Fin q) K :=
    Matrix.of fun x y => boundaryGraphValue T3.toGraph (fun _ => M) (fun _ => 1) ![x, y]
  have mem : t3 ∈ ordinaryExactTables M L.period := by
    refine ⟨T3.I, T3.E, inferInstance, inferInstance, T3.toGraph, T3.toGraph_drawing,
      T3.toGraph_connected ?_, fun i => ?_, rfl⟩
    · exact Gad.conn_series (Gad.conn_rep (pathGad_conn h2) _)
        (Gad.conn_series (Gad.conn_parallel root1 (Gad.conn_edges hp))
          (Gad.conn_rep (pathGadRev_conn h2) _))
    · rw [Gad.toGraph_degree]
      fin_cases i
      · change T3.deg false = L.period
        simp only [T3, P1, Gad.deg_series_false, Gad.deg_rep, pathGad, Gad.deg_edges]
        omega
      · change T3.deg true = L.period
        simp only [T3, P2, Gad.deg_series_true, Gad.deg_rep, pathGadRev, Gad.deg_edges]
        omega
  -- the value of the final table
  set κ : ℂ := (L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ L.period with hκ
  have hκ0 : κ ≠ 0 := by
    have : (L.colSize * L.order : ℂ) ≠ 0 := by
      have h1 : (L.colSize : ℂ) ≠ 0 := by exact_mod_cast L.colSize_pos.ne'
      have h2 : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
      exact mul_ne_zero h1 h2
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ L.scale_ne_zero) this)
  have value3 : ∀ x y, ι (t3 x y) = κ * κ * L.scale ^ L.period *
      ∑ k, (if L.rowClass x = L.rowClass k then (1 : ℂ) else 0) *
        ∑ l, ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![k, l]) *
          (if L.rowClass l = L.rowClass y then 1 else 0) := by
    intro x y
    have e1 : t3 x y = ∑ k, P1.sig M x k *
        ∑ l, (T1.sig M k l * M k l ^ L.period) * P2.sig M l y := by
      show boundaryGraphValue T3.toGraph (fun _ => M) (fun _ => 1) ![x, y] = _
      rw [Gad.toGraph_value]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, T3,
        Gad.sig_series, Gad.sig_parallel, Gad.sig_edges]
    rw [e1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ordinary_pathRep_value L, map_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, map_pow, ordinary_pathRevRep_value L, L.entry_pow_period,
      Gad.ofOrdered_sig]
    ring
  by_cases hs0 : s = 0
  · refine ⟨t3, mem, 0, ?_⟩
    ext x y
    simp [hs, hs0]
  · have hιs : ι s ≠ 0 := (map_ne_zero ι).mpr hs0
    -- twin constancy of the live table
    have tc1 : ∀ x x' y y', L.rowClass x = L.rowClass x' → L.rowClass y = L.rowClass y' →
        ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![x, y]) =
          ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![x', y']) := by
      intro x x' y y' hx hy
      have h := tc x x' y y' hx hy
      simp only [Matrix.of_apply, hs, map_mul] at h
      exact mul_left_cancel₀ hιs h
    have hsize : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
    have value3' : ∀ x y, ι (t3 x y) = κ * κ * L.scale ^ L.period * (L.rowSize : ℂ) ^ 2 *
        ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![x, y]) := by
      intro x y
      rw [value3]
      have inner : ∀ k, ∑ l, ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1)
          ![k, l]) * (if L.rowClass l = L.rowClass y then (1 : ℂ) else 0) =
          L.rowSize * ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![k, y]) := by
        intro k
        have := ordinary_class_sum L y (fun l => ι (boundaryGraphValue (liveGraph G) (fun _ => M)
          (fun _ => 1) ![k, l])) (fun l hl => tc1 k k l y rfl hl)
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : L.rowClass l = L.rowClass y
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]; ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
          ring
      simp only [inner]
      have := ordinary_class_sum L x (fun k => (L.rowSize : ℂ) * ι (boundaryGraphValue (liveGraph G)
        (fun _ => M) (fun _ => 1) ![k, y])) (fun k hk => by rw [tc1 k x y y hk rfl])
      rw [this]
      ring
    refine ⟨t3, mem, ι s * (κ * κ * L.scale ^ L.period * (L.rowSize : ℂ) ^ 2)⁻¹, ?_⟩
    have hc : κ * κ * L.scale ^ L.period * (L.rowSize : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hκ0) (pow_ne_zero _ L.scale_ne_zero))
        (pow_ne_zero _ hsize)
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hs, map_mul,
      value3']
    have hsc := pow_ne_zero L.period L.scale_ne_zero
    field_simp

/-- **`OrdinaryReadings` for every ordinary sheet.** -/
theorem ordinaryReadings_of_lift : OrdinaryReadings M L.period ι :=
  ordinaryReadings_of_connect L (ordinaryConnect L)

end SymPlGH.FiniteType
