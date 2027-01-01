module

public import SymPlGH.FiniteType.SortedExactPowers
public import SymPlGH.FiniteType.ReturnSorted
public import SymPlGH.FiniteType.SortedEncoding
public import SymPlGH.FiniteType.SortedCriterion
public import SymPlGH.FiniteType.TraceFamily
public import SymPlGH.Paper.FiniteType.FlatGadgets

@[expose] public section

attribute [local simp] Function.swap

/-!
# The criterion for finite type at any period of a presentation

Let `D` be a twinned Hadamard matrix in a presentation (a periodic lift), and
call `ℓ` a *period* of the presentation if `ℓ` is even and positive and every
phase and every entry of the Hadamard core is an `ℓ`-th root of unity
(`PeriodicLift.IsPeriod`). The full period `PeriodicLift.period` is one
(`PeriodicLift.isPeriod_period`), and so is the greatest common divisor of two
periods (`PeriodicLift.IsPeriod.gcd`).

**At any period `ℓ`, `D` has finite type exactly when every connected gadget
with two distinct terminals on the chosen side, both of degree exactly `ℓ`,
has a torsion value** (`ordinary_frt_iff_exactFlat_of_isPeriod`,
`sorted_frt_iff_exactFlat_of_isPeriod`, `EdgeProblem.frt_iff_exactFlat_of_isPeriod`).

Finite type gives torsion at every degree. Conversely, let `g` be the greatest
common divisor of `ℓ` and the full period `N`. Torsion at degree `ℓ`, a
multiple of `g`, gives torsion at degree `g` (`OrdinaryExactFlat.of_mul`:
parallel copies). The connection step holds at every period `g`
(`ordinaryConnect_of_isPeriod`, `sortedConnect_of_isPeriod`): a two-terminal
value constant on twin classes is a multiple of a connected value with both
terminals of degree exactly `g`, built from a bundle of `g` edges between the
terminals and `g` equality paths at each of them. Every connected value at
degree `N` is constant on twin classes, so torsion at degree `g` gives
torsion at degree `N`, and the criterion at the full period (Theorem 7.1) gives finite type.
-/


noncomputable section

namespace SymPlGH.Paper.OpeningPeriod

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical

section Period

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- **A period of a presentation**: an even positive `h` such that every phase
and every core entry is an `h`-th root of unity. -/
structure _root_.SymPlGH.Assembly.PeriodicLift.IsPeriod (P : PeriodicLift D) (h : ℕ) : Prop where
  pos : 0 < h
  even : Even h
  rowPhase_pow : ∀ x, P.rowPhase x ^ h = 1
  colPhase_pow : ∀ y, P.colPhase y ^ h = 1
  core_pow : ∀ a b, P.core a b ^ h = 1

theorem _root_.SymPlGH.Assembly.PeriodicLift.isPeriod_period (P : PeriodicLift D) :
    P.IsPeriod P.period where
  pos := P.period_pos
  even := P.period_even
  rowPhase_pow := P.rowPhase_pow_period
  colPhase_pow := P.colPhase_pow_period
  core_pow := P.core_pow_period

theorem _root_.SymPlGH.Assembly.PeriodicLift.IsPeriod.two_le {P : PeriodicLift D} {h : ℕ}
    (hP : P.IsPeriod h) : 2 ≤ h := by
  obtain ⟨k, hk⟩ := hP.even
  have := hP.pos
  omega

/-- The greatest common divisor of two periods is a period. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.IsPeriod.gcd {P : PeriodicLift D} {h h' : ℕ}
    (hP : P.IsPeriod h) (hP' : P.IsPeriod h') : P.IsPeriod (Nat.gcd h h') where
  pos := Nat.gcd_pos_of_pos_left _ hP.pos
  even := (even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp hP.even)
    (even_iff_two_dvd.mp hP'.even)))
  rowPhase_pow x := pow_gcd_eq_one.mpr ⟨hP.rowPhase_pow x, hP'.rowPhase_pow x⟩
  colPhase_pow y := pow_gcd_eq_one.mpr ⟨hP.colPhase_pow y, hP'.colPhase_pow y⟩
  core_pow a b := pow_gcd_eq_one.mpr ⟨hP.core_pow a b, hP'.core_pow a b⟩

end Period

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) {g : ℕ} (hg : L.IsPeriod g)

include hg

/-- The `g`-th power of every entry is the `g`-th power of the scalar. -/
theorem ordinary_entry_pow_at (x y : Fin q) : ι (M x y) ^ g = L.scale ^ g := by
  rw [L.entry', mul_pow, mul_pow, mul_pow, hg.rowPhase_pow, hg.rowPhase_pow, hg.core_pow]
  ring

/-- The equality path at the period `g`: one edge at `y`, `g - 1` at `x`. -/
theorem ordinary_path_value_at (y x : Fin q) :
    ι (∑ m, M y m * M m x ^ (g - 1)) =
      L.scale ^ g * (L.colSize * L.order : ℂ) * L.rowPhase y *
        L.rowPhase x ^ (g - 1) * if L.rowClass y = L.rowClass x then 1 else 0 := by
  have hp := hg.pos
  have hstar : ∀ z : ℂ, z ^ g = 1 → z ^ (g - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hsym : ∀ a b, L.core b a = L.core a b := fun a b => by
    have := congrFun (congrFun L.core_symmetric a) b
    simpa [Matrix.transpose_apply] using this
  have hterm : ∀ m, ι (M y m * M m x ^ (g - 1)) =
      L.scale ^ g * L.rowPhase y * L.rowPhase x ^ (g - 1) *
        (L.core (L.rowClass y) (L.rowClass m) * star (L.core (L.rowClass x) (L.rowClass m))) := by
    intro m
    rw [map_mul, map_pow, L.entry', L.entry', mul_pow, mul_pow, mul_pow,
      hstar _ (hg.core_pow _ _), hsym (L.rowClass x) (L.rowClass m)]
    have hs : L.scale ^ g = L.scale * L.scale ^ (g - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm : L.rowPhase m * L.rowPhase m ^ (g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hp, hg.rowPhase_pow]
    rw [hs]
    linear_combination (L.scale * L.rowPhase y * L.core (L.rowClass y) (L.rowClass m) *
      (L.scale ^ (g - 1) * L.rowPhase x ^ (g - 1) *
        star (L.core (L.rowClass x) (L.rowClass m)))) * hm
  rw [map_sum, Finset.sum_congr rfl fun m _ => hterm m, ← Finset.mul_sum]
  have hcls := L.toPeriodicLift.sum_colClass
    (fun b => L.core (L.rowClass y) b * star (L.core (L.rowClass x) b))
  rw [← L.class_eq] at hcls
  rw [hcls, L.toPeriodicLift.core_orthogonal, nsmul_eq_mul]
  split_ifs
  · simp only [mul_one]; ring
  · simp

theorem ordinary_pathRep_value_at (x k : Fin q) :
    ι (((pathGad g).rep (g - 1)).sig M x k) =
      (L.scale ^ g * (L.colSize * L.order : ℂ)) ^ g *
        if L.rowClass x = L.rowClass k then 1 else 0 := by
  have hp := hg.pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow]
  have hQ : (pathGad g).sig M x k = ∑ m, M x m * M m k ^ (g - 1) := by
    simp only [pathGad, Gad.sig_series, Gad.sig_edges, pow_one]
  rw [hQ, ordinary_path_value_at L hg]
  have hb : (L.rowPhase k ^ (g - 1)) ^ g = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hg.rowPhase_pow, one_pow]
  simp only [mul_pow, hg.rowPhase_pow, hb, mul_one]
  split_ifs <;> simp [hp.ne']

theorem ordinary_pathRevRep_value_at (l y : Fin q) :
    ι (((pathGadRev g).rep (g - 1)).sig M l y) =
      (L.scale ^ g * (L.colSize * L.order : ℂ)) ^ g *
        if L.rowClass l = L.rowClass y then 1 else 0 := by
  have hp := hg.pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow]
  have hQ : ι ((pathGadRev g).sig M l y) = ι (∑ m, M y m * M m l ^ (g - 1)) := by
    simp only [pathGadRev, Gad.sig_series, Gad.sig_edges, pow_one, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ordinary_symm_entry L l m, ordinary_symm_entry L m y]
    ring
  rw [hQ, ordinary_path_value_at L hg]
  have hb : (L.rowPhase l ^ (g - 1)) ^ g = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hg.rowPhase_pow, one_pow]
  simp only [mul_pow, hg.rowPhase_pow, hb, mul_one]
  by_cases h : L.rowClass y = L.rowClass l
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
    simp [hp.ne']

/-- **The connection step at a period, ordinary mode**: a two-terminal value
whose complex image is constant on twin classes is a complex multiple of a
connected table with both terminals of degree exactly `g`. -/
theorem ordinaryConnect_of_isPeriod : OrdinaryConnect M g ι L.rowClass := by
  intro t ht tc
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, hA, rfl⟩ := ht
  have hA' : A = fun _ => M := funext fun e => Set.mem_singleton_iff.mp (hA e)
  subst hA'
  have hp := hg.pos
  have h2 := hg.two_le
  obtain ⟨s, hs⟩ := boundaryGraphValue_live G (fun _ => M)
  let T1 := Gad.ofOrdered (liveGraph G) (OrderedBoundaryDrawing.live G D)
  have root1 : T1.Rooted := Gad.ofOrdered_rooted _ _ (live_rooted G)
  let P1 := (pathGad g).rep (g - 1)
  let P2 := (pathGadRev g).rep (g - 1)
  let T3 := P1.series ((T1.parallel (Gad.edges g)).series P2)
  let t3 : Matrix (Fin q) (Fin q) K :=
    Matrix.of fun x y => boundaryGraphValue T3.toGraph (fun _ => M) (fun _ => 1) ![x, y]
  have mem : t3 ∈ ordinaryExactTables M g := by
    refine ⟨T3.I, T3.E, inferInstance, inferInstance, T3.toGraph, T3.toGraph_drawing,
      T3.toGraph_connected ?_, fun i => ?_, rfl⟩
    · exact Gad.conn_series (Gad.conn_rep (pathGad_conn h2) _)
        (Gad.conn_series (Gad.conn_parallel root1 (Gad.conn_edges hp))
          (Gad.conn_rep (pathGadRev_conn h2) _))
    · rw [Gad.toGraph_degree]
      fin_cases i
      · change T3.deg false = g
        simp only [T3, P1, Gad.deg_series_false, Gad.deg_rep, pathGad, Gad.deg_edges]
        omega
      · change T3.deg true = g
        simp only [T3, P2, Gad.deg_series_true, Gad.deg_rep, pathGadRev, Gad.deg_edges]
        omega
  set κ : ℂ := (L.scale ^ g * (L.colSize * L.order : ℂ)) ^ g with hκ
  have hκ0 : κ ≠ 0 := by
    have : (L.colSize * L.order : ℂ) ≠ 0 := by
      have h1 : (L.colSize : ℂ) ≠ 0 := by exact_mod_cast L.colSize_pos.ne'
      have h2 : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
      exact mul_ne_zero h1 h2
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ L.scale_ne_zero) this)
  have value3 : ∀ x y, ι (t3 x y) = κ * κ * L.scale ^ g *
      ∑ k, (if L.rowClass x = L.rowClass k then (1 : ℂ) else 0) *
        ∑ l, ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![k, l]) *
          (if L.rowClass l = L.rowClass y then 1 else 0) := by
    intro x y
    have e1 : t3 x y = ∑ k, P1.sig M x k *
        ∑ l, (T1.sig M k l * M k l ^ g) * P2.sig M l y := by
      show boundaryGraphValue T3.toGraph (fun _ => M) (fun _ => 1) ![x, y] = _
      rw [Gad.toGraph_value]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, T3,
        Gad.sig_series, Gad.sig_parallel, Gad.sig_edges]
    rw [e1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ordinary_pathRep_value_at L hg, map_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, map_pow, ordinary_pathRevRep_value_at L hg, ordinary_entry_pow_at L hg,
      Gad.ofOrdered_sig]
    ring
  by_cases hs0 : s = 0
  · refine ⟨t3, mem, 0, ?_⟩
    ext x y
    simp [hs, hs0]
  · have hιs : ι s ≠ 0 := (map_ne_zero ι).mpr hs0
    have tc1 : ∀ x x' y y', L.rowClass x = L.rowClass x' → L.rowClass y = L.rowClass y' →
        ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![x, y]) =
          ι (boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1) ![x', y']) := by
      intro x x' y y' hx hy
      have h := tc x x' y y' hx hy
      simp only [Matrix.of_apply, hs, map_mul] at h
      exact mul_left_cancel₀ hιs h
    have hsize : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
    have value3' : ∀ x y, ι (t3 x y) = κ * κ * L.scale ^ g * (L.rowSize : ℂ) ^ 2 *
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
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
            ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
          ring
      simp only [inner]
      have := ordinary_class_sum L x (fun k => (L.rowSize : ℂ) * ι (boundaryGraphValue (liveGraph G)
        (fun _ => M) (fun _ => 1) ![k, y])) (fun k hk => by rw [tc1 k x y y hk rfl])
      rw [this]
      ring
    refine ⟨t3, mem, ι s * (κ * κ * L.scale ^ g * (L.rowSize : ℂ) ^ 2)⁻¹, ?_⟩
    have hc : κ * κ * L.scale ^ g * (L.rowSize : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hκ0) (pow_ne_zero _ L.scale_ne_zero))
        (pow_ne_zero _ hsize)
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hs, map_mul,
      value3']
    have hsc := pow_ne_zero g L.scale_ne_zero
    field_simp

omit hg in
/-- Torsion at a period `g` gives torsion at the full period. -/
theorem ordinary_exactFlat_period_of_isPeriod {g : ℕ} (hg : L.IsPeriod g)
    (flat : OrdinaryExactFlat M g) : OrdinaryExactFlat M L.period := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht
  have tc := ordinary_exact_twinConstant L ht
  have tc' : TwinConstant L.rowClass (Matrix.of fun x y => ι (f ![x, y])) := by
    intro x x' y y' hx hy
    have := tc x x' y y' hx hy
    simpa only [Matrix.of_apply, htf] using this
  obtain ⟨t', ht', c, hc⟩ := ordinaryConnect_of_isPeriod L hg f hf tc'
  have h1 : HasTorsionRatios fun p : Fin q × Fin q => ι (t' p.1 p.2) :=
    SymPlGH.Paper.FiniteType.hasTorsionRatios_map (flat t' ht') ι
  have h2 := hasTorsionRatios_const_mul h1 c
  apply hasTorsionRatios_of_comp_map (ι := ι)
  convert h2 using 2 with p
  have := congrFun (congrFun hc p.1) p.2
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
  rw [htf, this]

omit hg in
/-- **Finite type at any period, ordinary mode**: at a period `ℓ` of an
ordinary presentation, finite type holds exactly when every connected gadget
with two distinct terminals, both of degree exactly `ℓ`, has a torsion value. -/
theorem ordinary_frt_iff_exactFlat_of_isPeriod [NumberField K] {ℓ : ℕ} (hℓ : L.IsPeriod ℓ) :
    OrdinaryFRT M ↔ OrdinaryExactFlat M ℓ := by
  refine ⟨ordinaryExactFlat_of_frt M ℓ (ordinary_powers M ℓ), fun flat => ?_⟩
  have hgp := hℓ.gcd L.isPeriod_period
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left ℓ L.period
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hℓ.pos
    omega
  have flatg : OrdinaryExactFlat M (Nat.gcd ℓ L.period) := by
    apply OrdinaryExactFlat.of_mul (k - 1)
    rw [show (k - 1 + 1) * Nat.gcd ℓ L.period = ℓ by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), mul_comm, ← hk]]
    exact flat
  have flatN := ordinary_exactFlat_period_of_isPeriod L hgp flatg
  have : Nonempty (Fin q) := ⟨⟨0, L.toPeriodicLift.rows_pos⟩⟩
  exact (ordinaryFRT_of_exactFlat M L.period ι (ordinaryEncoding_of_lift L)
    (ordinaryReadings_of_lift L) flatN).1

end Ordinary

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y)) {g : ℕ} (hg : P.IsPeriod g)

include hg

theorem sorted_entry_pow_at (x : Fin l) (y : Fin r) : ι (B x y) ^ g = P.scale ^ g := by
  rw [P.entry, mul_pow, mul_pow, mul_pow, hg.rowPhase_pow, hg.colPhase_pow, hg.core_pow]
  ring

/-- The row equality path at the period `g`, through a column vertex. -/
theorem sorted_rowPath_value_at (y X : Fin l) :
    ι (∑ z, B y z * B X z ^ (g - 1)) =
      P.scale ^ g * (r : ℂ) * P.rowPhase y *
        P.rowPhase X ^ (g - 1) * if P.rowClass y = P.rowClass X then 1 else 0 := by
  have hp := hg.pos
  have hstar : ∀ z : ℂ, z ^ g = 1 → z ^ (g - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hterm : ∀ z, ι (B y z * B X z ^ (g - 1)) =
      P.scale ^ g * P.rowPhase y * P.rowPhase X ^ (g - 1) *
        (P.core (P.rowClass y) (P.colClass z) * star (P.core (P.rowClass X) (P.colClass z))) := by
    intro z
    rw [map_mul, map_pow, P.entry, P.entry, mul_pow, mul_pow, mul_pow,
      hstar _ (hg.core_pow _ _)]
    have hs : P.scale ^ g = P.scale * P.scale ^ (g - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm : P.colPhase z * P.colPhase z ^ (g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hp, hg.colPhase_pow]
    rw [hs]
    linear_combination (P.scale * P.rowPhase y * P.core (P.rowClass y) (P.colClass z) *
      (P.scale ^ (g - 1) * P.rowPhase X ^ (g - 1) *
        star (P.core (P.rowClass X) (P.colClass z)))) * hm
  rw [map_sum, Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum]
  rw [P.sum_colClass (fun b => P.core (P.rowClass y) b * star (P.core (P.rowClass X) b)),
    P.core_orthogonal, nsmul_eq_mul, sorted_card_col ι P]
  split_ifs
  · simp only [mul_one]; ring
  · simp

theorem sorted_bundle_value_at (k l0 : Fin l) :
    ι ((bundleGad g).sig (doubleTable (Matrix.of B)) (Sum.inl k) (Sum.inl l0)) =
      (r : ℂ) * P.scale ^ g * P.scale ^ g := by
  rw [bundleGad_sig hg.pos, map_sum]
  simp only [map_mul, map_pow, sorted_entry_pow_at P hg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sorted_pathRep_value_at (x k : Fin l) :
    ι (((pathGad g).rep (g - 1)).sig (doubleTable (Matrix.of B))
        (Sum.inl x) (Sum.inl k)) =
      (P.scale ^ g * (r : ℂ)) ^ g *
        if P.rowClass x = P.rowClass k then 1 else 0 := by
  have hp := hg.pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow, pathGad_sig_inl, sorted_rowPath_value_at P hg]
  have hb : (P.rowPhase k ^ (g - 1)) ^ g = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hg.rowPhase_pow, one_pow]
  simp only [mul_pow, hg.rowPhase_pow, hb, mul_one]
  split_ifs <;> simp [hp.ne']

theorem sorted_pathRevRep_value_at (l0 y : Fin l) :
    ι (((pathGadRev g).rep (g - 1)).sig (doubleTable (Matrix.of B))
        (Sum.inl l0) (Sum.inl y)) =
      (P.scale ^ g * (r : ℂ)) ^ g *
        if P.rowClass l0 = P.rowClass y then 1 else 0 := by
  have hp := hg.pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow, pathGadRev_sig_inl, sorted_rowPath_value_at P hg]
  have hb : (P.rowPhase l0 ^ (g - 1)) ^ g = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hg.rowPhase_pow, one_pow]
  simp only [mul_pow, hg.rowPhase_pow, hb, mul_one]
  by_cases h : P.rowClass y = P.rowClass l0
  · rw [ite_eq_left h, ite_eq_left h.symm]; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp [hp.ne']

omit hg in
theorem sorted_pathRep_inr_at (hh : 2 ≤ g) (x : Fin l) (k : Fin r) :
    ((pathGad g).rep (g - 1)).sig (doubleTable (Matrix.of B)) (Sum.inl x) (Sum.inr k) = 0 := by
  rw [Gad.sig_rep, pathGad_sig_inr hh, zero_pow (by omega)]

omit hg in
theorem sorted_pathRevRep_inr_at (hh : 2 ≤ g) (k : Fin r) (y : Fin l) :
    ((pathGadRev g).rep (g - 1)).sig (doubleTable (Matrix.of B)) (Sum.inr k) (Sum.inl y) = 0 := by
  rw [Gad.sig_rep, pathGadRev_sig_inr hh, zero_pow (by omega)]

/-- **The connection step at a period, bipartite mode**: a two-terminal value
at row terminals whose complex image is constant on row twin classes is a
complex multiple of a connected table with both terminals of degree exactly
`g`. -/
theorem sortedConnect_of_isPeriod : SortedConnect B g ι P.rowClass := by
  intro t ht tc
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := ht
  have hp := hg.pos
  have h2 := hg.two_le
  obtain ⟨s, hs⟩ := typedBoundaryGraphValue_live G (fun _ => doubleTable (Matrix.of B)) shoreOf
    (Sum.elim (fun _ => (0 : Fin 2)) sort)
  set G1 := liveGraph G
  set sort1 : Fin 2 ⊕ LiveVertex G → Fin 2 :=
    fun u => Sum.elim (fun _ => (0 : Fin 2)) sort (Sum.map id Subtype.val u)
  obtain ⟨q, hq⟩ : ∃ q : K, ∀ x : Fin 2 → Fin l ⊕ Fin r, (∀ i, shoreOf (x i) = 0) →
      typedBoundaryGraphValue G1 (fun _ => doubleTable (Matrix.of B)) shoreOf sort1 x =
        q * boundaryGraphValue G1 (fun _ => doubleTable (Matrix.of B)) (fun _ => 1) x := by
    by_cases hpr : ∀ e, sort1 (G1.src e) ≠ sort1 (G1.dst e)
    · exact ⟨1, fun x hx => by
        rw [one_mul]
        exact typed_eq_untyped_of_rooted _ G1 (live_rooted G) sort1 hpr x hx⟩
    · push Not at hpr
      obtain ⟨e, he⟩ := hpr
      exact ⟨0, fun x _ => by
        rw [zero_mul]
        exact typed_eq_zero_of_improper _ G1 sort1 e he x⟩
  let U : Fin l → Fin l → K := fun k l0 =>
    boundaryGraphValue G1 (fun _ => doubleTable (Matrix.of B)) (fun _ => 1)
      ![Sum.inl k, Sum.inl l0]
  have ht : ∀ x y : Fin l, typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
      (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y] = s * q * U x y := by
    intro x y
    rw [hs, hq _ (fun i => by fin_cases i <;> rfl), mul_assoc]
  let T1 := Gad.ofOrdered G1 (OrderedBoundaryDrawing.live G D)
  have root1 : T1.Rooted := Gad.ofOrdered_rooted _ _ (live_rooted G)
  let P1 := (pathGad g).rep (g - 1)
  let P2 := (pathGadRev g).rep (g - 1)
  let T3 := P1.series ((T1.parallel (bundleGad g)).series P2)
  have hconn : T3.Conn :=
    Gad.conn_series (Gad.conn_rep (pathGad_conn h2) _)
      (Gad.conn_series (Gad.conn_parallel root1 (bundleGad_conn hp))
        (Gad.conn_rep (pathGadRev_conn h2) _))
  have rooted3 : ∀ u, ∃ i, Relation.EqvGen (EndpointStep T3.toGraph.src T3.toGraph.dst)
      (.inl i) u := fun u => ⟨0, T3.toGraph_connected hconn _ u⟩
  obtain ⟨sort3, hsort3⟩ := exists_sort_of_rooted (Matrix.of B) T3.toGraph rooted3
    (fun _ => 0)
  let t3 : Matrix (Fin l) (Fin l) K :=
    Matrix.of fun x y => T3.sig (doubleTable (Matrix.of B)) (Sum.inl x) (Sum.inl y)
  have mem : t3 ∈ sortedExactTables (Matrix.of B) g := by
    refine ⟨T3.I, T3.E, inferInstance, inferInstance, T3.toGraph, T3.toGraph_drawing,
      T3.toGraph_connected hconn, fun i => ?_, sort3, ?_⟩
    · rw [Gad.toGraph_degree]
      fin_cases i
      · change T3.deg false = g
        simp only [T3, P1, Gad.deg_series_false, Gad.deg_rep, pathGad, Gad.deg_edges]
        omega
      · change T3.deg true = g
        simp only [T3, P2, Gad.deg_series_true, Gad.deg_rep, pathGadRev, Gad.deg_edges]
        omega
    · ext x y
      simp only [t3, Matrix.of_apply]
      rw [hsort3 _ (fun i => by fin_cases i <;> rfl), Gad.toGraph_value]
      rfl
  set κ : ℂ := (P.scale ^ g * (r : ℂ)) ^ g with hκ
  have hr : (r : ℂ) ≠ 0 := by
    rw [sorted_card_col ι P]
    exact mul_ne_zero (by exact_mod_cast P.colSize_pos.ne') (by exact_mod_cast P.order_pos.ne')
  have hκ0 : κ ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ P.scale_ne_zero) hr)
  set β : ℂ := (r : ℂ) * P.scale ^ g * P.scale ^ g with hβ
  have hβ0 : β ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ P.scale_ne_zero)) (pow_ne_zero _ P.scale_ne_zero)
  have value3 : ∀ x y, ι (t3 x y) = κ * κ * β *
      ∑ k, (if P.rowClass x = P.rowClass k then (1 : ℂ) else 0) *
        ∑ l0, ι (U k l0) * (if P.rowClass l0 = P.rowClass y then 1 else 0) := by
    intro x y
    have e1 : t3 x y = ∑ k, P1.sig (doubleTable (Matrix.of B)) (Sum.inl x) k *
        ∑ l0, (T1.sig (doubleTable (Matrix.of B)) k l0 *
          (bundleGad g).sig (doubleTable (Matrix.of B)) k l0) *
            P2.sig (doubleTable (Matrix.of B)) l0 (Sum.inl y) := by
      simp only [t3, Matrix.of_apply, T3, Gad.sig_series, Gad.sig_parallel]
    rw [e1, Fintype.sum_sum_type]
    simp only [P1, sorted_pathRep_inr_at h2, zero_mul, Finset.sum_const_zero, add_zero]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [P2, sorted_pathRevRep_inr_at h2, mul_zero, Finset.sum_const_zero, add_zero]
    rw [map_mul, sorted_pathRep_value_at P hg, map_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l0 _ => ?_
    rw [map_mul, map_mul, sorted_bundle_value_at P hg, sorted_pathRevRep_value_at P hg,
      Gad.ofOrdered_sig]
    simp only [U]
    ring
  by_cases hsq : s * q = 0
  · refine ⟨t3, mem, 0, ?_⟩
    ext x y
    simp [ht, hsq]
  · have hιs : ι (s * q) ≠ 0 := (map_ne_zero ι).mpr hsq
    have tc1 : ∀ x x' y y', P.rowClass x = P.rowClass x' → P.rowClass y = P.rowClass y' →
        ι (U x y) = ι (U x' y') := by
      intro x x' y y' hx hy
      have h := tc x x' y y' hx hy
      simp only [Matrix.of_apply, ht, map_mul] at h
      rw [← map_mul] at h
      exact mul_left_cancel₀ hιs h
    have hsize : (P.rowSize : ℂ) ≠ 0 := by exact_mod_cast P.rowSize_pos.ne'
    have value3' : ∀ x y, ι (t3 x y) = κ * κ * β * (P.rowSize : ℂ) ^ 2 * ι (U x y) := by
      intro x y
      rw [value3]
      have inner : ∀ k, ∑ l0, ι (U k l0) * (if P.rowClass l0 = P.rowClass y then (1 : ℂ) else 0) =
          P.rowSize * ι (U k y) := by
        intro k
        have := sorted_class_sum P y (fun l0 => ι (U k l0)) (fun l0 hl => tc1 k k l0 y rfl hl)
        rw [← this]
        refine Finset.sum_congr rfl fun l0 _ => ?_
        by_cases h : P.rowClass l0 = P.rowClass y
        · rw [ite_eq_left h, ite_eq_left h.symm]; ring
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
      simp only [inner]
      have := sorted_class_sum P x (fun k => (P.rowSize : ℂ) * ι (U k y))
        (fun k hk => by rw [tc1 k x y y hk rfl])
      rw [this]
      ring
    refine ⟨t3, mem, ι (s * q) * (κ * κ * β * (P.rowSize : ℂ) ^ 2)⁻¹, ?_⟩
    have hc : κ * κ * β * (P.rowSize : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hκ0) hβ0) (pow_ne_zero _ hsize)
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ht, map_mul,
      value3']
    field_simp

omit hg in
/-- Torsion at a period `g` gives torsion at the full period, bipartite mode. -/
theorem sorted_exactFlat_period_of_isPeriod {g : ℕ} (hg : P.IsPeriod g)
    (flat : SortedExactFlat (Matrix.of B) g) : SortedExactFlat (Matrix.of B) P.period := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht
  have tc := sorted_exact_twinConstant P ht
  have tc' : TwinConstant P.rowClass (Matrix.of fun x y => ι (f ![Sum.inl x, Sum.inl y])) := by
    intro x x' y y' hx hy
    have := tc x x' y y' hx hy
    simpa only [Matrix.of_apply, htf] using this
  obtain ⟨t', ht', c, hc⟩ := sortedConnect_of_isPeriod P hg f hf tc'
  have h1 : HasTorsionRatios fun p : Fin l × Fin l => ι (t' p.1 p.2) :=
    SymPlGH.Paper.FiniteType.hasTorsionRatios_map (flat t' ht') ι
  have h2 := hasTorsionRatios_const_mul h1 c
  apply hasTorsionRatios_of_comp_map (ι := ι)
  convert h2 using 2 with p
  have := congrFun (congrFun hc p.1) p.2
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
  rw [htf, this]

omit hg in
/-- **Finite type at any period, bipartite mode**: at a period `ℓ` of a
bipartite presentation, finite type holds exactly when every connected gadget
with two distinct terminals on the row side, both of degree exactly `ℓ`, has
a torsion value. -/
theorem sorted_frt_iff_exactFlat_of_isPeriod [NumberField K] {ℓ : ℕ} (hℓ : P.IsPeriod ℓ) :
    SortedFRT (Matrix.of B) ↔ SortedExactFlat (Matrix.of B) ℓ := by
  refine ⟨sortedExactFlat_of_frt _ ℓ (sorted_powers _ ℓ), fun flat => ?_⟩
  have hgp := hℓ.gcd P.isPeriod_period
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left ℓ P.period
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hℓ.pos
    omega
  have flatg : SortedExactFlat (Matrix.of B) (Nat.gcd ℓ P.period) := by
    apply SortedExactFlat.of_mul (k - 1)
    rw [show (k - 1 + 1) * Nat.gcd ℓ P.period = ℓ by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), mul_comm, ← hk]]
    exact flat
  have flatN := sorted_exactFlat_period_of_isPeriod P hgp flatg
  have : Nonempty (Fin l) := ⟨⟨0, P.rows_pos⟩⟩
  exact (sortedFRT_of_exactFlat (Matrix.of B) P.period ι (sortedEncoding_of_lift P)
    (sortedReadings_of_lift P) flatN).1

end Sorted

end SymPlGH.Paper.OpeningPeriod

namespace SymPlGH.Assembly

open SymPlGH.FiniteType SymPlGH.Paper.OpeningPeriod

/-- **A period of an edge problem**: a period of some presentation of the edge
in its own mode. -/
def EdgeProblem.IsPeriod : EdgeProblem → ℕ → Prop
  | .ordinary P, ℓ => ∃ L : OrdinaryLift fun x y =>
    P.field.complexEmbedding (P.interaction.table x y),
      L.IsPeriod ℓ
  | .sorted F B, ℓ => ∃ L : PeriodicLift fun x y => F.complexEmbedding (B x y), L.IsPeriod ℓ

/-- **Finite type at any period of a presentation**: at a period `ℓ` of a
presentation of the edge, finite type holds exactly when every connected
gadget with two distinct terminals on the chosen side (the row side in the
bipartite kind), both of degree exactly `ℓ`, has a torsion value. -/
theorem EdgeProblem.frt_iff_exactFlat_of_isPeriod (S : EdgeProblem) {ℓ : ℕ}
    (hℓ : S.IsPeriod ℓ) : S.FRT ↔ S.ExactFlat ℓ := by
  cases S with
  | ordinary P =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
    obtain ⟨L, hL⟩ := hℓ
    exact ordinary_frt_iff_exactFlat_of_isPeriod L hL
  | sorted F B =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
    obtain ⟨L, hL⟩ := hℓ
    exact sorted_frt_iff_exactFlat_of_isPeriod L hL

/-- The full period of a sheet is a period of the edge. -/
theorem EdgeProblem.isPeriod_sheetPeriod (S : EdgeProblem) (h : S.IsSheet) :
    S.IsPeriod (S.sheetPeriod h) := by
  cases S with
  | ordinary P => exact ⟨Classical.choice h, (Classical.choice h).isPeriod_period⟩
  | sorted F B => exact ⟨Classical.choice h, (Classical.choice h).isPeriod_period⟩

end SymPlGH.Assembly
