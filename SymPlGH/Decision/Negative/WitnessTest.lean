module

public import SymPlGH.Decision.Negative.Modes

/-!
# Soundness and completeness of the witness test

See Lemma 39.6.

* `witness_sound`: at a code denoting `S`, a valid candidate whose colours are row colours and
  which passes the witness test shows `¬ S.FRT`. The candidate is drawn (`Cand.drawing`), its
  table is the image of the value of the drawn graph, FRT would make the ratio of the two
  entries a root of unity (`torsion_of_ordinaryFRT`, `torsion_of_sortedFRT`), and the generated
  field of the code has degree at most `degBound` (`not_isOfFinOrder_of_pow_ne`).
* `witness_complete`: at a code denoting a sheet without FRT the criterion
  `frt_iff_exactFlat_isSheet` gives a drawn table with a ratio of infinite order; its candidate
  (`exists_rot_valid`, `gval_candOf`) passes the test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH PlanarHom
open scoped Classical

theorem ne_zero_of_map {K : Type} [Field K] (φ : K →+* ℂ) {u : K} (h : φ u ≠ 0) : u ≠ 0 := by
  rintro rfl; exact h (map_zero φ)

/-- **Soundness of the witness test.** -/
theorem witness_sound {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S) (cand : Cand)
    (hv : cand.Valid) (hcols : colsOk c cand = true) (hw : witnessB c cand = true) :
    ¬ S.FRT := by
  obtain ⟨hmode, hrows, hcolsS, L, hL, hentry⟩ := hd
  obtain ⟨hfin, hdeg⟩ := finrank_genField_le hL
  have := hfin
  simp only [colsOk, decide_eq_true_eq] at hcols
  obtain ⟨h1, h2, h3, h4⟩ := hcols
  have hE : cand.EdgesIn := hv.1
  cases S with
  | ordinary P =>
    rename_i q
    have hr : c.rows = q := hrows
    let M := Matrix.of P.interaction.table
    obtain ⟨ga, va⟩ := ordinary_tableN P hmode hr _ (fun x x' => hentry x x') cand hE
      (show cand.cols.1.1 < q by omega) (show cand.cols.1.2 < q by omega)
    obtain ⟨gb, vb⟩ := ordinary_tableN P hmode hr _ (fun x x' => hentry x x') cand hE
      (show cand.cols.2.1 < q by omega) (show cand.cols.2.2 < q by omega)
    obtain ⟨na, nb, hp⟩ := (witnessB_iff hL cand ga gb).mp hw
    intro frt
    have tor := torsion_of_ordinaryFRT M frt (apexFreeGraph cand.graph) (Cand.drawing hv)
    have eu : ∀ x x' : Fin q, boundaryGraphValue (apexFreeGraph cand.graph) (fun _ => M)
        (fun _ => 1) ![x, x'] = gval cand.innerGraph M (fun _ _ => 1) ![x, x'] := fun x x' => by
      rw [boundaryGraphValue_eq_gval, Cand.gval_apexFree hE]
    rw [va] at na hp
    rw [vb] at nb hp
    have key := tor (⟨cand.cols.1.1, by omega⟩, ⟨cand.cols.1.2, by omega⟩)
      (⟨cand.cols.2.1, by omega⟩, ⟨cand.cols.2.2, by omega⟩)
      (by beta_reduce; rw [eu]; exact ne_zero_of_map _ na)
      (by beta_reduce; rw [eu]; exact ne_zero_of_map _ nb)
    simp only [eu] at key
    exact not_isOfFinOrder_of_pow_ne P.field.complexEmbedding (genField L) hdeg
      (by rw [← va]; exact val_mem_genField L _) (by rw [← vb]; exact val_mem_genField L _)
      nb hp key
  | sorted F B =>
    rename_i l r
    have hr : c.rows = l := hrows
    have hc : c.ordinary = false := hmode
    obtain ⟨ga, va⟩ := sorted_tableN F B hc hr hcolsS _ (fun x x' => hentry x x') cand hE
      (show cand.cols.1.1 < l by omega) (show cand.cols.1.2 < l by omega)
    obtain ⟨gb, vb⟩ := sorted_tableN F B hc hr hcolsS _ (fun x x' => hentry x x') cand hE
      (show cand.cols.2.1 < l by omega) (show cand.cols.2.2 < l by omega)
    obtain ⟨na, nb, hp⟩ := (witnessB_iff hL cand ga gb).mp hw
    intro frt
    have tor := torsion_of_sortedFRT (Matrix.of B) frt (apexFreeGraph cand.graph)
      (Cand.drawing hv) (sortOf cand)
    have eu : ∀ x x' : Fin l, typedBoundaryGraphValue (apexFreeGraph cand.graph)
        (fun _ => doubleTable (Matrix.of B)) shoreOf (Sum.elim (fun _ => 0) (sortOf cand))
        ![.inl x, .inl x'] = gval cand.innerGraph (doubleTable (Matrix.of B))
          (fun j col => if shoreOf col = sortOf cand j then 1 else 0) ![.inl x, .inl x'] := by
      intro x x'
      rw [typedBoundaryGraphValue_eq_gval _ _ _ _ _ (fun i => by fin_cases i <;> rfl),
        Cand.gval_apexFree hE]
      congr 1
      funext j col
      by_cases h : shoreOf col = sortOf cand j <;> simp [h]
    rw [va] at na hp
    rw [vb] at nb hp
    have key := tor (⟨cand.cols.1.1, by omega⟩, ⟨cand.cols.1.2, by omega⟩)
      (⟨cand.cols.2.1, by omega⟩, ⟨cand.cols.2.2, by omega⟩)
      (by beta_reduce; rw [eu]; exact ne_zero_of_map _ na)
      (by beta_reduce; rw [eu]; exact ne_zero_of_map _ nb)
    simp only [eu] at key
    exact not_isOfFinOrder_of_pow_ne F.complexEmbedding (genField L) hdeg
      (by rw [← va]; exact val_mem_genField L _) (by rw [← vb]; exact val_mem_genField L _)
      nb hp key

/-- A ratio of infinite order has images with different powers. -/
theorem pow_ne_of_not_isOfFinOrder {K : Type} [Field K] (φ : K →+* ℂ) {u v : K} (hv : v ≠ 0)
    (h : ¬ IsOfFinOrder (u / v)) (N : ℕ) (hN : 0 < N) : φ u ^ N ≠ φ v ^ N := by
  intro heq
  apply h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, φ.injective ?_⟩
  rw [map_pow, map_div₀, div_pow, heq, div_self (pow_ne_zero _ ((map_ne_zero φ).mpr hv)),
    map_one]

theorem getD_ofFn_bool {k : ℕ} (f : Fin k → Bool) (j : Fin k) :
    (List.ofFn f).getD j.val false = f j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **Completeness of the witness test.** -/
theorem witness_complete {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S) (hs : S.IsSheet)
    (hf : ¬ S.FRT) : ∃ cand : Cand, cand.Valid ∧ colsOk c cand = true ∧ witnessB c cand = true := by
  rw [S.frt_iff_exactFlat_isSheet hs] at hf
  obtain ⟨hmode, hrows, hcolsS, L, hL, hentry⟩ := hd
  have hN := torsionExp_pos (degBound c.vars)
  cases S with
  | ordinary P =>
    rename_i q
    have hr : c.rows = q := hrows
    change ¬ OrdinaryExactFlat (Matrix.of P.interaction.table) _ at hf
    simp only [OrdinaryExactFlat, HasTorsionRatios, not_forall] at hf
    obtain ⟨t, ⟨V, E, _, _, G, ⟨D⟩, -, -, rfl⟩, p, p', hp, hp', ht⟩ := hf
    obtain ⟨rot, hrot⟩ := exists_rot_valid D
    let cand := candOf G rot [] ((p.1.val, p.2.val), (p'.1.val, p'.2.val))
    have hE : cand.EdgesIn := (hrot _ _).1
    have hcol : cand.cols = ((p.1.val, p.2.val), (p'.1.val, p'.2.val)) := rfl
    obtain ⟨ga, va⟩ := ordinary_tableN P hmode hr _ (fun x x' => hentry x x') cand hE
      (show cand.cols.1.1 < q by rw [hcol]; exact p.1.isLt) (show cand.cols.1.2 < q by rw [hcol]; exact p.2.isLt)
    obtain ⟨gb, vb⟩ := ordinary_tableN P hmode hr _ (fun x x' => hentry x x') cand hE
      (show cand.cols.2.1 < q by rw [hcol]; exact p'.1.isLt) (show cand.cols.2.2 < q by rw [hcol]; exact p'.2.isLt)
    have hval : ∀ x x' : Fin q, gval cand.innerGraph (Matrix.of P.interaction.table) (fun _ _ => 1) ![x, x'] =
        boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x, x'] := fun x x' => by
      rw [boundaryGraphValue_eq_gval]
      exact gval_candOf rot [] _ (Matrix.of P.interaction.table) (fun _ _ => 1) _
    refine ⟨cand, hrot _ _, ?_, (witnessB_iff hL cand ga gb).mpr ?_⟩
    · simp only [colsOk, decide_eq_true_eq, hr]
      exact ⟨p.1.isLt, p.2.isLt, p'.1.isLt, p'.2.isLt⟩
    · rw [va, vb]
      rw [hval, hval]
      refine ⟨(map_ne_zero _).mpr hp, (map_ne_zero _).mpr hp', ?_⟩
      exact pow_ne_of_not_isOfFinOrder _ hp' ht _ hN
  | sorted F B =>
    rename_i l r
    have hr : c.rows = l := hrows
    have hc : c.ordinary = false := hmode
    change ¬ SortedExactFlat (Matrix.of B) _ at hf
    simp only [SortedExactFlat, HasTorsionRatios, not_forall] at hf
    obtain ⟨t, ⟨V, E, _, _, G, ⟨D⟩, -, -, sort, rfl⟩, p, p', hp, hp', ht⟩ := hf
    obtain ⟨rot, hrot⟩ := exists_rot_valid D
    let sorts := List.ofFn fun j : Fin (Fintype.card V) =>
      decide (sort ((Fintype.equivFin V).symm j) = 1)
    let cand := candOf G rot sorts ((p.1.val, p.2.val), (p'.1.val, p'.2.val))
    have hE : cand.EdgesIn := (hrot _ _).1
    have hcol : cand.cols = ((p.1.val, p.2.val), (p'.1.val, p'.2.val)) := rfl
    obtain ⟨ga, va⟩ := sorted_tableN F B hc hr hcolsS _ (fun x x' => hentry x x') cand hE
      (show cand.cols.1.1 < l by rw [hcol]; exact p.1.isLt) (show cand.cols.1.2 < l by rw [hcol]; exact p.2.isLt)
    obtain ⟨gb, vb⟩ := sorted_tableN F B hc hr hcolsS _ (fun x x' => hentry x x') cand hE
      (show cand.cols.2.1 < l by rw [hcol]; exact p'.1.isLt) (show cand.cols.2.2 < l by rw [hcol]; exact p'.2.isLt)
    have hsort : ∀ j : Fin cand.k, sortOf cand j = sort ((Fintype.equivFin V).symm j) := by
      intro j
      simp only [sortOf, cand, candOf, Cand.sorts]
      rw [getD_ofFn_bool (fun j : Fin (Fintype.card V) =>
        decide (sort ((Fintype.equivFin V).symm j) = 1)) j]
      generalize sort ((Fintype.equivFin V).symm j) = s
      fin_cases s <;> rfl
    have hval : ∀ x x' : Fin l, gval cand.innerGraph (doubleTable (Matrix.of B))
        (fun j col => if shoreOf col = sortOf cand j then 1 else 0) ![.inl x, .inl x'] =
        typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
          (Sum.elim (fun _ => 0) sort) ![.inl x, .inl x'] := fun x x' => by
      rw [typedBoundaryGraphValue_eq_gval _ _ _ _ _ (fun i => by fin_cases i <;> rfl)]
      have := gval_candOf (G := G) rot sorts ((p.1.val, p.2.val), (p'.1.val, p'.2.val))
        (doubleTable (Matrix.of B)) (fun v col => if shoreOf col = sort v then 1 else 0)
        ![.inl x, .inl x']
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1
        funext j col
        rw [hsort j]
      · congr 1
        funext v col
        by_cases h : shoreOf col = sort v <;> simp [h]
    refine ⟨cand, hrot _ _, ?_, (witnessB_iff hL cand ga gb).mpr ?_⟩
    · simp only [colsOk, decide_eq_true_eq, hr]
      exact ⟨p.1.isLt, p.2.isLt, p'.1.isLt, p'.2.isLt⟩
    · rw [va, vb]
      rw [hval, hval]
      refine ⟨(map_ne_zero _).mpr hp, (map_ne_zero _).mpr hp', ?_⟩
      exact pow_ne_of_not_isOfFinOrder _ hp' ht _ hN

end SymPlGH.Decision.Negative
