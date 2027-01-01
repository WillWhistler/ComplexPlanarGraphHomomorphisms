module

public import SymPlGH.Decision.Run.LiftStep

/-!
# The step of the lift stage in both modes

See Lemma 20.5: `sorted_step` and `ordinary_step`. The copies of the code
are those of the lift renumbered (`relabel_of_counts`), the bases
are those of the lift (`base_eq`, `ord_base_eq` at the reference
rows of the code), so the code denotes the renumbered lift.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Structure SymPlGH.Assembly SymPlGH.GHStatement
  PlanarCounting.Statement

namespace Lift

/-- Copies listed in a list and copies of a map with the same counts differ by a
renumbering. -/
theorem relabel_of_counts {N n : ℕ} (cl : List ℕ) (hcl : ∀ x ∈ cl, x < n) (E : Fin N → Fin n)
    (ν : Fin n → ℕ) (hcount : ∀ x : Fin n, cl.count (x : ℕ) = ν x)
    (hE : ∀ x, (Finset.univ.filter fun j => E j = x).card = ν x) :
    ∃ π : Fin cl.length ≃ Fin N, ∀ i : Fin cl.length,
      E (π i) = ⟨cl[i], hcl _ (List.getElem_mem _)⟩ := by
  classical
  refine exists_relabel_of_card (fun i : Fin cl.length => (⟨cl[i], hcl _ (List.getElem_mem _)⟩ : Fin n))
    E fun x => ?_
  rw [Fintype.card_subtype (fun j => E j = x), hE, ← hcount,
    ← card_fibre_eq_count]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [Fin.ext_iff])

/-- A rational equal to the norm of `z` and to `p.1 / p.2` is the rational of `p`. -/
theorem rho_of_norm {ρ : ℚ} {p : ℕ × ℕ} {z : ℂ} (h1 : ‖z‖ = (ρ : ℝ))
    (h2 : ‖z‖ = (p.1 : ℝ) / p.2) : ρ = LiftRat.qPair p := by
  have : ((ρ : ℚ) : ℝ) = ((LiftRat.qPair p : ℚ) : ℝ) := by
    rw [← h1, h2, LiftRat.qPair]; push_cast; rfl
  exact_mod_cast this

/-- **The lift step in sorted mode.** -/
theorem sorted_step {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (c : SheetCode) (m : List (List (ℕ × ℕ))) (hD : DenotesM (c, m) (.sorted F B))
    (inh : (EdgeProblem.sorted F B).Inhabited) (zf : (EdgeProblem.sorted F B).ZeroFree)
    (sp : (EdgeProblem.sorted F B).Specialized) (pass : (EdgeProblem.sorted F B).M1Pass)
    (k : ℕ) (hk : LiftPower (EdgeProblem.sorted F B).entry k) :
    ∃ T : EdgeProblem, Denotes (liftCode (c, m) k) T ∧ T.Lifted ∧ Transfers (.sorted F B) T := by
  obtain ⟨⟨hord, hrows, hcols, L, hL, hent⟩, hmod⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = l at hrows
  change r' = r at hcols
  change o = false at hord
  subst hrows hcols hord
  let I : SortedLift.Input l' r' := ⟨F, B, inh.1, inh.2, zf, sp, pass.2⟩
  have hL' : List.Forall₂ Describes vs L := hL
  have hT : M1.Table (false, (l', r'), vs, es) L I.rows.A := fun x y => hent x y
  have hM : M1.Moduli (false, (l', r'), vs, es) m I.rows.A := fun x y => hmod x y
  have hz : ∀ x y, I.rows.A x y ≠ 0 := fun x y => zf x y
  have hTt : M1.Table (transC (false, (l', r'), vs, es)) L I.cols.A := table_transC hT
  have hMt : M1.Moduli (transC (false, (l', r'), vs, es)) (transM m l' r') I.cols.A :=
    moduli_transC hM
  have hzt : ∀ y x, I.cols.A y x ≠ 0 := fun y x => hz x y
  have hmR : ∀ x y, I.rows.ρ x y = LiftRat.qPair (modAt m x y) := fun x y =>
    rho_of_norm (I.rows.norm_A x y) (hM x y).2.2
  have hmC : ∀ y x, I.cols.ρ y x = LiftRat.qPair (modAt (transM m l' r') y x) := fun y x =>
    rho_of_norm (I.cols.norm_A y x) (hMt y x).2.2
  obtain ⟨hlift, htr, hblock⟩ := sortedLift_atPower I k hk pass.1
  -- the copies
  have hcolsL : colsL (false, (l', r'), vs, es) m k = LiftRat.copyList (transM m l' r') r' l' k := rfl
  have hrowsL : rowsL (false, (l', r'), vs, es) m k = LiftRat.copyList m l' r' k := rfl
  have hrowsLt : ∀ x ∈ rowsL (false, (l', r'), vs, es) m k, x < l' := fun x hx => by
    rw [hrowsL] at hx; exact mem_copyList_lt _ _ _ _ hx
  have hcolsLt : ∀ y ∈ colsL (false, (l', r'), vs, es) m k, y < r' := fun y hy => by
    rw [hcolsL] at hy; exact mem_copyList_lt _ _ _ _ hy
  obtain ⟨π, hπ⟩ := relabel_of_counts (n := l') (rowsL (false, (l', r'), vs, es) m k) hrowsLt
    (I.rows.E k (I.copiesL k)) (fun x => I.rows.νAt k (I.rows.levIdx x))
    (fun x => by rw [hrowsL, count_copyList _ _ _ _ _ x.isLt]; exact nu_eq I.rows m hmR k x)
    (fun x => by
      have h := I.rows.card_copies k (I.copiesL k) (· = x)
      rw [Finset.sum_eq_single x] at h
      · simp only [ite_true] at h
        convert h
      · intro b _ hb; simp [hb]
      · simp)
  obtain ⟨π', hπ'⟩ := relabel_of_counts (n := r') (colsL (false, (l', r'), vs, es) m k) hcolsLt
    (I.cols.E k (I.copiesR k)) (fun y => I.cols.νAt k (I.cols.levIdx y))
    (fun y => by rw [hcolsL, count_copyList _ _ _ _ _ y.isLt]; exact nu_eq I.cols _ hmC k y)
    (fun y => by
      have h := I.cols.card_copies k (I.copiesR k) (· = y)
      rw [Finset.sum_eq_single y] at h
      · simp only [ite_true] at h
        convert h
      · intro b _ hb; simp [hb]
      · simp)
  refine ⟨.sorted F fun i j => (I.liftPres k 0).block (π i) (π' j), ?_, ?_,
    htr.trans (sorted_relabel_transfers F _ π π')⟩
  · -- the code denotes the renumbered lift
    refine ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩
    have hi : (i : ℕ) < (rowsL (false, (l', r'), vs, es) m k).length := i.isLt
    have hj : (j : ℕ) < (colsL (false, (l', r'), vs, es) m k).length := j.isLt
    rw [liftCode_entry ((false, (l', r'), vs, es), m) k hi hj]
    let x : Fin l' := ⟨_, hrowsLt _ (List.getElem_mem hi)⟩
    let y : Fin r' := ⟨_, hcolsLt _ (List.getElem_mem hj)⟩
    have hwC : wC (false, (l', r'), vs, es) m y = wN (transC (false, (l', r'), vs, es)) (transM m l' r') y := rfl
    change NumC.Good _ (NumC.mul (NumC.mul (SheetCode.entry (false, (l', r'), vs, es) x y)
      (wN (false, (l', r'), vs, es) m x)) (wC (false, (l', r'), vs, es) m y)) ∧ _ = NumC.val _
        (NumC.mul (NumC.mul (SheetCode.entry (false, (l', r'), vs, es) x y)
          (wN (false, (l', r'), vs, es) m x)) (wC (false, (l', r'), vs, es) m y))
    rw [hwC]
    -- the reference rows
    obtain ⟨hx1, hxp, hxl⟩ := refRow_prop (c := (false, (l', r'), vs, es)) hL' hT hM hz inh.2
      inh.1 x (by
      obtain ⟨x', hp, hl⟩ := I.rows.exists_level_in_class ⟨0, inh.1⟩ x
      have e : rowLevel I.rows.A x' = rowLevel I.rows.A x := by
        rw [I.rows.rowLevel_eq, I.rows.rowLevel_eq, hl]
      exact ⟨x', hp, e⟩)
    obtain ⟨hy1, hyp, hyl⟩ := refRow_prop (c := transC (false, (l', r'), vs, es)) hL' hTt hMt
      hzt inh.1 inh.2 y (by
        obtain ⟨y', hp, hl⟩ := I.cols.exists_level_in_class ⟨0, inh.2⟩ y
        have e : rowLevel I.cols.A y' = rowLevel I.cols.A y := by
          rw [I.cols.rowLevel_eq, I.cols.rowLevel_eq, hl]
        exact ⟨y', hp, e⟩)
    have bx : I.rows.base x = LiftRat.qPair (modAt m (refRow (false, (l', r'), vs, es) m x) 0) /
        LiftRat.qPair (modAt m 0 0) := by
      have hxl' : rowLevel I.rows.A ⟨_, hx1⟩ = rowLevel I.rows.A x := hxl
      rw [I.rows.rowLevel_eq, I.rows.rowLevel_eq] at hxl'
      rw [base_eq I.rows x ⟨_, hx1⟩ hxp (by exact_mod_cast hxl')]
      rw [hmR, hmR]; rfl
    have byy : I.cols.base y = LiftRat.qPair (modAt (transM m l' r')
        (refRow (transC (false, (l', r'), vs, es)) (transM m l' r') y) 0) /
        LiftRat.qPair (modAt (transM m l' r') 0 0) := by
      have hyl' : rowLevel I.cols.A ⟨_, hy1⟩ = rowLevel I.cols.A y := hyl
      rw [I.cols.rowLevel_eq, I.cols.rowLevel_eq] at hyl'
      rw [base_eq I.cols y ⟨_, hy1⟩ hyp (by exact_mod_cast hyl')]
      rw [hmC, hmC]; rfl
    obtain ⟨gx, vx⟩ := val_wN (envOf L) (false, (l', r'), vs, es) m x (hM ⟨0, inh.1⟩ ⟨0, inh.2⟩).2.1
      (hM ⟨_, hx1⟩ ⟨0, inh.2⟩).1
    obtain ⟨gy, vy⟩ := val_wN (envOf L) (transC (false, (l', r'), vs, es)) (transM m l' r') y
      (hMt ⟨0, inh.2⟩ ⟨0, inh.1⟩).2.1 (hMt ⟨_, hy1⟩ ⟨0, inh.1⟩).1
    refine ⟨NumC.good_mul _ (NumC.good_mul _ (hT x y).1 gx) gy, ?_⟩
    rw [NumC.val_mul, NumC.val_mul, vx, vy, ← (hT x y).2, ← bx, ← byy]
    change I.F.complexEmbedding ((I.liftPres k 0).block (π i) (π' j)) = _
    rw [hblock, copyTable]
    erw [hπ i, hπ' j]
    rfl
  · -- the renumbered lift is lifted
    have := liftedTable_relabel _ π.symm π'.symm hlift
    change LiftedTable (fun i j => F.complexEmbedding ((I.liftPres k 0).block (π i) (π' j)))
    convert this using 1
    funext i j
    simp only [relabelTable, Equiv.symm_symm]
    rfl

/-- **The lift step in ordinary mode.** -/
theorem ordinary_step {q : ℕ} (P : Presentation q)
    (c : SheetCode) (m : List (List (ℕ × ℕ))) (hD : DenotesM (c, m) (.ordinary P))
    (inh : (EdgeProblem.ordinary P).Inhabited) (zf : (EdgeProblem.ordinary P).ZeroFree)
    (sp : (EdgeProblem.ordinary P).Specialized) (pass : (EdgeProblem.ordinary P).M1Pass)
    (k : ℕ) (hk : LiftPower (EdgeProblem.ordinary P).entry k) :
    ∃ T : EdgeProblem, Denotes (liftCode (c, m) k) T ∧ T.Lifted ∧ Transfers (.ordinary P) T := by
  obtain ⟨⟨hord, hrows, hcols, L, hL, hent⟩, hmod⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = q at hrows
  change r' = q at hcols
  change o = true at hord
  subst hrows hcols hord
  let I : OrdinaryLift.Input r' := ⟨P, inh.1, zf, sp, pass.2, k, hk⟩
  have hL' : List.Forall₂ Describes vs L := hL
  have hT : M1.Table (true, (r', r'), vs, es) L I.A := fun x y => hent x y
  have hM : M1.Moduli (true, (r', r'), vs, es) m I.A := fun x y => hmod x y
  have hz : ∀ x y, I.A x y ≠ 0 := fun x y => zf x y
  have hmR : ∀ x y, I.ρ x y = LiftRat.qPair (modAt m x y) := fun x y =>
    rho_of_norm (I.norm_A x y) (hM x y).2.2
  have hrowsL : rowsL (true, (r', r'), vs, es) m k = LiftRat.copyList m r' r' k := rfl
  have hcolsL : colsL (true, (r', r'), vs, es) m k = rowsL (true, (r', r'), vs, es) m k := rfl
  have hrowsLt : ∀ x ∈ rowsL (true, (r', r'), vs, es) m k, x < r' := fun x hx => by
    rw [hrowsL] at hx; exact mem_copyList_lt _ _ _ _ hx
  obtain ⟨π, hπ⟩ := relabel_of_counts (n := r') (rowsL (true, (r', r'), vs, es) m k) hrowsLt
    I.E (fun x => I.ν (I.levIdx x))
    (fun x => by rw [hrowsL, count_copyList _ _ _ _ _ x.isLt]; exact ord_nu_eq I m hmR x)
    (fun x => by
      have h := I.card_copies (· = x)
      rw [Finset.sum_eq_single x] at h
      · simp only [ite_true] at h
        convert h
      · intro b _ hb; simp [hb]
      · simp)
  have htr : Transfers (.ordinary P) (.ordinary I.lift) := ⟨I.fp_of_lift, ordinaryLiftReverse I⟩
  refine ⟨_, ?_, ?_, htr.trans (ordinary_relabel_transfers I.lift π)⟩
  · refine ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩
    have hi : (i : ℕ) < (rowsL (true, (r', r'), vs, es) m k).length := i.isLt
    have hj : (j : ℕ) < (colsL (true, (r', r'), vs, es) m k).length := j.isLt
    rw [liftCode_entry ((true, (r', r'), vs, es), m) k hi hj]
    let x : Fin r' := ⟨_, hrowsLt _ (List.getElem_mem hi)⟩
    let y : Fin r' := ⟨_, hrowsLt _ (List.getElem_mem (show (j : ℕ) < (rowsL (true, (r', r'), vs, es) m k).length from hj))⟩
    change NumC.Good _ (NumC.mul (NumC.mul (SheetCode.entry (true, (r', r'), vs, es) x y)
      (wN (true, (r', r'), vs, es) m x)) (wN (true, (r', r'), vs, es) m y)) ∧ _ = NumC.val _
        (NumC.mul (NumC.mul (SheetCode.entry (true, (r', r'), vs, es) x y)
          (wN (true, (r', r'), vs, es) m x)) (wN (true, (r', r'), vs, es) m y))
    have href : ∀ z : Fin r', ∃ h : refRow (true, (r', r'), vs, es) m z < r',
        RowsProportional I.A ⟨_, h⟩ I.y0 ∧ rowLevel I.A ⟨_, h⟩ = rowLevel I.A z := fun z =>
      refRow_prop (c := (true, (r', r'), vs, es)) hL' hT hM hz inh.2 inh.1 z (by
        obtain ⟨x', hc, hl⟩ := I.exists_level_in_class I.y0 z
        have e : rowLevel I.A x' = rowLevel I.A z := by rw [I.rowLevel_eq, I.rowLevel_eq, hl]
        exact ⟨x', (I.rowsProportional_iff_class _ _).2 hc, e⟩)
    have bz : ∀ z : Fin r', I.base z = LiftRat.qPair (modAt m (refRow (true, (r', r'), vs, es) m z) 0) /
        LiftRat.qPair (modAt m 0 0) := fun z => by
      obtain ⟨h1, hp, hl⟩ := href z
      have hq : rowLevel I.A ⟨_, h1⟩ = rowLevel I.A z := hl
      rw [I.rowLevel_eq, I.rowLevel_eq] at hq
      rw [ord_base_eq I z ⟨_, h1⟩ hp (by exact_mod_cast hq), hmR, hmR]; rfl
    have gw : ∀ z : Fin r', NumC.Good (envOf L) (wN (true, (r', r'), vs, es) m z) ∧
        NumC.val (envOf L) (wN (true, (r', r'), vs, es) m z) = I.w z := fun z => by
      obtain ⟨h1, -, -⟩ := href z
      obtain ⟨g, v⟩ := val_wN (envOf L) (true, (r', r'), vs, es) m z (hM ⟨0, inh.1⟩ ⟨0, inh.1⟩).2.1
        (hM ⟨_, h1⟩ ⟨0, inh.1⟩).1
      exact ⟨g, by rw [v, ← bz]; rfl⟩
    refine ⟨NumC.good_mul _ (NumC.good_mul _ (hT x y).1 (gw x).1) (gw y).1, ?_⟩
    rw [NumC.val_mul, NumC.val_mul, (gw x).2, (gw y).2, ← (hT x y).2]
    have e := congrFun (congrFun I.lift_entry (π i)) (π j)
    refine Eq.trans e ?_
    rw [copyTable]
    erw [hπ i, hπ j]
    rfl
  · have := liftedTable_relabel _ π.symm π.symm (I.lifted pass.1)
    change LiftedTable (fun i j => I.lift.field.complexEmbedding (I.lift.interaction.table (π i) (π j)))
    convert this using 1
    funext i j
    simp only [relabelTable, Equiv.symm_symm]
    rfl

end Lift

end SymPlGH.Decision.Run
