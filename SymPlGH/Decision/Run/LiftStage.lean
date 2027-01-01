module

public import SymPlGH.Decision.Run.LiftProg
public import SymPlGH.Decision.Run.LiftSteps
public import SymPlGH.Decision.Run.Stage
public import SymPlGH.Algorithm.TotalSearch
public import SymPlGH.Structure.Lift.PowerExists

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lift stage

Section 40, Stage 2: on a specialized code
with moduli the stage decides the class tests (`m1B`, equivalent to `M1Pass`
by `m1B_iff`) and rejects when they fail (hardness by `hard_of_not_m1Pass`);
otherwise it searches the power `k` (the first `k` found by the total search
of `selectWitness`, with `LiftPower` at every code denoting the edge,
`liftPower_of_kOK`), and returns the code of the lift (`Lift.liftCode`), which
denotes a lifted edge with transfers both ways (`sorted_step`,
`ordinary_step`).
-/

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Structure SymPlGH.Assembly SymPlGH.GHStatement
  SymPlGH.Algorithm SymPlGH.Decision.Arithmetic

namespace Lift

/-! ### The tests -/

/-- The class tests on both shores. -/
def m1B (d : SheetCode × List (List (ℕ × ℕ))) : Bool :=
  decide (M1.countN d.1 = M1.countN (transC d.1)) && !M1.depB d.1 && M1.profB d.1 d.2 &&
    M1.profB (transC d.1) (transM d.2 d.1.rows d.1.cols)

/-- Positive moduli. -/
def posB (d : SheetCode × List (List (ℕ × ℕ))) : Bool :=
  (List.range d.1.rows).all fun x => (List.range d.1.cols).all fun y =>
    decide (0 < (modAt d.2 x y).1) && decide (0 < (modAt d.2 x y).2)

/-- The guard of the search of the power. -/
def guard (d : SheetCode × List (List (ℕ × ℕ))) : Bool :=
  Spec.adm d.1 && Spec.adm (transC d.1) && posB d && decide (0 < d.1.rows) && decide (0 < d.1.cols)

/-- The power test on both shores. -/
def kOK (d : SheetCode × List (List (ℕ × ℕ))) (k : ℕ) : Bool :=
  decide (0 < k) && M1.powB d.1 d.2 k && M1.powB (transC d.1) (transM d.2 d.1.rows d.1.cols) k

/-! ### Admissible codes -/

/-- A code whose entries at the described numbers are defined and nonzero is admissible. -/
theorem adm_of_table {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
    (h : ∀ (x : Fin c.rows) (y : Fin c.cols),
      NumC.Good (envOf L) (c.entry x y) ∧ NumC.val (envOf L) (c.entry x y) ≠ 0) :
    Spec.adm c = true := by
  rw [Spec.adm_iff]
  refine ⟨L, hL, fun i hi => ?_⟩
  have hc : 0 < c.cols := by
    rcases Nat.eq_zero_or_pos c.cols with h0 | h0
    · rw [SheetCode.size, h0, mul_zero] at hi; omega
    · exact h0
  have hx : i / c.cols < c.rows := by
    rw [Nat.div_lt_iff_lt_mul hc]; exact hi
  exact h ⟨i / c.cols, hx⟩ ⟨i % c.cols, Nat.mod_lt _ hc⟩

/-- An admissible code has described numbers at which its entries are defined and nonzero. -/
theorem entries_of_adm {c : SheetCode} (h : Spec.adm c = true) :
    ∃ L : List ℝ, List.Forall₂ Describes c.vars L ∧ ∀ (x : Fin c.rows) (y : Fin c.cols),
      NumC.Good (envOf L) (c.entry x y) ∧ NumC.val (envOf L) (c.entry x y) ≠ 0 := by
  obtain ⟨L, hL, hg⟩ := (Spec.adm_iff c).1 h
  refine ⟨L, hL, fun x y => ?_⟩
  have hc : 0 < c.cols := Fin.pos y
  have hi : (x : ℕ) * c.cols + y < c.size := by
    rw [SheetCode.size]
    calc (x : ℕ) * c.cols + y < x * c.cols + c.cols := by omega
      _ = (x + 1) * c.cols := by ring
      _ ≤ c.rows * c.cols := Nat.mul_le_mul_right _ x.isLt
  have := hg _ hi
  have e : c.z ((x : ℕ) * c.cols + y) = c.entry x y := by
    rw [SheetCode.z, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hc,
      Nat.div_eq_of_lt y.isLt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
  rw [e] at this
  exact this

/-! ### The power exists on admissible codes -/

/-- Every guarded datum has a passing power. -/
theorem exists_kOK (d : SheetCode × List (List (ℕ × ℕ))) (hg : guard d = true) :
    ∃ k, kOK d k = true := by
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hr⟩, hc⟩ := hg
  obtain ⟨L, hL, hgood⟩ := entries_of_adm h1
  obtain ⟨L', hL', hgood'⟩ := entries_of_adm h2
  have hpos : ∀ (x : Fin d.1.rows) (y : Fin d.1.cols), 0 < (modAt d.2 x y).1 ∧ 0 < (modAt d.2 x y).2 := by
    intro x y
    simp only [posB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3 x x.isLt y y.isLt
  have hposT : ∀ (y : Fin (transC d.1).rows) (x : Fin (transC d.1).cols),
      0 < (modAt (transM d.2 d.1.rows d.1.cols) y x).1 ∧
        0 < (modAt (transM d.2 d.1.rows d.1.cols) y x).2 := fun y x => by
    rw [modAt_transM d.2 (show (x : ℕ) < d.1.rows from x.isLt) (show (y : ℕ) < d.1.cols from y.isLt)]
    exact hpos x y
  have e1 := M1.eventually_powB (m := d.2) hL hgood hpos hc
  have e2 := M1.eventually_powB (c := transC d.1) (m := transM d.2 d.1.rows d.1.cols) hL' hgood' hposT hr
  obtain ⟨k, hk⟩ := ((e1.and e2).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨k, ?_⟩
  simp only [kOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, hk.1.1⟩, hk.1.2⟩

/-! ### Semantics on a code of a specialized edge -/

section Sem

variable {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
  {A : Fin c.rows → Fin c.cols → ℂ}
  (hL : List.Forall₂ Describes c.vars L) (hT : M1.Table c L A) (hM : M1.Moduli c m A)
  (hz : ∀ x y, A x y ≠ 0) (hr : 0 < c.rows) (hc : 0 < c.cols)
  (hsp : ∀ x y, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ A x y = φ * q)

include hL hT hM hz hr hc hsp in
/-- **The class tests decided.** -/
theorem m1B_iff : m1B (c, m) = true ↔ M1Pass A := by
  have hTt := table_transC hT
  have hMt := moduli_transC hM
  have hzt : ∀ y x, transposeTable A y x ≠ 0 := fun y x => hz x y
  have hspt : ∀ y x, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ transposeTable A y x = φ * q :=
    fun y x => hsp x y
  simp only [m1B, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [M1.countN_eq hL hT hz hc, M1.countN_eq (c := transC c) hL hTt hzt hr,
    M1.depB_false_iff hL hT hz hc, M1.profB_iff hL hT hM hz hc hsp,
    M1.profB_iff (c := transC c) hL hTt hMt hzt hr hspt]
  unfold M1Pass RankTest
  (first | (clear * -; tauto) | tauto)

include hL hT hM hz hr hc hsp in
/-- **The power test gives `LiftPower`.** -/
theorem liftPower_of_kOK (k : ℕ) (hk : kOK (c, m) k = true) : LiftPower A k := by
  have hTt := table_transC hT
  have hMt := moduli_transC hM
  have hzt : ∀ y x, transposeTable A y x ≠ 0 := fun y x => hz x y
  have hspt : ∀ y x, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ transposeTable A y x = φ * q :=
    fun y x => hsp x y
  have hph : ∀ x, rowPhase A x ^ Spec.tExp c = 1 := fun x =>
    M1.pow_tExp hL (by rw [← (M1.phN_spec hL hT hM hz hc x).2]; exact val_mem_genField L _)
      (rowPhase_isOfFinOrder A hc hz hsp x)
  have hphT : ∀ y, rowPhase (transposeTable A) y ^ Spec.tExp (transC c) = 1 := fun y =>
    M1.pow_tExp (c := transC c) hL (by
      have := val_mem_genField L (M1.phN (transC c) (transM m c.rows c.cols) y)
      rw [(M1.phN_spec (c := transC c) hL hTt hMt hzt hr y).2] at this
      exact this)
      (rowPhase_isOfFinOrder _ hr hzt hspt y)
  simp only [kOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hk0, h1⟩, h2⟩ := hk
  exact ⟨hk0, (M1.powB_iff hL hT hM hz hc hph k).1 h1,
    (M1.powB_iff (c := transC c) hL hTt hMt hzt hr hphT k).1 h2⟩

end Sem


/-! ### On codes of edges -/

/-- At a table with moduli, the class test decides the M1 pass, the guard holds and every passing
    power is a lift power. -/
theorem sem_core {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
    {A : Fin c.rows → Fin c.cols → ℂ} (hL : List.Forall₂ Describes c.vars L)
    (hT : M1.Table c L A) (hM : M1.Moduli c m A) (hz : ∀ x y, A x y ≠ 0) (hr : 0 < c.rows)
    (hc : 0 < c.cols)
    (hsp : ∀ x y, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ A x y = φ * q) :
    (m1B (c, m) = true ↔ M1Pass A) ∧ guard (c, m) = true ∧
      ∀ k, kOK (c, m) k = true → LiftPower A k := by
  refine ⟨m1B_iff hL hT hM hz hr hc hsp, ?_, fun k hk => liftPower_of_kOK hL hT hM hz hr hc hsp k hk⟩
  have h1 : Spec.adm c = true := adm_of_table hL fun x y =>
    ⟨(hT x y).1, by rw [← (hT x y).2]; exact hz x y⟩
  have h2 : Spec.adm (transC c) = true := adm_of_table (c := transC c) hL fun y x =>
    ⟨(table_transC hT y x).1, by rw [← (table_transC hT y x).2]; exact hz x y⟩
  have h3 : posB (c, m) = true := by
    simp only [posB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact fun x hx y hy => ⟨(hM ⟨x, hx⟩ ⟨y, hy⟩).1, (hM ⟨x, hx⟩ ⟨y, hy⟩).2.1⟩
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, hr⟩, hc⟩

/-- The semantics of the tests on a code of an edge. -/
theorem sem_of_denotesM (d : SheetCode × List (List (ℕ × ℕ))) (S : EdgeProblem)
    (hD : DenotesM d S) (inh : S.Inhabited) (zf : S.ZeroFree) (sp : S.Specialized) :
    (m1B d = true ↔ S.M1Pass) ∧ guard d = true ∧ ∀ k, kOK d k = true → LiftPower S.entry k := by
  obtain ⟨c, m⟩ := d
  obtain ⟨⟨hord, hrows, hcols, L, hL, hent⟩, hmod⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  cases S with
  | ordinary P =>
    change l' = _ at hrows
    change r' = _ at hcols
    subst hrows hcols
    exact sem_core hL (fun x y => hent x y) (fun x y => hmod x y) zf inh.1 inh.2 sp
  | sorted F B =>
    change l' = _ at hrows
    change r' = _ at hcols
    subst hrows hcols
    exact sem_core hL (fun x y => hent x y) (fun x y => hmod x y) zf inh.1 inh.2 sp

/-! ### Programs for the tests -/

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog
  SymPlGH.Decision.Run.Spec.Prog SymPlGH.Decision.Run.M1.Prog

/-- `m1B`. -/
def m1BP : Expr [.prod sheetT modT] .bool :=
  and (and (and (natEq (fn (σ := sheetT) (τ := .nat) _ countN_computable (fst v0))
        (fn (σ := sheetT) (τ := .nat) _ countN_computable
          (fn (σ := sheetT) (τ := sheetT) _ transC_computable (fst v0))))
      (not (fn (σ := sheetT) (τ := .bool) _ depB_computable (fst v0))))
      (fn (σ := .prod sheetT modT) (τ := .bool) _ profB_computable v0))
    (fn (σ := .prod sheetT modT) (τ := .bool) _ profB_computable
      (.pair (fn (σ := sheetT) (τ := sheetT) _ transC_computable (fst v0))
        (fn (σ := .prod modT (.prod .nat .nat)) (τ := modT) _
          transM_computable (.pair (snd v0) (.pair (rowsE (fst v0)) (colsE (fst v0)))))))

/-- `m1B` is computable as a function of the tuple of its arguments. -/
theorem m1B_computable : Computable fun d : (Ty.prod sheetT modT).denote => m1B d :=
  (computable_closed m1BP rfl).of_eq fun d => by
    simp only [m1BP, m1B, eval_and, eval_natEq, eval_not, eval_fn, eval_fst, eval_snd, eval_v0,
      eval_pair, eval_rowsE, eval_colsE]
    rfl

/-- `posB`. -/
def posBP : Expr [.prod sheetT modT] .bool :=
  all (range (rowsE (fst v0))) (all (range (colsE (fst v1)))
    (and (natLt (.const 0) (fst (modAtE (snd v2) v1 v0)))
      (natLt (.const 0) (snd (modAtE (snd v2) v1 v0)))))

/-- `guard`. -/
def guardP : Expr [.prod sheetT modT] .bool :=
  and (and (and (and (fn (σ := sheetT) (τ := .bool) _ adm_computable (fst v0))
    (fn (σ := sheetT) (τ := .bool) _ adm_computable
      (fn (σ := sheetT) (τ := sheetT) _ transC_computable (fst v0)))) posBP)
    (natLt (.const 0) (rowsE (fst v0)))) (natLt (.const 0) (colsE (fst v0)))

set_option linter.unusedSimpArgs false in
/-- `guard` is computable as a function of the tuple of its arguments. -/
theorem guard_computable : Computable fun d : (Ty.prod sheetT modT).denote => guard d :=
  (computable_closed guardP rfl).of_eq fun d => by
    simp only [guardP, guard, posBP, posB, eval_and, eval_fn, eval_fst, eval_snd, eval_v0,
      eval_v1, eval_v2, eval_all, eval_range, eval_rowsE, eval_colsE, eval_natLt,
      eval_const, eval_modAtE]
    rfl

/-- `kOK`. Input `((c, m), k)`. -/
def kOKP : Expr [.prod (.prod sheetT modT) .nat] .bool :=
  and (and (natLt (.const 0) (snd v0))
      (fn (σ := .prod sheetT (.prod modT .nat)) (τ := .bool) _ powB_computable
        (.pair (fst (fst v0)) (.pair (snd (fst v0)) (snd v0)))))
    (fn (σ := .prod sheetT (.prod modT .nat)) (τ := .bool) _ powB_computable
      (.pair (fn (σ := sheetT) (τ := sheetT) _ transC_computable (fst (fst v0)))
        (.pair (fn (σ := .prod modT (.prod .nat .nat)) (τ := modT) _
        transM_computable (.pair (snd (fst v0)) (.pair (rowsE (fst (fst v0))) (colsE (fst (fst v0))))))
        (snd v0))))

/-- `kOK` is computable as a function of the tuple of its arguments. -/
theorem kOK_computable : Computable fun p : (Ty.prod (.prod sheetT modT) .nat).denote => kOK p.1 p.2 :=
  (computable_closed kOKP rfl).of_eq fun p => by
    simp only [kOKP, kOK, eval_and, eval_natLt, eval_const, eval_snd, eval_fst, eval_v0, eval_fn,
      eval_pair, eval_rowsE, eval_colsE]
    rfl

end Prog

/-! ### The search of the power -/

/-- The relation searched for. -/
def KRel (d : SheetCode × List (List (ℕ × ℕ))) (k : ℕ) : Prop := guard d = true → kOK d k = true

/-- The test `KRel` is a computable predicate. -/
theorem kRel_test : ComputablePred fun p : (SheetCode × List (List (ℕ × ℕ))) × ℕ => KRel p.1 p.2 := by
  classical
  let f : (SheetCode × List (List (ℕ × ℕ))) × ℕ → Bool := fun p => !guard p.1 || kOK p.1 p.2
  have hf : Computable f :=
    Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (Prog.guard_computable.comp Computable.fst))
      Prog.kOK_computable
  have hiff : ∀ p, f p = true ↔ KRel p.1 p.2 := by
    intro p
    simp only [f, KRel, Bool.or_eq_true, Bool.not_eq_true']
    cases guard p.1 <;> simp
  exact ⟨fun p => decidable_of_iff _ (hiff p), hf.of_eq fun p => by
    cases h : f p <;> simp [h, decide]⟩

/-- Every datum has a related power. -/
theorem kRel_complete (d : SheetCode × List (List (ℕ × ℕ))) : ∃ k, KRel d k := by
  by_cases h : guard d = true
  · obtain ⟨k, hk⟩ := exists_kOK d h
    exact ⟨k, fun _ => hk⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- There is a total algorithm choosing a related power. -/
theorem exists_kChoice : ∃ a : TotalAlgorithm (SheetCode × List (List (ℕ × ℕ))) ℕ, ∀ d, KRel d (a.run d) :=
  selectWitness KRel kRel_test kRel_complete

/-- The search of the power. -/
noncomputable def kChoice : TotalAlgorithm (SheetCode × List (List (ℕ × ℕ))) ℕ :=
  Classical.choose exists_kChoice

/-- The chosen power is related to the datum. -/
theorem kChoice_spec (d : SheetCode × List (List (ℕ × ℕ))) : KRel d (kChoice.run d) :=
  Classical.choose_spec exists_kChoice d

/-- The run of the lift stage. -/
noncomputable def runLift (d : SheetCode × List (List (ℕ × ℕ))) : Option SheetCode :=
  bif m1B d then some (liftCode d (kChoice.run d)) else none

/-- The function `runLift` is computable. -/
theorem runLift_computable : Computable runLift := by
  have h1 : Computable fun d : SheetCode × List (List (ℕ × ℕ)) => m1B d := Prog.m1B_computable
  have h2 : Computable fun p : (SheetCode × List (List (ℕ × ℕ))) × ℕ => liftCode p.1 p.2 :=
    Prog.liftCode_computable
  exact (Computable.cond h1 (Computable.option_some.comp
    (h2.comp (Computable.id.pair kChoice.computable))) (Computable.const none)).of_eq fun _ => rfl

end Lift

open Lift in
/-- **The lift stage** (for Theorem 40.1). -/
noncomputable def liftStage (rank : RectangularRank) (profile : ProfileNecessity) :
    Stage (SheetCode × List (List (ℕ × ℕ))) SheetCode DenotesM Denotes
      (fun S => S.Inhabited ∧ S.ZeroFree ∧ S.Specialized) EdgeProblem.Lifted where
  run := runLift
  computable := runLift_computable
  reject d S hD pre h := by
    obtain ⟨hm1, -, -⟩ := sem_of_denotesM d S hD pre.1 pre.2.1 pre.2.2
    refine hard_of_not_m1Pass rank profile S pre.1 pre.2.1 pre.2.2 fun hpass => ?_
    have := hm1.2 hpass
    simp [runLift, this] at h
  step d S hD pre e h := by
    obtain ⟨hm1, hg, hk⟩ := sem_of_denotesM d S hD pre.1 pre.2.1 pre.2.2
    cases hb : m1B d with
    | false => simp [runLift, hb] at h
    | true =>
      simp only [runLift, hb, Bool.cond_true, Option.some.injEq] at h
      subst h
      have hpass := hm1.1 hb
      have hpow := hk _ (kChoice_spec d hg)
      obtain ⟨c, m⟩ := d
      cases S with
      | ordinary P =>
        obtain ⟨T, hT, hl, htr⟩ := ordinary_step P c m hD pre.1 pre.2.1 pre.2.2 hpass _ hpow
        exact ⟨T, hT, hl, htr⟩
      | sorted F B =>
        obtain ⟨T, hT, hl, htr⟩ := sorted_step F B c m hD pre.1 pre.2.1 pre.2.2 hpass _ hpow
        exact ⟨T, hT, hl, htr⟩

end SymPlGH.Decision.Run
