module

public import SymPlGH.Paper.OddMomentBounds.PaperBounds
public import SymPlGH.Decision.Branch.ChoiceProg
public import SymPlGH.Decision.Branch.Of
public import SymPlGH.Decision.Compile.Bal.OrdPal.Prog
public import SymPlGH.Decision.Compile.Bal.OrdinaryBounds

/-!
# The period and the order of the synchronised power, read from a code

For an ordinary code (a nonbipartite twinned Hadamard matrix `D` with entries in a number field), a *choice with
unit diagonal* is an ordinary lift `D x y = s θ_x θ_y H(a(x), a(y))` whose core has `H(a, a) = 1`, and a *period* of
it is an even `ℓ ≥ 2` with `θ_x ^ ℓ = 1` and `H(a, b) ^ ℓ = 1` for all rows and classes (`IsUnitPeriod`).

The period `T` is read from the code without a lift (`powPeriod`). At a lift with unit diagonal,
`D(x, x) / D(0, 0) = (θ_x / θ_0)²` and `D(x, y) / D(0, 0) = (θ_x / θ_0) (θ_y / θ_0) H(a(x), a(y))`, and dividing the
phases by `θ_0` keeps the unit diagonal. So an even `ℓ ≥ 2` is a period of some choice with unit diagonal exactly
when `D(x, y) ^ ℓ = D(0, 0) ^ ℓ` and `D(x, x) ^ (ℓ / 2) = D(0, 0) ^ (ℓ / 2)` for all rows `x, y`
(`periodB_iff_exists_lift`). These are exact equations on the numbers of the code (`periodB`). The test passes
at the even exponent `ℓ_code = 2 lcm(1, …, 2D)` of the field of the code (`periodB_ordL`), and the periods form
the even multiples of one number. So `powPeriod c`, the least even divisor of `ℓ_code` that passes, is the least
period of all choices with unit diagonal (`powPeriod_le`), and some choice with unit diagonal has it as a period
(`exists_lift_powPeriod`).

The synchronised power at the integer `T` colours with tuples of length `|λ| = mixedPrefix T + 1` (four, or six
when `3 ∣ T`). Its order is `powOrder c = m ^ |λ|` for the number `m` of twin classes of the code, at least `2` on
the branch of a nonzero moment at an odd degree (`two_le_powOrder`) and at most the literal size `qOf c` that the
replica at `ℓ_code` uses (`powOrder_le_qOf`). Both numbers are computable from the code (`powPeriod_computable`,
`powOrder_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile.Bal.OrdPal

/-! ### The least period -/

/-- A candidate `l` for the period: even, `l ≥ 2`, a divisor of `ordL c`, and passing the test. -/
def periodCand (c : SheetCode) (l : ℕ) : Bool :=
  decide (1 < l) && decide (l % 2 = 0) && decide (ordL c % l = 0) && periodB c l

/-- **The period `T` of the power**: the least even divisor of `ordL c` that passes the test of a period; at a
denoted ordinary sheet, the least period of a choice with unit diagonal. -/
def powPeriod (c : SheetCode) : ℕ := ((List.range (ordL c + 1)).filter (periodCand c)).headD (ordL c)

/-- **The order `m' = m ^ |λ|` of the synchronised power** at the integer `T = powPeriod c`, with `m` the number of
twin classes of the code and `|λ| = mixedPrefix T + 1`. -/
def powOrder (c : SheetCode) : ℕ := nCls c ^ (mixedPrefix (powPeriod c) + 1)

/-! ### Computability -/

namespace Prog

open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog

/-- `periodCand` as a program. -/
def periodCandP : Expr [.prod sheetT .nat] .bool :=
  and (and (and (natLt (.const 1) (snd v0)) (natEq (natMod (snd v0) (.const 2)) (.const 0)))
      (natEq (natMod (fn (σ := sheetT) (τ := .nat) _ SymPlGH.Decision.Compile.Bal.OrdPal.Prog.ordL_computable
        (fst v0)) (snd v0)) (.const 0)))
    (fn (σ := .prod sheetT .nat) _ periodB_computable v0)

end Prog

open SymPlGH.Algorithm.Language Prog in
theorem periodCand_computable : Computable fun p : SheetCode × ℕ => periodCand p.1 p.2 :=
  (computable_closed periodCandP rfl).of_eq fun p => by
    simp [periodCandP, periodCand]
    rfl

namespace Prog

open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog

/-- `powPeriod` as a program. -/
def powPeriodP : Expr [sheetT] .nat :=
  .listCase
    (filter (range (natAdd (fn (σ := sheetT) (τ := .nat) _
        SymPlGH.Decision.Compile.Bal.OrdPal.Prog.ordL_computable v0) (.const 1)))
      (fn (σ := .prod sheetT .nat) _ periodCand_computable (.pair v1 v0)))
    (fn (σ := sheetT) (τ := .nat) _ SymPlGH.Decision.Compile.Bal.OrdPal.Prog.ordL_computable v0) v0

end Prog

open SymPlGH.Algorithm.Language Prog in
/-- **The period `T` is computable from the code.** -/
theorem powPeriod_computable : Computable powPeriod :=
  (computable_closed powPeriodP rfl).of_eq fun c => by
    rw [powPeriod]
    cases h : (List.range (ordL c + 1)).filter (periodCand c) <;> simp [powPeriodP, h]

/-- **The order of the power is computable from the code.** -/
theorem powOrder_computable : Computable powOrder :=
  (Primrec.nat_pow.to_comp.comp SymPlGH.Decision.Compile.Bal.OrdPal.Prog.nCls_computable
    (Computable.succ.comp (mixedPrefix_primrec.to_comp.comp powPeriod_computable)) :)

/-! ### Unconditional facts -/

theorem one_lt_ordL (c : SheetCode) : 1 < ordL c := by
  have h := ordL_half_pos c
  omega

theorem ordL_mod_two (c : SheetCode) : ordL c % 2 = 0 := by
  rw [ordL_eq c]; omega

/-- The head of a list sorted upwards is at most each of its members. -/
theorem headD_le_of_mem {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {a : ℕ} (ha : a ∈ l) (d : ℕ) : l.headD d ≤ a := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hs ha

theorem headD_mem {l : List ℕ} (hl : l ≠ []) (d : ℕ) : l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact List.mem_cons_self

theorem filter_range_pairwise (c : SheetCode) :
    ((List.range (ordL c + 1)).filter (periodCand c)).Pairwise (· ≤ ·) :=
  (List.pairwise_lt_range.filter _).imp le_of_lt

/-- **The period is a divisor of `ordL c`.** -/
theorem powPeriod_dvd_ordL (c : SheetCode) : powPeriod c ∣ ordL c := by
  by_cases h : (List.range (ordL c + 1)).filter (periodCand c) = []
  · rw [powPeriod, h]; exact dvd_rfl
  · have hm := List.mem_filter.1 (headD_mem h (ordL c))
    simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact Nat.dvd_of_mod_eq_zero hm.2.1.2

/-- The period is at most `ordL c`. -/
theorem powPeriod_le_ordL (c : SheetCode) : powPeriod c ≤ ordL c :=
  Nat.le_of_dvd (by have := one_lt_ordL c; omega) (powPeriod_dvd_ordL c)

/-- The number of members of the list `λ` at the period is at most the number of digits of the replica at
`ordL c`. -/
theorem mixedPrefix_powPeriod_le (c : SheetCode) : mixedPrefix (powPeriod c) ≤ mixedPrefix (ordL c) := by
  rw [mixedPrefix_eq, mixedPrefix_eq]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h1).trans (powPeriod_dvd_ordL c))) h2
  · omega
  · exact le_rfl

/-- **The order of the power is at most the literal size of the replica at `ordL c`.** -/
theorem powOrder_le_qOf (c : SheetCode) : powOrder c ≤ qOf c := by
  unfold powOrder qOf qOfAt ordDegAt
  rcases Nat.eq_zero_or_pos (nCls c) with h | h
  · rw [h, zero_pow (Nat.succ_ne_zero _)]; exact Nat.zero_le _
  · exact Nat.pow_le_pow_right h (Nat.succ_le_succ (mixedPrefix_powPeriod_le c))

theorem powOrder_le_ordQ (c : SheetCode) : powOrder c ≤ SymPlGH.Decision.Compile.Bal.ordQ c :=
  (powOrder_le_qOf c).trans (le_max_right _ _)

/-! ### Periods of choices with unit diagonal -/

section Sheet

open SymPlGH.Assembly SymPlGH.GHStatement

/-- **A period of a choice with unit diagonal**: an ordinary lift whose core has diagonal one, and an even
`l ≥ 2` with `θ_x ^ l = 1` for all rows and `H(a, b) ^ l = 1` for all classes. -/
def IsUnitPeriod {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) (l : ℕ) : Prop :=
  1 < l ∧ l % 2 = 0 ∧ (∀ a, Lf.core a a = 1) ∧ (∀ x, Lf.rowPhase x ^ l = 1) ∧ ∀ a b, Lf.core a b ^ l = 1

variable {q : ℕ} {P : Presentation q} {c : SheetCode}

/-- The entries of a sheet through an ordinary lift, with the phases of the rows on both sides. -/
theorem entry_rows {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) (x y : Fin q) :
    D x y = Lf.scale * Lf.rowPhase x * Lf.rowPhase y * Lf.core (Lf.rowClass x) (Lf.rowClass y) := by
  rw [Lf.entry, ← Lf.phase_eq, ← Lf.class_eq]

/-- **The test of a period on the code** is the pair of equations `D(x, y) ^ l = D(0, 0) ^ l`,
`D(x, x) ^ (l / 2) = D(0, 0) ^ (l / 2)` on the entries of the denoted sheet. -/
theorem periodB_iff (hd : Denotes c (.ordinary P)) (h0 : 0 < q) (l : ℕ) :
    periodB c l = true ↔
      (∀ x y : Fin q, P.field.complexEmbedding (P.interaction.table x y) ^ l =
          P.field.complexEmbedding (P.interaction.table ⟨0, h0⟩ ⟨0, h0⟩) ^ l) ∧
        ∀ x : Fin q, P.field.complexEmbedding (P.interaction.table x x) ^ (l / 2) =
          P.field.complexEmbedding (P.interaction.table ⟨0, h0⟩ ⟨0, h0⟩) ^ (l / 2) := by
  obtain ⟨-, hr, -, L, hL, he⟩ := hd
  change c.rows = q at hr
  change ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
    P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) at he
  let x₀ : Fin q := ⟨0, h0⟩
  have hg : ∀ (x y : Fin q) (k : ℕ), NumC.Good (envOf L) (NumC.npow (c.entry x y) k) :=
    fun x y k => NumC.good_npow _ (he x y).1 k
  rw [periodB, Spec.decideAt_iff hL]
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have := (holds_eqAtoms _ (hg x y l) (hg x₀ x₀ l)).1 fun t ht => h t
        (List.mem_flatMap.2 ⟨x.1, List.mem_range.2 (hr ▸ x.2),
          List.mem_append_right _ (List.mem_flatMap.2 ⟨y.1, List.mem_range.2 (hr ▸ y.2), ht⟩)⟩)
      rw [NumC.val_npow, NumC.val_npow, ← (he x y).2, ← (he x₀ x₀).2] at this
      exact this
    · have := (holds_eqAtoms _ (hg x x (l / 2)) (hg x₀ x₀ (l / 2))).1 fun t ht => h t
        (List.mem_flatMap.2 ⟨x.1, List.mem_range.2 (hr ▸ x.2), List.mem_append_left _ ht⟩)
      rw [NumC.val_npow, NumC.val_npow, ← (he x x).2, ← (he x₀ x₀).2] at this
      exact this
  · rintro ⟨h1, h2⟩ t ht
    simp only [periodAtoms, List.mem_flatMap, List.mem_append, List.mem_range] at ht
    obtain ⟨x, hx, ht | ⟨y, hy, ht⟩⟩ := ht
    · let x' : Fin q := ⟨x, hr ▸ hx⟩
      refine (holds_eqAtoms _ (hg x' x' (l / 2)) (hg x₀ x₀ (l / 2))).2 ?_ t ht
      rw [NumC.val_npow, NumC.val_npow, ← (he x' x').2, ← (he x₀ x₀).2]
      exact h2 x'
    · let x' : Fin q := ⟨x, hr ▸ hx⟩
      let y' : Fin q := ⟨y, hr ▸ hy⟩
      refine (holds_eqAtoms _ (hg x' y' l) (hg x₀ x₀ l)).2 ?_ t ht
      rw [NumC.val_npow, NumC.val_npow, ← (he x' y').2, ← (he x₀ x₀).2]
      exact h1 x' y'

/-! ### From the equations to a choice and back -/

section Lifts

variable {D : Fin q → Fin q → ℂ}

/-- A period of a choice with unit diagonal satisfies the equations of the test, at any row `z`. -/
theorem unitPeriod_eqs (Lf : OrdinaryLift D) {l : ℕ} (h : IsUnitPeriod Lf l) (z : Fin q) :
    (∀ x y, D x y ^ l = D z z ^ l) ∧ ∀ x, D x x ^ (l / 2) = D z z ^ (l / 2) := by
  obtain ⟨-, hl2, hdiag, hph, hcore⟩ := h
  have hk : l = 2 * (l / 2) := by omega
  have hfull : ∀ x y, D x y ^ l = Lf.scale ^ l := fun x y => by
    rw [entry_rows Lf, mul_pow, mul_pow, mul_pow, hph, hph, hcore, mul_one, mul_one, mul_one]
  have hhalf : ∀ x, D x x ^ (l / 2) = Lf.scale ^ (l / 2) := fun x => by
    rw [entry_rows Lf, hdiag, mul_one, mul_assoc, mul_pow, ← sq, ← pow_mul, ← hk, hph, mul_one]
  exact ⟨fun x y => by rw [hfull, hfull], fun x => by rw [hhalf, hhalf]⟩

/-- **The choice of a lift divided by the phase of one row**: the scale `s θ_z²` and the phases `θ_x / θ_z`, with
the same classes and core. -/
noncomputable def rescaleLift (Lf : OrdinaryLift D) (z : Fin q) : OrdinaryLift D where
  toPeriodicLift :=
    { Lf.toPeriodicLift with
      fullPeriod := none
      scale := Lf.scale * Lf.rowPhase z ^ 2
      scale_ne_zero := mul_ne_zero Lf.scale_ne_zero (pow_ne_zero _ (rowPhase_ne Lf.toPeriodicLift z))
      rowPhase := fun x => Lf.rowPhase x / Lf.rowPhase z
      colPhase := fun x => Lf.rowPhase x / Lf.rowPhase z
      rowPhase_torsion := fun x => SymPlGH.Decision.Compile.Bal.OrdPal.Tor.div
        (Lf.rowPhase_torsion x) (Lf.rowPhase_torsion z)
      colPhase_torsion := fun x => SymPlGH.Decision.Compile.Bal.OrdPal.Tor.div
        (Lf.rowPhase_torsion x) (Lf.rowPhase_torsion z)
      entry := fun x y => by
        have hz := rowPhase_ne Lf.toPeriodicLift z
        rw [Lf.entry, ← Lf.phase_eq]
        field_simp }
  class_eq := Lf.class_eq
  phase_eq := rfl
  core_symmetric := Lf.core_symmetric

/-- **The equations of the test give a period of a choice with unit diagonal.** -/
theorem exists_unitPeriod_of_eqs (Lf : OrdinaryLift D) (hdiag : ∀ a, Lf.core a a = 1) {l : ℕ} (hl : 1 < l)
    (hl2 : l % 2 = 0) (z : Fin q) (h1 : ∀ x y, D x y ^ l = D z z ^ l)
    (h2 : ∀ x, D x x ^ (l / 2) = D z z ^ (l / 2)) : ∃ Lf' : OrdinaryLift D, IsUnitPeriod Lf' l := by
  have hk : l = 2 * (l / 2) := by omega
  have hz := rowPhase_ne Lf.toPeriodicLift z
  have hD : ∀ x, D x x = Lf.scale * Lf.rowPhase x ^ 2 := fun x => by
    rw [entry_rows Lf, hdiag]; ring
  have hDz : D z z ≠ 0 := by
    rw [hD]; exact mul_ne_zero Lf.scale_ne_zero (pow_ne_zero _ hz)
  let Lf' := rescaleLift Lf z
  have hph : ∀ x, Lf'.rowPhase x ^ l = 1 := fun x => by
    change (Lf.rowPhase x / Lf.rowPhase z) ^ l = 1
    have hsq : (Lf.rowPhase x / Lf.rowPhase z) ^ 2 = D x x / D z z := by
      have hs := Lf.scale_ne_zero
      rw [hD, hD]; field_simp
    rw [hk, pow_mul, hsq, div_pow, h2 x, div_self (pow_ne_zero _ hDz)]
  have hscale : Lf'.scale = D z z := (hD z).symm
  refine ⟨Lf', hl, hl2, hdiag, hph, fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := exists_row Lf.toPeriodicLift a
  obtain ⟨y, rfl⟩ := exists_row Lf.toPeriodicLift b
  have e := congrArg (· ^ l) (entry_rows Lf' x y)
  simp only [mul_pow, hph x, hph y, mul_one] at e
  rw [h1 x y, hscale] at e
  exact (mul_left_cancel₀ (pow_ne_zero l hDz) (e.symm.trans (mul_one _).symm) :)

/-- The ratio of two entries of a sheet is a root of unity. -/
theorem tor_ratio (Lf : OrdinaryLift D) (x y z : Fin q) :
    SymPlGH.Decision.Compile.Bal.OrdPal.Tor (D x y * (D z z)⁻¹) := by
  have hs := Lf.scale_ne_zero
  have e : D x y * (D z z)⁻¹ = (Lf.rowPhase x * Lf.rowPhase y * Lf.core (Lf.rowClass x) (Lf.rowClass y)) /
      (Lf.rowPhase z * Lf.rowPhase z * Lf.core (Lf.rowClass z) (Lf.rowClass z)) := by
    rw [entry_rows Lf, entry_rows Lf]
    have := rowPhase_ne Lf.toPeriodicLift z
    have := core_ne Lf.toPeriodicLift (Lf.rowClass z) (Lf.rowClass z)
    field_simp
  rw [e]
  exact SymPlGH.Decision.Compile.Bal.OrdPal.Tor.div
    (SymPlGH.Decision.Compile.Bal.OrdPal.Tor.mul
      (SymPlGH.Decision.Compile.Bal.OrdPal.Tor.mul (Lf.rowPhase_torsion x) (Lf.rowPhase_torsion y))
      (Lf.core_torsion _ _))
    (SymPlGH.Decision.Compile.Bal.OrdPal.Tor.mul
      (SymPlGH.Decision.Compile.Bal.OrdPal.Tor.mul (Lf.rowPhase_torsion z) (Lf.rowPhase_torsion z))
      (Lf.core_torsion _ _))

end Lifts

end Sheet

/-- Two equal powers at `m` and at `n` are equal at `gcd m n`. -/
theorem pow_eq_pow_gcd {a b : ℂ} (hb : b ≠ 0) {m n : ℕ} (hm : a ^ m = b ^ m) (hn : a ^ n = b ^ n) :
    a ^ Nat.gcd m n = b ^ Nat.gcd m n := by
  have h1 : (a / b) ^ m = 1 := by rw [div_pow, hm, div_self (pow_ne_zero _ hb)]
  have h2 : (a / b) ^ n = 1 := by rw [div_pow, hn, div_self (pow_ne_zero _ hb)]
  have := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at this

/-! ### The period and the order at a denoted sheet -/

section Code

open SymPlGH.Assembly SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q} {c : SheetCode}

theorem rows_pos_of_sheet (hS : (EdgeProblem.ordinary P).IsSheet) : 0 < q :=
  (exists_row (Evaluation.Parity.sheetLift P hS).toPeriodicLift
    ⟨0, (Evaluation.Parity.sheetLift P hS).order_pos⟩).choose.pos

/-- **The test of a period on the code** holds at an even `l ≥ 2` exactly when `l` is a period of some choice with
unit diagonal of the denoted sheet. -/
theorem periodB_iff_exists_lift (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) {l : ℕ}
    (hl : 1 < l) (hl2 : l % 2 = 0) :
    periodB c l = true ↔
      ∃ Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y), IsUnitPeriod Lf l := by
  have h0 := rows_pos_of_sheet hS
  rw [periodB_iff hd h0]
  constructor
  · rintro ⟨h1, h2⟩
    exact exists_unitPeriod_of_eqs (Evaluation.Parity.sheetLift P hS) (Evaluation.Parity.sheetLift_diag P hS)
      hl hl2 ⟨0, h0⟩ h1 h2
  · rintro ⟨Lf, h⟩
    exact unitPeriod_eqs Lf h ⟨0, h0⟩

/-- **The test passes at `ordL c`**: the ratios of the entries of the sheet are roots of unity of the field of
the code, so their `ordL c / 2`-th powers are one. -/
theorem periodB_ordL (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) :
    periodB c (ordL c) = true := by
  have h0 := rows_pos_of_sheet hS
  let Lf := Evaluation.Parity.sheetLift P hS
  let x₀ : Fin q := ⟨0, h0⟩
  have hd' := hd
  obtain ⟨-, hr, -, L, hL, he⟩ := hd'
  change ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
    P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) at he
  have hne : P.field.complexEmbedding (P.interaction.table x₀ x₀) ≠ 0 := D_ne Lf.toPeriodicLift x₀ x₀
  have half : ∀ x y : Fin q, P.field.complexEmbedding (P.interaction.table x y) ^ (ordL c / 2) =
      P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ (ordL c / 2) := fun x y => by
    have hv : NumC.val (envOf L) (NumC.mul (c.entry x y) (NumC.inv (c.entry x₀ x₀))) =
        P.field.complexEmbedding (P.interaction.table x y) *
          (P.field.complexEmbedding (P.interaction.table x₀ x₀))⁻¹ := by
      rw [NumC.val_mul, NumC.val_inv, ← (he x y).2, ← (he x₀ x₀).2]
    have h := val_pow_half hL _ (hv ▸ tor_ratio Lf x y x₀)
    rw [hv, mul_pow, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hne)] at h
    exact h
  rw [periodB_iff hd h0]
  refine ⟨fun x y => ?_, fun x => half x x⟩
  rw [ordL_eq c, pow_mul', pow_mul', half x y]

/-- **The period is a period**: an even divisor `T ≥ 2` of `ordL c` that passes the test. -/
theorem periodCand_powPeriod (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) :
    periodCand c (powPeriod c) = true := by
  have hmem : ordL c ∈ (List.range (ordL c + 1)).filter (periodCand c) := by
    refine List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨one_lt_ordL c, ordL_mod_two c⟩, Nat.mod_self _⟩, periodB_ordL hd hS⟩
  exact (List.mem_filter.1 (headD_mem (List.ne_nil_of_mem hmem) (ordL c))).2

theorem one_lt_powPeriod (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) :
    1 < powPeriod c := by
  have h := periodCand_powPeriod hd hS
  simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem powPeriod_mod_two (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) :
    powPeriod c % 2 = 0 := by
  have h := periodCand_powPeriod hd hS
  simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- **Some choice with unit diagonal has the period `T = powPeriod c`.** -/
theorem exists_lift_powPeriod (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) :
    ∃ Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
      IsUnitPeriod Lf (powPeriod c) := by
  have h := periodCand_powPeriod hd hS
  simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (periodB_iff_exists_lift hd hS h.1.1.1 h.1.1.2).1 h.2

/-- **`T = powPeriod c` is the least period of a choice with unit diagonal.** -/
theorem powPeriod_le (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) {l : ℕ}
    (h : IsUnitPeriod Lf l) : powPeriod c ≤ l := by
  have h0 := rows_pos_of_sheet hS
  let x₀ : Fin q := ⟨0, h0⟩
  have hne : P.field.complexEmbedding (P.interaction.table x₀ x₀) ≠ 0 :=
    D_ne (Evaluation.Parity.sheetLift P hS).toPeriodicLift x₀ x₀
  obtain ⟨hl, hl2, -⟩ := id h
  have hN := one_lt_ordL c
  have hN2 := ordL_mod_two c
  obtain ⟨a1, a2⟩ := (periodB_iff hd h0 l).1 ((periodB_iff_exists_lift hd hS hl hl2).2 ⟨Lf, h⟩)
  obtain ⟨b1, b2⟩ := (periodB_iff hd h0 (ordL c)).1 (periodB_ordL hd hS)
  set g := Nat.gcd l (ordL c) with hg
  have hg2 : 2 ∣ g := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hl2) (Nat.dvd_of_mod_eq_zero hN2)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hhalf : g / 2 = Nat.gcd (l / 2) (ordL c / 2) := by
    have e : g = Nat.gcd (2 * (l / 2)) (2 * (ordL c / 2)) := by
      rw [hg]; congr 1 <;> omega
    rw [e, Nat.gcd_mul_left]; omega
  have hpass : periodB c g = true := by
    rw [periodB_iff hd h0]
    refine ⟨fun x y => pow_eq_pow_gcd hne (a1 x y) (b1 x y), fun x => ?_⟩
    rw [hhalf]
    exact pow_eq_pow_gcd hne (a2 x) (b2 x)
  have hgN : g ≤ ordL c := Nat.gcd_le_right _ (by omega)
  have hmem : g ∈ (List.range (ordL c + 1)).filter (periodCand c) := by
    refine List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le hgN), ?_⟩
    simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, Nat.mod_eq_zero_of_dvd hg2⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩, hpass⟩
    obtain ⟨k, hk⟩ := hg2
    omega
  exact (headD_le_of_mem (filter_range_pairwise c) hmem (ordL c)).trans (Nat.gcd_le_left _ (by omega))

/-- **The order of the power is `m ^ |λ|`** for the order `m` of any ordinary lift of the denoted sheet. -/
theorem powOrder_eq (hd : Denotes c (.ordinary P))
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) :
    powOrder c = Lf.order ^ (mixedPrefix (powPeriod c) + 1) := by
  obtain ⟨-, hr, hc, L, hL, he⟩ := hd
  rw [powOrder, nCls_eq_order Lf hL hr hc he]

end Code

open SymPlGH.Assembly in
/-- **The order of the power is at least `2`** on the branch of a nonzero moment at an odd degree. -/
theorem two_le_powOrder {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) : 2 ≤ powOrder c := by
  cases S with
  | sorted F B =>
    have h1 : c.ordinary = true := branchOf_mode.1 (Or.inl hb)
    have h2 : c.ordinary = false := hd.1
    rw [h1] at h2; exact absurd h2 (by decide)
  | ordinary P =>
    have h := ((branchOf_ordinary hd hS).2.2.1 hb).1
    rw [powOrder_eq hd (Evaluation.Parity.sheetLift P hS)]
    exact h.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

/-! ### The least period as a period function -/

/-- The least period passes the test of a period, or it is the period `ordL c` of the field of the code. -/
theorem powPeriod_cases (c : SheetCode) : periodCand c (powPeriod c) = true ∨ powPeriod c = ordL c := by
  unfold powPeriod
  by_cases h : (List.range (ordL c + 1)).filter (periodCand c) = []
  · right; rw [h]; rfl
  · left; exact (List.mem_filter.1 (headD_mem h _)).2

/-- **The least period as a period function**: `powPeriod c`, at a denoted ordinary sheet the least period of a
choice with unit diagonal. -/
def _root_.SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn.least : PeriodFn where
  per := powPeriod
  computable := powPeriod_computable
  even c := by
    rcases powPeriod_cases c with h | h
    · simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2
    · rw [h]; exact ordL_mod_two c
  one_lt c := by
    rcases powPeriod_cases c with h | h
    · simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
    · rw [h]; exact one_lt_ordL c
  valid c := by
    rcases powPeriod_cases c with h | h
    · simp only [periodCand, Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inl h.2
    · exact Or.inr h

/-- The period of the palette at the least period is `powPeriod c`. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn.least_per (c : SheetCode) :
    ordLAt PeriodFn.least c = powPeriod c := rfl

/-- The least period passes the test of a period, or it is the period of the procedure. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn.least_cases (c : SheetCode) :
    periodCand c (ordLAt PeriodFn.least c) = true ∨ ordLAt PeriodFn.least c = ordL c :=
  powPeriod_cases c

end SymPlGH.Paper.OddMomentSharp
