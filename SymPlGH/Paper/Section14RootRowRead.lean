module

public import SymPlGH.Paper.Section14DiscRules
public import SymPlGH.Paper.Section14DiscBendRows
public import SymPlGH.Evaluation.Odd.Record.PermittedLoop
public import SymPlGH.Evaluation.Odd.Record.ProbeLines
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftForced

/-!
# The record of a closed expression and its value at the root station (proof of Lemma 14.36)

At the root the disc is the whole closed expression, its front is empty and its station is the base point `c₀`. The
record of the expression (the root reading at the lift `1`) vanishes unless its list at the root is `1`
(`LiftedLetters.cons_of_twRecord_ne_zero`, property NR3 of Section 14.10); when it is `1` the value at the unit is the
multiplication by a central element `z`, and

* the value of the disc at a station `c` is `z_c` times the unit row of the empty port (`stationRow_nil_central`),
  `z_c` the character of `z` at `c`;
* the record is the character of `z` at the base point (`twRecord_eq_twReadAt`).

So the record does not vanish exactly when the list at the root is `1` and the value at the base point does not
vanish (`twRecord_ne_zero_iff_stationRow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-! ## The probe row of a central multiplication on the empty word -/

omit ML in
/-- **A central element multiplies every matrix unit of a block by its character there.** -/
theorem prod_unit_of_central {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin M.blocks) (j k : Fin (M.size c)) :
    R.prod z (M.unit c j k) = M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • M.unit c j k := by
  conv_lhs => rw [M.eq_sum_blockUnit_of_central hz]
  rw [RecordDatum.prod_sum_left]
  simp only [RecordDatum.prod_smul_left, M.blockUnit_prod_unit]
  rw [Finset.sum_eq_single c (fun b _ hb => by rw [ite_eq_right_iff.mpr (fun h => absurd h hb), smul_zero]) (fun h => absurd (Finset.mem_univ c) h),
    ite_eq_left rfl]

/-- The multiplication by an element on the opened empty word. -/
def nilMul (z : R.Reg → L.K) : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K :=
  Matrix.of fun p q => R.leftMul z p.1 q.1

omit ML in
/-- **The multiplication by a central element on a basis vector of the empty word** is its character at the right
block of the index. -/
theorem nilMul_basisVec {z : R.Reg → L.K} (hz : R.IsCentral z) (p : M.BasisIdx []) :
    nilMul z *ᵥ M.basisVec hsize p =
      M.coord z p.2.2.1 ⟨0, M.size_pos _⟩ ⟨0, M.size_pos _⟩ • M.basisVec hsize p := by
  obtain ⟨⟨sw, hsw⟩, b, c, ι, j, k⟩ := p
  have hs : sw = [] := by
    cases sw with
    | nil => rfl
    | cons x w => exact absurd hsw (by simp [SelWord.letters])
  subst hs
  obtain ⟨hbc⟩ := ι
  subst hbc
  funext ⟨s, u⟩
  cases u
  have hv : ∀ t : R.Reg × WordIdx R.letterDim [],
      M.basisVec hsize (⟨⟨[], hsw⟩, b, b, ⟨rfl⟩, j, k⟩ : M.BasisIdx []) t = M.unit b j k t.1 := fun _ => rfl
  have e := congrFun (prod_unit_of_central hz b j k) s
  simp only [Matrix.mulVec, dotProduct, nilMul, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, hv,
    Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [← e]
  simp only [RecordDatum.prod, RecordDatum.leftMul, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The probe row of the multiplication by a central element on the empty word at a station** is its character at
the station times the unit row. -/
theorem mrow_nilMul_central {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin M.blocks) :
    ML.mrow (nilMul z) [] rfl c =
      M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ •
        ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) [] rfl c := by
  funext ⟨u, p⟩ o q
  by_cases hu : u = []
  · subst hu
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ML.mrow_mk, ML.mrow_mk]
    by_cases hq : q.1 = c
    · rw [ite_eq_left hq, ite_eq_left hq]
      by_cases hb : M.leftOf ([] : SelWord R) q.1 = some o.1
      · rw [dite_eq_left hb, dite_eq_left hb]
        unfold MultLines.basisRow
        rw [nilMul_basisVec hz, ML.basisCoef_smul, Matrix.one_mulVec]
        by_cases hp : p = ⟨⟨[], rfl⟩, o.1, q.1, M.lineIdx [] o.1 q.1 hb, o.2, q.2⟩
        · subst hp
          have e : M.coord z q.1 ⟨0, M.size_pos q.1⟩ ⟨0, M.size_pos q.1⟩ =
              M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ := by
            subst hq
            rfl
          exact congrArg (· * _) e
        · rw [ML.basisCoef_basisVec, ite_eq_right hp, mul_zero, mul_zero]
      · rw [dite_eq_right hb, dite_eq_right hb, mul_zero]
    · rw [ite_eq_right hq, ite_eq_right hq, mul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ML.mrow_other _ _ _ _ _ hu,
      ML.mrow_other _ _ _ _ _ hu, mul_zero]

/-- **The unit row of the empty port at a station does not vanish.** -/
theorem mrow_one_nil_ne_zero' (c : Fin M.blocks) :
    ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) [] rfl c ≠ 0 := by
  intro h
  have h1 := mrow_one_self ML ([] : SelWord R) rfl c c rfl ⟨0, hsize c⟩ ⟨0, hsize c⟩
  rw [h] at h1
  exact one_ne_zero h1.symm

/-! ## The value of a closed expression at a station -/

variable {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}

/-- **The value of a closed expression with the list `1` at its root at a station** (Section 14.10, 'The value at a
station', at the root): the character at the station of the value of the expression, times the unit row of the empty
port. -/
theorem stationRow_nil_central (hA : TwistLaws R A act) (ρ : H) (E : Expr S [] [])
    (μ : Expr.Labels R.Perms readers E) (htop : Expr.top E μ = 1) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ E μ [] rfl c =
      M.coord (twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ E μ) c ⟨0, M.size_pos c⟩
          ⟨0, M.size_pos c⟩ •
        ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) [] rfl c := by
  have hz := LoopCaps.isCentral_twValue (T := T) (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ E μ htop
  have hV : T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ * 1) ρ E μ 1 1 =
      nilMul (twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ E μ) := by
    rw [T.typedVal_one hA, LoopCaps.unitL_closed (T := T) (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ E μ]
    ext ⟨s, ⟨⟩⟩ ⟨t, ⟨⟩⟩
    rfl
  unfold stationRow
  rw [hV]
  exact mrow_nilMul_central ML hz c

/-- **The record does not vanish exactly when the list at the root is `1` and the value at the base point does not
vanish** (Lemma 14.34 and Section 14.10, 'The table', at the root): the record vanishes at a list other than `1` at
the root (NR3), and at the list `1` it is the character at the block of the reading of the central value, which is the
factor of the value at the base point by the unit row of the empty port. -/
theorem twRecord_ne_zero_iff_stationRow (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (E : Expr S [] [])
    (μ : Expr.Labels R.Perms readers E) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) E μ ≠ 0 ↔
      Expr.top E μ = 1 ∧ stationRow ML T mat A readers hreaders 1 E μ [] rfl M.readingBlock ≠ 0 := by
  constructor
  · intro h
    have htop := (T.cons_of_twRecord_ne_zero hA hT E μ h).2
    refine ⟨htop, ?_⟩
    rw [stationRow_nil_central ML hA 1 E μ htop, smul_ne_zero_iff]
    rw [T.twRecord_eq_twReadAt M hA E μ htop] at h
    exact ⟨h, mrow_one_nil_ne_zero' ML _⟩
  · rintro ⟨htop, h⟩
    rw [stationRow_nil_central ML hA 1 E μ htop, smul_ne_zero_iff] at h
    rw [T.twRecord_eq_twReadAt M hA E μ htop]
    exact h.1

end SymPlGH.Paper.StepsDiscs
