module

public import SymPlGH.Evaluation.Odd.Phase.PhaseSolveProgram

/-!
# Correctness of the program of (Section 15)

See Section 15.

On the tables of explicit vectors (`tablesOf`) the program `phaseSolveProgram` returns
`∑_α conj(c_α) w_α` under the following hypotheses, all on the compressed corner:

* (transfer) a relation `∑ q_j A_j = 0` gives `∑ q_j (B_j)_{xx} = 0` and `∑ q_j (B_j)_{yy} = 0`
  (each linear relation on the physical list holds also on the checking
  list);
* (densities) some solution of `∑ p_j A_j = P_0` has `∑ p_j (B_j)_{xx} = μ_P (ψ_P)_x conj((ψ_P)_x)`,
  that is `ω(P) = μ_P ψ_P ψ_P^*` read at `(x, x)`, and the same for `Q` at `(y, y)`;
* (Z) when the overlap and the two norms `μ_P`, `μ_Q` are nonzero, `Z = ∑ c_α M_α` is a combination of the
  list with checking entry `μ_P μ_Q (ψ_P)_x conj(ψ_Q^* ψ_P) conj((ψ_Q)_y)`, the entry of `ω(P) ω(Q)`;
* (uniqueness) under the same condition, every solution of the phase system has `t = c` (Step 4,
  `Phase.coefficients_eq`);
* (zero) when the overlap vanishes, `c = 0` (the functor gives the zero test), and when one
  norm vanishes, `c = 0` (Lemma 15.24: each tree is contracted against its mirror to detect a zero
  norm, and zero is returned in that case).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase.Solve

open SymPlGH SymPlGH.Statement SymPlGH.Statement.FieldSolve SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K)
variable {J E a' : ℕ} (A : Fin J → Fin E → P.K) (M : Fin (a' + 1) → Fin E → P.K)
  (P0 Q0 : Fin E → P.K) (Bxx Byy Bxy : Fin J → P.K) (ψP ψQ ov : P.K)

/-- The tables of explicit vectors. -/
def tablesOf : Tables P.K :=
  ((List.ofFn fun e => List.ofFn fun j => A j e, List.ofFn fun e => List.ofFn fun β => M β e),
    ((List.ofFn P0, List.ofFn Q0), ((List.ofFn Bxx, (List.ofFn Byy, List.ofFn Bxy)), (ψP, (ψQ, ov)))))

/-! ## The density systems -/

/-- The matrix of `∑_j A_j p_j = R_0`, `∑_j B_j p_j - w = 0`. -/
def densityMatrix (B : Fin J → P.K) : Matrix (Fin (E + 1)) (Fin (J + 1)) P.K :=
  fun r c => Fin.lastCases (Fin.lastCases (-1) B c) (fun e => Fin.lastCases 0 (fun j => A j e) c) r

/-- Its right-hand side. -/
def densityRhs (R0 : Fin E → P.K) : Fin (E + 1) → P.K := Fin.lastCases 0 R0

/-- A list of `n + 1` values is the list of the first `n` followed by the last. -/
theorem ofFn_succ_append {α : Type} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i => f i.castSucc) ++ [f (Fin.last n)] := by
  rw [List.ofFn_succ', List.concat_eq_append]

/-- The density system program on the tables returns the density matrix and right-hand side. -/
theorem densitySystem_tables (rhs bs : Program (Tables P.K) (List P.K) (tablesBits P)
      (listBitEncoding P.bitEncoding))
    (R0' : Fin E → P.K) (B' : Fin J → P.K)
    (hrhs : rhs.run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) = List.ofFn R0')
    (hbs : bs.run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) = List.ofFn B') :
    (densitySystem P rhs bs).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) =
      ((List.ofFn fun r => List.ofFn (densityMatrix P A B' r), List.ofFn (densityRhs P R0')),
        List.replicate (J + 1) ()) := by
  rw [densitySystem_run, hrhs, hbs]
  simp only [rowsAProgram, Program.comp_run, projectFirst_run, tablesOf]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [ofFn_succ_append (fun r => List.ofFn (densityMatrix P A B' r))]
    simp only [List.map_ofFn, Function.comp_def]
    congr 1
    · refine congrArg List.ofFn (funext fun e => ?_)
      rw [ofFn_succ_append]
      simp [densityMatrix]
    · rw [ofFn_succ_append]
      simp [densityMatrix]
  · rw [ofFn_succ_append (densityRhs P R0')]
    simp [densityRhs, Fin.lastCases_castSucc, Fin.lastCases_last]
  · simp [List.map_ofFn, Function.comp_def, List.ofFn_const, List.replicate_succ']

/-- A vector solves the density system exactly when it solves the linear conditions and its last
    entry is the `B`-combination. -/
theorem densityMatrix_mulVec (B : Fin J → P.K) (x : Fin (J + 1) → P.K) (R0 : Fin E → P.K) :
    (densityMatrix P A B).mulVec x = densityRhs P R0 ↔
      (∀ e, ∑ j, A j e * x j.castSucc = R0 e) ∧ x (Fin.last J) = ∑ j, B j * x j.castSucc := by
  constructor
  · intro h
    refine ⟨fun e => ?_, ?_⟩
    · have := congrFun h e.castSucc
      simpa [Matrix.mulVec, dotProduct, densityMatrix, densityRhs, Fin.sum_univ_castSucc] using this
    · have := congrFun h (Fin.last E)
      simp [Matrix.mulVec, dotProduct, densityMatrix, densityRhs, Fin.sum_univ_castSucc] at this
      linear_combination -this
  · rintro ⟨h1, h2⟩
    funext r
    refine Fin.lastCases ?_ (fun e => ?_) r
    · simp [Matrix.mulVec, dotProduct, densityMatrix, densityRhs, Fin.sum_univ_castSucc, h2]
    · simpa [Matrix.mulVec, dotProduct, densityMatrix, densityRhs, Fin.sum_univ_castSucc] using h1 e

/-- The value read from a density system: `∑ p_j B_j` for any solution, by the transfer. -/
theorem density_read (R0 : Fin E → P.K) (B : Fin J → P.K)
    (htransfer : ∀ q : Fin J → P.K, (∀ e, ∑ j, A j e * q j = 0) → ∑ j, B j * q j = 0)
    (p0 : Fin J → P.K) (hp0 : ∀ e, ∑ j, A j e * p0 j = R0 e) :
    (fieldLastCoordinateProgram P).run
        ((List.ofFn fun r => List.ofFn (densityMatrix P A B r), List.ofFn (densityRhs P R0)),
          List.replicate (J + 1) ()) = ∑ j, B j * p0 j := by
  have hsol : (densityMatrix P A B).mulVec (Fin.snoc p0 (∑ j, B j * p0 j)) = densityRhs P R0 := by
    rw [densityMatrix_mulVec]
    simp [Fin.snoc_castSucc, Fin.snoc_last, hp0]
  have := fieldLastCoordinateProgram_exact P (densityMatrix P A B) (densityRhs P R0)
    (Fin.snoc p0 (∑ j, B j * p0 j)) hsol (by
      intro y hy
      rw [densityMatrix_mulVec] at hy
      rw [Fin.snoc_last, hy.2]
      have h := htransfer (fun j => y j.castSucc - p0 j) (fun e => by
        simp only [mul_sub, Finset.sum_sub_distrib, hy.1 e, hp0 e, sub_self])
      simp only [mul_sub, Finset.sum_sub_distrib] at h
      exact sub_eq_zero.mp h)
  rw [this, Fin.snoc_last]

/-! ## The system -/

/-- The matrix of the phase system in the unknowns `(z, t ∘ succAbove α, t_α)`. -/
def sixMatrix (α : Fin (a' + 1)) : Matrix (Fin (E + 1)) (Fin (J + a' + 1)) P.K :=
  fun r c => Fin.lastCases
    (Fin.lastCases 0 (Fin.append Bxy (fun _ => (0 : P.K))) c)
    (fun e => Fin.lastCases (-M α e) (Fin.append (fun j => A j e) (fun i => -M (α.succAbove i) e)) c) r

/-- Its right-hand side. -/
def sixRhs (z : P.K) : Fin (E + 1) → P.K := Fin.lastCases z fun _ => 0

/-- Indexed mapping of `ofFn`. -/
theorem mapIdx_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : ℕ → α → β) :
    (List.ofFn f).mapIdx g = List.ofFn fun i => g i.val (f i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- Reading position `k` of a list of values returns the `k`-th value. -/
theorem getElem?_ofFn_getD {α : Type} {n : ℕ} (f : Fin n → α) (k : Fin n) (default : α) :
    (List.ofFn f)[k.val]?.getD default = f k := by
  simp

/-- Appending tuples and reading at an index of the first part returns the first tuple. -/
theorem append_castLE {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) (h : m ≤ m + n)
    (i : Fin m) : Fin.append f g (Fin.castLE h i) = f i :=
  Fin.append_left f g i

/-- The rows of the six-matrix for `e` are the `A` row followed by the negated `M` entries. -/
theorem sixRow_ofFn (α : Fin (a' + 1)) (e : Fin E) :
    List.ofFn (sixMatrix P A M Bxy α e.castSucc) =
      List.ofFn (fun j => A j e) ++ (List.ofFn (fun i => -M (α.succAbove i) e) ++ [-M α e]) := by
  rw [ofFn_succ_append, List.ofFn_add, List.append_assoc]
  simp only [sixMatrix, Fin.lastCases_castSucc, Fin.lastCases_last, append_castLE,
    Fin.append_right]

/-- The last row of the six-matrix is `Bxy` followed by zeros. -/
theorem sixLast_ofFn (α : Fin (a' + 1)) :
    List.ofFn (sixMatrix P A M Bxy α (Fin.last E)) = List.ofFn Bxy ++ List.replicate (a' + 1) 0 := by
  rw [ofFn_succ_append, List.ofFn_add, List.append_assoc]
  simp only [sixMatrix, Fin.lastCases_castSucc, Fin.lastCases_last, append_castLE,
    Fin.append_right, List.ofFn_const, List.replicate_succ']

/-- The six-system program on the tables returns the six-matrix and its right-hand side. -/
theorem sixSystem_tables (α : Fin (a' + 1)) :
    (sixSystem P conj a' α).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) =
      ((List.ofFn fun r => List.ofFn (sixMatrix P A M Bxy α r),
          List.ofFn (sixRhs (E := E) P ((readZProgram P conj).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov)))),
        List.replicate (J + a' + 1) ()) := by
  simp only [sixSystem, Program.fanout_run, Program.comp_run, appendFramedList_run,
    mapFramedList_run, zipFramedListsWithDefault_run, singletonFramedList_run, constant_run,
    constLike_run, rowsAProgram, rowsMProgram, bxyProgram, projectFirst_run, projectSecond_run,
    tablesOf]
  simp only [Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ofFn_succ_append (fun r => List.ofFn (sixMatrix P A M Bxy α r)), mapIdx_ofFn,
      List.map_ofFn]
    congr 1
    · refine congrArg List.ofFn (funext fun e => ?_)
      rw [sixRow_ofFn]
      simp only [sixRowProgram, blockRowProgram, Program.comp_run, Program.fanout_run,
        appendFramedList_run, projectFirst_run, projectSecond_run, negList_run,
        listFixedPrograms_run, List.map_append, List.map_ofFn, Function.comp_def, getConst_run,
        getElem?_ofFn_getD, List.map_cons, List.map_nil]
    · rw [sixLast_ofFn]
  · rw [ofFn_succ_append (sixRhs P _)]
    simp [sixRhs, Fin.lastCases_castSucc, Fin.lastCases_last, List.map_ofFn, Function.comp_def,
      List.ofFn_const]
  · simp only [List.map_ofFn, Function.comp_def, List.ofFn_const]
    rw [← List.replicate_add]
    rfl

/-- The unknowns of the phase system from a vector of the system. -/
def tOf (α : Fin (a' + 1)) (x : Fin (J + a' + 1) → P.K) : Fin (a' + 1) → P.K :=
  Fin.insertNth α (x (Fin.last _)) fun i => x (Fin.natAdd J i).castSucc

/-- A vector solves the six-system exactly when it solves the linear conditions and the `Bxy`
    combination equals `z`. -/
theorem sixMatrix_mulVec (α : Fin (a' + 1)) (x : Fin (J + a' + 1) → P.K) (z : P.K) :
    (sixMatrix P A M Bxy α).mulVec x = sixRhs P z ↔
      (∀ e, ∑ j, A j e * x (Fin.castAdd a' j).castSucc = ∑ β, tOf P α x β * M β e) ∧
        ∑ j, Bxy j * x (Fin.castAdd a' j).castSucc = z := by
  have row : ∀ e, (sixMatrix P A M Bxy α).mulVec x e.castSucc =
      ∑ j, A j e * x (Fin.castAdd a' j).castSucc - ∑ β, tOf P α x β * M β e := by
    intro e
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add, Fin.sum_univ_succAbove (fun β => tOf P α x β * M β e) α]
    simp only [sixMatrix, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.append_left,
      Fin.append_right]
    simp only [tOf, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp only [neg_mul, Finset.sum_neg_distrib]
    have hc : ∀ i : Fin a', x (Fin.natAdd J i).castSucc * M (α.succAbove i) e =
        M (α.succAbove i) e * x (Fin.natAdd J i).castSucc := fun _ => mul_comm _ _
    simp only [hc]
    ring
  have last : (sixMatrix P A M Bxy α).mulVec x (Fin.last E) =
      ∑ j, Bxy j * x (Fin.castAdd a' j).castSucc := by
    simp [Matrix.mulVec, dotProduct, sixMatrix, Fin.sum_univ_castSucc, Fin.sum_univ_add]
  constructor
  · intro h
    refine ⟨fun e => ?_, ?_⟩
    · have := congrFun h e.castSucc
      rw [row] at this
      simpa [sixRhs, sub_eq_zero] using this
    · have := congrFun h (Fin.last E)
      rw [last] at this
      simpa [sixRhs] using this
  · rintro ⟨h1, h2⟩
    funext r
    refine Fin.lastCases ?_ (fun e => ?_) r
    · rw [last, h2]; simp [sixRhs]
    · (first | rw [row, h1 e] | (rw [row]; dsimp only; rw [h1 e])); simp [sixRhs]

/-- The coefficient read from the phase system. -/
theorem six_read (α : Fin (a' + 1)) (c : Fin (a' + 1) → P.K) (z : P.K)
    (z0 : Fin J → P.K) (hz0 : ∀ e, ∑ j, A j e * z0 j = ∑ β, c β * M β e)
    (hz0B : ∑ j, Bxy j * z0 j = z)
    (huniq : ∀ (zz : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      (∀ e, ∑ j, A j e * zz j = ∑ β, t β * M β e) → ∑ j, Bxy j * zz j = z → t = c) :
    (fieldLastCoordinateProgram P).run
        ((List.ofFn fun r => List.ofFn (sixMatrix P A M Bxy α r), List.ofFn (sixRhs (E := E) P z)),
          List.replicate (J + a' + 1) ()) = c α := by
  let x0 : Fin (J + a' + 1) → P.K := Fin.snoc (Fin.append z0 fun i => c (α.succAbove i)) (c α)
  have ht0 : tOf P α x0 = c := by
    funext β
    refine Fin.succAboveCases α ?_ (fun i => ?_) β
    · simp [tOf, x0, Fin.snoc_last]
    · simp only [tOf, x0, Fin.insertNth_apply_succAbove]
      rw [Fin.snoc_castSucc, Fin.append_right]
  have hx0z : ∀ j, x0 (Fin.castAdd a' j).castSucc = z0 j := by
    intro j; simp [x0, Fin.snoc_castSucc, Fin.append_left]
  have hsol : (sixMatrix P A M Bxy α).mulVec x0 = sixRhs P z := by
    rw [sixMatrix_mulVec]
    simp only [hx0z, ht0]
    exact ⟨hz0, hz0B⟩
  have := fieldLastCoordinateProgram_exact P (sixMatrix P A M Bxy α) (sixRhs P z) x0 hsol (by
    intro y hy
    rw [sixMatrix_mulVec] at hy
    have e := huniq _ _ hy.1 hy.2
    have h1 : y (Fin.last _) = tOf P α y α := by simp [tOf]
    rw [h1, e, ← ht0]
    simp [tOf])
  rw [this]
  simp [x0, Fin.snoc_last]

/-! ## The program -/

/-- The program reading `z` returns `μP μQ ψP conj(ov) conj(ψQ)` on the tables. -/
theorem readZ_tables (hψP : ψP ≠ 0) (hψQ : ψQ ≠ 0) (μP μQ : P.K)
    (hsP : (sPProgram P).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) = μP * (ψP * conj ψP))
    (hsQ : (sQProgram P).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) = μQ * (ψQ * conj ψQ)) :
    (readZProgram P conj).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) =
      μP * μQ * ψP * conj ov * conj ψQ := by
  have hc : conj ψP ≠ 0 := (map_ne_zero conj).mpr hψP
  simp only [readZProgram, Program.comp_run, Program.fanout_run, Presentation.divisionProgram_run,
    Presentation.multiplicationProgram_run, conjProgram_run]
  rw [hsP, hsQ]
  change μP * (ψP * conj ψP) * (μQ * (ψQ * conj ψQ)) * conj ov / (conj ψP * ψQ) = _
  field_simp

/-- **Correctness of the program of Step 4.** -/
theorem phaseSolveProgram_exact (w : Fin (a' + 1) → P.K) (c : Fin (a' + 1) → P.K) (μP μQ : P.K)
    (hψP : ψP ≠ 0) (hψQ : ψQ ≠ 0)
    (htransfer : ∀ q : Fin J → P.K, (∀ e, ∑ j, A j e * q j = 0) →
      ∑ j, Bxx j * q j = 0 ∧ ∑ j, Byy j * q j = 0)
    (hP : ∃ p : Fin J → P.K, (∀ e, ∑ j, A j e * p j = P0 e) ∧ ∑ j, Bxx j * p j = μP * (ψP * conj ψP))
    (hQ : ∃ q : Fin J → P.K, (∀ e, ∑ j, A j e * q j = Q0 e) ∧ ∑ j, Byy j * q j = μQ * (ψQ * conj ψQ))
    (hZ : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∃ z : Fin J → P.K, (∀ e, ∑ j, A j e * z j = ∑ β, c β * M β e) ∧
      ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ)
    (hU : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∀ (z : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      (∀ e, ∑ j, A j e * z j = ∑ β, t β * M β e) →
        ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ → t = c)
    (h0 : ov = 0 → c = 0) (hμ0 : μP = 0 ∨ μQ = 0 → c = 0) :
    (phaseSolveProgram P conj a' w).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) =
      ∑ α, conj (c α) * w α := by
  classical
  obtain ⟨p, hp, hpB⟩ := hP
  obtain ⟨q, hq, hqB⟩ := hQ
  have hsP : (sPProgram P).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) = μP * (ψP * conj ψP) := by
    rw [sPProgram, Program.comp_run,
      densitySystem_tables P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov _ _ P0 Bxx
        rfl rfl,
      density_read P A P0 Bxx (fun q h => (htransfer q h).1) p hp, hpB]
  have hsQ : (sQProgram P).run (tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov) = μQ * (ψQ * conj ψQ) := by
    rw [sQProgram, Program.comp_run,
      densitySystem_tables P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov _ _ Q0 Byy
        rfl rfl,
      density_read P A Q0 Byy (fun q h => (htransfer q h).2) q hq, hqB]
  have hZr := readZ_tables P conj A M P0 Q0 Bxx Byy Bxy ψP ψQ ov hψP hψQ μP μQ hsP hsQ
  simp only [phaseSolveProgram, Program.comp_run, Program.fanout_run,
    Presentation.multiplicationProgram_run, Presentation.naturalCastProgram_run,
    sumPrograms_run, List.map_ofFn, Function.comp_def,
    conjProgram_run, constant_run, List.sum_ofFn]
  rw [hZr, Presentation.fieldNonzeroFlagProgram_run]
  by_cases hz : μP * μQ * ψP * conj ov * conj ψQ = 0
  · have hc : c = 0 := by
      have hcq : conj ψQ ≠ 0 := (map_ne_zero conj).mpr hψQ
      rcases mul_eq_zero.mp hz with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · rcases mul_eq_zero.mp h3 with h4 | h4
            · exact hμ0 (Or.inl h4)
            · exact hμ0 (Or.inr h4)
          · exact absurd h3 hψP
        · exact h0 ((map_eq_zero conj).mp h2)
      · exact absurd h1 hcq
    rw [hc]
    simp [hz]
  · simp only [hz, ↓reduceIte, Nat.cast_one, one_mul]
    have hμP : μP ≠ 0 := fun h => hz (by rw [h]; ring)
    have hμQ : μQ ≠ 0 := fun h => hz (by rw [h]; ring)
    have hov : ov ≠ 0 := fun h => hz (by rw [h, map_zero]; ring)
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨z0, hz0, hz0B⟩ := hZ hμP hμQ hov
    rw [tProgram, Program.comp_run, sixSystem_tables, hZr,
      six_read P A M Bxy α c _ z0 hz0 hz0B (hU hμP hμQ hov)]

end SymPlGH.Evaluation.Odd.Phase.Solve
