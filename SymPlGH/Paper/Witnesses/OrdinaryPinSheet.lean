module

public import SymPlGH.Paper.Witnesses.OrdinaryPinFiniteType
public import SymPlGH.Evaluation.Parity.Moments

/-!
# The twin extension of an ordinary sheet

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. For an ordinary lift
`D(x, y) = c β_x β_y H(a x, a y)` the twin extension by the copy phases
`g(x, α) = ∏_{c ≠ a x} ζ_c^{α_c}` is again an ordinary lift (`extLift`): same core, the classes
`a⁻¹(c) × (C → Fin B)`, the phases `β_x g(x, α)`. Its moments at a degree divisible by `B` are
`B^{|C|}` times the old ones (`liftMoment_normalize_extLift`), so a nonzero odd moment survives
(`exists_oddMoment_extLift`) when `B` is prime to the period. Finite type of the library of `D`
with the class indicators gives finite raw type of the extension (`ordinaryFRT_extTable`).

The orders are the primes `pinPrime T c`, beyond `T`; `B` is their product and `ζ_c` is
`exp(2πi / p_c)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Evaluation.Parity SymPlGH.Hardness.Ordinary
open scoped BigOperators

/-! ### Relabelled colours -/

section Reindex

variable {Q Q' K : Type} [Fintype Q] [Fintype Q'] [Field K]

open SymPlGH in
theorem boundaryGraphValue_reindex (e : Q ≃ Q') (M : Matrix Q Q K) {m : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (x : Fin m → Q') :
    boundaryGraphValue G (fun _ => M.reindex e e) (fun _ => 1) x =
      boundaryGraphValue G (fun _ => M) (fun _ => 1) (fun j => e.symm (x j)) := by
  classical
  unfold boundaryGraphValue
  rw [← (Equiv.arrowCongr (Equiv.refl V) e).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_const_one, one_mul, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Finset.prod_congr rfl fun ε _ => ?_
  have h : ∀ w, e.symm (Sum.elim x ((Equiv.arrowCongr (Equiv.refl V) e) f) w) =
      Sum.elim (fun j => e.symm (x j)) f w := by
    intro w; cases w <;> simp [Equiv.arrowCongr_apply]
  rw [h, h]

/-- **Relabelling the colours keeps finite raw type.** -/
theorem ordinaryFRT_reindex (e : Q ≃ Q') (M : Matrix Q Q K) (h : OrdinaryFRT M) :
    OrdinaryFRT (M.reindex e e) := by
  rw [ordinaryFRT_iff_distinct] at h ⊢
  intro m
  let lin : ((Fin m → Q) → K) →ₗ[K] ((Fin m → Q') → K) :=
    { toFun := fun T x => T fun j => e.symm (x j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (finite_projectiveRay_image K lin _ (h m)).subset ?_
  rintro _ ⟨f, ⟨V, E, hV, hE, G, hG, W, hW, rfl⟩, rfl⟩
  have hW' : W = fun _ => M.reindex e e := funext fun ε => hW ε
  subst hW'
  refine ⟨_, ⟨_, ⟨V, E, hV, hE, G, hG, fun _ => M, fun _ => rfl, rfl⟩, rfl⟩, ?_⟩
  congr 1
  funext x
  exact (boundaryGraphValue_reindex e M G x).symm

end Reindex

/-! ### The primes and roots -/

/-- The primes beyond `T`, one for each class. -/
noncomputable def pinPrime (T : ℕ) {n : ℕ} (c : Fin n) : ℕ := Nat.nth Nat.Prime (T + c)

theorem pinPrime_prime (T : ℕ) {n : ℕ} (c : Fin n) : (pinPrime T c).Prime :=
  Nat.prime_nth_prime _

theorem pinPrime_injective (T n : ℕ) : Function.Injective (pinPrime T (n := n)) := by
  intro c c' h
  have := (Nat.nth_injective Nat.infinite_setOfPred_prime) h
  exact Fin.ext (by omega)

theorem pinPrime_coprime {T : ℕ} (hT : 0 < T) {n : ℕ} (c : Fin n) : (pinPrime T c).Coprime T := by
  rw [Nat.Prime.coprime_iff_not_dvd (pinPrime_prime T c)]
  intro hd
  have hle := Nat.le_of_dvd hT hd
  have := Nat.add_two_le_nth_prime (T + c)
  unfold pinPrime at hle
  omega

/-- The product `B` of the primes. -/
noncomputable def pinModulus (T n : ℕ) : ℕ := ∏ c : Fin n, pinPrime T c

theorem pinPrime_dvd (T : ℕ) {n : ℕ} (c : Fin n) : pinPrime T c ∣ pinModulus T n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ c)

theorem pinModulus_pos (T n : ℕ) : 0 < pinModulus T n :=
  Finset.prod_pos fun c _ => (pinPrime_prime T c).pos

theorem pinModulus_coprime {T : ℕ} (hT : 0 < T) (n : ℕ) : (pinModulus T n).Coprime T :=
  Nat.Coprime.prod_left fun c _ => pinPrime_coprime hT c

/-- The primitive root `exp(2πi / p_c)`. -/
noncomputable def pinRoot (T : ℕ) {n : ℕ} (c : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (pinPrime T c : ℂ))

theorem pinRoot_primitive (T : ℕ) {n : ℕ} (c : Fin n) :
    IsPrimitiveRoot (pinRoot T c) (pinPrime T c) :=
  Complex.isPrimitiveRoot_exp _ (pinPrime_prime T c).ne_zero

theorem pinRoot_pow_modulus (T : ℕ) {n : ℕ} (c : Fin n) : pinRoot T c ^ pinModulus T n = 1 :=
  (pinRoot_primitive T c).pow_eq_one_iff_dvd _ |>.mpr (pinPrime_dvd T c)

/-! ### The extended lift -/

section Lift

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)

/-- The period `T` of the normalized phases. -/
noncomputable abbrev pinPeriod : ℕ := (normalizeLift L).period

/-- The modulus `B` of the copies. -/
noncomputable abbrev extB : ℕ := pinModulus (pinPeriod L) L.order

/-- The colours of the extension. -/
abbrev ExtColour := Fin q × (Fin L.order → Fin (extB L))

/-- The copy phases of the extension. -/
noncomputable abbrev extPhase : Fin q → (Fin L.order → Fin (extB L)) → ℂ :=
  copyPhase L.rowClass (pinRoot (pinPeriod L))

/-- The number of colours of the extension. -/
noncomputable abbrev extCount : ℕ := Fintype.card (ExtColour L)

/-- The labelling of the colours of the extension. -/
noncomputable abbrev extEquiv : ExtColour L ≃ Fin (extCount L) := Fintype.equivFin _

/-- The extended matrix on its colours. -/
noncomputable def extMatrix : Matrix (ExtColour L) (ExtColour L) ℂ :=
  twinExtension (Matrix.of D) (extPhase L)

/-- The extended matrix on `Fin q♯`. -/
noncomputable def extTable : Fin (extCount L) → Fin (extCount L) → ℂ :=
  fun i j => extMatrix L ((extEquiv L).symm i) ((extEquiv L).symm j)

theorem extPhase_pow_modulus (x : Fin q) (α : Fin L.order → Fin (extB L)) :
    extPhase L x α ^ extB L = 1 := by
  simp only [extPhase, copyPhase, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun c _ => ?_
  split_ifs
  · exact one_pow _
  · rw [← pow_mul, mul_comm, pow_mul, pinRoot_pow_modulus, one_pow]

theorem extPhase_torsion (x : Fin q) (α : Fin L.order → Fin (extB L)) :
    IsTorsion (extPhase L x α) :=
  ⟨extB L, pinModulus_pos _ _, extPhase_pow_modulus L x α⟩

theorem extClass_card (a : Fin L.order) :
    Fintype.card {i : Fin (extCount L) // L.rowClass ((extEquiv L).symm i).1 = a} =
      L.rowSize * extB L ^ L.order := by
  classical
  have e1 : {i : Fin (extCount L) // L.rowClass ((extEquiv L).symm i).1 = a} ≃
      {p : ExtColour L // L.rowClass p.1 = a} :=
    (extEquiv L).symm.subtypeEquiv fun i => Iff.rfl
  rw [Fintype.card_congr
      (e1.trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => L.rowClass x = a))),
    Fintype.card_prod, L.row_card a, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

variable {D' : Fin (extCount L) → Fin (extCount L) → ℂ} (hD' : ∀ i j, D' i j = extTable L i j)

/-- **The extended lift** of an ordinary lift, for any table `D'` equal to the extended table:
the same scale and core, the classes of the first coordinate and the phases `β_x g(x, α)`. -/
noncomputable def extLift : OrdinaryLift D' where
  order := L.order
  order_pos := L.order_pos
  rowClass i := L.rowClass ((extEquiv L).symm i).1
  colClass i := L.rowClass ((extEquiv L).symm i).1
  rowSize := L.rowSize * extB L ^ L.order
  colSize := L.rowSize * extB L ^ L.order
  rowSize_pos := Nat.mul_pos L.rowSize_pos (pow_pos (pinModulus_pos _ _) _)
  colSize_pos := Nat.mul_pos L.rowSize_pos (pow_pos (pinModulus_pos _ _) _)
  row_card a := extClass_card L a
  col_card a := extClass_card L a
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  rowPhase i := L.rowPhase ((extEquiv L).symm i).1 *
    extPhase L ((extEquiv L).symm i).1 ((extEquiv L).symm i).2
  colPhase i := L.rowPhase ((extEquiv L).symm i).1 *
    extPhase L ((extEquiv L).symm i).1 ((extEquiv L).symm i).2
  core := L.core
  rowPhase_torsion i := IsTorsion.mul (L.rowPhase_torsion _) (extPhase_torsion L _ _)
  colPhase_torsion i := IsTorsion.mul (L.rowPhase_torsion _) (extPhase_torsion L _ _)
  core_torsion := L.core_torsion
  hadamard := L.hadamard
  entry i j := by
    rw [hD']
    simp only [extTable, extMatrix, twinExtension, Matrix.of_apply]
    rw [L.entry, ← L.class_eq, ← L.phase_eq]
    ring
  class_eq := rfl
  phase_eq := rfl
  core_symmetric := L.core_symmetric

/-- **The moments of the extension**: at a degree divisible by `B` they are `B^{|C|}` times the
moments of the normalized lift. -/
theorem liftMoment_normalize_extLift (a : Fin L.order) {n : ℕ} (hn : extB L ∣ n) :
    liftMoment (normalizeLift (extLift L hD')) a n =
      (extB L : ℂ) ^ L.order * liftMoment (normalizeLift L) a n := by
  classical
  unfold liftMoment
  rw [← (extEquiv L).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ α, if L.rowClass ((extEquiv L).symm ((extEquiv L) (x, α))).1 = a then
      (L.rowPhase ((extEquiv L).symm ((extEquiv L) (x, α))).1 *
        extPhase L ((extEquiv L).symm ((extEquiv L) (x, α))).1
          ((extEquiv L).symm ((extEquiv L) (x, α))).2 * liftDiagRoot L
          (L.rowClass ((extEquiv L).symm ((extEquiv L) (x, α))).1)) ^ n else 0) =
    (extB L : ℂ) ^ L.order * if L.rowClass x = a then
      (L.rowPhase x * liftDiagRoot L (L.rowClass x)) ^ n else 0
  simp only [Equiv.symm_apply_apply]
  split_ifs with hx
  · have hsum : ∑ α : Fin L.order → Fin (extB L), extPhase L x α ^ n =
        (extB L : ℂ) ^ L.order := by
      rw [copySum_of_all L.rowClass (pinRoot (pinPeriod L)) x n (fun c _ => by
        obtain ⟨k, rfl⟩ := hn
        rw [pow_mul, pinRoot_pow_modulus, one_pow]), Fintype.card_fin]
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  · simp

/-- **A nonzero odd moment survives the extension**, at a degree `n` congruent to the old one
modulo the period and divisible by `B`. -/
theorem exists_oddMoment_extLift (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0) :
    ∃ a n, Odd n ∧ liftMoment (normalizeLift (extLift L hD')) a n ≠ 0 := by
  obtain ⟨a, n, hn, hne⟩ := odd
  set T := pinPeriod L
  have hT : 0 < T := (normalizeLift L).toPeriodicLift.period_pos
  have hcop : (extB L).Coprime T := pinModulus_coprime hT _
  let k := Nat.chineseRemainder hcop 0 n
  have hk1 : k.val ≡ 0 [MOD extB L] := k.prop.1
  have hk2 : k.val ≡ n [MOD T] := k.prop.2
  refine ⟨a, k.val, ?_, ?_⟩
  · have h2T : 2 ∣ T := even_iff_two_dvd.mp (lift_period_even (normalizeLift L))
    have h2 : k.val % 2 = n % 2 := Nat.ModEq.of_dvd h2T hk2
    rw [Nat.odd_iff] at hn ⊢
    omega
  · rw [liftMoment_normalize_extLift L hD' a (Nat.modEq_zero_iff_dvd.mp hk1)]
    refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (pinModulus_pos _ _).ne')) ?_
    rw [← liftMoment_mod (normalizeLift L) (lift_rowPhase_pow_period (normalizeLift L)) a k.val,
      hk2, liftMoment_mod (normalizeLift L) (lift_rowPhase_pow_period (normalizeLift L))]
    exact hne

/-- **Finite raw type of the extension** from finite type of the library of `D` with the class
indicators of the lift. -/
theorem ordinaryFRT_extTable (h : ClassIndicatorFRT (Matrix.of D) L.rowClass) :
    OrdinaryFRT (Matrix.of (extTable L)) := by
  have h1 := ordinaryFRT_twinExtension (Matrix.of D) L.rowClass (pinRoot (pinPeriod L))
    (fun c => pinPrime (pinPeriod L) c) (fun c => pinRoot_primitive _ c)
    (fun c => pinPrime_dvd _ c) (Nat.cast_ne_zero.mpr (pinModulus_pos _ _).ne') h
  have h2 := ordinaryFRT_reindex (extEquiv L) _ h1
  convert h2 using 1
  ext i j
  simp [extTable, extMatrix, Matrix.reindex_apply]

end Lift

end SymPlGH.Paper.Witnesses
