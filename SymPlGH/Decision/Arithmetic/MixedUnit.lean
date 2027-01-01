module

public import SymPlGH.Decision.Arithmetic.MixedTest
public import SymPlGH.Decision.Rational

/-!
# The digit exponents of the mixed replica

Theorem 41.3, the scalar test with at most six factors: the ordered list `λ` of units is `(1,1,1,3)` when
`3 ∤ N` and `(1,1,1,1,u,u+4)` when `3 ∣ N`, where `u` is the least positive integer below `N` such that `u` and
`u + 4` are coprime to `N`; this bounded search succeeds. For instance `N = 30` gives `(u, v) = (7, 11)`.

* `mixedUnit N`: the bounded least-choice search for `u` over `0, …, N - 1`, with the default `1` if it misses
  (only at malformed periods: `mixedUnit_spec` for `N > 1`, `mixedUnit_least`); `mixedUnit_eq_one` when `5 ∤ N`.
* `mixedPrefix N` (`5` or `3`), `mixedList N` and `mixedExp N : Fin (mixedPrefix N + 1) → ℕ`: the digit exponents,
  the distinguished digit last; `detectsTorsion_mixedExp` for every positive even `N`.
* The search, the prefix length and the list are primitive recursive (`mixedUnit_primrec`, `mixedPrefix_primrec`,
  `mixedList_primrec`); the proof does not use the field `ℚ(ζ_N)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Arithmetic

/-! ### The executable search -/

/-- The test of the search at a candidate `u`: `0 < u`, and `u`, `u + 4` coprime to `N`. -/
def mixedOK (N u : ℕ) : Bool := decide (0 < u) && Nat.gcd u N == 1 && Nat.gcd (u + 4) N == 1

/-- **The bounded least-choice search for `u`** (for Lemma 41.1): the least `u < N` passing `mixedOK N`; `1` if
none does. -/
def mixedUnit (N : ℕ) : ℕ :=
  if (List.range N).findIdx (mixedOK N) < N then (List.range N).findIdx (mixedOK N) else 1

/-- **The number of digits before the distinguished one**: `5` when `3 ∣ N`, `3` otherwise. Irreducible: the
replica colours `Fin (mixedPrefix N + 1) → _` at a symbolic period are compared without the case split; its value is
read through `mixedPrefix_eq`. -/
@[irreducible] def mixedPrefix (N : ℕ) : ℕ := if N % 3 = 0 then 5 else 3

/-- The mixed prefix length is `5` when `3 ∣ N` and `3` otherwise. -/
theorem mixedPrefix_eq (N : ℕ) : mixedPrefix N = if N % 3 = 0 then 5 else 3 := by
  rw [mixedPrefix]

/-- **The digit exponents as a list** (for Lemma 41.1): `[1,1,1,1,u,u+4]` when `3 ∣ N`, `[1,1,1,3]` otherwise. -/
def mixedList (N : ℕ) : List ℕ :=
  if N % 3 = 0 then [1, 1, 1, 1, mixedUnit N, mixedUnit N + 4] else [1, 1, 1, 3]

/-- **The digit exponents** `λ`, indexed by the digits, the distinguished digit last. -/
def mixedExp (N : ℕ) : Fin (mixedPrefix N + 1) → ℕ := fun i => (mixedList N).getD i 1

/-- The test `mixedOK N u` passes exactly when `u > 0` and both `u` and `u + 4` are coprime to `N`. -/
theorem mixedOK_iff (N u : ℕ) : mixedOK N u = true ↔ 0 < u ∧ u.Coprime N ∧ (u + 4).Coprime N := by
  simp [mixedOK, Nat.Coprime, and_assoc]

/-- The mixed digit list has one more entry than the mixed prefix length. -/
theorem mixedList_length (N : ℕ) : (mixedList N).length = mixedPrefix N + 1 := by
  rw [mixedList, mixedPrefix_eq]
  split_ifs <;> rfl

variable {N : ℕ}

/-- For `N > 1`, some `u < N` passes `mixedOK`. -/
theorem findIdx_range_mixedOK_lt (hN : 1 < N) : (List.range N).findIdx (mixedOK N) < N := by
  obtain ⟨u, huN, hu0, hu, hv⟩ := mixedUnits hN
  have h := List.findIdx_lt_length_of_exists (p := mixedOK N) (xs := List.range N)
    ⟨u, List.mem_range.2 huN, (mixedOK_iff N u).2 ⟨hu0, hu, hv⟩⟩
  simpa using h

/-- **The search succeeds** for `N > 1`: `0 < u < N` with `u` and `u + 4` coprime to `N`. -/
theorem mixedUnit_spec (hN : 1 < N) :
    0 < mixedUnit N ∧ mixedUnit N < N ∧ (mixedUnit N).Coprime N ∧ (mixedUnit N + 4).Coprime N := by
  have hlt := findIdx_range_mixedOK_lt hN
  have hok := List.findIdx_getElem (p := mixedOK N) (xs := List.range N) (w := by simpa using hlt)
  rw [List.getElem_range] at hok
  unfold mixedUnit
  rw [ite_eq_left hlt]
  obtain ⟨h0, h1, h2⟩ := (mixedOK_iff N _).1 hok
  exact ⟨h0, hlt, h1, h2⟩
/-- **The search returns the least admissible `u`.** -/
theorem mixedUnit_least (hN : 1 < N) {v : ℕ} (hv : v < mixedUnit N) :
    ¬ (0 < v ∧ v.Coprime N ∧ (v + 4).Coprime N) := by
  have hlt := findIdx_range_mixedOK_lt hN
  unfold mixedUnit at hv
  rw [ite_eq_left hlt] at hv
  have h := List.not_of_lt_findIdx (p := mixedOK N) (xs := List.range N) hv
  rw [List.getElem_range] at h
  rw [← mixedOK_iff]
  simpa using h

/-- **When `5 ∤ N` the minimum is `1`.** -/
theorem mixedUnit_eq_one (hN : 1 < N) (h5 : ¬ 5 ∣ N) : mixedUnit N = 1 := by
  obtain ⟨h0, -, -, -⟩ := mixedUnit_spec hN
  by_contra hne
  exact mixedUnit_least hN (v := 1) (by omega)
    ⟨one_pos, Nat.coprime_one_left N, (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).2 h5⟩


/-- Transport of the test along an equality of the numbers of digits. -/
theorem DetectsTorsion.congr {p p' : ℕ} (h : p = p') {lam : Fin (p + 1) → ℕ} {lam' : Fin (p' + 1) → ℕ}
    (hl : ∀ i, lam i = lam' (Fin.cast (by rw [h]) i)) (hd : DetectsTorsion N lam) : DetectsTorsion N lam' := by
  subst h
  have e : lam = lam' := funext fun i => hl i
  rw [← e]
  exact hd

/-- **The digit exponents detect torsion ratios** at every positive even period (Lemma 41.1). -/
theorem detectsTorsion_mixedExp (hN : 0 < N) (he : Even N) : DetectsTorsion N (mixedExp N) := by
  have h1 : 1 < N := by
    obtain ⟨k, hk⟩ := he
    omega
  by_cases h3 : N % 3 = 0
  · have hp : mixedPrefix N = 5 := by rw [mixedPrefix_eq, ite_eq_left h3]
    obtain ⟨-, -, hu, hv⟩ := mixedUnit_spec h1
    refine DetectsTorsion.congr hp.symm (fun i => ?_) (detectsTorsion_five hN he hu hv)
    simp only [mixedExp, mixedList, ite_eq_left h3]
    fin_cases i <;> rfl
  · have hp : mixedPrefix N = 3 := by rw [mixedPrefix_eq, ite_eq_right h3]
    have h3' : Nat.Coprime 3 N :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).2 fun h => h3 (by omega)
    refine DetectsTorsion.congr hp.symm (fun i => ?_) (detectsTorsion_three hN he h3')
    simp only [mixedExp, mixedList, ite_eq_right h3]
    fin_cases i <;> rfl

/-! ### Computability -/

/-- The function `mixedOK` is primitive recursive. -/
theorem mixedOK_primrec : Primrec₂ mixedOK := by
  have hgcd := SymPlGH.Decision.natGcd_primrec
  have h0 : Primrec₂ fun (_ : ℕ) (u : ℕ) => decide (0 < u) :=
    (Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.snd).to₂
  have h1 : Primrec₂ fun (N u : ℕ) => Nat.gcd u N == 1 :=
    (Primrec.beq.comp (hgcd.comp Primrec.snd Primrec.fst) (Primrec.const 1)).to₂
  have h2 : Primrec₂ fun (N u : ℕ) => Nat.gcd (u + 4) N == 1 :=
    (Primrec.beq.comp (hgcd.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 4)) Primrec.fst)
      (Primrec.const 1)).to₂
  exact ((Primrec.and.comp (Primrec.and.comp h0 h1) h2).to₂).of_eq fun _ _ => rfl

/-- The search for the first index passing `mixedOK` is primitive recursive. -/
theorem findIdx_mixedOK_primrec : Primrec fun N : ℕ => (List.range N).findIdx (mixedOK N) :=
  Primrec.list_findIdx Primrec.list_range mixedOK_primrec

/-- **The search is primitive recursive.** -/
theorem mixedUnit_primrec : Primrec mixedUnit :=
  (Primrec.ite (Primrec.nat_lt.comp findIdx_mixedOK_primrec Primrec.id) findIdx_mixedOK_primrec
    (Primrec.const 1)).of_eq fun _ => rfl

/-- The prefix of digit exponents of the mixed replica is primitive recursive. -/
theorem mixedPrefix_primrec : Primrec mixedPrefix :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3)) (Primrec.const 0))
    (Primrec.const 5) (Primrec.const 3)).of_eq fun N => by rw [mixedPrefix_eq]; rfl

/-- **The digit exponents are primitive recursive.** -/
theorem mixedList_primrec : Primrec mixedList := by
  have hu := mixedUnit_primrec
  have hcons : Primrec fun N => [1, 1, 1, 1, mixedUnit N, mixedUnit N + 4] :=
    Primrec.list_cons.comp (Primrec.const 1) (Primrec.list_cons.comp (Primrec.const 1)
      (Primrec.list_cons.comp (Primrec.const 1) (Primrec.list_cons.comp (Primrec.const 1)
        (Primrec.list_cons.comp hu (Primrec.list_cons.comp (Primrec.nat_add.comp hu (Primrec.const 4))
          (Primrec.const []))))))
  exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3)) (Primrec.const 0))
    hcons (Primrec.const [1, 1, 1, 3])).of_eq fun _ => rfl

end SymPlGH.Decision.Arithmetic
