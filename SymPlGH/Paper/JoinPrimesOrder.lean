module

public import SymPlGH.Structure.Primary.Powers

@[expose] public section

attribute [local simp] Function.swap

/-!
# Joining the primes: the rows of the odd part form a group of order `∏ m_p` (Lemma 9.6)

The setting of Section 9: `H` is the dephased block of a graded presentation `P` (first row
`i₀` and first column `j₀` of ones), its entries are `ℓ`-th roots of unity with
`ℓ = ℓ_odd 2^ν`, `ℓ_odd = m` odd and `ν = a ≥ 1`, and Condition F holds on both sides, in the
form of finitely many binary rays of the residue palette `R` on each side (as in
`exists_primarySplit_of_finiteRays`).

* The odd part of `H` is the entrywise power `H^{∘ j_odd}` for any `j_odd` with
  `j_odd ≡ 1 (mod ℓ_odd)` and `j_odd ≡ 0 (mod 2^ν)`.
* For an odd prime `p` dividing `ℓ`, with `p^e` the largest power of `p` dividing `ℓ`, and any
  `j_p` with `j_p ≡ 1 (mod p^e)` and `j_p ≡ 0 (mod ℓ / p^e)`, the number `m_p` is the order of the
  Hadamard matrix `H^{(p)}` that `H^{∘ j_p}` induces on its classes of equal rows and columns,
  that is, the number of distinct rows of `H^{∘ j_p}`.

Lemma 9.6: the distinct rows of the odd part form a group under the entrywise product, of odd
order `∏_p m_p` (`oddRows_group_of_finiteRays`). The proof is that of
`oddRows_closed_of_finiteRays`, with the exponents `j_odd` and `j_p` of the statement in place of
`2^ν` and the exponents of `exists_primaryExponents`.
-/

noncomputable section

namespace SymPlGH.Structure.Primary

open SymPlGH.TwoSorted
open scoped Classical BigOperators Matrix

/-- Exponents congruent to one modulo the `p`-part and to zero modulo the complementary part of
an odd modulus `m` reconstruct every element of exponent dividing `m` as the product of its
powers. -/
theorem eq_prod_pow_of_primaryExponents (m : ℕ) (mPos : 0 < m) (f : ℕ → ℕ)
    (fOne : ∀ p ∈ m.primeFactors, f p ≡ 1 [MOD p ^ m.factorization p])
    (fZero : ∀ p ∈ m.primeFactors, f p ≡ 0 [MOD m / p ^ m.factorization p])
    {M : Type*} [CommMonoid M] (x : M) (root : x ^ m = 1) :
    x = ∏ p ∈ m.primeFactors, x ^ f p := by
  let v (p : ℕ) := m.factorization p
  rw [Finset.prod_pow_eq_pow_sum]
  have each (p : ℕ) (hp : p ∈ m.primeFactors) :
      (∑ p' ∈ m.primeFactors, f p') ≡ 1 [MOD p ^ v p] := by
    rw [← Finset.add_sum_erase _ _ hp]
    have rest : (∑ p' ∈ m.primeFactors.erase p, f p') ≡ 0 [MOD p ^ v p] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      apply Finset.dvd_sum
      intro p' hp'
      have ne : p' ≠ p := Finset.ne_of_mem_erase hp'
      have hp'm := Finset.mem_of_mem_erase hp'
      refine (Nat.dvd_div_of_mul_dvd ?_).trans (Nat.modEq_zero_iff_dvd.mp (fZero p' hp'm))
      exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp'm)
          (Nat.prime_of_mem_primeFactors hp)).mpr ne))
        (Nat.ordProj_dvd m p') (Nat.ordProj_dvd m p))
    simpa using (fOne p hp).add rest
  by_cases one : m = 1
  · subst one; simpa using root
  have sumPos : 1 ≤ ∑ p' ∈ m.primeFactors, f p' := by
    obtain ⟨p, hp⟩ : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    by_contra zero
    have : (∑ p' ∈ m.primeFactors, f p') = 0 := by omega
    have e := each p hp
    rw [this] at e
    have big : 1 < p ^ v p := Nat.one_lt_pow
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd mPos.ne'
        (Nat.dvd_of_mem_primeFactors hp)).ne' (Nat.prime_of_mem_primeFactors hp).one_lt
    have := Nat.ModEq.symm e
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr big.ne', Nat.zero_mod] at this
    exact one_ne_zero this
  have dvd : m ∣ (∑ p' ∈ m.primeFactors, f p') - 1 := by
    have prod := prod_dvd_of_primePowers m.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p => p ^ v p) (fun p _ => ⟨v p, rfl⟩) _
      (fun p hp => (Nat.modEq_iff_dvd' sumPos).mp (each p hp).symm)
    rwa [← Nat.prod_primeFactors_pow_factorization mPos.ne'] at prod
  obtain ⟨k, hk⟩ := dvd
  have : (∑ p' ∈ m.primeFactors, f p') = m * k + 1 := by omega
  rw [this, pow_succ, pow_mul, root, one_pow, one_mul]

variable {q : ℕ} {P : Presentation q q}

/-- A power of an `ℓ`-th root of unity depends on the exponent modulo `ℓ`. -/
theorem pow_eq_pow_of_modEq {K : Type*} [Monoid K] {z : K} {ℓ E E' : ℕ} (root : z ^ ℓ = 1)
    (h : E ≡ E' [MOD ℓ]) : z ^ E = z ^ E' := by
  rw [← Nat.mod_add_div E ℓ, ← Nat.mod_add_div E' ℓ, pow_add, pow_add, pow_mul, pow_mul, root,
    one_pow, one_pow, h]

/-- **Lemma 9.6 (joining the primes).** Let Condition F hold on both sides. Then the distinct rows
of the odd part `H^{∘ j_odd}` of the dephased block form a group under the entrywise product, of
odd order `∏_p m_p`, where `p` runs over the odd primes that divide `ℓ = ℓ_odd 2^ν` (the primes of
`ℓ_odd = m`) and `m_p` is the number of distinct rows of `H^{∘ j_p}`. -/
theorem oddRows_group_of_finiteRays (R : ResiduePalette P) (qPos : 0 < q) (m a : ℕ)
    (mOdd : Odd m) (aPos : 0 < a) (root : ∀ i j, P.block i j ^ (m * 2 ^ a) = 1)
    (leftDiv : R.leftOrder ∣ m * 2 ^ a) (rightDiv : R.rightOrder ∣ m * 2 ^ a)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, P.block i₀ j = 1) (firstColumn : ∀ i, P.block i j₀ = 1)
    (finite : ∀ side, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite)
    (jOdd : ℕ) (jOddOne : jOdd ≡ 1 [MOD m]) (jOddZero : jOdd ≡ 0 [MOD 2 ^ a])
    (jp : ℕ → ℕ) (jpOne : ∀ p ∈ m.primeFactors, jp p ≡ 1 [MOD p ^ m.factorization p])
    (jpZero : ∀ p ∈ m.primeFactors, jp p ≡ 0 [MOD m * 2 ^ a / p ^ m.factorization p]) :
    let S := Finset.univ.image (powerRow P jOdd)
    (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ 1 ∈ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧
      S.card = ∏ p ∈ m.primeFactors, (Finset.univ.image (powerRow P (jp p))).card ∧
      Odd S.card := by
  intro S
  let embed := P.field.complexEmbedding
  let h := m * 2 ^ a
  have mPos : 0 < m := mOdd.pos
  have wide : 2 ≤ h := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) aPos
    calc 2 ≤ 2 ^ a := this
      _ ≤ m * 2 ^ a := Nat.le_mul_of_pos_left _ mPos
  have finiteT := finite_rays_transpose_all R finite
  have blow (E : ℕ) : ∃ B : HadamardBlowup (fun i j => embed (P.block i j ^ E)),
      Function.Surjective B.rowClass :=
    exists_poweredHadamardBlowup_of_finiteRawType R embed qPos h E wide leftDiv rightDiv root finite
  have blowT (E : ℕ) : ∃ B : HadamardBlowup (fun i j => embed (P.block j i ^ E)),
      Function.Surjective B.rowClass :=
    exists_poweredHadamardBlowup_of_finiteRawType R.transpose embed qPos h E wide rightDiv leftDiv
      (fun i j => root j i) finiteT
  have dephasedColumn (E : ℕ) (i : Fin q) : embed (P.block i j₀ ^ E) = 1 := by
    rw [firstColumn, one_pow, map_one]
  have dephasedRow (E : ℕ) (j : Fin q) : embed (P.block i₀ j ^ E) = 1 := by
    rw [firstRow, one_pow, map_one]
  have twoDvd : 2 ^ a ∣ jOdd := (Nat.modEq_zero_iff_dvd.mp jOddZero)
  -- every row of the odd part has exponent dividing `m`
  have rowRoot (i : Fin q) : powerRow P jOdd i ^ m = 1 := by
    rw [powerRow_pow]
    funext j
    simp only [powerRow, Pi.one_apply]
    obtain ⟨c, hc⟩ := twoDvd
    rw [hc, show 2 ^ a * c * m = m * 2 ^ a * c by ring, pow_mul, root, one_pow, map_one]
  have nonempty : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
  obtain ⟨B₂, onto₂⟩ := blow jOdd
  obtain ⟨C₂, ontoT₂⟩ := blowT jOdd
  have upstairs (u : Fin q) :
      (Finset.univ.filter fun i => powerRow P jOdd i = powerRow P jOdd u).card =
        C₂.columnMultiplicity :=
    rowFibre_card B₂ C₂ onto₂ ontoT₂ j₀ (dephasedColumn _) u
  have c₁pos : 0 < C₂.columnMultiplicity := C₂.columnMultiplicity_pos qPos
  -- the rows of `H^{∘ (j_odd j_p)}` are those of `H^{∘ j_p}`
  have sameRows (p : ℕ) (hp : p ∈ m.primeFactors) : powerRow P (jOdd * jp p) = powerRow P (jp p) := by
    funext i j
    simp only [powerRow]
    congr 1
    apply pow_eq_pow_of_modEq (root i j)
    have one : 1 ≤ jOdd := by
      rcases Nat.eq_zero_or_pos jOdd with z | z
      · exfalso
        rw [z] at jOddOne
        have big : 1 < m := by
          have := Nat.prime_of_mem_primeFactors hp
          exact lt_of_lt_of_le this.one_lt (Nat.le_of_dvd mPos (Nat.dvd_of_mem_primeFactors hp))
        have := jOddOne
        rw [Nat.ModEq, Nat.zero_mod, Nat.one_mod_eq_one.mpr big.ne'] at this
        exact zero_ne_one this
      · exact z
    have split : jOdd * jp p = jp p + jp p * (jOdd - 1) := by
      rw [Nat.mul_sub, mul_one, Nat.mul_comm]
      have : jp p ≤ jp p * jOdd := Nat.le_mul_of_pos_right _ one
      omega
    rw [split]
    refine Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr ?_)
    rw [Nat.add_sub_cancel_left]
    have pv : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    have left : m * 2 ^ a / p ^ m.factorization p ∣ jp p := Nat.modEq_zero_iff_dvd.mp (jpZero p hp)
    have right : p ^ m.factorization p ∣ jOdd - 1 :=
      pv.trans ((Nat.modEq_iff_dvd' one).mp jOddOne.symm)
    have eq : m * 2 ^ a / p ^ m.factorization p * p ^ m.factorization p = m * 2 ^ a :=
      Nat.div_mul_cancel (pv.trans (dvd_mul_right _ _))
    rw [← eq]
    exact Nat.mul_dvd_mul left right
  have perPrime (p : ℕ) (hp : p ∈ m.primeFactors) :
      (∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ^ jp p = x ^ jp p * y ^ jp p) ∧
      (∃ k, (S.image fun x => x ^ jp p).card = p ^ k) ∧
      (∃ c, ∀ y ∈ S.image (fun x => x ^ jp p), (S.filter fun x => x ^ jp p = y).card = c) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨prime⟩
    have oddPrime : Odd p := Odd.of_dvd_nat mOdd (Nat.dvd_of_mem_primeFactors hp)
    let v := m.factorization p
    have vPos : 0 < v := prime.factorization_pos_of_dvd mPos.ne' (Nat.dvd_of_mem_primeFactors hp)
    let other := m / p ^ v * 2 ^ a
    let E := jOdd * jp p
    have periodEq : p ^ (v - 1 + 1) * other = m * 2 ^ a := by
      rw [Nat.sub_add_cancel vPos, ← mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd m p)]
    have multiple : other ∣ E := by
      have hz : m * 2 ^ a / p ^ v ∣ jp p := Nat.modEq_zero_iff_dvd.mp (jpZero p hp)
      have : other = m * 2 ^ a / p ^ v := Nat.div_mul_right_comm (Nat.ordProj_dvd m p) _
      rw [this]
      exact hz.trans (dvd_mul_left _ _)
    obtain ⟨B, onto⟩ := blow E
    obtain ⟨C, ontoT⟩ := blowT E
    obtain ⟨Ap, rowp, columnp, left, right, ⟨k, cardp⟩, read⟩ :=
      exists_characterReading_of_native_primaryBlowups (k := v - 1) P R qPos E other multiple
        (periodEq ▸ leftDiv) (periodEq ▸ rightDiv) (periodEq ▸ root) oddPrime embed B C onto ontoT
        (finite false)
    have closedE := closedRows_of_gaugedCharacters (fun i j => embed (P.block i j ^ E))
      (fun i => rowp (B.rowClass i)) (rowp.surjective.comp onto)
      (fun j => columnp (B.columnClass j)) left right read i₀ j₀ (dephasedRow E) (dephasedColumn E)
    have powRead (i : Fin q) : powerRow P jOdd i ^ jp p = powerRow P E i := powerRow_pow P _ _ i
    have imageEq : S.image (fun x => x ^ jp p) = Finset.univ.image (powerRow P E) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ => powRead i
    refine ⟨?_, ?_, ?_⟩
    · rintro _ hx _ hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i'', hi''⟩ := closedE i i'
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i''), ?_⟩
      rw [powRead, powRead, powRead]
      funext j
      exact hi'' j
    · refine ⟨k, ?_⟩
      rw [imageEq]
      change (Finset.univ.image fun i => fun j => embed (P.block i j ^ E)).card = _
      rw [card_rows_eq_order B onto j₀ (dephasedColumn E), ← cardp, Nat.card_congr rowp.symm,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    · refine ⟨C.columnMultiplicity / C₂.columnMultiplicity, ?_⟩
      have downstairs (u : Fin q) :
          (Finset.univ.filter fun i => powerRow P jOdd i ^ jp p = powerRow P jOdd u ^ jp p).card =
            C.columnMultiplicity := by
        simp only [powRead]
        exact rowFibre_card B C onto ontoT j₀ (dephasedColumn E) u
      exact fibre_card_of_counts (powerRow P jOdd) (jp p) _ _ c₁pos upstairs downstairs
  have zeroOdd (p : ℕ) (hp : p ∈ m.primeFactors) : jp p ≡ 0 [MOD m / p ^ m.factorization p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hz : m * 2 ^ a / p ^ m.factorization p ∣ jp p := Nat.modEq_zero_iff_dvd.mp (jpZero p hp)
    rw [← Nat.div_mul_right_comm (Nat.ordProj_dvd m p)] at hz
    exact (dvd_mul_right _ _).trans hz
  obtain ⟨closed, card⟩ := join_closed S nonempty m.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) jp
    (by
      rintro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact eq_prod_pow_of_primaryExponents m mPos jp jpOne zeroOdd _ (rowRoot i))
    (fun p hp => (perPrime p hp).1) (fun p hp => (perPrime p hp).2.1)
    (fun p hp => (perPrime p hp).2.2)
  have oneMem : (1 : Fin q → ℂ) ∈ S := by
    refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, ?_⟩
    funext j
    simp [powerRow, firstRow]
  have powMem (x : Fin q → ℂ) (hx : x ∈ S) : ∀ k : ℕ, x ^ k ∈ S := by
    intro k
    induction k with
    | zero => simpa using oneMem
    | succ k ih => rw [pow_succ]; exact closed _ ih _ hx
  have rootMem (x : Fin q → ℂ) (hx : x ∈ S) : x ^ m = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact rowRoot i
  have cardEq : ∀ p ∈ m.primeFactors,
      (S.image fun x => x ^ jp p).card = (Finset.univ.image (powerRow P (jp p))).card := by
    intro p hp
    rw [Finset.image_image, ← sameRows p hp]
    congr 1
    exact Finset.image_congr fun i _ => powerRow_pow P _ _ i
  refine ⟨closed, oneMem, ?_, ?_, ?_⟩
  · intro x hx
    have inv : x⁻¹ = x ^ (m - 1) := by
      funext j
      have hj : x j ^ m = 1 := by simpa using congrFun (rootMem x hx) j
      have hm : m = m - 1 + 1 := (Nat.sub_add_cancel mPos).symm
      have : x j ^ (m - 1) * x j = 1 := by rw [← pow_succ, ← hm, hj]
      simp only [Pi.inv_apply, Pi.pow_apply]
      exact (eq_inv_of_mul_eq_one_left this).symm
    rw [inv]
    exact powMem x hx _
  · rw [card]
    exact Finset.prod_congr rfl cardEq
  · rw [card]
    apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    intro p hp
    obtain ⟨k, hk⟩ := (perPrime p hp).2.1
    rw [hk]
    exact (Odd.of_dvd_nat mOdd (Nat.dvd_of_mem_primeFactors hp)).pow
