module

public import SymPlGH.Structure.Primary.PowersAlgebra
public import SymPlGH.Structure.Primary.GroupTable
public import SymPlGH.Problem.Native.NativePrimaryBlowupCharacter
public import SymPlGH.Problem.Native.NativePoweredGramFromRawType
public import SymPlGH.Problem.ClassDiamondFactorsFromRawType
public import SymPlGH.Problem.ClassDiamondPrimaryTensor

/-!
# Powers: the split of the core under finite raw type

Theorem 10.1, at a graded presentation `P` of the core with finite
binary rays on both shores, its block dephased at one row and one column,
with entries of order dividing `m 2^a` (`m` odd).

* Lemma 9.3 is `exists_poweredHadamardBlowup_of_finiteRawType`.
* Lemma 9.5, with the field-free odd-prime lemmas of Section 9, is
  `exists_characterReading_of_native_primaryBlowups`.
* Lemma 9.6 is `oddRows_closed_of_finiteRays` here: the distinct rows of the
  `2^a`-th power are closed under products and their number is odd.
* Lemma 9.7 is the class-diamond factorization
  `exists_classDiamondFactorization_of_finiteRawType_withOuterPeriod` with
  `classDiamond_primaryTensor`.

`exists_primarySplit_of_finiteRays` assembles the four into the split
`K((a,x),(b,y)) = χ(a,b) C(x,y)` of Theorem 9.2 with `χ` the character
table of an odd group, in the form consumed by `SplitConclusion`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Primary

open SymPlGH.TwoSorted
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q}

/-- The finite binary rays of the transposed palette. -/
theorem finite_rays_transpose_all (R : ResiduePalette P)
    (finite : ∀ side, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite) :
    ∀ side, (ResidueBoundaryGadget.rays R.transpose (fun _ : Fin 2 => side)).Finite := fun side =>
  ResidueBoundaryGadget.finite_rays_transpose R (fun _ => !side) (fun _ => side)
    (fun _ => by simp) (finite (!side))

/-- A chart and a transposed chart of one table have the same order and the
same column multiplicity. -/
theorem order_eq_of_transpose {N : Fin q → Fin q → ℂ} (qPos : 0 < q) (B : HadamardBlowup N)
    (C : HadamardBlowup fun i j => N j i) (onto : Function.Surjective B.rowClass)
    (transposeOnto : Function.Surjective C.rowClass) :
    C.order = B.order ∧ C.columnMultiplicity = B.columnMultiplicity := by
  have orders : C.order = B.order := by
    rw [← card_image_of_surjective _ transposeOnto,
      ← card_image_of_surjective _ (B.columnClass_surjective qPos)]
    exact card_image_congr _ _ fun i j =>
      (C.rowClass_eq_iff_proportional i j).trans (B.columnClass_eq_iff_proportional onto i j).symm
  refine ⟨orders, ?_⟩
  obtain ⟨e, _⟩ := B.exists_columnFibreIndex
  obtain ⟨e', _⟩ := C.exists_columnFibreIndex
  have hB := Fintype.card_congr e
  have hC := Fintype.card_congr e'
  simp only [Fintype.card_fin, Fintype.card_prod] at hB hC
  have pos : 0 < B.order := by
    rcases Nat.eq_zero_or_pos B.order with z | p
    · rw [z, zero_mul] at hB; omega
    · exact p
  rw [orders] at hC
  exact Nat.eq_of_mul_eq_mul_left pos (hC.symm.trans hB)

/-- The rows of a power of the block, as functions on the columns. -/
def powerRow (P : Presentation q q) (E : ℕ) (i : Fin q) : Fin q → ℂ :=
  fun j => P.field.complexEmbedding (P.block i j ^ E)

/-- Powers of a power row multiply the exponent. -/
theorem powerRow_pow (P : Presentation q q) (E k : ℕ) (i : Fin q) :
    powerRow P E i ^ k = powerRow P (E * k) i := by
  funext j
  simp [powerRow, Pi.pow_apply, ← map_pow, ← pow_mul]

/-- Lemma 9.6: at finite binary rays, the distinct rows of the
`2^a`-th power of the dephased block are closed under products, and their
number is odd. The odd-prime step is the native character reading
(Section 9); the primary factors are joined by `join_closed`. -/
theorem oddRows_closed_of_finiteRays (R : ResiduePalette P) (qPos : 0 < q) (m a : ℕ)
    (mOdd : Odd m) (aPos : 0 < a) (root : ∀ i j, P.block i j ^ (m * 2 ^ a) = 1)
    (leftDiv : R.leftOrder ∣ m * 2 ^ a) (rightDiv : R.rightOrder ∣ m * 2 ^ a)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, P.block i₀ j = 1) (firstColumn : ∀ i, P.block i j₀ = 1)
    (finite : ∀ side, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite) :
    (∀ x ∈ Finset.univ.image (powerRow P (2 ^ a)), ∀ y ∈ Finset.univ.image (powerRow P (2 ^ a)),
      x * y ∈ Finset.univ.image (powerRow P (2 ^ a))) ∧
    Odd (Finset.univ.image (powerRow P (2 ^ a))).card := by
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
  obtain ⟨f, fDvd, recon⟩ := exists_primaryExponents m mPos
  let S := Finset.univ.image (powerRow P (2 ^ a))
  have nonempty : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
  obtain ⟨B₂, onto₂⟩ := blow (2 ^ a)
  obtain ⟨C₂, ontoT₂⟩ := blowT (2 ^ a)
  have upstairs (u : Fin q) :
      (Finset.univ.filter fun i => powerRow P (2 ^ a) i = powerRow P (2 ^ a) u).card =
        C₂.columnMultiplicity :=
    rowFibre_card B₂ C₂ onto₂ ontoT₂ j₀ (dephasedColumn _) u
  have c₁pos : 0 < C₂.columnMultiplicity := C₂.columnMultiplicity_pos qPos
  have perPrime (p : ℕ) (hp : p ∈ m.primeFactors) :
      (∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ^ f p = x ^ f p * y ^ f p) ∧
      (∃ k, (S.image fun x => x ^ f p).card = p ^ k) ∧
      (∃ c, ∀ y ∈ S.image (fun x => x ^ f p), (S.filter fun x => x ^ f p = y).card = c) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨prime⟩
    have oddPrime : Odd p := Odd.of_dvd_nat mOdd (Nat.dvd_of_mem_primeFactors hp)
    let v := m.factorization p
    have vPos : 0 < v := prime.factorization_pos_of_dvd mPos.ne' (Nat.dvd_of_mem_primeFactors hp)
    let other := m / p ^ v * 2 ^ a
    let E := 2 ^ a * f p
    have periodEq : p ^ (v - 1 + 1) * other = m * 2 ^ a := by
      rw [Nat.sub_add_cancel vPos, ← mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd m p)]
    have multiple : other ∣ E := by
      show m / p ^ v * 2 ^ a ∣ 2 ^ a * f p
      rw [Nat.mul_comm (2 ^ a) (f p)]
      exact Nat.mul_dvd_mul_right (fDvd p hp) _
    obtain ⟨B, onto⟩ := blow E
    obtain ⟨C, ontoT⟩ := blowT E
    obtain ⟨Ap, rowp, columnp, left, right, ⟨k, cardp⟩, read⟩ :=
      exists_characterReading_of_native_primaryBlowups (k := v - 1) P R qPos E other multiple
        (periodEq ▸ leftDiv) (periodEq ▸ rightDiv) (periodEq ▸ root) oddPrime embed B C onto ontoT
        (finite false)
    have closedE := closedRows_of_gaugedCharacters (fun i j => embed (P.block i j ^ E))
      (fun i => rowp (B.rowClass i)) (rowp.surjective.comp onto)
      (fun j => columnp (B.columnClass j)) left right read i₀ j₀ (dephasedRow E) (dephasedColumn E)
    have powRead (i : Fin q) : powerRow P (2 ^ a) i ^ f p = powerRow P E i := powerRow_pow P _ _ i
    have imageEq : S.image (fun x => x ^ f p) = Finset.univ.image (powerRow P E) := by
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
          (Finset.univ.filter fun i => powerRow P (2 ^ a) i ^ f p = powerRow P (2 ^ a) u ^ f p).card =
            C.columnMultiplicity := by
        simp only [powRead]
        exact rowFibre_card B C onto ontoT j₀ (dephasedColumn E) u
      exact fibre_card_of_counts (powerRow P (2 ^ a)) (f p) _ _ c₁pos upstairs downstairs
  obtain ⟨closed, card⟩ := join_closed S nonempty m.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) f
    (by
      rintro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      apply recon
      rw [powerRow_pow]
      funext j
      simp only [powerRow, Pi.one_apply]
      rw [show 2 ^ a * m = m * 2 ^ a from Nat.mul_comm _ _, root, map_one])
    (fun p hp => (perPrime p hp).1) (fun p hp => (perPrime p hp).2.1) (fun p hp => (perPrime p hp).2.2)
  refine ⟨closed, ?_⟩
  rw [card]
  apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro p hp
  obtain ⟨k, hk⟩ := (perPrime p hp).2.1
  rw [hk]
  exact (Odd.of_dvd_nat mOdd (Nat.dvd_of_mem_primeFactors hp)).pow

/-- Proportionality classes of a table dephased in one column, over a field
embedded in `ℂ`, are counted by its distinct embedded rows. -/
theorem card_quotient_rectRowSetoid {K : Type*} [Field K] (ι : K →+* ℂ) (N : Fin q → Fin q → K)
    (j₀ : Fin q) (firstColumn : ∀ i, N i j₀ = 1) :
    Nat.card (Quotient (rectRowSetoid N)) = (Finset.univ.image fun i => fun j => ι (N i j)).card := by
  let row (i : Fin q) : Fin q → ℂ := fun j => ι (N i j)
  have same (i i' : Fin q) : (rectRowSetoid N).r i i' ↔ row i = row i' := by
    change RectRowProportional N i i' ↔ _
    rw [rectRowProportional_iff_eq N j₀ firstColumn]
    constructor
    · intro h; funext j; simp [row, congrFun h j]
    · intro h; funext j; exact ι.injective (congrFun h j)
  let lift : Quotient (rectRowSetoid N) → (Finset.univ.image row) :=
    Quotient.lift (fun i => ⟨row i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      (fun i i' h => Subtype.ext ((same i i').mp h))
  have bij : Function.Bijective lift := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((same _ _).mpr (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨Quotient.mk _ i, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective lift bij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A Hadamard matrix has distinct rows. -/
theorem rows_distinct_of_hadamard {t : ℕ} {K : Type*} [Field K] (ι : K →+* ℂ)
    (A : Matrix (Fin t) (Fin t) K) (had : (A.map ι).IsHadamard) (a a' : Fin t)
    (same : ∀ b, A a b = A a' b) : a = a' := by
  by_contra ne
  have h₁ := complexRowPairing_hadamard _ had a a'
  have h₂ := complexRowPairing_hadamard _ had a a
  simp only [ne, ↓reduceIte] at h₁
  simp only [↓reduceIte] at h₂
  have : complexRowPairing (A.map ι) a a' = complexRowPairing (A.map ι) a a := by
    unfold complexRowPairing
    exact Finset.sum_congr rfl fun b _ => by simp [Matrix.map_apply, same b]
  rw [h₁, h₂] at this
  exact (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero fun z => by subst z; exact a.elim0).ne') this.symm

/-- Theorem 9.2: at finite binary rays, the dephased block splits as
`χ ⊗ C`, with `χ` the character table of an odd abelian group (read through
the complex embedding, columns in their original order) and `C` complex
Hadamard of two-power order. -/
theorem exists_primarySplit_of_finiteRays (R : ResiduePalette P) (qPos : 0 < q) (m a : ℕ)
    (mOdd : Odd m) (aPos : 0 < a) (root : ∀ i j, P.block i j ^ (m * 2 ^ a) = 1)
    (leftDiv : R.leftOrder ∣ m * 2 ^ a) (rightDiv : R.rightOrder ∣ m * 2 ^ a)
    (hadamard : (Matrix.of fun i j => P.field.complexEmbedding (P.block i j)).IsHadamard)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, P.block i₀ j = 1) (firstColumn : ∀ i, P.block i j₀ = 1)
    (finite : ∀ side, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite) :
    ∃ (t b : ℕ) (A : Matrix (Fin t) (Fin t) P.field.K) (C : Matrix (Fin b) (Fin b) P.field.K)
      (row column : Fin q ≃ Fin t × Fin b) (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (oddRows : Fin t ≃ G) (oddColumns : Fin t ≃ (G →* ℂˣ)),
      (∀ i j, P.block i j = A (row i).1 (column j).1 * C (row i).2 (column j).2) ∧
      (∀ i j, A i j ^ m = 1) ∧ (∀ i j, C i j ^ (2 ^ a : ℕ) = 1) ∧
      (C.map P.field.complexEmbedding).IsHadamard ∧ Odd (Nat.card G) ∧
      ∀ i j, P.field.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ) := by
  let embed := P.field.complexEmbedding
  let M : Matrix (Fin q) (Fin q) ℂ := fun i j => embed (P.block i j)
  let h := m * 2 ^ a
  have mPos : 0 < m := mOdd.pos
  have hPos : 0 < h := Nat.mul_pos mPos (by positivity)
  have wide : 2 ≤ h := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) aPos
    calc 2 ≤ 2 ^ a := this
      _ ≤ m * 2 ^ a := Nat.le_mul_of_pos_left _ mPos
  have finiteT := finite_rays_transpose_all R finite
  have blowM (E : ℕ) : ∃ B : HadamardBlowup (fun i j => M i j ^ E),
      Function.Surjective B.rowClass := by
    have eq : (fun i j => embed (P.block i j ^ E)) = (fun i j => M i j ^ E) := by
      funext i j; simp [M, embed]
    exact eq ▸ exists_poweredHadamardBlowup_of_finiteRawType R embed qPos h E wide leftDiv rightDiv
      root finite
  have blowMT (E : ℕ) : ∃ B : HadamardBlowup (fun i j => M j i ^ E),
      Function.Surjective B.rowClass := by
    have eq : (fun i j => embed (P.block j i ^ E)) = (fun i j => M j i ^ E) := by
      funext i j; simp [M, embed]
    exact eq ▸ exists_poweredHadamardBlowup_of_finiteRawType R.transpose embed qPos h E wide rightDiv
      leftDiv (fun i j => root j i) finiteT
  have rootsM (i j : Fin q) : M i j ^ h = 1 := by
    simp only [M, ← map_pow, root, map_one, h]
  obtain ⟨B₂, onto₂⟩ := blowM (2 ^ a)
  obtain ⟨C₂, ontoT₂⟩ := blowMT (2 ^ a)
  obtain ⟨orderEq, multEq⟩ := order_eq_of_transpose qPos B₂ C₂ onto₂ ontoT₂
  -- Lemma 9.6: the odd rows
  obtain ⟨closedS, oddS⟩ := oddRows_closed_of_finiteRays R qPos m a mOdd aPos root leftDiv rightDiv
    i₀ j₀ firstRow firstColumn finite
  have rowsImage : Finset.univ.image (powerRow P (2 ^ a)) =
      Finset.univ.image (fun i => fun j => M i j ^ 2 ^ a) :=
    Finset.image_congr fun i _ => by funext j; simp [powerRow, M, embed]
  have Mcol (i : Fin q) : M i j₀ ^ 2 ^ a = 1 := by simp [M, firstColumn]
  have Mrow (j : Fin q) : M i₀ j ^ 2 ^ a = 1 := by simp [M, firstRow]
  have cardS : (Finset.univ.image (powerRow P (2 ^ a))).card = B₂.order := by
    rw [rowsImage]
    exact card_rows_eq_order B₂ onto₂ j₀ Mcol
  have oddT : Odd B₂.order := cardS ▸ oddS
  -- Lemma 9.7: the class diamonds
  have coprime : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr mOdd)
  let e := (Nat.chineseRemainder coprime 1 0).val
  have unitPower : e ≡ 1 [MOD 2 ^ a] := (Nat.chineseRemainder coprime 1 0).property.1
  have divides : m ∣ e := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder coprime 1 0).property.2
  obtain ⟨Bₑ, _⟩ := blowM e
  obtain ⟨Cₑ, _⟩ := blowMT e
  obtain ⟨rows, rowRoots⟩ := exists_classDiamondFactorization_of_finiteRawType_withOuterPeriod
    R.transpose M hadamard qPos (fun _ _ => rfl) (2 ^ a) h hPos rootsM rightDiv leftDiv B₂ C₂ onto₂
    (finiteT true)
  have colsEx := exists_classDiamondFactorization_of_finiteRawType_withOuterPeriod
    R (fun i x => M x i) hadamard.transpose qPos (fun _ _ => rfl) (2 ^ a) h hPos
    (fun i x => rootsM x i) leftDiv rightDiv C₂ B₂ ontoT₂ (finite true)
  rw [orderEq, multEq] at colsEx
  obtain ⟨cols, colRoots⟩ := colsEx
  have rootsM' (i j : Fin q) : M i j ^ (2 ^ a * m) = 1 := by rw [Nat.mul_comm]; exact rootsM i j
  have rowCount : Nat.card (Quotient (rectRowSetoid (fun i j => P.block i j ^ (2 ^ a : ℕ)))) =
      B₂.order := by
    rw [card_quotient_rectRowSetoid embed _ j₀ (fun i => by simp [firstColumn])]
    rw [← card_rows_eq_order B₂ onto₂ j₀ Mcol]
    congr 1
  have colCount : Nat.card (Quotient (rectColumnSetoid (fun i j => P.block i j ^ (2 ^ a : ℕ)))) =
      B₂.order := by
    change Nat.card (Quotient (rectRowSetoid (fun j i => P.block i j ^ (2 ^ a : ℕ)))) = _
    rw [card_quotient_rectRowSetoid embed _ i₀ (fun j => by simp [firstRow]),
      ← orderEq, ← card_rows_eq_order C₂ ontoT₂ i₀ Mrow]
    refine congrArg (fun g : Fin q → Fin q → ℂ => (Finset.image g Finset.univ).card) ?_
    funext i j
    simp [M, embed]
  obtain ⟨row, col, A, C, tensor, Aroot, Croot, hadA, hadC, Arow, _, _, _⟩ :=
    classDiamond_primaryTensor (a := a) (m := m) (e := e) embed (fun i j => P.block i j) hadamard
      i₀ j₀ firstRow firstColumn (fun i j => root i j) (Nat.Coprime.symm coprime) oddT unitPower
      divides rows cols (fun r i w => rowRoots (2 ^ a * m) rootsM' r i w)
      (fun r i w => colRoots (2 ^ a * m) (fun i j => rootsM' j i) r i w) Bₑ Cₑ rowCount colCount
  -- the odd part as a power of the block
  let eₒ := (Nat.chineseRemainder (Nat.Coprime.symm coprime) 1 0).val
  have eOne : eₒ ≡ 1 [MOD m] := (Nat.chineseRemainder (Nat.Coprime.symm coprime) 1 0).property.1
  obtain ⟨w, hw⟩ : 2 ^ a ∣ eₒ :=
    Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder (Nat.Coprime.symm coprime) 1 0).property.2
  have powE (i j : Fin q) : P.block i j ^ eₒ = A (row i).1 (col j).1 := by
    first | rw [tensor, mul_pow, pow_eq_pow_mod eₒ (Aroot _ _), eOne, hw, pow_mul, Croot, one_pow, mul_one] | (rw [tensor]; dsimp only; rw [mul_pow, pow_eq_pow_mod eₒ (Aroot _ _), eOne, hw, pow_mul, Croot, one_pow, mul_one])
    rcases Nat.eq_or_lt_of_le mPos with one | big
    · subst one
      simpa using (Aroot (row i).1 (col j).1).symm
    · rw [Nat.one_mod_eq_one.mpr big.ne', pow_one]
  have closedA : ∀ a₁ a₂, ∃ a₃, ∀ b', A a₃ b' = A a₁ b' * A a₂ b' := by
    intro a₁ a₂
    let y₀ := (row i₀).2
    let i₁ := row.symm (a₁, y₀)
    let i₂ := row.symm (a₂, y₀)
    obtain ⟨i₃, _, hi₃⟩ := Finset.mem_image.mp (closedS _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₁))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₂)))
    refine ⟨(row i₃).1, fun b' => ?_⟩
    have key : powerRow P eₒ i₃ = powerRow P eₒ i₁ * powerRow P eₒ i₂ := by
      rw [hw, ← powerRow_pow, ← powerRow_pow, ← powerRow_pow, hi₃, mul_pow]
    let j := col.symm (b', (col j₀).2)
    have entry := congrFun key j
    simp only [powerRow, Pi.mul_apply, powE, ← map_mul] at entry
    have read := embed.injective entry
    simpa [i₁, i₂, j] using read
  obtain ⟨G, _, _, oddRows, oddColumns, read⟩ := exists_characterTable_of_closedRows embed A mPos Aroot
    ⟨(row i₀).1, Arow⟩ closedA (rows_distinct_of_hadamard embed A hadA)
    (fun b b' same => rows_distinct_of_hadamard embed A.transpose
      (by rw [Matrix.transpose_map]; exact hadA.transpose) b b' same)
  have cardG : Nat.card G = B₂.order := by
    rw [← Nat.card_congr oddRows, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨_, _, A, C, row, col, G, inferInstance, inferInstance, oddRows, oddColumns, tensor, Aroot,
    Croot, hadC, cardG ▸ oddT, read⟩

end SymPlGH.Structure.Primary
