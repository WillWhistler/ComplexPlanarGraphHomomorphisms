module

public import SymPlGH.Paper.Section15PiecesT3_1572Statement
public import SymPlGH.Paper.Section15PiecesT3_1572Omega
public import SymPlGH.Paper.Section15PiecesChartSignedPQ

/-!
# Lemma 15.76 ((T3) insertion): the printed matrix form

At the family of Lemma 15.67(a), at a cut `e` with signed coordinates `K` of the calculus of the lifts:

* `ZeroWordReading K n`: **a reading of the word of `n` letters `𝖠₀` as matrices**: a super space `W` and, for every
  coordinate of `K` on the word, a matrix of `W`, of the parity of the coordinate (at a letter, the coordinate of the
  signed image `Sg = End(S)` read through `ab` as a pair (row, column) of `S`; `letterReading`, `wordReading`);
* `ZeroWordReading.read`: the matrix of a vector of the super space of the word;
* `readPair`, `readTriple`: **the matrices of the vectors of `T₁ T₂` and of `T₁ T_I T₂`**, the readings of the parts
  put side by side through the splittings of `K`, with the Koszul sign `∑_{i < j} |t_i| (|s_j| + |t_j|)`;
* `gapSigned X Y`: **`Y ⊗ X` carried to the order of the points by the signed exchanges**, `Y` put in the gap of `X`;
* `readTriple_midCol`: the matrix of `(1 ⊗ φ ⊗ 1) x` is the matrix of the column `φ` put in the gap of that of `x`;
* `lemma_15_76_iv_of_family`: **Lemma 15.76, the matrix form**: the vector of `ins(X)` is `ϰ` times the inserted
  vector, and its matrix at `e` is `ϰ (φφ^* ⊗ ω_e(X))`, carried to the order of the points by the signed exchanges.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e); Lemma 15.72(ii); Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

local notation "ksg" => SymPlGH.Algebra.Super.sgn

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

/-! ### Readings of the words as matrices -/

/-- **A reading of the word of `n` letters `𝖠₀` as matrices** of a super space `W`: to every coordinate `s` of the
super space of the word in the signed coordinates `K`, a matrix `ker s` of `W`, nonzero only at pairs of basis
vectors whose parities add to that of `s` (at a letter: the coordinates of the signed image `Sg = End(S)` read as
pairs (row, column) of `S`). -/
structure ZeroWordReading (K : CutSignedCoords (Kc)) (n : ℕ) where
  W : Type
  [finW : Fintype W]
  [decW : DecidableEq W]
  par : W → ZMod 2
  ker : K.S (zw n) → Matrix W W ℂ
  ker_par : ∀ s r r', ker s r r' ≠ 0 → K.par (zw n) s = par r + par r'

attribute [instance] ZeroWordReading.finW ZeroWordReading.decW

variable {R}

/-- **The matrix of a vector** of the super space of the word, in a reading: `∑_s v(s) ker(s)`. -/
def ZeroWordReading.read {K : CutSignedCoords (Kc)} {n : ℕ} (B : ZeroWordReading M xfer roots conj keep positive d
    lxfer hpc hper R K n) (v : K.S (zw n) → ℂ) : Matrix B.W B.W ℂ :=
  ∑ s, v s • B.ker s

/-- **The vector of a map from the unit** in signed coordinates: the sum of its columns (the super space of the
unit has at most one point, `subsingleton_S_nil`). -/
def unitColVec {K : CutSignedCoords (Kc)} {A : Type} [Fintype A] (Cm : Matrix A (K.S []) ℂ) : A → ℂ :=
  fun s => ∑ t, Cm s t

variable (K : CutSignedCoords (Kc))

/-- **The super space of the unit has at most one point**: `S_{[] ++ []} = S_{[]}` splits as `S_{[]} × S_{[]}`. -/
theorem subsingleton_S_nil : Subsingleton (K.S []) := by
  have hc : Fintype.card (K.S []) = Fintype.card (K.S []) * Fintype.card (K.S []) := by
    have h := Fintype.card_congr (K.split [] [])
    rwa [Fintype.card_prod] at h
  have hle : Fintype.card (K.S []) ≤ 1 := by
    rcases Nat.lt_or_ge (Fintype.card (K.S [])) 2 with h | h
    · omega
    · nlinarith
  exact Fintype.card_le_one_iff_subsingleton.mp hle

/-- The point of the super space of the unit is even. -/
theorem par_S_nil (t : K.S []) : K.par [] t = 0 :=
  par_eq_zero_of_split K (K.split [] []) (K.par_split [] []) t

/-- The splitting of the super space of the word of `T₁ T_I T₂`, bracketed as `(T₁ T_I) T₂`. -/
def split3E {ι : Type} (T₁ TI T₂ : List ι) :
    K.S (zw (T₁ ++ (TI ++ T₂)).length) ≃ (K.S (zw T₁.length) × K.S (zw TI.length)) × K.S (zw T₂.length) :=
  (Equiv.cast (congrArg K.S (zeroWord_split3L M xfer roots conj keep positive d hpc T₁ TI T₂))).trans
    ((K.split (zw T₁.length ++ zw TI.length) (zw T₂.length)).trans
      (Equiv.prodCongr (K.split (zw T₁.length) (zw TI.length)) (Equiv.refl _)))

/-- The splitting of the super space of the word of `T₁ T₂`, bracketed as `(T₁ ∅) T₂`. -/
def split2E {ι : Type} (T₁ T₂ : List ι) :
    K.S (zw (T₁ ++ T₂).length) ≃ (K.S (zw T₁.length) × K.S []) × K.S (zw T₂.length) :=
  (Equiv.cast (congrArg K.S (zeroWord_split2L M xfer roots conj keep positive d hpc T₁ T₂))).trans
    ((K.split (zw T₁.length ++ []) (zw T₂.length)).trans
      (Equiv.prodCongr (K.split (zw T₁.length) []) (Equiv.refl _)))

/-- **The entries of `1 ⊗ φ ⊗ 1`** through the splittings. -/
theorem midCol_apply {ι : Type} (T₁ TI T₂ : List ι) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (s : K.S (zw (T₁ ++ (TI ++ T₂)).length)) (u : K.S (zw (T₁ ++ T₂).length)) :
    midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ s u =
      (if (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).1.1 =
          (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂ u).1.1 then 1 else 0) *
        φ (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).1.2
          (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂ u).1.2 *
        (if (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).2 =
          (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂ u).2 then 1 else 0) := by
  simp only [midCol, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, split3E, split2E,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply]

variable {K}

/-- **The matrix of a vector of `T₁ T₂`** in the readings `B₁` of `T₁` and `B₂` of `T₂`: at `(r₁ r₂, t₁ t₂)` it is
`(-1)^{|t₁| (|r₂| + |t₂|)} ∑_s v(s) ker₁(s₁)(r₁, t₁) ker₂(s₂)(r₂, t₂)`, `s = s₁ ⊗ s₂` through the splittings. -/
def readPair {ι : Type} (T₁ T₂ : List ι)
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length)
    (v : K.S (zw (T₁ ++ T₂).length) → ℂ) : Matrix (B₁.W × B₂.W) (B₁.W × B₂.W) ℂ :=
  Matrix.of fun r t => ksg (B₁.par t.1 * (B₂.par r.2 + B₂.par t.2)) *
    ∑ s, v s * B₁.ker (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂ s).1.1 r.1 t.1 *
      B₂.ker (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂ s).2 r.2 t.2

/-- **The matrix of a vector of `T₁ T_I T₂`** in the readings `B₁`, `B_I`, `B₂` of the three parts, with the Koszul
sign `|t₁| (|r_I| + |t_I| + |r₂| + |t₂|) + |t_I| (|r₂| + |t₂|)`. -/
def readTriple {ι : Type} (T₁ TI T₂ : List ι)
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (BI : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K TI.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length)
    (v : K.S (zw (T₁ ++ (TI ++ T₂)).length) → ℂ) :
    Matrix ((B₁.W × BI.W) × B₂.W) ((B₁.W × BI.W) × B₂.W) ℂ :=
  Matrix.of fun r t =>
    ksg (B₁.par t.1.1 * (BI.par r.1.2 + BI.par t.1.2 + (B₂.par r.2 + B₂.par t.2)) +
      BI.par t.1.2 * (B₂.par r.2 + B₂.par t.2)) *
    ∑ s, v s * B₁.ker (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).1.1 r.1.1 t.1.1 *
      BI.ker (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).1.2 r.1.2 t.1.2 *
      B₂.ker (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).2 r.2 t.2

/-! ### The signed exchanges -/

/-- **`Y ⊗ X` carried to the order of the points by the signed exchanges**: `Y` on `W_I` put in the gap of `X` on
`W₁ ⊗ W₂`, the exchange of `W_I` past `W₂` carrying the sign; at `((r₁ r_I) r₂, (t₁ t_I) t₂)` it is
`(-1)^{|r_I||r₂| + |t_I||t₂|} X(r₁ r₂, t₁ t₂) Y(r_I, t_I)`. -/
def gapSigned {W₁ WI W₂ : Type} (pI : WI → ZMod 2) (p₂ : W₂ → ZMod 2) (X : Matrix (W₁ × W₂) (W₁ × W₂) ℂ)
    (Y : Matrix WI WI ℂ) : Matrix ((W₁ × WI) × W₂) ((W₁ × WI) × W₂) ℂ :=
  Matrix.of fun r t => SymPlGH.Algebra.Super.sgn (pI r.1.2 * p₂ r.2 + pI t.1.2 * p₂ t.2) *
    X (r.1.1, r.2) (t.1.1, t.2) * Y r.1.2 t.1.2

/-! ### The matrix of the inserted vector -/

/-- The parities of two pairs of basis vectors, one pair even, give the Koszul sign of three parts as the sign of the
exchange times that of two parts. -/
theorem ksg_triple_eq (a m m' b b' : ZMod 2) (hm : m = m') :
    ksg (a * (m + m' + (b + b')) + m' * (b + b')) = ksg (m * b + m' * b') * ksg (a * (b + b')) := by
  rw [← SymPlGH.Algebra.Super.sgn_add]
  congr 1
  subst hm
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (a * m) * h2

/-- Two parities of sum zero are equal. -/
theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h - b * h2

/-- A triple sum with a factor on the middle index, whose sign changes only where that factor vanishes. -/
theorem sum_triple_mul_eq {A I B : Type} [Fintype A] [Fintype I] [Fintype B] (c₃ c c₂ : ℂ) (φ κ : I → ℂ)
    (F : A → B → ℂ) (g : A → ℂ) (h : B → ℂ) (hc : ∀ i, φ i * κ i ≠ 0 → c₃ = c * c₂) :
    c₃ * ∑ a, ∑ i, ∑ b, φ i * F a b * g a * κ i * h b =
      c * (c₂ * ∑ a, ∑ b, F a b * g a * h b) * ∑ i, φ i * κ i := by
  have hc' : ∀ i, c₃ * (φ i * κ i) = c * c₂ * (φ i * κ i) := fun i => by
    by_cases h0 : φ i * κ i = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hc i h0]
  calc c₃ * ∑ a, ∑ i, ∑ b, φ i * F a b * g a * κ i * h b
      = ∑ a, ∑ i, ∑ b, (c₃ * (φ i * κ i)) * (F a b * g a * h b) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ a, ∑ i, ∑ b, (c * c₂ * (φ i * κ i)) * (F a b * g a * h b) := by simp only [hc']
    _ = ∑ i, ∑ a, ∑ b, (c * c₂ * (φ i * κ i)) * (F a b * g a * h b) := Finset.sum_comm
    _ = c * (c₂ * ∑ a, ∑ b, F a b * g a * h b) * ∑ i, φ i * κ i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

/-- **The column of `(1 ⊗ φ ⊗ 1) x`**, at the point `o` of the unit: `φ(s_I) x(s₁ ⊗ s₂)`. -/
theorem midCol_mul_apply {ι : Type} (T₁ TI T₂ : List ι) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (Cm : Matrix (K.S (zw (T₁ ++ T₂).length)) (K.S []) ℂ) (o : K.S []) (s : K.S (zw (T₁ ++ (TI ++ T₂)).length)) :
    (midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ * Cm) s o =
      φ (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).1.2 o *
        Cm ((split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂).symm
          (((split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).1.1, o),
            (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂ s).2)) o := by
  have := subsingleton_S_nil M xfer roots conj keep positive d lxfer hpc hper K
  rw [Matrix.mul_apply, ← (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [midCol_apply, Equiv.apply_symm_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_subsingleton _ o]

/-- **The matrix of the inserted column** (Lemma 15.76): in readings `B₁`, `B_I`, `B₂` of the three parts, the
matrix of `(1 ⊗ φ ⊗ 1) x` is the matrix of `φ` put in the gap of the matrix of `x`, carried by the signed exchanges,
when `φ` is even. -/
theorem readTriple_midCol {ι : Type} (T₁ TI T₂ : List ι)
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (BI : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K TI.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length)
    (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : Nonempty (K.S (zw T₁.length)) → ∀ sI t, φ sI t ≠ 0 → K.par (zw TI.length) sI = 0)
    (Cm : Matrix (K.S (zw (T₁ ++ T₂).length)) (K.S []) ℂ) :
    readTriple M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper
          (midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ * Cm)) =
      gapSigned BI.par B₂.par
        (readPair M xfer roots conj keep positive d lxfer hpc hper T₁ T₂ B₁ B₂
          (unitColVec M xfer roots conj keep positive d lxfer hpc hper Cm))
        (ZeroWordReading.read M xfer roots conj keep positive d lxfer hpc hper BI
          (unitColVec M xfer roots conj keep positive d lxfer hpc hper φ)) := by
  have := subsingleton_S_nil M xfer roots conj keep positive d lxfer hpc hper K
  ext ⟨⟨r₁, rI⟩, r₂⟩ ⟨⟨t₁, tI⟩, t₂⟩
  rcases isEmpty_or_nonempty (K.S []) with hE | hne
  · simp [readTriple, readPair, gapSigned, unitColVec]
  obtain ⟨o⟩ := hne
  rcases isEmpty_or_nonempty (K.S (zw T₁.length)) with h1 | hne1
  · have : IsEmpty (K.S (zw (T₁ ++ (TI ++ T₂)).length)) :=
      (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂).isEmpty
    have : IsEmpty (K.S (zw (T₁ ++ T₂).length)) :=
      (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂).isEmpty
    simp [readTriple, readPair, gapSigned]
  have hφ' := hφ hne1
  have hcs : ∀ {A : Type} [Fintype A] (Mx : Matrix A (K.S []) ℂ) (s : A),
      unitColVec M xfer roots conj keep positive d lxfer hpc hper Mx s = Mx s o :=
    fun Mx s => Fintype.sum_subsingleton _ o
  simp only [readTriple, readPair, gapSigned, Matrix.of_apply, hcs, ZeroWordReading.read, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, midCol_mul_apply]
  rw [← (split3E M xfer roots conj keep positive d lxfer hpc hper K T₁ TI T₂).symm.sum_comp,
    ← (split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_subsingleton _ o]
  refine sum_triple_mul_eq _ _ _ (fun sI => φ sI o) (fun sI => BI.ker sI rI tI)
    (fun a b => Cm ((split2E M xfer roots conj keep positive d lxfer hpc hper K T₁ T₂).symm ((a, o), b)) o)
    (fun a => B₁.ker a r₁ t₁) (fun b => B₂.ker b r₂ t₂) fun sI h0 => ?_
  have hpI := BI.ker_par sI rI tI (right_ne_zero_of_mul h0)
  rw [hφ' sI o (left_ne_zero_of_mul h0)] at hpI
  exact ksg_triple_eq _ _ _ _ _ (zmod2_eq_of_add_eq_zero hpI.symm)


/-! ### The column carried along `T₁` is even -/

/-- A sign `(-1)^{|x|}` equal to the parity sign of `y` has `x = y`. -/
theorem eq_of_neg_one_pow_val_eq_sgn {x y : ZMod 2} (h : (-1 : ℂ) ^ x.val = ksg y) : x = y := by
  rcases SymPlGH.Algebra.Super.zmod2_cases x with rfl | rfl <;>
    rcases SymPlGH.Algebra.Super.zmod2_cases y with rfl | rfl
  · rfl
  · rw [SymPlGH.Algebra.Super.sgn_one, ZMod.val_zero, pow_zero] at h; norm_num at h
  · rw [SymPlGH.Algebra.Super.sgn_zero, ZMod.val_one, pow_one] at h; norm_num at h
  · rfl

/-- **The column carried along `T₁` is even** (Theorem 13.32, the readings of maps are even): when the reading of
`1_{T₁} ⊗_𝒩 z` at the cut is `1 ⊗ φ`, a map of the calculus, the entries of `φ` vanish at odd coordinates, as soon as
the super space of the word of `T₁` has a point. -/
theorem carriedColumn_par {ι : Type} (T₁ TI : List ι) (z : LL k (zw TI.length) → ℂ)
    (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI z φ)
    (hF : liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw T₁.length) e)
        (vecCol M xfer roots conj keep positive d lxfer hpc R _ z) ∈
      (Kc).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length))
    (a : K.S (zw T₁.length)) (sI : K.S (zw TI.length)) (t : K.S []) (h : φ sI t ≠ 0) :
    K.par (zw TI.length) sI = 0 := by
  have hev := congrFun (congrFun (K.even _ hF) ((K.split (zw T₁.length) (zw TI.length)).symm (a, sI)))
    ((K.split (zw T₁.length) []).symm (a, t))
  rw [hφ] at hev
  simp only [parityOpS, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul] at hev
  rw [K.par_split, K.par_split, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    par_S_nil M xfer roots conj keep positive d lxfer hpc hper K t, add_zero] at hev
  have h1 : (-1 : ℂ) ^ (K.par (zw T₁.length) a + K.par (zw TI.length) sI).val =
      (-1 : ℂ) ^ (K.par (zw T₁.length) a).val := (mul_left_cancel₀ h (by rw [hev]; ring)).symm
  have hs : ∀ x : ZMod 2, (-1 : ℂ) ^ x.val = ksg x := fun x => by
    rcases SymPlGH.Algebra.Super.zmod2_cases x with rfl | rfl
    · rw [SymPlGH.Algebra.Super.sgn_zero, ZMod.val_zero, pow_zero]
    · rw [SymPlGH.Algebra.Super.sgn_one, ZMod.val_one, pow_one]
  rw [hs, hs, SymPlGH.Algebra.Super.sgn_add] at h1
  have h2 : ksg (K.par (zw TI.length) sI) = 1 := by
    have hne : ksg (K.par (zw T₁.length) a) ≠ 0 := by
      unfold SymPlGH.Algebra.Super.sgn; split_ifs <;> norm_num
    exact mul_left_cancel₀ hne (by rw [h1, mul_one])
  rw [← SymPlGH.Algebra.Super.sgn_zero, ← hs, ← hs] at h2
  exact eq_of_neg_one_pow_val_eq_sgn (h2.trans (hs 0))

/-! ### The readings of the letters and of the words -/

/-- **The reading of one letter** through the signed image: `J` an isometry from the coordinates of the algebra `Sg`
of the cut piece onto the signed image in the super space of `𝖠₀`, carrying the parity `par` of the coordinates of
`Sg` to that of `K`, and `ab` the split of the coordinates of `Sg` as pairs (row, column) of `S = ℂ^{p|q}`, adding
the parities (Lemma 15.72(ii), `exists_pqChart_ab`); the matrix of a vector `v` is `Jᴴ v` read through `ab`. -/
def letterReading {p q N : ℕ} (J : Matrix (K.S [Z₀]) (Fin N) ℂ) (par : Fin N → ZMod 2)
    (ab : Fin N ≃ (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q))
    (hab : ∀ i, par i = pqPar p q (ab i).1 + pqPar p q (ab i).2)
    (hJ : parityOpS (K.par [Z₀]) * J = J * Matrix.diagonal fun i => ksg (par i)) :
    ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K 1 where
  W := Fin p ⊕ Fin q
  par := pqPar p q
  ker s := Matrix.of fun x y => star (J s (ab.symm (x, y)))
  ker_par s x y h := by
    have hJs : J s (ab.symm (x, y)) ≠ 0 := fun h0 => h (by simp [h0])
    have h1 := congrFun (congrFun hJ s) (ab.symm (x, y))
    simp only [parityOpS, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have h2 : (-1 : ℂ) ^ (K.par [Z₀] s).val = ksg (par (ab.symm (x, y))) :=
      mul_left_cancel₀ hJs (by rw [mul_comm, h1])
    rw [hab, Equiv.apply_symm_apply] at h2
    exact eq_of_neg_one_pow_val_eq_sgn h2

/-- **The reading of a letter followed by a word**: the matrices of the letter and of the word side by side, through
the splitting of `K`, with the Koszul sign `(-1)^{|t₁| (|r| + |t|)}`. -/
def consReading {n : ℕ} (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K 1)
    (B : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K n) :
    ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K (n + 1) where
  W := B₁.W × B.W
  par r := B₁.par r.1 + B.par r.2
  ker s := Matrix.of fun r t => ksg (B₁.par t.1 * (B.par r.2 + B.par t.2)) *
    B₁.ker (K.split (zw 1) (zw n) s).1 r.1 t.1 * B.ker (K.split (zw 1) (zw n) s).2 r.2 t.2
  ker_par s r t h := by
    have h1 : B₁.ker (K.split (zw 1) (zw n) s).1 r.1 t.1 ≠ 0 := fun h0 => h (by
      rw [Matrix.of_apply, h0]; ring)
    have h2 : B.ker (K.split (zw 1) (zw n) s).2 r.2 t.2 ≠ 0 := fun h0 => h (by
      rw [Matrix.of_apply, h0]; ring)
    have hs := K.par_split (zw 1) (zw n) s
    change K.par (zw 1 ++ zw n) s = _
    rw [hs, B₁.ker_par _ _ _ h1, B.ker_par _ _ _ h2]
    ring

/-- **The reading of the empty word**: the one-point space, every coordinate read as `1`. -/
def nilReading : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K 0 where
  W := Unit
  par _ := 0
  ker _ := 1
  ker_par s _ _ _ := by
    change K.par [] s = _
    rw [par_S_nil M xfer roots conj keep positive d lxfer hpc hper K s, add_zero]

/-- **The letterwise reading of a word**: the readings of its letters, side by side with the Koszul signs (the
coordinates of `End(S_1) ⊗ ⋯ ⊗ End(S_n)` read as matrices of `S_1 ⊗ ⋯ ⊗ S_n`). -/
def wordReading : (L : List (ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K 1)) →
    ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K L.length
  | [] => nilReading M xfer roots conj keep positive d lxfer hpc hper
  | B :: L => consReading M xfer roots conj keep positive d lxfer hpc hper B (wordReading L)

/-- **The reading of a letter exists** (Lemma 15.72(ii)): for a graded-simple standard algebra `Sg` of dimension
`r²` on the signed image, with the parity of `K` carried to the diagonal parity of `Sg` by `J`, there are `p + q = r`,
a chart of `Sg` as `End(ℂ^{p|q})` and a split `ab` of the coordinates adding the parities; the reading of a vector
`v` is `Jᴴ v` read through `ab`. -/
theorem exists_letterReading {Sg : SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra} (hA : Sg.GradedSimple)
    (hstd : Sg.Standard) {r : ℕ} (hr : 0 < r) (hN : Sg.N = r ^ 2) (J : Matrix (K.S [Z₀]) (Fin Sg.N) ℂ)
    (par : Fin Sg.N → ZMod 2) (hγ : Sg.γ = Matrix.diagonal fun i => ksg (par i))
    (hJ : parityOpS (K.par [Z₀]) * J = J * Sg.γ) :
    ∃ p q : ℕ, p + q = r ∧ Nonempty (PQChart Sg p q) ∧
      ∃ (ab : Fin Sg.N ≃ (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q))
        (hab : ∀ i, par i = pqPar p q (ab i).1 + pqPar p q (ab i).2),
        ∀ v : K.S (zw 1) → ℂ,
          ZeroWordReading.read M xfer roots conj keep positive d lxfer hpc hper
              (letterReading M xfer roots conj keep positive d lxfer hpc hper J par ab hab (hγ ▸ hJ)) v =
            Matrix.of fun x y => (Jᴴ *ᵥ v) (ab.symm (x, y)) := by
  obtain ⟨p, q, hpq, hch, ab, hab⟩ := exists_pqChart_ab hA hstd hr hN par (Equiv.refl _) hγ
  refine ⟨p, q, hpq, hch, ab, hab, fun v => ?_⟩
  ext x y
  simp only [ZeroWordReading.read, letterReading, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Lemma 15.76, the matrix form -/

/-- The column of a multiple of a vector is the multiple of its column. -/
theorem vecCol_smul (U : List (LiftObj M xfer roots conj keep positive d hpc)) (c : ℂ) (v : LL k U → ℂ) :
    vecCol M xfer roots conj keep positive d lxfer hpc R U (c • v) =
      c • vecCol M xfer roots conj keep positive d lxfer hpc R U v := by
  ext p r
  simp only [vecCol, Matrix.of_apply, Matrix.mulVec_smul, Pi.smul_apply, Matrix.smul_apply]

/-- The matrix of a multiple of a vector of `T₁ T_I T₂` is the multiple of its matrix. -/
theorem readTriple_smul {ι : Type} (T₁ TI T₂ : List ι)
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (BI : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K TI.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length) (c : ℂ)
    (Cm : Matrix (K.S (zw (T₁ ++ (TI ++ T₂)).length)) (K.S []) ℂ) :
    readTriple M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper (c • Cm)) =
      c • readTriple M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper Cm) := by
  ext r t
  simp only [readTriple, unitColVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.mul_sum]
  ring

variable {u : (Z₀).L → ℂ}

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.76 ((T3) insertion), the matrix form**, at the family of Lemma 15.67(a), from the family statement
`Lemma1576Family` (clauses (i) to (iii)): let `a` be a system of labelled arcs on `T_I`, with `a^* a = ϰ` times the
cut `ẽ` reached after `T₁`, `z` the vector of `E_arc = ϰ⁻¹ a a^*`, `x′` the vector of `T_I` carried along `T₁` to
`z`, and `φ` its column in the coordinates `K` at `e` carried along `T₁`. Let `B₁`, `B_I`, `B₂` be readings of the
words of `T₁`, `T_I` and `T₂` as matrices (at the letters, the coordinates of `Sg = End(S)` read through `ab`,
`letterReading`, `wordReading`), in which the vector of `E_arc` has the matrix `ψψ^*`. Then for every vector `x` of
`T₁ T₂` at `e` (the vector of `X`):
* the vector of `ins(X) = (1 ⊗ a ⊗ 1) X (1 ⊗ a^* ⊗ 1)` is `ϰ` times the inserted vector `x″`;
* the matrix at `e` of that vector is `ϰ (ψψ^* ⊗ ω_e(X))`, carried to the order of the points by the signed
  exchanges. -/
theorem lemma_15_76_iv_of_family (O : OuterOpening (shoreFamily M))
    (hfam : Lemma1576Family M xfer roots conj keep positive d lxfer hpc hper R (u := u) O)
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → InNumberedC M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    (hΘ : pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a)
    {κ : ℂ} (hκ : κ ≠ 0) {et : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hea : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))) e)
    (het : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    {z : LL k (zw TI.length) → ℂ}
    (hz : pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z = κ⁻¹ • (a * aᴴ))
    (T₁ T₂ : List (Cs.X pieceSort)) (x' : LL k (zw TI.length) → ℂ)
    (hrun : (leftMulR (frobRegAlg R) e ⊗ₖ
        (1 : Matrix (strType q (doubledWord T₁.length)) (strType q (doubledWord T₁.length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R T₁ =
      pieceString M xfer roots conj keep positive d lxfer hpc R T₁ *
        numRightString M xfer roots conj keep positive d lxfer hpc R T₁.length et)
    (hT : pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg R) e ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
            (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI TI T₂
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z))
    (hee : regAlgProd (frobRegAlg R) e e = e)
    (hact : ∀ U, wordRight M xfer roots conj keep positive d lxfer hpc R U e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U e)
    (hprod : ∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (Kc).maps X X' → g ∈ (Kc).maps Y Y' →
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f g ∈ (Kc).maps (X ++ Y) (X' ++ Y'))
    (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI x' φ)
    (hx : vecCol M xfer roots conj keep positive d lxfer hpc R _ x ∈ (Kc).maps [] (zw (T₁ ++ T₂).length))
    (hz' : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (vecCol M xfer roots conj keep positive d lxfer hpc R _ x'))
    (hF : liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw T₁.length) e)
        (vecCol M xfer roots conj keep positive d lxfer hpc R _ x') ∈
      (Kc).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length))
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (BI : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K TI.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length)
    (ψ : BI.W → ℂ)
    (hψ : ZeroWordReading.read M xfer roots conj keep positive d lxfer hpc hper BI
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper φ) = Matrix.vecMulVec ψ (star ψ)) :
    insM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI T₂ a
        (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ T₂) x) =
      κ • pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x') ∧
    readTriple M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper
          (K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
            (vecCol M xfer roots conj keep positive d lxfer hpc R _
              (κ • insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x')))) =
      κ • gapSigned BI.par B₂.par
        (readPair M xfer roots conj keep positive d lxfer hpc hper T₁ T₂ B₁ B₂
          (unitColVec M xfer roots conj keep positive d lxfer hpc hper
            (K.ω [] (zw (T₁ ++ T₂).length) (vecCol M xfer roots conj keep positive d lxfer hpc R _ x))))
        (Matrix.vecMulVec ψ (star ψ)) := by
  obtain ⟨-, hii, hiii⟩ := hfam hSc ha hΘ hκ he hea het haa hz T₁ T₂ x' hrun hT
  refine ⟨hii x, ?_⟩
  have hcol := hiii hee hact K hprod x φ hφ hx hz' hF
  rw [vecCol_smul, LinearMap.map_smul, hcol, readTriple_smul, ← hψ]
  congr 1
  exact readTriple_midCol M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂ φ
    (fun ⟨a₁⟩ sI t h => carriedColumn_par M xfer roots conj keep positive d lxfer hpc hper T₁ TI x' φ hφ hF a₁ sI t h)
    _

end SymPlGH.Paper.Section15Steps
