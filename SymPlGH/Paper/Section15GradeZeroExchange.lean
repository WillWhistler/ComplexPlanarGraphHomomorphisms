module

public import SymPlGH.Paper.Section15GradeZeroProjectionStrings
public import SymPlGH.Paper.Section15StepsLiftsLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The part of grade zero and the exchange of two letters of different sides

For letters `i ≠ j` of different sides and strings `A`, `B`, let `S` be the passage of Lemma 15.26 of the fine
classes of the side `i` through those of the side `j`, juxtaposed with the identities of `A` and `B`. Then `S`
carries the part of grade zero of `A i j B` to that of `A j i B`:

  `P_{A j i B} S = S P_{A i j B}`.

The projection of each side is the contraction of the tables `ϑ` along the labels of the side read on the string
(`sideZeroProj_eq_labelExpOn`), so it is enough that `S` carries each label read on `A i j B` to the label read at
the same letter of `A j i B`. On `A` this holds as `S` is the identity there. At the two letters it is the passage
of a label across a letter of the other side (`finePass_passing`, `finePass_passed`). On `B` the label wire has
passed both letters, in the two orders, and the exchange of the two letters is natural for the passages of the
label wire (`FineCodeData.exch_hom`).

* `juxtId`, `pairSwap`: the juxtaposition of a map with the identity of a string on the left, and the exchange
  of the two letters on `i j B`.
* `labelExp_intertwine`: the contraction of the tables is carried along by any map that carries the label
  matrices of the letters.
* `sideZeroProj_exchange`, `gradeZeroProj_exchange`: `P_{A j i B} S = S P_{A i j B}`, for each side and for `P`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The contraction of the tables is carried along by a map** that carries the label matrices of the letters,
letter by letter, with the same dual flags. -/
theorem labelExp_intertwine (ϑ : κ → κ → κ → ℂ) (z₀ : κ) (S : Matrix Y₂ Y₁ ℂ)
    {w₁ : List (Bool × (κ → Matrix Y₁ Y₁ ℂ))} {w₂ : List (Bool × (κ → Matrix Y₂ Y₂ ℂ))}
    (hw : List.Forall₂ (fun a b => a.1 = b.1 ∧ ∀ x, b.2 x * S = S * a.2 x) w₁ w₂) :
    ∀ (ρ : κ → ℂ) (M₁ : Matrix Y₁ Y₁ ℂ) (M₂ : Matrix Y₂ Y₂ ℂ), M₂ * S = S * M₁ →
      labelExp ϑ z₀ w₂ ρ M₂ * S = S * labelExp ϑ z₀ w₁ ρ M₁ := by
  induction hw with
  | nil =>
    intro ρ M₁ M₂ h
    simp only [labelExp]
    rw [Matrix.smul_mul, Matrix.mul_smul, h]
  | @cons a b w₁ w₂ hab _ ih =>
    intro ρ M₁ M₂ h
    simp only [labelExp]
    rw [Matrix.sum_mul, Matrix.mul_sum, hab.1]
    refine Finset.sum_congr rfl fun x _ => ih _ _ _ ?_
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hab.2 x, Matrix.mul_assoc]

variable {J I Bt : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype Bt] [DecidableEq Bt]

/-- **The exchange of two letters followed by a string**: `E ⊗ 1` on `J × (I × B) ← I × (J × B)`. -/
def pairSwap (E : Matrix (J × I) (I × J) ℂ) : Matrix (J × (I × Bt)) (I × (J × Bt)) ℂ :=
  (E ⊗ₖ (1 : Matrix Bt Bt ℂ)).submatrix (Equiv.prodAssoc J I Bt).symm (Equiv.prodAssoc I J Bt).symm

/-- A sum of products of maps of two letters with maps of the string after them. -/
def pairSum {ζ : Type} [Fintype ζ] (Q : ζ → Matrix (J × I) (J × I) ℂ) (R : ζ → Matrix Bt Bt ℂ) :
    Matrix (J × (I × Bt)) (J × (I × Bt)) ℂ :=
  (∑ z, Q z ⊗ₖ R z).submatrix (Equiv.prodAssoc J I Bt).symm (Equiv.prodAssoc J I Bt).symm

theorem pairSum_pairSwap {ζ : Type} [Fintype ζ] (E : Matrix (J × I) (I × J) ℂ)
    (Q₂ : ζ → Matrix (J × I) (J × I) ℂ) (Q₁ : ζ → Matrix (I × J) (I × J) ℂ) (R : ζ → Matrix Bt Bt ℂ)
    (h : ∀ z, Q₂ z * E = E * Q₁ z) :
    pairSum Q₂ R * pairSwap E = pairSwap E * pairSum Q₁ R := by
  unfold pairSum pairSwap
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_mul]

theorem sum_kron_sum_eq_pairSum {ζ ζ' : Type} [Fintype ζ] [Fintype ζ'] (C : ζ → Matrix J J ℂ)
    (D : ζ → ζ' → Matrix I I ℂ) (R : ζ' → Matrix Bt Bt ℂ) :
    (∑ y, C y ⊗ₖ ∑ z, D y z ⊗ₖ R z) = pairSum (fun z => ∑ y, C y ⊗ₖ D y z) R := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [pairSum, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.sum_apply,
    kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem sum_kron_one_eq_pairSum {ζ : Type} [Fintype ζ] (C : ζ → Matrix J J ℂ) (D : ζ → Matrix I I ℂ) :
    (∑ y, C y ⊗ₖ (D y ⊗ₖ (1 : Matrix Bt Bt ℂ))) =
      pairSum (fun _ : Unit => ∑ y, C y ⊗ₖ D y) (fun _ => (1 : Matrix Bt Bt ℂ)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [pairSum, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.sum_apply,
    kroneckerMap_apply, Finset.sum_mul, Finset.univ_unique, Finset.sum_singleton]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron_one_eq_pairSum (D : Matrix J J ℂ) :
    (D ⊗ₖ (1 : Matrix (I × Bt) (I × Bt) ℂ)) =
      pairSum (fun _ : Unit => D ⊗ₖ (1 : Matrix I I ℂ)) (fun _ => (1 : Matrix Bt Bt ℂ)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [pairSum, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

variable {Z P Q : Type} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem kron_one_comm_one_kron (W : Matrix Z Z ℂ) (Sm : Matrix P Q ℂ) :
    (W ⊗ₖ (1 : Matrix P P ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ Sm) = ((1 : Matrix Z Z ℂ) ⊗ₖ Sm) * (W ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem sum_kron_comm_one_kron {ζ : Type} [Fintype ζ] (C : ζ → Matrix Z Z ℂ) (R₂ : ζ → Matrix P P ℂ)
    (R₁ : ζ → Matrix Q Q ℂ) (Sm : Matrix P Q ℂ) (h : ∀ y, R₂ y * Sm = Sm * R₁ y) :
    (∑ y, C y ⊗ₖ R₂ y) * ((1 : Matrix Z Z ℂ) ⊗ₖ Sm) = ((1 : Matrix Z Z ℂ) ⊗ₖ Sm) * ∑ y, C y ⊗ₖ R₁ y := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h y]

end Generic

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **A map juxtaposed with the identity of a string on its left**, read through `stringAppendEquiv`. -/
def juxtId (A : List FineLetter) {L L' : List FineLetter} (M : Matrix (stringWire d L') (stringWire d L) ℂ) :
    Matrix (stringWire d (A ++ L')) (stringWire d (A ++ L)) ℂ :=
  ((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ M).submatrix (stringAppendEquiv d A L')
    (stringAppendEquiv d A L)

theorem juxtId_nil {L L' : List FineLetter} (M : Matrix (stringWire d L') (stringWire d L) ℂ) :
    juxtId d [] M = M := by
  ext x y
  show (1 : Matrix Unit Unit ℂ) () () * M x y = M x y
  rw [Matrix.one_apply_eq, one_mul]

theorem juxtId_cons (l : FineLetter) (A : List FineLetter) {L L' : List FineLetter}
    (M : Matrix (stringWire d L') (stringWire d L) ℂ) :
    juxtId d (l :: A) M = ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ juxtId d A M :
      Matrix (fineWire d l.1 × stringWire d (A ++ L')) (fineWire d l.1 × stringWire d (A ++ L)) ℂ) := by
  ext ⟨a, x⟩ ⟨a', y⟩
  have h1 : (1 : Matrix (stringWire d (l :: A)) (stringWire d (l :: A)) ℂ) =
      ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ (1 : Matrix (stringWire d A) (stringWire d A) ℂ)) :=
    Matrix.one_kronecker_one.symm
  unfold juxtId
  rw [h1]
  show ((((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ (1 : Matrix (stringWire d A) (stringWire d A) ℂ)) ⊗ₖ M)
      ((a, (stringAppendEquiv d A L' x).1), (stringAppendEquiv d A L' x).2)
      ((a', (stringAppendEquiv d A L y).1), (stringAppendEquiv d A L y).2)) =
    (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) a a' *
      (((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ M) (stringAppendEquiv d A L' x) (stringAppendEquiv d A L y))
  simp only [kroneckerMap_apply]
  ring

/-- The label of the side `b` of a letter of that side, read on it. -/
theorem letterRead_side (b : Bool) (x : Fin (fineCount d b)) : letterRead d (b, false) b x = fineLabel d b x := by
  cases b <;> rfl

theorem placeRead_cons_succ (l : FineLetter) (L : List FineLetter) (k : ℕ) (b : Bool) (x : Fin (fineCount d b)) :
    placeRead d (l :: L) (k + 1) b x = ∑ y, (passageBlock (labelCross d l b) y x)ᴴ ⊗ₖ placeRead d L k b y := rfl

theorem labelCross_false (b' b : Bool) : labelCross d (b', false) b = d.pass b b' := rfl

/-- **Labels read on `A`** are carried by a map juxtaposed with the identity of `A`. -/
theorem placeRead_juxtId_prefix {L L' : List FineLetter} (M : Matrix (stringWire d L') (stringWire d L) ℂ)
    (b : Bool) : ∀ (A : List FineLetter) (k : ℕ), k < A.length → ∀ x : Fin (fineCount d b),
      placeRead d (A ++ L') k b x * juxtId d A M = juxtId d A M * placeRead d (A ++ L) k b x
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | l :: A, 0, _, x => by
    rw [juxtId_cons]
    exact kron_one_comm_one_kron (letterRead d l b x) (juxtId d A M)
  | l :: A, k + 1, hk, x => by
    rw [juxtId_cons]
    exact sum_kron_comm_one_kron (fun y => (passageBlock (labelCross d l b) y x)ᴴ) (fun y => placeRead d (A ++ L') k b y)
      (fun y => placeRead d (A ++ L) k b y) (juxtId d A M)
      (placeRead_juxtId_prefix M b A k (by simp at hk; omega))

/-- **Labels read after `A`** are carried by a map juxtaposed with the identity of `A` when they are carried
by the map. -/
theorem placeRead_juxtId {L L' : List FineLetter} (M : Matrix (stringWire d L') (stringWire d L) ℂ) (b : Bool)
    (k k' : ℕ) (h : ∀ x : Fin (fineCount d b), placeRead d L' k' b x * M = M * placeRead d L k b x) :
    ∀ (A : List FineLetter) (x : Fin (fineCount d b)),
      placeRead d (A ++ L') (A.length + k') b x * juxtId d A M = juxtId d A M * placeRead d (A ++ L) (A.length + k) b x
  | [], x => by
    rw [juxtId_nil]
    simpa only [List.nil_append, List.length_nil, Nat.zero_add] using h x
  | l :: A, x => by
    rw [juxtId_cons]
    have e : ∀ n, (l :: A).length + n = (A.length + n) + 1 := fun n => by simp only [List.length_cons]; omega
    rw [e k', e k]
    exact sum_kron_comm_one_kron (fun y => (passageBlock (labelCross d l b) y x)ᴴ)
      (fun y => placeRead d (A ++ L') (A.length + k') b y) (fun y => placeRead d (A ++ L) (A.length + k) b y)
      (juxtId d A M) (placeRead_juxtId M b k k' h A)

/-- The exchange of the letters `i`, `j` followed by the string `B`. -/
abbrev exchangeTail (i j : Bool) (B : List FineLetter) :
    Matrix (stringWire d ((j, false) :: (i, false) :: B)) (stringWire d ((i, false) :: (j, false) :: B)) ℂ :=
  pairSwap (Bt := stringWire d B) (finePass d i j)

/-- **The label of the first letter**, of the side `i`, read after the exchange on the second letter. -/
theorem placeRead_exchange_first (i j : Bool) (B : List FineLetter) (x : Fin (fineCount d i)) :
    placeRead d ((j, false) :: (i, false) :: B) 1 i x * exchangeTail d i j B =
      exchangeTail d i j B * placeRead d ((i, false) :: (j, false) :: B) 0 i x := by
  have e₂ : placeRead d ((j, false) :: (i, false) :: B) 1 i x =
      pairSum (fun _ : Unit => secondLabel d j i x) (fun _ => (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) := by
    rw [placeRead_cons_succ, labelCross_false]
    show (∑ y, (passageBlock (d.pass i j) y x)ᴴ ⊗ₖ (letterRead d (i, false) i y ⊗ₖ
      (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) = _
    simp only [letterRead_side]
    exact sum_kron_one_eq_pairSum _ _
  have e₁ : placeRead d ((i, false) :: (j, false) :: B) 0 i x =
      pairSum (fun _ : Unit => fineLabel d i x ⊗ₖ (1 : Matrix (fineWire d j) (fineWire d j) ℂ))
        (fun _ => (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) := by
    show letterRead d (i, false) i x ⊗ₖ (1 : Matrix (fineWire d j × stringWire d B) (fineWire d j × stringWire d B) ℂ) = _
    rw [letterRead_side]
    exact kron_one_eq_pairSum _
  rw [e₂, e₁]
  exact pairSum_pairSwap _ _ _ _ fun _ => (finePass_passing d i j x).symm

/-- **The label of the second letter**, of the side `j`, read after the exchange on the first letter. -/
theorem placeRead_exchange_second (i j : Bool) (B : List FineLetter) (x : Fin (fineCount d j)) :
    placeRead d ((j, false) :: (i, false) :: B) 0 j x * exchangeTail d i j B =
      exchangeTail d i j B * placeRead d ((i, false) :: (j, false) :: B) 1 j x := by
  have e₂ : placeRead d ((j, false) :: (i, false) :: B) 0 j x =
      pairSum (fun _ : Unit => fineLabel d j x ⊗ₖ (1 : Matrix (fineWire d i) (fineWire d i) ℂ))
        (fun _ => (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) := by
    show letterRead d (j, false) j x ⊗ₖ (1 : Matrix (fineWire d i × stringWire d B) (fineWire d i × stringWire d B) ℂ) = _
    rw [letterRead_side]
    exact kron_one_eq_pairSum _
  have e₁ : placeRead d ((i, false) :: (j, false) :: B) 1 j x =
      pairSum (fun _ : Unit => secondLabel d i j x) (fun _ => (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) := by
    rw [placeRead_cons_succ, labelCross_false]
    show (∑ y, (passageBlock (d.pass j i) y x)ᴴ ⊗ₖ (letterRead d (j, false) j y ⊗ₖ
      (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) = _
    simp only [letterRead_side]
    exact sum_kron_one_eq_pairSum _ _
  rw [e₂, e₁]
  exact pairSum_pairSwap _ _ _ _ fun _ => (finePass_passed d i j x).symm

/-- **The exchange of two fine wires is natural for the passages of a label wire**: the label wire passing `j`
and then `i`, against `i` and then `j`. -/
theorem labelPass_exchange (b i j : Bool) (z x : Fin (fineCount d b)) :
    (∑ y, (passageBlock (d.pass b j) y x)ᴴ ⊗ₖ (passageBlock (d.pass b i) z y)ᴴ) * finePass d i j =
      finePass d i j * ∑ y, (passageBlock (d.pass b i) y x)ᴴ ⊗ₖ (passageBlock (d.pass b j) z y)ᴴ := by
  have hB : ∀ (w : Bool) (y a : Fin (fineCount d b)),
      (passageBlock (d.pass b w) y a)ᴴ = passageBlock (d.pass b w) y a :=
    fun w y a => (((d.strandCarrier w).magic b).hermitian y a).eq
  simp only [hB]
  have e := d.exch_hom i j b z x
  simp only [CodeFamily.Carrier.tensor_pass] at e
  have e₁ := passageBlock_successiveCarrierPassage ((d.strandCarrier j).pass b) ((d.strandCarrier i).pass b) z x
  have e₂ := passageBlock_successiveCarrierPassage ((d.strandCarrier i).pass b) ((d.strandCarrier j).pass b) z x
  exact (congrArg (· * d.exch i j) e₁).symm.trans (e.trans (congrArg (d.exch i j * ·) e₂))

/-- **Labels read on `B`** after the two letters, carried by the exchange. -/
theorem placeRead_exchange_tail (i j b : Bool) (B : List FineLetter) (m : ℕ) (x : Fin (fineCount d b)) :
    placeRead d ((j, false) :: (i, false) :: B) (m + 2) b x * exchangeTail d i j B =
      exchangeTail d i j B * placeRead d ((i, false) :: (j, false) :: B) (m + 2) b x := by
  have e₂ : placeRead d ((j, false) :: (i, false) :: B) (m + 2) b x =
      pairSum (fun z => ∑ y, (passageBlock (d.pass b j) y x)ᴴ ⊗ₖ (passageBlock (d.pass b i) z y)ᴴ)
        (fun z => placeRead d B m b z) := by
    rw [placeRead_cons_succ]
    simp only [placeRead_cons_succ, labelCross_false]
    exact sum_kron_sum_eq_pairSum _ _ _
  have e₁ : placeRead d ((i, false) :: (j, false) :: B) (m + 2) b x =
      pairSum (fun z => ∑ y, (passageBlock (d.pass b i) y x)ᴴ ⊗ₖ (passageBlock (d.pass b j) z y)ᴴ)
        (fun z => placeRead d B m b z) := by
    rw [placeRead_cons_succ]
    simp only [placeRead_cons_succ, labelCross_false]
    exact sum_kron_sum_eq_pairSum _ _ _
  rw [e₂, e₁]
  exact pairSum_pairSwap _ _ _ _ fun z => labelPass_exchange d b i j z x

theorem readWordOn_cons (Lf : List FineLetter) (b : Bool) (l : FineLetter) (L : List FineLetter) (off : ℕ) :
    readWordOn d Lf b (l :: L) off = if l.1 = b then (l.2, placeRead d Lf off b) :: readWordOn d Lf b L (off + 1)
      else readWordOn d Lf b L (off + 1) := rfl

theorem readWordOn_cons_side (Lf : List FineLetter) (b du : Bool) (L : List FineLetter) (off : ℕ) :
    readWordOn d Lf b ((b, du) :: L) off = (du, placeRead d Lf off b) :: readWordOn d Lf b L (off + 1) := by
  rw [readWordOn_cons]
  simp

theorem readWordOn_cons_other (Lf : List FineLetter) (b b' du : Bool) (h : b' ≠ b) (L : List FineLetter) (off : ℕ) :
    readWordOn d Lf b ((b', du) :: L) off = readWordOn d Lf b L (off + 1) := by
  rw [readWordOn_cons]
  simp [h]

theorem readWordOn_append (Lf : List FineLetter) (b : Bool) : ∀ (D D' : List FineLetter) (off : ℕ),
    readWordOn d Lf b (D ++ D') off = readWordOn d Lf b D off ++ readWordOn d Lf b D' (off + D.length)
  | [], D', off => by simp [readWordOn]
  | l :: D, D', off => by
    have e : off + 1 + D.length = off + (l :: D).length := by simp only [List.length_cons]; omega
    show readWordOn d Lf b (l :: (D ++ D')) off = _
    rw [readWordOn_cons, readWordOn_cons]
    split_ifs
    · rw [readWordOn_append Lf b D D' (off + 1), e]; rfl
    · rw [readWordOn_append Lf b D D' (off + 1), e]

/-- The words of the labels read on two strings at the same places are carried by a map that carries each label
read there. -/
theorem readWordOn_forall₂ {L₁ L₂ : List FineLetter} (b : Bool) (Sm : Matrix (stringWire d L₂) (stringWire d L₁) ℂ) :
    ∀ (D : List FineLetter) (off : ℕ), (∀ n, n < D.length → ∀ x : Fin (fineCount d b),
      placeRead d L₂ (off + n) b x * Sm = Sm * placeRead d L₁ (off + n) b x) →
    List.Forall₂ (fun a c => a.1 = c.1 ∧ ∀ x, c.2 x * Sm = Sm * a.2 x)
      (readWordOn d L₁ b D off) (readWordOn d L₂ b D off)
  | [], _, _ => List.Forall₂.nil
  | l :: D, off, h => by
    have ht : ∀ n, n < D.length → ∀ x : Fin (fineCount d b),
        placeRead d L₂ (off + 1 + n) b x * Sm = Sm * placeRead d L₁ (off + 1 + n) b x := fun n hn x => by
      have := h (n + 1) (by simp only [List.length_cons]; omega) x
      rwa [show off + (n + 1) = off + 1 + n by omega] at this
    rw [readWordOn_cons, readWordOn_cons]
    split_ifs
    · exact List.Forall₂.cons ⟨rfl, fun x => by simpa using h 0 (by simp) x⟩ (readWordOn_forall₂ b Sm D (off + 1) ht)
    · exact readWordOn_forall₂ b Sm D (off + 1) ht

/-- **The projection of each side is carried by the exchange of two letters of different sides.** -/
theorem sideZeroProj_exchange (A B : List FineLetter) (i j : Bool) (hij : i ≠ j) (b : Bool) :
    sideZeroProj d b (A ++ (j, false) :: (i, false) :: B) * juxtId d A (exchangeTail d i j B) =
      juxtId d A (exchangeTail d i j B) * sideZeroProj d b (A ++ (i, false) :: (j, false) :: B) := by
  set L₁ := A ++ (i, false) :: (j, false) :: B with hL₁
  set L₂ := A ++ (j, false) :: (i, false) :: B with hL₂
  set Sm := juxtId d A (exchangeTail d i j B)
  have hA : ∀ n, n < A.length → ∀ x : Fin (fineCount d b),
      placeRead d L₂ (0 + n) b x * Sm = Sm * placeRead d L₁ (0 + n) b x := fun n hn x => by
    rw [Nat.zero_add]
    exact placeRead_juxtId_prefix d (exchangeTail d i j B) b A n hn x
  have hB : ∀ n, n < B.length → ∀ x : Fin (fineCount d b),
      placeRead d L₂ (A.length + 2 + n) b x * Sm = Sm * placeRead d L₁ (A.length + 2 + n) b x := fun n _ x => by
    rw [show A.length + 2 + n = A.length + (n + 2) by omega]
    exact placeRead_juxtId d (exchangeTail d i j B) b (n + 2) (n + 2)
      (fun x => placeRead_exchange_tail d i j b B n x) A x
  have wA := readWordOn_forall₂ d b Sm A 0 hA
  have wB := readWordOn_forall₂ d b Sm B (A.length + 2) hB
  have w : List.Forall₂ (fun a c => a.1 = c.1 ∧ ∀ x, c.2 x * Sm = Sm * a.2 x)
      (sideWordOn d b L₁) (sideWordOn d b L₂) := by
    simp only [sideWordOn, hL₁, hL₂, readWordOn_append, Nat.zero_add]
    refine List.rel_append wA ?_
    by_cases hb : i = b
    · subst hb
      rw [readWordOn_cons_side, readWordOn_cons_other d _ i j false (Ne.symm hij),
        readWordOn_cons_other d _ i j false (Ne.symm hij), readWordOn_cons_side]
      refine List.Forall₂.cons ⟨rfl, fun x => ?_⟩ (by simpa only [Nat.add_assoc] using wB)
      have := placeRead_juxtId d (exchangeTail d i j B) i 0 1 (fun x => placeRead_exchange_first d i j B x) A x
      simpa only [Nat.add_zero] using this
    · have hjb : j = b := by cases i <;> cases j <;> cases b <;> simp_all
      subst hjb
      rw [readWordOn_cons_other d _ j i false hb, readWordOn_cons_side, readWordOn_cons_side,
        readWordOn_cons_other d _ j i false hb]
      refine List.Forall₂.cons ⟨rfl, fun x => ?_⟩ (by simpa only [Nat.add_assoc] using wB)
      have := placeRead_juxtId d (exchangeTail d i j B) j 1 0 (fun x => placeRead_exchange_second d i j B x) A x
      simpa only [Nat.add_zero] using this
  rw [sideZeroProj_eq_labelExpOn, sideZeroProj_eq_labelExpOn]
  exact labelExp_intertwine _ _ Sm w _ _ _ (by rw [Matrix.one_mul, Matrix.mul_one])

/-- The juxtaposition of the passage `strPass d i j` with the identities of `A` and `B` is the exchange of the
two letters juxtaposed with the identity of `A`. -/
theorem juxt_strPass_eq (A B : List FineLetter) (i j : Bool) :
    ((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ
        ((strPass d i j ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
          (stringAppendEquiv d [(j, false), (i, false)] B) (stringAppendEquiv d [(i, false), (j, false)] B))).submatrix
        (stringAppendEquiv d A ([(j, false), (i, false)] ++ B))
        (stringAppendEquiv d A ([(i, false), (j, false)] ++ B)) =
      juxtId d A (exchangeTail d i j B) := by
  show juxtId d A _ = _
  congr 1

/-- **The part of grade zero and the exchange of letters of different sides** (in the proof of Lemma
15.44(iii)): for letters `i ≠ j` of different sides and strings `A`, `B`, the passage `strPass d i j` juxtaposed
with the identities of `A` and `B` carries `P_{A i j B}` to `P_{A j i B}`: `P_{A j i B} S = S P_{A i j B}`. -/
theorem gradeZeroProj_exchange (A B : List FineLetter) (i j : Bool) (hij : i ≠ j) :
    gradeZeroProj d (A ++ (j, false) :: (i, false) :: B) *
        (((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ
          ((strPass d i j ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
            (stringAppendEquiv d [(j, false), (i, false)] B)
            (stringAppendEquiv d [(i, false), (j, false)] B))).submatrix
          (stringAppendEquiv d A ([(j, false), (i, false)] ++ B))
          (stringAppendEquiv d A ([(i, false), (j, false)] ++ B)) :
          Matrix (stringWire d (A ++ (j, false) :: (i, false) :: B)) (stringWire d (A ++ (i, false) :: (j, false) :: B)) ℂ) =
      (((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ
          ((strPass d i j ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
            (stringAppendEquiv d [(j, false), (i, false)] B)
            (stringAppendEquiv d [(i, false), (j, false)] B))).submatrix
          (stringAppendEquiv d A ([(j, false), (i, false)] ++ B))
          (stringAppendEquiv d A ([(i, false), (j, false)] ++ B)) :
          Matrix (stringWire d (A ++ (j, false) :: (i, false) :: B)) (stringWire d (A ++ (i, false) :: (j, false) :: B)) ℂ) *
        gradeZeroProj d (A ++ (i, false) :: (j, false) :: B) := by
  rw [juxt_strPass_eq]
  unfold gradeZeroProj
  rw [Matrix.mul_assoc, sideZeroProj_exchange d A B i j hij true, ← Matrix.mul_assoc,
    sideZeroProj_exchange d A B i j hij false, Matrix.mul_assoc]

end Strings

end SymPlGH.Paper.Section15Steps
