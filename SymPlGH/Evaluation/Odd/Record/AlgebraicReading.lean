module

public import SymPlGH.Decision.RealTest.FixedTablesComplex
public import SymPlGH.Evaluation.Odd.Overlap.Collection

@[expose] public section

attribute [local simp] Function.swap

/-!
# One algebraic reading

See Section 17.

* `AlgPoly f`: a function of finitely many complex entries `w : σ → ℂ` given by a polynomial with algebraic coefficients
  in the entries and their conjugates; closed under constants, entries, conjugates, sums and products.
* `AlgPolyMat F`: matrices of such functions; closed under products, Kronecker products, reindexing, conjugation and
  transposition, so under the site operations `siteKron`, `siteAdj` and the structural site maps.
* `exists_algebraic_transfer`: a complex point has an algebraic point at which every `AlgPoly` identity of the complex
  point holds (the fixed-table corollary).
* `sum_smul_eq_zero_iff_of_gram`: two families of matrices with proportional Gram matrices have the same linear
  relations.
* `exists_algebraic_gram`: readings polynomial in the entries whose Gram matrices take algebraic values at a complex
  point take the same Gram values at an algebraic point, which keeps every other `AlgPoly` identity.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open MvPolynomial
open SymPlGH.Decision.RealTest (AlgC mem_algC conj_mem_algC exists_algebraic_complex_realization)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit siteTrace
  parityOp sgn)
open scoped Kronecker Matrix ComplexOrder

namespace AlgebraicReading

variable {σ : Type}

/-- The entries together with their conjugates: the variables of a polynomial in the entries and their conjugates. -/
def conjPoint (w : σ → ℂ) : σ ⊕ σ → ℂ := Sum.elim w fun i => (starRingEnd ℂ) (w i)

/-- **A function of the entries given by a polynomial with algebraic coefficients** in the entries and their
conjugates. -/
def AlgPoly (f : (σ → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial (σ ⊕ σ) AlgC, ∀ w, f w = eval (conjPoint w) (map (algebraMap AlgC ℂ) P)

/-! ## Closure of the polynomial functions -/

/-- A constant algebraic number is an algebraic polynomial function. -/
theorem algPoly_const (c : ℂ) (hc : IsAlgebraic ℚ c) : AlgPoly (σ := σ) fun _ => c :=
  ⟨C ⟨c, mem_algC.2 hc⟩, fun w => by rw [map_C, eval_C]; rfl⟩

/-- A coordinate function is an algebraic polynomial function. -/
theorem algPoly_entry (i : σ) : AlgPoly fun w => w i :=
  ⟨X (Sum.inl i), fun w => by rw [map_X, eval_X]; rfl⟩

/-- Algebraic polynomial functions are closed under addition. -/
theorem AlgPoly.add {f g : (σ → ℂ) → ℂ} (hf : AlgPoly f) (hg : AlgPoly g) : AlgPoly fun w => f w + g w := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun w => by simp only [map_add, hP w, hQ w]⟩

/-- Algebraic polynomial functions are closed under multiplication. -/
theorem AlgPoly.mul {f g : (σ → ℂ) → ℂ} (hf : AlgPoly f) (hg : AlgPoly g) : AlgPoly fun w => f w * g w := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun w => by simp only [map_mul, hP w, hQ w]⟩

/-- Algebraic polynomial functions are closed under negation. -/
theorem AlgPoly.neg {f : (σ → ℂ) → ℂ} (hf : AlgPoly f) : AlgPoly fun w => -f w := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨-P, fun w => by simp only [map_neg, hP w]⟩

/-- Algebraic polynomial functions are closed under subtraction. -/
theorem AlgPoly.sub {f g : (σ → ℂ) → ℂ} (hf : AlgPoly f) (hg : AlgPoly g) : AlgPoly fun w => f w - g w := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Algebraic polynomial functions are closed under finite sums. -/
theorem algPoly_sum {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (hf : ∀ i ∈ s, AlgPoly (f i)) :
    AlgPoly fun w => ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun w => by simp only [Finset.sum_empty, map_zero]⟩
  | @insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h

/-- Complex conjugation on the algebraic numbers. -/
def conjAlg : AlgC →+* AlgC where
  toFun a := ⟨(starRingEnd ℂ) a, conj_mem_algC a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- Conjugation of algebraic numbers is compatible with complex conjugation under the inclusion into `ℂ`. -/
theorem algebraMap_comp_conjAlg :
    (algebraMap AlgC ℂ).comp conjAlg = (starRingEnd ℂ).comp (algebraMap AlgC ℂ) :=
  RingHom.ext fun _ => rfl

/-- Swapping the two halves of the conjugate point gives the complex conjugate of the point. -/
theorem conjPoint_comp_swap (w : σ → ℂ) : conjPoint w ∘ Sum.swap = (starRingEnd ℂ) ∘ conjPoint w := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => simp [conjPoint]

/-- The complex conjugate of an algebraic polynomial function is an algebraic polynomial function. -/
theorem AlgPoly.conj {f : (σ → ℂ) → ℂ} (hf : AlgPoly f) : AlgPoly fun w => (starRingEnd ℂ) (f w) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨rename Sum.swap (map conjAlg P), fun w => ?_⟩
  show (starRingEnd ℂ) (f w) = _
  rw [hP w, map_rename, eval_rename, map_map, algebraMap_comp_conjAlg, conjPoint_comp_swap, eval_map, eval_map,
    eval₂_comp_left]

/-! ## Matrices of polynomial functions -/

/-- **A matrix of functions of the entries, each given by a polynomial with algebraic coefficients.** -/
def AlgPolyMat {m n : Type} (F : (σ → ℂ) → Matrix m n ℂ) : Prop := ∀ i j, AlgPoly fun w => F w i j

/-- A constant matrix with algebraic entries is an algebraic polynomial matrix. -/
theorem algPolyMat_const {m n : Type} (A : Matrix m n ℂ) (hA : ∀ i j, IsAlgebraic ℚ (A i j)) :
    AlgPolyMat (σ := σ) fun _ => A :=
  fun i j => algPoly_const (A i j) (hA i j)

/-- Algebraic polynomial matrices are closed under products. -/
theorem AlgPolyMat.mul {m n p : Type} [Fintype n] {F : (σ → ℂ) → Matrix m n ℂ} {G : (σ → ℂ) → Matrix n p ℂ}
    (hF : AlgPolyMat F) (hG : AlgPolyMat G) : AlgPolyMat fun w => F w * G w :=
  fun i k => by
    simpa only [Matrix.mul_apply] using algPoly_sum Finset.univ fun j _ => (hF i j).mul (hG j k)

/-- Algebraic polynomial matrices are closed under addition. -/
theorem AlgPolyMat.add {m n : Type} {F G : (σ → ℂ) → Matrix m n ℂ} (hF : AlgPolyMat F) (hG : AlgPolyMat G) :
    AlgPolyMat fun w => F w + G w :=
  fun i j => by simpa only [Matrix.add_apply] using (hF i j).add (hG i j)

/-- Algebraic polynomial matrices are closed under multiplication by an algebraic scalar. -/
theorem AlgPolyMat.smul {m n : Type} {F : (σ → ℂ) → Matrix m n ℂ} (hF : AlgPolyMat F) (c : ℂ)
    (hc : IsAlgebraic ℚ c) : AlgPolyMat fun w => c • F w :=
  fun i j => by simpa only [Matrix.smul_apply, smul_eq_mul] using (algPoly_const c hc).mul (hF i j)

/-- Algebraic polynomial matrices are closed under Kronecker products. -/
theorem AlgPolyMat.kron {m n m' n' : Type} {F : (σ → ℂ) → Matrix m n ℂ} {G : (σ → ℂ) → Matrix m' n' ℂ}
    (hF : AlgPolyMat F) (hG : AlgPolyMat G) : AlgPolyMat fun w => F w ⊗ₖ G w :=
  fun p q => by simpa only [Matrix.kroneckerMap_apply] using (hF p.1 q.1).mul (hG p.2 q.2)

/-- Algebraic polynomial matrices are closed under taking submatrices. -/
theorem AlgPolyMat.submatrix {m n m' n' : Type} {F : (σ → ℂ) → Matrix m n ℂ} (hF : AlgPolyMat F) (r : m' → m)
    (c : n' → n) : AlgPolyMat fun w => (F w).submatrix r c :=
  fun i j => hF (r i) (c j)

/-- Algebraic polynomial matrices are closed under transposition. -/
theorem AlgPolyMat.transpose {m n : Type} {F : (σ → ℂ) → Matrix m n ℂ} (hF : AlgPolyMat F) :
    AlgPolyMat fun w => (F w).transpose :=
  fun i j => hF j i

/-- Algebraic polynomial matrices are closed under entrywise complex conjugation. -/
theorem AlgPolyMat.map_conj {m n : Type} {F : (σ → ℂ) → Matrix m n ℂ} (hF : AlgPolyMat F) :
    AlgPolyMat fun w => (F w).map (starRingEnd ℂ) :=
  fun i j => (hF i j).conj

/-- Algebraic polynomial matrices are closed under conjugate transposition. -/
theorem AlgPolyMat.conjTranspose {m n : Type} {F : (σ → ℂ) → Matrix m n ℂ} (hF : AlgPolyMat F) :
    AlgPolyMat fun w => (F w)ᴴ :=
  fun i j => (hF j i).conj

/-- The identity matrix is an algebraic polynomial matrix. -/
theorem algPolyMat_one {m : Type} [DecidableEq m] : AlgPolyMat (σ := σ) fun _ => (1 : Matrix m m ℂ) :=
  algPolyMat_const 1 fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

/-- **The trace of a product of matrices of polynomial functions is a polynomial function.** -/
theorem AlgPolyMat.trace_mul {m n : Type} [Fintype m] [Fintype n] {F : (σ → ℂ) → Matrix m n ℂ}
    {G : (σ → ℂ) → Matrix n m ℂ} (hF : AlgPolyMat F) (hG : AlgPolyMat G) : AlgPoly fun w => (F w * G w).trace := by
  simpa only [Matrix.trace, Matrix.diag_apply] using algPoly_sum Finset.univ fun i _ => (hF.mul hG) i i

/-! ## The site operations -/

section Sites

variable {S : SiteAlphabet}

/-- The sign of an element of `ZMod 2` is algebraic. -/
theorem isAlgebraic_sgn (e : ZMod 2) : IsAlgebraic ℚ (sgn ℂ e) := by
  unfold sgn
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_one.neg

/-- Algebraic polynomial site matrices are closed under the site Kronecker product. -/
theorem AlgPolyMat.siteKron {X Y X' Y' : List (Fin S.types)} {F : (σ → ℂ) → SiteMatrix ℂ S X Y}
    {G : (σ → ℂ) → SiteMatrix ℂ S X' Y'} (hF : AlgPolyMat F) (hG : AlgPolyMat G) :
    AlgPolyMat fun w => siteKron (F w) (G w) :=
  (hF.kron hG).submatrix _ _

/-- Algebraic polynomial site matrices are closed under the site adjoint. -/
theorem AlgPolyMat.siteAdj {X Y : List (Fin S.types)} {F : (σ → ℂ) → SiteMatrix ℂ S X Y} (hF : AlgPolyMat F) :
    AlgPolyMat fun w => siteAdj (starRingEnd ℂ) (F w) :=
  hF.transpose.map_conj

/-- The site swap of two types is an algebraic polynomial matrix. -/
theorem algPolyMat_siteSwap (t t' : Fin S.types) : AlgPolyMat (σ := σ) fun _ => siteSwap (S := S) (𝕜 := ℂ) t t' :=
  algPolyMat_const _ fun y x => by
    simp only [siteSwap, Matrix.of_apply]
    split_ifs
    · exact isAlgebraic_sgn _
    · exact isAlgebraic_zero

/-- The site multiplication of a type is an algebraic polynomial matrix. -/
theorem algPolyMat_siteMul (t : Fin S.types) : AlgPolyMat (σ := σ) fun _ => siteMul (S := S) (𝕜 := ℂ) t :=
  algPolyMat_const _ fun y x => by
    simp only [siteMul, Matrix.of_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

/-- The site unit of a type is an algebraic polynomial matrix. -/
theorem algPolyMat_siteUnit (t : Fin S.types) : AlgPolyMat (σ := σ) fun _ => siteUnit (S := S) (𝕜 := ℂ) t :=
  algPolyMat_const _ fun y x => by
    simp only [siteUnit, Matrix.of_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

end Sites

/-! ## The algebraic point -/

/-- **The fixed-table corollary for polynomial functions** (Lemma 17.29): a complex point has an algebraic
point at which every polynomial identity of the complex point, with algebraic coefficients in the entries and their
conjugates, holds. -/
theorem exists_algebraic_transfer [Fintype σ] (z : σ → ℂ) :
    ∃ w : σ → ℂ, (∀ i, IsAlgebraic ℚ (w i)) ∧ ∀ f : (σ → ℂ) → ℂ, AlgPoly f → f z = 0 → f w = 0 := by
  obtain ⟨w, halg, -, hzero⟩ := exists_algebraic_complex_realization z [] (by simp) (by simp)
  refine ⟨w, halg, fun f hf hfz => ?_⟩
  obtain ⟨P, hP⟩ := hf
  rw [hP] at hfz ⊢
  exact hzero _ (fun m => by rw [coeff_map]; exact mem_algC.1 (P.coeff m).2) hfz

/-- **Equal Gram matrices keep the linear relations** (Section 15): two families of matrices whose Gram matrices
`Tr(a_i^* a_j)` and `Tr(b_i^* b_j)` are proportional by a nonzero factor have the same linear relations. -/
theorem sum_smul_eq_zero_iff_of_gram {ι m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (s : Finset ι) (a : ι → Matrix m n ℂ) (b : ι → Matrix m' n' ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, ((a i)ᴴ * a j).trace = κ * ((b i)ᴴ * b j).trace) (c : ι → ℂ) :
    ∑ i ∈ s, c i • a i = 0 ↔ ∑ i ∈ s, c i • b i = 0 := by
  have key : ((∑ i ∈ s, c i • a i)ᴴ * ∑ i ∈ s, c i • a i).trace =
      κ * ((∑ i ∈ s, c i • b i)ᴴ * ∑ i ∈ s, c i • b i).trace := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [h j hj i hi]
    ring
  constructor
  · intro ha
    rw [ha, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero] at key
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 ((mul_eq_zero.1 key.symm).resolve_left hκ)
  · intro hb
    rw [hb, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, mul_zero] at key
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 key

/-- **One algebraic reading for all the Gram values** (Section 15): readings `F t d` of the diagrams `d` of each
type `t`, polynomial in finitely many entries, whose Gram values at a complex point `z` are algebraic numbers, take the
same Gram values at an algebraic point `w`, which also keeps every other polynomial identity of `z`. -/
theorem exists_algebraic_gram [Fintype σ] (z : σ → ℂ) {T : Type} (m n : T → Type) [∀ t, Fintype (m t)]
    [∀ t, Fintype (n t)] (D : T → Type) (F : ∀ t, D t → (σ → ℂ) → Matrix (m t) (n t) ℂ)
    (hF : ∀ t d, AlgPolyMat (F t d)) (gram : ∀ t, D t → D t → ℂ) (halg : ∀ t d d', IsAlgebraic ℚ (gram t d d'))
    (hz : ∀ t d d', ((F t d z)ᴴ * F t d' z).trace = gram t d d') :
    ∃ w : σ → ℂ, (∀ i, IsAlgebraic ℚ (w i)) ∧ (∀ t d d', ((F t d w)ᴴ * F t d' w).trace = gram t d d') ∧
      ∀ f : (σ → ℂ) → ℂ, AlgPoly f → f z = 0 → f w = 0 := by
  obtain ⟨w, hw, htr⟩ := exists_algebraic_transfer z
  refine ⟨w, hw, fun t d d' => ?_, htr⟩
  have hp : AlgPoly fun x => ((F t d x)ᴴ * F t d' x).trace - gram t d d' :=
    ((hF t d).conjTranspose.trace_mul (hF t d')).sub (algPoly_const _ (halg t d d'))
  exact sub_eq_zero.1 (htr _ hp (sub_eq_zero.2 (hz t d d')))

end AlgebraicReading

end SymPlGH.Evaluation.Odd.Record
