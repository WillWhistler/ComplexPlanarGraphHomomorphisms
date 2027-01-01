module

public import SymPlGH.Core.SupportedRegularCoefficientAlgebra
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Exact matrix units of a supported regular product

The coefficient split supplies matrix-unit columns. An exact support
projection ensures that their complex span is the physical regular
carrier, since each column of the projection is a coefficient point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {K X H : Type*} [Field K] [Algebra K ℂ]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

local notation "emb" => algebraMap K ℂ

variable {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (laws : SupportedUnitalProduct P m η)
variable (E : Matrix X H ℂ) (iso : Eᴴ*E=1) (range : E*Eᴴ=P)
variable (m₀ : Matrix X (X × X) K) (mRead : m₀.map (algebraMap K ℂ) = m)
  (η₀ : Matrix X Unit K) (ηRead : η₀.map (algebraMap K ℂ) = η)

local notation "A" => SupportedRegularAlgebra laws E iso range
local notation "B" => supportedRegularCoefficientAlgebra laws E iso range m₀ mRead η₀ ηRead
local notation "point" => laws.pointChart E iso range
local notation "coeff" => supportedRegularCoefficientPoint laws E iso range m₀ mRead η₀ ηRead

def elementary {r : ℕ} (d : Fin r → ℕ) (a : Fin r) (i j : Fin (d a)) :
    ∀ b : Fin r, Matrix (Fin (d b)) (Fin (d b)) K :=
  Pi.single a (Matrix.single i j 1)

omit [Algebra K ℂ] in
theorem elementary_ne_zero {r : ℕ} (d : Fin r → ℕ) (a : Fin r) (i j : Fin (d a)) :
    elementary (K := K) d a i j ≠ 0 := by
  intro eq
  have read := congrArg (fun M : ∀ b : Fin r, Matrix (Fin (d b)) (Fin (d b)) K => M a i j) eq
  simp [elementary] at read

omit [Algebra K ℂ] in
theorem elementary_mul {r : ℕ} (d : Fin r → ℕ) (a : Fin r) (i j u v : Fin (d a)) :
    elementary (K := K) d a i j * elementary d a u v =
      if j = u then elementary d a i v else 0 := by
  by_cases join : j = u
  · subst u
    funext b
    by_cases same : b=a
    · subst b
      simp [elementary,Pi.mul_apply]
    · simp [elementary,Pi.mul_apply,Pi.single_eq_of_ne same]
  · rw [ite_eq_right join]
    funext b
    by_cases same : b=a
    · subst b
      simp [elementary,Pi.mul_apply,Matrix.single_mul_single_of_ne _ _ _ _ join]
    · simp [elementary,Pi.mul_apply,Pi.single_eq_of_ne same]

omit [Algebra K ℂ] in
theorem elementary_mul_of_ne {r : ℕ} (d : Fin r → ℕ)
    (a b : Fin r) (different : a ≠ b) (i j : Fin (d a)) (u v : Fin (d b)) :
    elementary (K := K) d a i j * elementary d b u v = 0 := by
  funext c
  by_cases same : c=a
  · subst c
    simp [elementary,Pi.mul_apply,Pi.single_eq_of_ne different]
  · simp [elementary,Pi.mul_apply,Pi.single_eq_of_ne same]

omit [Algebra K ℂ] in
theorem elementary_diagonal_sum {r : ℕ} (d : Fin r → ℕ) :
    (∑ a, ∑ i, elementary (K := K) d a i i) = 1 := by
  funext a
  rw [Finset.sum_apply,Finset.sum_eq_single a]
  · simp only [Finset.sum_apply,elementary,Pi.single_eq_same,Pi.one_apply]
    exact Matrix.sum_single_one
  · intro b _ off
    simp [elementary,Finset.sum_apply,Pi.single_eq_of_ne (Ne.symm off)]
  · simp

omit [Algebra K ℂ] in
theorem elementary_expansion {r : ℕ} (d : Fin r → ℕ)
    (M : ∀ b : Fin r, Matrix (Fin (d b)) (Fin (d b)) K) :
    (∑ a, ∑ i, ∑ j, M a i j • elementary d a i j) = M := by
  funext a
  rw [Finset.sum_apply,Finset.sum_eq_single a]
  · simp only [Finset.sum_apply,Pi.smul_apply,elementary,Pi.single_eq_same]
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using (Matrix.matrix_eq_sum_single (M a)).symm
  · intro b _ off
    simp [elementary,Finset.sum_apply,Pi.single_eq_of_ne (Ne.symm off)]
  · simp

/-- Algebraic matrix units on the physical regular carrier. The
laws give their exact product in the actual ambient coordinates. -/
structure EmbeddedRegularMatrixUnits {K X : Type*} [Field K] [Fintype X]
    (embed : K →+* ℂ) (P : Matrix X X ℂ) (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) where
  blocks : ℕ
  width : Fin blocks → ℕ
  positive : ∀ a, 0 < width a
  column : (a : Fin blocks) → Fin (width a) → Fin (width a) → Matrix X Unit K
  nonzero : ∀ a i j, (column a i j).map embed ≠ 0
  resolves : (∑ a, ∑ i, (column a i i).map embed) = η
  same : ∀ a (i j u v : Fin (width a)),
    m * columnTensor ((column a i j).map embed) ((column a u v).map embed) =
      if j=u then (column a i v).map embed else 0
  different : ∀ a b, a ≠ b → ∀ (i j : Fin (width a)) (u v : Fin (width b)),
    m * columnTensor ((column a i j).map embed) ((column b u v).map embed) = 0
  span : Submodule.span ℂ (Set.range (fun s : Σ a, Fin (width a) × Fin (width a) =>
    (column s.1 s.2.1 s.2.2).map embed)) = frobeniusSupportedPoints P

set_option synthInstance.maxHeartbeats 80000 in
/-- Realize a split of the smaller coefficient algebra as matrix-unit
columns on the original physical carrier. -/
def embeddedRegularMatrixUnitsOfSplit
    (P₀ : Matrix X X K) (pRead : P₀.map emb = P)
    {r : ℕ} (d : Fin r → ℕ) (positive : ∀ a, 0 < d a)
    (split : B ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K) :
    EmbeddedRegularMatrixUnits emb P m η := by
  let B' : Subalgebra K A := B
  let unit (a : Fin r) (i j : Fin (d a)) : B' := split.symm (elementary d a i j)
  let v : B' →+ Matrix X Unit ℂ :=
    (frobeniusSupportedPoints P).subtype.toAddMonoidHom.comp
      ((point).toLinearMap.toAddMonoidHom.comp B'.val.toAddMonoidHom)
  have vApply (x : B') : v x = (point x.val).val := rfl
  have vScale (c : K) (x : B') : v (c • x) = emb c • v x := by
    change (point (c • x.val)).val = emb c • (point x.val).val
    rw [← smul_one_smul ℂ c x.val,Algebra.smul_def c (1 : ℂ),mul_one,map_smul,
      Submodule.coe_smul]
  let column (a : Fin r) (i j : Fin (d a)) := coeff (unit a i j)
  have read (a i j) : (column a i j).map emb = (point (unit a i j).val).val :=
    supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead _
  have mulRead (x y : B') :
      (point (x*y).val).val = m * columnTensor (point x.val).val (point y.val).val :=
    laws.pointChart_mul E iso range x.val y.val
  refine ⟨r,d,positive,column,?_,?_,?_,?_,?_⟩
  · intro a i j zero
    rw [read] at zero
    have pointZero : point (unit a i j).val = point (0 : A) :=
      Subtype.ext (by simpa only [map_zero,Submodule.coe_zero] using zero)
    have algebraZero : unit a i j = 0 := Subtype.ext ((point).injective pointZero)
    apply elementary_ne_zero (K := K) d a i j
    simpa only [unit,split.apply_symm_apply,map_zero] using congrArg split algebraZero
  · have sum : (∑ a, ∑ i, unit a i i) = 1 := by
      apply split.injective
      simp only [unit,map_sum,split.apply_symm_apply,map_one,elementary_diagonal_sum]
    have eq := congrArg v sum
    simp only [map_sum] at eq
    simpa only [read,vApply,Subalgebra.coe_one,laws.pointChart_one] using eq
  · intro a i j u v
    rw [read,read,← mulRead]
    have prod : unit a i j * unit a u v = if j=u then unit a i v else 0 := by
      apply split.injective
      simp only [unit,map_mul,split.apply_symm_apply,apply_ite (f := split),map_zero,elementary_mul]
    rw [prod]
    split <;> simp only [read,map_zero,Subalgebra.coe_zero,Submodule.coe_zero]
  · intro a b distinct i j u v
    rw [read,read,← mulRead]
    have prod : unit a i j * unit b u v = 0 := by
      apply split.injective
      simp only [unit,map_mul,split.apply_symm_apply,map_zero,elementary_mul_of_ne d a b distinct]
    simp only [prod,Subalgebra.coe_zero,map_zero,Submodule.coe_zero]
  · let U := Submodule.span ℂ (Set.range (fun s : Σ a, Fin (d a) × Fin (d a) =>
      (column s.1 s.2.1 s.2.2).map emb))
    have intoCarrier : U ≤ frobeniusSupportedPoints P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,i,j⟩,rfl⟩
      change (column a i j).map emb ∈ frobeniusSupportedPoints P
      rw [read]
      exact (point (unit a i j).val).property
    have coefficientMem (x : B') : (point x.val).val ∈ U := by
      have sum : (∑ a, ∑ i, ∑ j, split x a i j • unit a i j) = x := by
        apply split.injective
        simp only [unit,map_sum,map_smul,split.apply_symm_apply,elementary_expansion]
      have eq := congrArg v sum
      simp only [map_sum,vScale] at eq
      change v x ∈ U
      rw [← eq]
      apply Submodule.sum_mem
      intro a _
      apply Submodule.sum_mem
      intro i _
      apply Submodule.sum_mem
      intro j _
      have single : v (unit a i j) ∈ U :=
        Submodule.subset_span ⟨⟨a,i,j⟩,read a i j⟩
      exact U.smul_mem _ single
    refine le_antisymm intoCarrier ?_
    intro v hv
    have idem : P*P=P := by
      rw [← range, Matrix.mul_assoc E, ← Matrix.mul_assoc Eᴴ E, iso,Matrix.one_mul]
    have basisPoint (i : X) : P.submatrix id (fun _ : Unit => i) ∈ U := by
      let z : frobeniusSupportedPoints P := ⟨P.submatrix id (fun _ : Unit => i), by
        change P * P.submatrix id (fun _ : Unit => i) = _
        ext j u
        cases u
        exact congrArg (fun M : Matrix X X ℂ => M j i) idem⟩
      let x : B' := ⟨(point).symm z, P₀.submatrix id (fun _ : Unit => i), by
        rw [(point).apply_symm_apply]
        change (P₀.map emb).submatrix id (fun _ : Unit => i) = P.submatrix id (fun _ : Unit => i)
        rw [pRead]⟩
      have member := coefficientMem x
      simpa only [x,LinearEquiv.apply_symm_apply,z] using member
    have sum : (∑ i : X, v i () • P.submatrix id (fun _ : Unit => i)) = P * v := by
      ext j u
      cases u
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,id_eq,
        Matrix.mul_apply,mul_comm]
    change P*v=v at hv
    rw [← hv,← sum]
    exact U.sum_mem (fun i _ => U.smul_mem _ (basisPoint i))

/-- Under the embedding, the column of the embedded regular matrix units at `(a, i, j)` is the
    point of the matrix unit at `(i, j)` in block `a`. -/
theorem embeddedRegularMatrixUnits_of_split_column
    (P₀ : Matrix X X K) (pRead : P₀.map emb = P)
    {r : ℕ} (d : Fin r → ℕ) (positive : ∀ a, 0 < d a)
    (split : B ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K)
    (a : Fin r) (i j : Fin (d a)) :
    ((embeddedRegularMatrixUnitsOfSplit laws E iso range m₀ mRead η₀ ηRead
      P₀ pRead d positive split).column a i j).map emb =
      (point (split.symm (Pi.single a (Matrix.single i j 1))).val).val :=
  supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead _

include laws E iso range m₀ mRead η₀ ηRead in
/-- Select a full family of matrix units over the algebraically
closed coefficient field. Neither a split chart over the complex
numbers nor algebraicity of a prechosen gauge is required. -/
theorem exists_embeddedRegularMatrixUnits [IsAlgClosed K]
    (P₀ : Matrix X X K) (pRead : P₀.map emb = P)
    (dagger : SpecialDaggerFrobeniusMatrix m η P)
    (conjugate : K →+* K) (readConj : ∀ c, emb (conjugate c) = star (emb c)) :
    Nonempty (EmbeddedRegularMatrixUnits emb P m η) := by
  obtain ⟨r,d,nonzero,⟨split⟩⟩ := supportedRegularCoefficientAlgebra_split
    laws E iso range m₀ mRead η₀ ηRead dagger conjugate readConj
  exact ⟨embeddedRegularMatrixUnitsOfSplit laws E iso range m₀ mRead η₀ ηRead P₀ pRead d
    (fun a => Nat.pos_of_ne_zero (nonzero a).out) split⟩

end SymPlGH.CopyPartition
