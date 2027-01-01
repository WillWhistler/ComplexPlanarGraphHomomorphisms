module

public import SymPlGH.Core.SupportedRegularAlgebra

/-!
# Coefficient descent for a supported regular algebra

An element belongs to the coefficient algebra when its physical
column has coefficients in the embedded field. Multiplication and
adjoint closure are tested on the ambient physical columns, so the
auxiliary orthonormal support coordinates can be chosen over the
complex numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {K X H : Type*} [Field K] [Algebra K ℂ]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

local notation "emb" => algebraMap K ℂ

omit [Fintype X] [DecidableEq X] in
theorem SupportedRegularCoefficientAlgebra.pointMap_injective :
    Function.Injective (fun z : Matrix X Unit K => z.map emb) :=
  fun _ _ eq => Matrix.ext fun i u => (emb).injective
    (congrArg (fun M : Matrix X Unit ℂ => M i u) eq)
open SupportedRegularCoefficientAlgebra

variable {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (laws : SupportedUnitalProduct P m η)
variable (E : Matrix X H ℂ) (iso : Eᴴ*E=1) (range : E*Eᴴ=P)

local notation "A" => SupportedRegularAlgebra laws E iso range
local notation "point" => laws.pointChart E iso range

variable (m₀ : Matrix X (X × X) K) (mRead : m₀.map (algebraMap K ℂ) = m)
  (η₀ : Matrix X Unit K) (ηRead : η₀.map (algebraMap K ℂ) = η)

/-- The algebra cut out by exact coefficients of the physical points. -/
def supportedRegularCoefficientAlgebra : Subalgebra K A where
  carrier := {a | ∃ v : Matrix X Unit K, v.map emb = (point a).val}
  add_mem' := by
    rintro a b ⟨u,readU⟩ ⟨v,readV⟩
    refine ⟨u+v, ?_⟩
    rw [map_add,Submodule.coe_add,← readU,← readV]
    ext i j
    exact (emb).map_add (u i j) (v i j)
  mul_mem' := by
    rintro a b ⟨u,readU⟩ ⟨v,readV⟩
    let uv : Matrix (X × X) Unit K := fun i _ => u i.1 () * v i.2 ()
    have readUV : uv.map emb = columnTensor (point a).val (point b).val := by
      rw [← readU,← readV]
      ext i j
      exact (emb).map_mul (u i.1 ()) (v i.2 ())
    refine ⟨m₀*uv, ?_⟩
    rw [Matrix.map_mul,mRead,readUV,laws.pointChart_mul]
  algebraMap_mem' c := by
    refine ⟨c • η₀, ?_⟩
    have scalar : algebraMap K A c = (emb c) • (1 : A) := by
      rw [IsScalarTower.algebraMap_apply K ℂ A,Algebra.algebraMap_eq_smul_one]
    rw [scalar,map_smul,Submodule.coe_smul,laws.pointChart_one,← ηRead]
    ext i j
    exact (emb).map_mul c (η₀ i j)

local notation "B" => supportedRegularCoefficientAlgebra laws E iso range m₀ mRead η₀ ηRead

/-- Read an exact point in the smaller coefficient field. -/
def supportedRegularCoefficientPoint (a : B) : Matrix X Unit K :=
  Classical.choose a.property

/-- The coefficient point of an element maps under the embedding to the point of the element. -/
theorem supportedRegularCoefficientPoint_map (a : B) :
    (supportedRegularCoefficientPoint laws E iso range m₀ mRead η₀ ηRead a).map emb =
      (point a.val).val :=
  Classical.choose_spec a.property

/-- The exact physical point read as a linear map over the coefficient field. -/
def supportedRegularCoefficientPointLinear : B →ₗ[K] Matrix X Unit K := by
  let v := supportedRegularCoefficientPoint laws E iso range m₀ mRead η₀ ηRead
  have read (a : B) : (v a).map emb = (point a.val).val :=
    supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead a
  exact {
    toFun := v
    map_add' := by
      intro a b
      apply pointMap_injective
      change (v (a+b)).map emb = (v a+v b).map emb
      rw [read]
      change (point (a.val+b.val)).val = _
      rw [map_add,Submodule.coe_add,← read,← read]
      ext i j
      exact ((emb).map_add (v a i j) (v b i j)).symm
    map_smul' := by
      intro c a
      apply pointMap_injective
      change (v (c • a)).map emb = (c • v a).map emb
      rw [read]
      change (point (c • a.val)).val = _
      rw [← smul_one_smul ℂ c a.val,Algebra.smul_def c (1 : ℂ),mul_one]
      change (point ((emb c) • a.val)).val = _
      rw [map_smul,Submodule.coe_smul,← read]
      ext i j
      exact ((emb).map_mul c (v a i j)).symm }

/-- The supported regular coefficient point map is injective. -/
theorem supportedRegularCoefficientPoint_injective :
    Function.Injective (supportedRegularCoefficientPointLinear laws E iso range m₀ mRead η₀ ηRead) := by
  let v := supportedRegularCoefficientPoint laws E iso range m₀ mRead η₀ ηRead
  have read (a : B) : (v a).map emb = (point a.val).val :=
    supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead a
  intro a b eq
  apply Subtype.ext
  apply (point).injective
  apply Subtype.ext
  rw [← read,← read]
  exact congrArg (fun w : Matrix X Unit K => w.map emb) eq

/-- The coefficient algebra is finite-dimensional in its own coordinates. -/
instance supportedRegularCoefficientAlgebra_finiteDimensional :
    FiniteDimensional K B :=
  FiniteDimensional.of_injective
    (supportedRegularCoefficientPointLinear laws E iso range m₀ mRead η₀ ηRead)
    (supportedRegularCoefficientPoint_injective laws E iso range m₀ mRead η₀ ηRead)

local notation "represent" => RingHom.comp (AlgHom.toRingHom (Subalgebra.val A))
  (AlgHom.toRingHom (Subalgebra.val B))

/-- The faithful ambient left action uses exact coefficients even if
the auxiliary compressed basis was chosen over the complex numbers. -/
def supportedRegularCoefficientLeftAction (a : B) : Matrix X X K :=
  let v := supportedRegularCoefficientPoint laws E iso range m₀ mRead η₀ ηRead a
  m₀ * (v ⊗ₖ (1 : Matrix X X K)).submatrix id (fun j => ((),j))

/-- Under the embedding, the left action of `a` on supported regular coefficients is the extended
    supported operator of `a`. -/
theorem supportedRegularCoefficientLeftAction_map (a : B) :
    (supportedRegularCoefficientLeftAction laws E iso range m₀ mRead η₀ ηRead a).map emb =
      extendSupportedOperator E a.val.val := by
  let v := supportedRegularCoefficientPoint laws E iso range m₀ mRead η₀ ηRead a
  have readV := supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead a
  let u : Matrix (X × X) X K := (v ⊗ₖ (1 : Matrix X X K)).submatrix id (fun j => ((),j))
  have readU : u.map emb = insertLeftUnit (point a.val).val := by
    rw [← readV]
    ext ⟨i,j⟩ k
    change emb (v i () * (1 : Matrix X X K) j k) =
      emb (v i ()) * (1 : Matrix X X ℂ) j k
    rw [map_mul]
    congr 1
    by_cases equal : j=k <;> simp [Matrix.one_apply,equal]
  change (m₀ * u).map emb = _
  rw [Matrix.map_mul,mRead,readU]
  exact (IntertwinesRightProduct.eq_leftAction laws.leftUnit
    (extendSupportedOperator_supported E P iso range a.val.val).2 a.val.property).symm

/-- Algebraic columns are closed under the physical adjoint if
the coefficient field contains conjugates of its elements. -/
theorem supportedRegularCoefficientRepresentation_adjoint_closed
    (dagger : SpecialDaggerFrobeniusMatrix m η P)
    (conjugate : K →+* K) (readConj : ∀ c, emb (conjugate c) = star (emb c))
    (a : B) : ∃ b : B, represent b = (represent a)ᴴ := by
  let t : A := ⟨(a.val.val)ᴴ,
    frobeniusRegularMatrixAlgebra_adjoint_mem E P iso range laws.output laws.left_input
      dagger a.val.property⟩
  let T := supportedRegularCoefficientLeftAction laws E iso range m₀ mRead η₀ ηRead a
  have readT : T.map emb = extendSupportedOperator E a.val.val :=
    supportedRegularCoefficientLeftAction_map laws E iso range m₀ mRead η₀ ηRead a
  have readAdj : (T.transpose.map conjugate).map emb = (T.map emb)ᴴ := by
    ext i j
    exact readConj (T j i)
  refine ⟨⟨t,(show t ∈ B from ⟨(T.transpose.map conjugate)*η₀, ?_⟩)⟩,rfl⟩
  rw [Matrix.map_mul,readAdj,readT,ηRead,← extendSupportedOperator_adjoint]
  rfl

/-- Artin–Wedderburn over the coefficient field gives an algebraic
split chart. The chart uses only values in that field. -/
theorem supportedRegularCoefficientAlgebra_split [IsAlgClosed K]
    (dagger : SpecialDaggerFrobeniusMatrix m η P)
    (conjugate : K →+* K) (readConj : ∀ c, emb (conjugate c) = star (emb c)) :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (B ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K) := by
  let fieldAlgebra : Subalgebra K A := B
  change ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
    Nonempty (fieldAlgebra ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K)
  let : FiniteDimensional K fieldAlgebra := supportedRegularCoefficientAlgebra_finiteDimensional
    laws E iso range m₀ mRead η₀ ηRead
  let ρ : fieldAlgebra →+* Matrix H H ℂ := represent
  have faithful : Function.Injective ρ := by
    intro a b same
    exact Subtype.ext (Subtype.ext same)
  have closed (a : fieldAlgebra) : ∃ b : fieldAlgebra, ρ b = (ρ a)ᴴ :=
    supportedRegularCoefficientRepresentation_adjoint_closed laws E iso range m₀ mRead η₀ ηRead
      dagger conjugate readConj a
  exact @embeddedAdjointClosedRepresentation_split H fieldAlgebra _ _ _ K _ _ _ _ ρ faithful closed

end SymPlGH.CopyPartition
