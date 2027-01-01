module

public import SymPlGH.Core.SupportedRegularCoefficientAlgebra
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Trace

/-!
# Regular trace over the exact coefficient field

The exact point read identifies the coefficient algebra with
all fixed columns of the exact projection. The ambient left
action and the regular multiplication have the same trace,
by the linear inclusion and projection of those columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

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
local notation "coeff" => supportedRegularCoefficientPointLinear laws E iso range m₀ mRead η₀ ηRead
local notation "action" => supportedRegularCoefficientLeftAction laws E iso range m₀ mRead η₀ ηRead

omit [Fintype X] [DecidableEq X] in
private theorem pointMap_injective :
    Function.Injective (fun z : Matrix X Unit K => z.map emb) :=
  Matrix.map_injective (emb).injective

variable (P₀ : Matrix X X K) (readP : P₀.map (algebraMap K ℂ) = P)

include readP in
/-- The smaller coefficient algebra contains every exact fixed column of
the projection. The point read determines that element uniquely. -/
theorem supportedRegularCoefficientPoint_range :
    Set.range coeff = {v : Matrix X Unit K | P₀ * v = v} := by
  have read (a : B) : (coeff a).map emb = (point a.val).val :=
    supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead a
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    change P₀ * coeff a = coeff a
    apply pointMap_injective
    change (P₀ * coeff a).map emb = (coeff a).map emb
    rw [Matrix.map_mul,readP,read]
    exact (point a.val).property
  · intro hv
    change P₀*v=v at hv
    let inProgram : frobeniusSupportedPoints P := ⟨v.map emb,by
      change P * v.map emb = v.map emb
      rw [← readP,← Matrix.map_mul,hv]⟩
    let a : B := ⟨(point).symm inProgram,v,by rw [(point).apply_symm_apply]⟩
    refine ⟨a,pointMap_injective ?_⟩
    change (coeff a).map emb = v.map emb
    rw [read]
    change (point ((point).symm inProgram)).val = v.map emb
    rw [(point).apply_symm_apply]

omit [Algebra K ℂ] in
private theorem matrixColumn_trace {M : Matrix X X K} :
    LinearMap.trace K (Matrix X Unit K) (mulLeftLinearMap Unit K M) = M.trace := by
  let entries : Matrix X Unit K ≃ₗ[K] (X → K) :=
    { toFun := fun v i => v i ()
      invFun := fun f i _ => f i
      left_inv := by intro v; ext i j; cases j; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have conj : entries.conj (mulLeftLinearMap Unit K M) = M.toLin' := by
    apply LinearMap.ext
    intro v
    rfl
  rw [← LinearMap.trace_conj' (mulLeftLinearMap Unit K M) entries,conj,Matrix.trace_toLin'_eq]

include readP in
set_option backward.isDefEq.respectTransparency false in
/-- The trace of the exact left action on the regular representation
is the regular algebra trace. The compressed complex representation
reads the same trace through the coefficient embedding. -/
theorem supportedRegularCoefficientRepresentation_trace
    (idem : P₀*P₀=P₀) (a : B) :
    a.val.val.trace = emb (LinearMap.trace K B (Algebra.lmul K B a)) := by
  let B' : Subalgebra K A := B
  let : AddCommGroup B' := (Subalgebra.toRing B').toAddCommGroup
  let : Module K B' := inferInstance
  change a.val.val.trace = emb (LinearMap.trace K B' (Algebra.lmul K B' a))
  have read (x : B') : (coeff x).map emb = (point x.val).val :=
    supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead x
  let M := action a
  have mapM : M.map emb = extendSupportedOperator E a.val.val :=
    supportedRegularCoefficientLeftAction_map laws E iso range m₀ mRead η₀ ηRead a
  have right : M*P₀=M := by
    apply Matrix.map_injective (emb).injective
    change (M*P₀).map emb = M.map emb
    rw [Matrix.map_mul,mapM,readP]
    exact (extendSupportedOperator_supported E P iso range a.val.val).2
  have product (b : B') : M * coeff b = coeff (a*b) := by
    apply pointMap_injective
    change (M*coeff b).map emb = (coeff (a*b)).map emb
    rw [Matrix.map_mul,mapM,read,read]
    change extendSupportedOperator E a.val.val * (extendSupportedOperator E b.val.val * η) =
      extendSupportedOperator E (a.val.val*b.val.val) * η
    rw [extendSupportedOperator_mul E iso,Matrix.mul_assoc]
  let c : B' →ₗ[K] Matrix X Unit K := coeff
  let inj : Function.Injective c :=
    supportedRegularCoefficientPoint_injective laws E iso range m₀ mRead η₀ ηRead
  let cIso := LinearEquiv.ofInjective c inj
  have rangeEq := supportedRegularCoefficientPoint_range laws E iso range m₀ mRead η₀ ηRead P₀ readP
  let projected := (mulLeftLinearMap Unit K P₀).codRestrict (LinearMap.range c) (by
    intro v
    change P₀ * v ∈ Set.range coeff
    rw [rangeEq]
    change P₀ * (P₀*v) = P₀*v
    rw [← Matrix.mul_assoc,idem])
  let back := cIso.symm.toLinearMap.comp projected
  have backRead (v : Matrix X Unit K) : c (back v) = P₀*v := by
    exact congrArg Subtype.val (cIso.apply_symm_apply (projected v))
  have retract : back.comp c = LinearMap.id := by
    apply LinearMap.ext
    intro b
    apply inj
    change c (back (c b)) = c b
    rw [backRead]
    change c b ∈ {v : Matrix X Unit K | P₀ * v = v}
    rw [← rangeEq]
    exact ⟨b,rfl⟩
  let multiply := Algebra.lmul K B' a
  have full : (c.comp multiply).comp back = mulLeftLinearMap Unit K M := by
    apply LinearMap.ext
    intro v
    change c (a * back v) = M*v
    rw [← show M * c (back v) = c (a * back v) from product _,backRead,← Matrix.mul_assoc,right]
  have restricted : back.comp (c.comp multiply) = multiply := by
    rw [← LinearMap.comp_assoc,retract,LinearMap.id_comp]
  let : Module.Free K B' := Module.Free.of_divisionRing K B'
  let : FiniteDimensional K B' := supportedRegularCoefficientAlgebra_finiteDimensional
    laws E iso range m₀ mRead η₀ ηRead
  have swap : LinearMap.trace K (Matrix X Unit K) ((c.comp multiply).comp back) =
      LinearMap.trace K B' (back.comp (c.comp multiply)) :=
    LinearMap.trace_comp_comm' (R := K) (M := Matrix X Unit K) (N := B')
      back (c.comp multiply)
  have exactTrace : M.trace = LinearMap.trace K B' multiply := by
    rw [← matrixColumn_trace,← full,swap,restricted]
  calc
    _ = (extendSupportedOperator E a.val.val).trace := by
      rw [extendSupportedOperator,Matrix.trace_mul_comm,← Matrix.mul_assoc,iso,Matrix.one_mul]
    _ = emb M.trace := by
      rw [← mapM]
      symm
      simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
    _ = _ := congrArg emb exactTrace

end SymPlGH.CopyPartition
