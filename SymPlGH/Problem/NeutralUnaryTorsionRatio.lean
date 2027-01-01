module

public import SymPlGH.Problem.Original.OriginalProportionalUniformity
public import SymPlGH.Core.FieldSubgroupValueChange
public import SymPlGH.Core.SupportedProductHom
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Torsion ratios of neutral paid unaries

A finite unary generates a finitely generated subgroup of field units.
Replacing its free coordinates by distinct positive rational primes is
an exact product interpolation. If the unary is constant on proportional
classes, public nonhardness forces the images of its nonzero values to
agree. Thus their original ratios have finite order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement (IsTuringHard)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Core SymPlGH.Reduction.Exact
open scoped Classical

variable {I K : Type} [Field K]

def unitOrOne (f : I → K) (i : I) : Kˣ :=
  if live : f i ≠ 0 then Units.mk0 (f i) live else 1

/-- The nonzero values of a finite unary generate this group of units. -/
def unaryValueGroup (f : I → K) : Subgroup Kˣ :=
  Subgroup.closure (Set.range (unitOrOne f))

def unaryEntry (f : I → K) (i : I) : unaryValueGroup f :=
  ⟨unitOrOne f i, Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem unaryEntry_val (f : I → K) (i : I) (live : f i ≠ 0) :
    ((unaryEntry f i).val : K) = f i := by
  simp only [unaryEntry, unitOrOne, dite_eq_left live, Units.val_mk0]

/-- Every multiplicative change of the nonzero values of a paid unary
is paid jointly with the original typed language. -/
def unaryCharacterAppendStructuredFiniteQuery [Algebra ℚ K]
    {q b u dt dimension : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop)
    (T : Fin u → Fin dt → Prop) (mark : Fin u) (φ : unaryValueGroup (U mark) →* Kˣ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B (appendOne T (T mark))))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B (appendOne T (T mark)) g} =>
        totalEvaluation M (extendedUnaries (appendOne U
          (fieldValueChange (unaryValueGroup (U mark)) φ ∘ U mark)) D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let f := U mark
  let G := unaryValueGroup f
  let v := fieldValueChange G φ ∘ f
  apply domainUnaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1) D B T
    (T mark) v mark (fun _ => id)
  · intro i zero
    simp only [v, Function.comp_apply, show f i = 0 from zero, fieldValueChange_zero]
  · apply SymPlGH.hasProductMaps_of_supportedGroupHom f v G (unaryEntry f)
      (unaryEntry_val f) φ
    intro i live
    change (φ (unaryEntry f i) : K) = fieldValueChange G φ (f i)
    rw [← unaryEntry_val f i live, fieldValueChange_unit G φ]

/-- Under public nonhardness, any two nonzero entries of a paid
class-constant unary on a zero-free block have a root-of-unity ratio. -/
theorem paidZeroFreeBlock_classUnary_rootRatio
    {q b u dt hostColours : ℕ}
    (P : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop)
    (T : Fin u → Fin dt → Prop) (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark rowTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (x : D rowTag) (y : D colTag), M original x.val y.val ≠ 0)
    (neutral : ∀ x y : D rowTag,
      FlatRowsProportional (fun (i : D rowTag) (j : D colTag) =>
        F.complexEmbedding (M original i.val j.val)) x y →
      U mark x.val = U mark y.val)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ IsTuringHard P) (x y : D rowTag)
    (xLive : U mark x.val ≠ 0) (yLive : U mark y.val ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (U mark x.val / U mark y.val) ^ k = 1 := by
  let : CharZero F.K := F.charZero
  let f := U mark
  let G := unaryValueGroup f
  let : Finite (Set.range (unitOrOne f)) := (Set.finite_range _).to_subtype
  let : Group.FG G := Subgroup.instIsMulFGSubtypeMemClosureOfFiniteElem _
  obtain ⟨Torsion, Free, torsionFinite, freeFinite, prime, primePrime, exponent, ⟨split⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let : Fintype Torsion := torsionFinite
  let : Fintype Free := freeFinite
  let (t : Torsion) : NeZero (prime t ^ exponent t) := ⟨(pow_pos (primePrime t).pos _).ne'⟩
  let φ := splitPositiveFieldCharacter (F := F.K) Free split
  let changeValue := fieldValueChange G φ
  let mark' := Fin.last u
  let V := appendOne U (changeValue ∘ f)
  let T' := appendOne T (T mark)
  let S := {i : Fin q // i ∈ D rowTag ∧ V mark' i ≠ 0}
  let e := (Fintype.equivFin S).symm
  let weight (i : Fin (Fintype.card S)) : ℝ :=
    (((splitPositiveRationalCharacter Free split (unaryEntry f (e i).val) : ℚˣ) : ℚ) : ℝ)
  have read (i : Fin q) : V mark' i = changeValue (f i) := by simp only [V, mark', appendOne_aux, Function.comp_apply]
  have readLive (i : Fin q) (h : f i ≠ 0) : V mark' i = (φ (unaryEntry f i) : F.K) := by
    rw [read, ← unaryEntry_val f i h]
    exact fieldValueChange_unit G φ (unaryEntry f i)
  have reads (i : Fin (Fintype.card S)) : F.complexEmbedding (V mark' (e i).val) = (weight i : ℂ) := by
    have live : f (e i).val ≠ 0 := by
      intro zero
      exact (e i).property.2 (by rw [read, zero, show changeValue 0 = 0 from fieldValueChange_zero G φ])
    rw [readLive _ live, show (φ (unaryEntry f (e i).val) : F.K) =
      (((splitPositiveRationalCharacter Free split (unaryEntry f (e i).val) : ℚˣ) : ℚ) : F.K)
      from splitPositiveFieldCharacter_value Free split _]
    simp only [weight, map_ratCast, Complex.ofReal_ratCast]
  have positive (i : Fin (Fintype.card S)) : 0 < weight i :=
    Rat.cast_pos.mpr (splitPositiveRationalCharacter_pos Free split _)
  have neutral' (i j : Fin (Fintype.card S))
      (related : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : D colTag,
        F.complexEmbedding (M original (e i).val a.val) =
          c * F.complexEmbedding (M original (e j).val a.val)) : weight i = weight j := by
    apply Complex.ofReal_injective
    rw [← reads i, ← reads j, read, read]
    exact congrArg (F.complexEmbedding ∘ changeValue)
      (neutral ⟨(e i).val, (e i).property.1⟩ ⟨(e j).val, (e j).property.1⟩ related)
  have markPlaced' : T' mark' rowTag := by simpa only [T', mark', appendOne_aux] using markPlaced
  have constant := paidZeroFreeBlock_uniformProportionalRowUnary P F M V D B T'
    original mark' rowTag colTag placed markPlaced' zeroFree e weight reads
    (fun i => (positive i).le) neutral'
    (available.comp (unaryCharacterAppendStructuredFiniteQuery F.planarHomBasis M U D B T mark φ))
    notHard
  let x' : S := ⟨x.val, x.property, by rw [readLive _ xLive]; exact Units.ne_zero _⟩
  let y' : S := ⟨y.val, y.property, by rw [readLive _ yLive]; exact Units.ne_zero _⟩
  have eqValue : V mark' x.val = V mark' y.val := by
    apply F.complexEmbedding.injective
    have h := (reads (e.symm x')).trans
      ((congrArg Complex.ofReal (constant (e.symm x') (e.symm y'))).trans (reads (e.symm y')).symm)
    simpa only [Equiv.apply_symm_apply, x', y'] using h
  have eqUnits : φ (unaryEntry f x.val) = φ (unaryEntry f y.val) := by
    apply Units.val_injective
    rw [readLive _ xLive, readLive _ yLive] at eqValue
    exact eqValue
  have order := (splitPositiveFieldCharacter_eq_iff (F := F.K) Free split _ _).mp eqUnits
  obtain ⟨k, positiveK, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp order
  refine ⟨k, positiveK, ?_⟩
  have readPower := congrArg (fun v : G => (v.val : F.K)) hpow
  simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_div, Units.val_div_eq_div_val,
    Subgroup.coe_one, Units.val_one, unaryEntry_val f x.val xLive, unaryEntry_val f y.val yLive] using readPower

end SymPlGH.TwoSorted
