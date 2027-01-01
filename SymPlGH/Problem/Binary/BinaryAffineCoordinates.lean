module

public import SymPlGH.Core.Finite.FiniteSubmoduleCoordinateProjection
public import SymPlGH.Problem.Binary.BinaryAffineLinearSupport

/-!
# Free coordinates for an affine Boolean support with nonzero vacuum

The coordinate equivalence comes from the linear subspace of the
homogeneous support rows. Its selected coordinates are source ports.
Assigning their Boolean values determines exactly one supported word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core

noncomputable section

/-- View a Boolean assignment as a vector over the Boolean field. -/
def binaryWordBitsEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → ZMod 2) where
  toFun := binaryWordBits
  invFun := fun x i => if x i = 0 then 0 else 1
  left_inv := by
    intro x
    have bit : ∀ z : Fin 2, (if (if z = 1 then 1 else 0 : ZMod 2) = 0 then 0 else 1) = z := by
      decide
    funext i
    exact bit (x i)
  right_inv := by
    intro x
    have bit : ∀ z : ZMod 2, (if (if z = 0 then 0 else 1 : Fin 2) = 1 then 1 else 0) = z := by
      decide
    funext i
    exact bit (x i)

/-- Converting bits to a binary word and back gives the bits. -/
@[simp] theorem binaryWordBits_wordBitsEquiv_symm {n : ℕ} (x : Fin n → ZMod 2) :
    binaryWordBits ((binaryWordBitsEquiv n).symm x) = x :=
  (binaryWordBitsEquiv n).apply_symm_apply x

/-- An injective set of literal source ports whose values specify all
supported source words linearly. -/
structure BinaryAffineCoordinateChart {K : Type} [Field K] (f : Statement.Signature K 2) where
  dimension : ℕ
  ports : Fin dimension ↪ Fin f.arity
  lift : (Fin dimension → ZMod 2) →ₗ[ZMod 2] (Fin f.arity → ZMod 2)
  selected : ∀ x i, lift x (ports i) = x i
  support_iff : ∀ word, f.table word ≠ 0 ↔ ∃ x, lift x = binaryWordBits word

/-- A Boolean affine support containing zero has a free-coordinate
chart drawn from the original ordered ports. -/
theorem IsBinaryAffineSupport.exists_coordinateChart {K : Type} [Field K]
    (f : Statement.Signature K 2) (affine : IsBinaryAffineSupport f)
    (vacuum : f.table (fun _ => 0) ≠ 0) : Nonempty (BinaryAffineCoordinateChart f) := by
  obtain ⟨rows, exactRows⟩ := affine
  have rhsZero (row : (Fin f.arity → ZMod 2) × ZMod 2) (mem : row ∈ rows) : row.2 = 0 := by
    have atZero := (exactRows _).mp vacuum row mem
    simpa [binaryAffineRowEval, binaryOneSupport] using atZero.symm
  let L : Submodule (ZMod 2) (Fin f.arity → ZMod 2) := {
    carrier := { x | ∀ row ∈ rows, affineCoefficientLinear row.1 x = 0 }
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy row mem
      rw [map_add, hx row mem, hy row mem, zero_add]
    smul_mem' := by
      intro scale x hx row mem
      rw [map_smul, hx row mem, smul_zero] }
  have member (word : Fin f.arity → Fin 2) : binaryWordBits word ∈ L ↔ f.table word ≠ 0 := by
    change (∀ row ∈ rows, affineCoefficientLinear row.1 (binaryWordBits word) = 0) ↔ _
    rw [exactRows]
    unfold BinaryAffineSupport
    constructor
    · intro equations row mem
      rw [binaryAffineRowEval_eq_coefficientLinear, equations row mem, rhsZero row mem]
    · intro equations row mem
      rw [← binaryAffineRowEval_eq_coefficientLinear, equations row mem, rhsZero row mem]
  obtain ⟨n, ports, coordinates, selected⟩ := exists_submodule_coordinateProjection_linearEquiv L
  let lift := L.subtype.comp coordinates.symm.toLinearMap
  refine ⟨⟨n, ports, lift, ?_, ?_⟩⟩
  · intro x i
    have port := selected (coordinates.symm x) i
    rw [LinearEquiv.apply_symm_apply] at port
    exact port.symm
  · intro word
    constructor
    · intro nonzero
      let point : L := ⟨binaryWordBits word, (member word).mpr nonzero⟩
      refine ⟨coordinates point, ?_⟩
      change (coordinates.symm (coordinates point)).val = _
      rw [LinearEquiv.symm_apply_apply]
    · rintro ⟨x, exactWord⟩
      apply (member word).mp
      rw [← exactWord]
      exact (coordinates.symm x).property

/-- Interpret a free-coordinate vector as its supported ordered word. -/
def BinaryAffineCoordinateChart.word {K : Type} [Field K] {f : Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) (x : Fin chart.dimension → ZMod 2) :
    Fin f.arity → Fin 2 :=
  (binaryWordBitsEquiv f.arity).symm (chart.lift x)

/-- The bits of the word of a coordinate vector `x` of a binary affine chart are the chart's lift
    of `x`. -/
@[simp] theorem BinaryAffineCoordinateChart.bits_word {K : Type} [Field K] {f : Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) (x : Fin chart.dimension → ZMod 2) :
    binaryWordBits (chart.word x) = chart.lift x := binaryWordBits_wordBitsEquiv_symm _

/-- The exact bijection from the free cube to the nonzero source
support. In particular the vacuum and coordinates remain literal. -/
def BinaryAffineCoordinateChart.supportEquiv {K : Type} [Field K] {f : Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) :
    (Fin chart.dimension → ZMod 2) ≃ { word : Fin f.arity → Fin 2 // f.table word ≠ 0 } :=
  Equiv.ofBijective (fun x => ⟨chart.word x, (chart.support_iff _).mpr ⟨x, (chart.bits_word x).symm⟩⟩)
    ⟨by
      intro x y equal
      funext i
      have words := congrArg (fun word : { word // f.table word ≠ 0 } =>
        binaryWordBits word.val (chart.ports i)) equal
      simpa only [chart.bits_word, chart.selected] using words,
     by
      rintro ⟨word, nonzero⟩
      obtain ⟨x, hx⟩ := (chart.support_iff word).mp nonzero
      refine ⟨x, Subtype.ext ?_⟩
      apply (binaryWordBitsEquiv f.arity).injective
      simpa only [binaryWordBitsEquiv, Equiv.coe_fn_mk, chart.bits_word] using hx⟩

end

end SymPlGH.GHStatement
