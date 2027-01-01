module

public import SymPlGH.Problem.Native.NativeNeutralProbeCode
public import SymPlGH.Core.Checkerboard.CheckerboardUniformAtom
public import SymPlGH.Core.SplitExpectationUniformAtom
public import SymPlGH.Core.SplitExpectationAtomChannel

/-!
# The paid vacuum of the occupied fine code

The original uniform state selects one atom of the common
anchored expectation. Its normalized code read uses an integer
ratio in the original coefficient field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.SupportedAnchoredExpectation

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  {J : Matrix (Fin n → Fin l ⊕ Fin r) (I × I) ℂ}
  {E : Matrix (I × I) (I × I) ℂ}

local notation "embed" => P.field.complexEmbedding

/-- Apply the placed commutant projection to the uniform two-leg
state on the same original chart. -/
theorem exists_paidVacuumState (iso : Jᴴ * J = 1)
    (G : SupportedAnchoredExpectation (I := I) R word current J E)
    (D : SplitExpectationModel I E) (one : ∀ a, D.multiplicity a = 1)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word current current J J)
    (empty : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ)
    (unit : (Matrix.of (fun _ _ => 1) : Matrix (I × I) Unit ℂ) ∈
      R.currentCodeMapBank Fin.elim0 word 0 current empty J) :
    ∃ root : Fin D.blockCount,
      (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
      (Matrix.of fun p (_ : Unit) => entries (D.codeAtom root) p) ∈
        R.currentCodeMapBank Fin.elim0 word 0 current empty J := by
  let P₀ := D.codeAtom
  have kraus : E = normalizedGramChannel (checkerboardCodeAtomFactor P₀) 1 :=
    D.normalizedGramChannel_codeAtoms one
  have fixed : normalizedGramChannel (checkerboardCodeAtomFactor P₀) 1 *ᵥ
      (1 : I × I → ℂ) = 1 := by rw [← kraus]; exact G.uniform
  obtain ⟨i,line⟩ := exists_checkerboardUniformAtom P₀ D.codeAtom_hermitian D.codeAtom_mul D.codeAtom_sum fixed
  let _ : CharZero P.field.K := P.field.charZero
  let β : P.field.K := (Fintype.card I : P.field.K) / (D.size i : P.field.K)
  have bLive : β ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr (D.size_pos i).ne')
  let V : Matrix (I × I) Unit ℂ := Matrix.of fun p _ => entries (P₀ i) p
  have product : D.commutantChannel * (Matrix.of (fun _ _ => 1) : Matrix (I × I) Unit ℂ) = embed β • V := by
    ext p j
    change (D.commutantChannel *ᵥ (1 : I × I → ℂ)) p = (embed β) * entries (P₀ i) p
    rw [D.commutantChannel_mulVec_uniformAtom i one line]
    simp only [β,P₀,map_div₀,map_natCast,Pi.smul_apply,smul_eq_mul]
  have paid := R.currentCodeMapBank_series (B := J) (by convert iso) unit code
  rw [product] at paid
  obtain ⟨C,s,sLive,read⟩ := paid
  refine ⟨i,line,C,s*β,mul_ne_zero sLive bLive,?_⟩
  rw [read, Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_mul]

end SymPlGH.TwoSorted.SupportedAnchoredExpectation
