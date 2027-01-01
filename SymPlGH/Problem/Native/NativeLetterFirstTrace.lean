module

public import SymPlGH.Core.Matrix.MatrixHostCentralizer
public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup

/-!
# Trace the first original signed cut

The original carrier stays on the left of the retained source
and target words. The genuine pairing closes it on that same
side, keeping the original order of every retained port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH SymPlGH.NativeOwner CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X U V : Type} [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {w : Fin a → Bool} {u : Fin b → Bool} {v : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {t : Fin c → R.PortCurrent}
  {A : NativePacketCut R emb w p X} {B : NativePacketCut R emb u q U} {C : NativePacketCut R emb v t V}
  {f : Matrix (X × V) (X × U) ℂ}

local notation "Void" => (empty R emb)
local notation "Id[" T "]" => (1 : Matrix T T ℂ)
local notation "Pair" => pairingRow Id[X]

theorem traceFirst_read (f : Matrix (X × V) (X × U) ℂ) :
    let cup := (Pairᴴ ⊗ₖ Id[U]).submatrix (Equiv.prodAssoc X X U).symm (Equiv.uniqueProd U Unit).symm
    let crossing := (Id[X] ⊗ₖ f).submatrix (Equiv.prodAssoc X X V) id
    let cap := (Pair ⊗ₖ Id[V]).submatrix (Equiv.uniqueProd V Unit).symm id
    cap * (crossing * cup) = traceFirstFactor f := by
  dsimp only
  have enclose (i j : X) (y : V) (x : U) :
      ((Id[X] ⊗ₖ f).submatrix (Equiv.prodAssoc X X V) id *
        (Pairᴴ ⊗ₖ Id[U]).submatrix (Equiv.prodAssoc X X U).symm (Equiv.uniqueProd U Unit).symm)
        ((i,j),y) x = f (j,y) (i,x) := by
    rw [Matrix.mul_apply]
    change (∑ k : X × (X × U), (Id[X] i k.1 * f (j,y) k.2) *
      (star (Id[X] k.1 k.2.1) * Id[U] k.2.2 x)) = _
    have term (k l : X) (z : U) : (Id[X] i k * f (j,y) (l,z)) * (star (Id[X] k l) * Id[U] z x) =
        if i = k then if k = l then if z = x then f (j,y) (l,z) else 0 else 0 else 0 := by
      by_cases first : i = k <;> by_cases second : k = l <;> by_cases last : z = x <;>
        simp [Matrix.one_apply,first,second,last]
    simp only [Fintype.sum_prod_type,term]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ off
      simp [Ne.symm off]
    · simp
  ext y x
  rw [traceFirstFactor_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [enclose,Matrix.submatrix_apply,Equiv.uniqueProd_symm_apply,Matrix.kronecker_apply,
    pairingRow,Matrix.one_apply,id_eq,ite_mul,one_mul,zero_mul]
  simp

/-- Close the common first letter through its genuine opposite ends.
The retained input and output may be different occupied cuts. -/
def partialTraceFirst (F : (A.tensor B).PaidMap (A.tensor C) f)
    (control : CheckerboardEncoderControl R side colour emb) :
    B.PaidMap C (traceFirstFactor f) := by
  let cap := A.genuineCap control
  have ratio : emb (1 : P.field.K) =
      star (((Void).gauge / (A.dual.tensor A).gauge : ℂˣ) : ℂ) *
        (((Void).gauge / (A.dual.tensor A).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) = star (↑((1 : ℂˣ) / (A.gauge⁻¹ * A.gauge)) : ℂ) *
      (↑((1 : ℂˣ) / (A.gauge⁻¹ * A.gauge)) : ℂ)
    simp
  let cup := cap.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 ratio
  let start := ((cup.tensor (identity B)).associateOutputRight).removeEmptyInputLeft
  let crossing := (((identity A.dual).tensor F).associateOutputLeft)
  let stop := (cap.tensor (identity C)).removeEmptyOutputLeft
  let closed := (start.series crossing).series stop
  refine ⟨closed.placed,closed.scale,closed.read.trans (congrArg (fun m =>
    B.multiplier C closed.scale • (C.chart * m * B.chartᴴ)) ?_)⟩
  exact traceFirst_read f

/-- Normalizing the trace multiplies its recorded field payment
by the dimension of the original carrier. -/
def normalizedTraceFirst [Nonempty X] (F : (A.tensor B).PaidMap (A.tensor C) f)
    (control : CheckerboardEncoderControl R side colour emb) :
    B.PaidMap C ((Fintype.card X : ℂ)⁻¹ • traceFirstFactor f) := by
  let folded := F.partialTraceFirst control
  let k : P.field.K := Fintype.card X
  have mass : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X))
  have live : k ≠ 0 := by
    intro vanishes
    apply mass
    simpa [k] using congrArg emb vanishes
  let pay := folded.scale * Units.mk0 k live
  refine ⟨folded.placed,pay,?_⟩
  rw [folded.read, Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  apply congrArg (· • (C.chart * traceFirstFactor f * B.chartᴴ))
  simp only [multiplier,pay,Units.val_mul,Units.val_mk0,map_mul,k,map_natCast]
  rw [mul_right_comm (emb (folded.scale : P.field.K)) (Fintype.card X : ℂ),
    mul_assoc, mul_inv_cancel₀ mass,mul_one]

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
