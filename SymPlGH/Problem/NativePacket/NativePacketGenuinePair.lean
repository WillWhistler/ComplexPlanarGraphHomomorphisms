module

public import SymPlGH.Problem.NativePacket.NativePacketMate
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.NativeSource.NativeSourceOneProjectedCup
public import SymPlGH.Core.Native.NativeBankTraceForward

/-!
# The genuine pairing on the same signed word

Bending the original occupied identity gives its ordered cup.
The cap is the field adjoint of the bend of the dual identity.
Both use the original currents, including nonzero port charges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

abbrev emptyCut := empty R embed

/-- The original identity sewn into its genuine word cup, with
the original cut on the left and the signed dual on the right. -/
def genuineCup (A : NativePacketCut R embed u p X) :
    (emptyCut (R := R) (embed := embed)).PaidMap (A.tensor A.dual) (pairingRow (1 : Matrix X X ℂ))ᴴ := by
  have cupValue : (pairingRow (1 : Matrix X X ℂ))ᴴ = Matrix.of fun (y,x) (_ : Unit) => (1 : Matrix X X ℂ) y x := by
    ext ⟨y,x⟩ ⟨⟩
    by_cases agrees : y = x <;> simp [pairingRow,Matrix.one_apply,agrees]
  rw [cupValue]
  exact A.projectedCup

theorem word_rev_rev : (u ∘ Fin.rev) ∘ Fin.rev = u := by
  funext i
  simp only [Function.comp_apply,Fin.rev_rev]

theorem currents_rev_rev : (fun j : Fin n => -(-p j.rev.rev)) = p := by
  funext i
  simp only [Fin.rev_rev,neg_neg]

theorem dual_chart_twice (A : NativePacketCut R embed u p X) : A.dual.dual.chart = A.chart := by
  ext x i
  simp only [NativePacketCut.dual,reverseDualProbeChart,Matrix.of_apply,star_star]
  rw [show (x ∘ Fin.rev) ∘ Fin.rev = x by funext j; simp only [Function.comp_apply,Fin.rev_rev]]

/-- Close the original dual and word in that order. The gauge
of the paired cut is one and the field factor is the adjoint
of the original projector scale. -/
def genuineCap (A : NativePacketCut R embed u p X) (control : CheckerboardEncoderControl R side colour embed) :
    (A.dual.tensor A).PaidMap (emptyCut (R := R) (embed := embed)) (pairingRow (1 : Matrix X X ℂ)) := by
  let cup := A.dual.genuineCup
  let cupRaw := cup.placed.castOutputWord
    (congrArg (Fin.append (u ∘ Fin.rev)) (word_rev_rev (u := u)))
    (congrArg (Fin.append (fun i => -p i.rev)) (currents_rev_rev (p := p)))
  let pay := Units.map control.conjugate.toMonoidHom cup.scale
  refine ⟨cupRaw.adjoint control.mirror,pay,?_⟩
  have raw : cupRaw.table = cup.placed.table := by
    ext y x
    exact table_castOutputWord cup.placed _ _ _ _
  rw [table_map_adjoint _ _ _ control.edge control.left control.right,raw,cup.read]
  have cupGauge :
      (emptyCut (R := R) (embed := embed)).multiplier (A.dual.tensor A.dual.dual) cup.scale =
        embed (cup.scale : P.field.K) := by
    change embed (cup.scale : P.field.K) * (((A.gauge⁻¹ * (A.gauge⁻¹)⁻¹) / 1 : ℂˣ) : ℂ) = _
    simp
  have capGauge : (A.dual.tensor A).multiplier (emptyCut (R := R) (embed := embed)) pay = embed (pay : P.field.K) := by
    change embed (pay : P.field.K) * ((1 / (A.gauge⁻¹ * A.gauge) : ℂˣ) : ℂ) = _
    simp
  have chart : (A.dual.tensor A.dual.dual).chart = (A.dual.tensor A).chart :=
    congrArg (orderedProductChart A.dual.chart) (dual_chart_twice A)
  rw [cupGauge,capGauge,chart]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    pay,Units.coe_map,Matrix.mul_assoc]
  change star (embed (cup.scale : P.field.K)) • _ = embed (control.conjugate (cup.scale : P.field.K)) • _
  rw [control.compatible]

end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed u p X}

private theorem identityPair_mate (W : NativePacketPassage A side colour) (x y : X) :
    (∑ a : X, (1 : Matrix X X ℂ) a y • passageBlock W.mate.operatorᴴ a x) =
      ∑ b : X, (1 : Matrix X X ℂ) x b • returningBlock W.operator b y := by
  simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  ext j k
  change star (passageBlock W.operator j k y x) = passageBlock W.operator j k x y
  exact congrFun (congrFun (W.blocks.hermitian j k).eq x) y

/-- The cap on the exact signed dual and old word has its
forward passage square on the original physical carrier. -/
theorem genuineCap_forward (W : NativePacketPassage A side colour) :
    (unitCarrierPassage (H := I))ᴴ * ((1 : Matrix I I ℂ) ⊗ₖ pairingRow (1 : Matrix X X ℂ)) =
      (pairingRow (1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix I I ℂ)) *
        successiveCarrierPassage W.mate.operator W.operator :=
  traceCap_forward _ _ _ W.unitary W.mate.unitary (identityPair_mate W)

end SymPlGH.TwoSorted.NativePacketPassage
