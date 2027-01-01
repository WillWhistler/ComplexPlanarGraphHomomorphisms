module

public import SymPlGH.Problem.Native.NativeNeutralProbeCode
public import SymPlGH.Problem.Placed.PlacedFineUniformPair
public import SymPlGH.Problem.Native.NativeCodeUniformAtomRead
public import SymPlGH.Problem.ProjectionSchurClasses
public import SymPlGH.Core.Native.NativeSameClassProduct
public import SymPlGH.Core.SplitExpectationAtomChannel

/-!
# The flat code on the original fine class chart

The physical sum of squares is the common expectation between
two coordinate COPYs. On a fine class chart one representative
per class reads every coefficient with the same nonzero factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "embed" => P.field.complexEmbedding

namespace NativeNeutralProbeFamily

variable {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (F : NativeNeutralProbeFamily R V)

local notation "site[" i "]" => (fun _ : Fin 1 => F.shore i)
local notation "host[" i "]" => neutralChannelWord (F.shore i)
local notation "pair[" i "]" => orderedProductChart (F.chart i) (F.chart i)

/-- The paid COPY reads the physical sum of atom squares
on the same one-site chart, in the original field. -/
theorem paid_fineCodeSchur (i : Z)
    {E : Matrix (V i × V i) (V i × V i) ℂ}
    (G : SupportedAnchoredExpectation (I := V i) R host[i] 0 pair[i] E)
    (D : SplitExpectationModel (V i) E) (one : ∀ a, D.multiplicity a = 1)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, embed (conj t) = star (embed t))
    (edge : ∀ a b, embed (P.block a b ^ (M.period - 1)) = star (embed (P.block a b)))
    (left : ∀ j a, embed (P.leftFields.get (M.leftLabel j) a) = star (embed (P.leftFields.get j a)))
    (right : ∀ j b, embed (P.rightFields.get (M.rightLabel j) b) = star (embed (P.rightFields.get j b))) :
    (Matrix.of fun a b => (projectionSchurRead D.codeAtom a b : ℂ)) ∈
      R.currentCodeMapBank site[i] site[i] 0 0 (F.chart i) (F.chart i) := by
  let Δ := coordinateCopy (C := V i)
  have pIso := orderedProductChart_isometry _ _ (F.isometry i) (F.isometry i)
  have zeros : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) =
      (0 : Fin 2 → R.PortCurrent) := by
    funext j
    fin_cases j <;> rfl
  have cut : Δ ∈ R.currentCodeMapBank site[i] host[i] 0 0 (F.chart i) pair[i] := by
    simpa only [zeros] using F.copy i
  have product := R.currentCodeMapBank_series (B := pair[i]) (by convert pIso) cut G.placed
  have mate := R.currentCodeMapBank_adjoint M edge left right conj keep cut
  have actual := R.currentCodeMapBank_series (B := pair[i]) (by convert pIso) product mate
  have read : Δᴴ * (E * Δ) = Matrix.of (fun a b => (projectionSchurRead D.codeAtom a b : ℂ)) := by
    ext a b
    rw [coordinateCopy_adjoint_mul_apply, mul_coordinateCopy_apply]
    have e := congrArg (fun M : Matrix (V i × V i) (V i × V i) ℂ => M (a,a) (b,b))
      (D.normalizedGramChannel_codeAtoms one)
    rw [e]
    simp only [normalizedGramChannel,Nat.cast_one,inv_one,one_smul,adjacentChoiOperator,
      Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,projectionSchurRead,
      Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl (fun c _ => Complex.mul_conj' (D.codeAtom c a b))
  rwa [read] at actual

end NativeNeutralProbeFamily

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} {side : Bool}

local notation "site" => (fun _ : Fin 1 => side)
private abbrev Width (s : Finset (Fin q)) := Fin (Fintype.card (Fin q) / s.card)

/-- Finite raw type reads constant modulus on the occupied
matrix entries of an actual fine endomorphism. -/
theorem PlacedFineClassProjection.fineTable_norm_eq
    (A : MaskedHadamardClassNumbering H S) (f : Fin q ↪ (Fin 1 → Fin l ⊕ Fin r))
    {X : Matrix S S ℂ}
    (actual :
      let J := physicalPinChart f * numberedClassIncidence A.row
      X ∈ R.currentCodeMapBank site site 0 0 J J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite)
    {a b c d : S} (live₁ : X a b ≠ 0) (live₂ : X c d ≠ 0) :
    ‖X a b‖ = ‖X c d‖ := by
  let J := physicalPinChart f * numberedClassIncidence A.row
  let rep (a : S) := A.row.symm (A.referenceClass,a)
  let α := hadamardClassScale (Width S)
  let _ : Nonempty (Width S) := ⟨A.referenceClass⟩
  have αLive : α ≠ 0 := by
    intro dead
    have square : α*α = (Fintype.card (Width S) : ℂ)⁻¹ := hadamardClassScale_mul_self
    rw [dead,zero_mul] at square
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) square.symm
  have entry (a b : S) : J (f (rep a)) b = if a = b then α else 0 := by
    have pin (i : Fin q) : physicalPinChart f (f (rep a)) i = if rep a = i then 1 else 0 := by
      simp only [physicalPinChart,Matrix.of_apply,f.injective.eq_iff]
    change (∑ i : Fin q, physicalPinChart f (f (rep a)) i * numberedClassIncidence A.row i b) = _
    simp only [pin,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    change (if (A.row (rep a)).2 = b then α else 0) = _
    rw [show A.row (rep a) = (A.referenceClass,a) from A.row.apply_symm_apply _]
  obtain ⟨G,s,live,table⟩ := actual
  let pins (ab : S × S) := operatorContour (f (rep ab.2)) (f (rep ab.1))
  let coef (ab : S × S) := (α * α) * X ab.1 ab.2
  have read (ab : S × S) : embed (G.gadget.tensor (pins ab)) = embed s * coef ab := by
    have h := congrArg (fun M : Matrix (Fin 1 → Fin l ⊕ Fin r) (Fin 1 → Fin l ⊕ Fin r) ℂ =>
      M (f (rep ab.1)) (f (rep ab.2))) table
    change embed (G.gadget.tensor (pins ab)) = embed s *
      (J * X * Jᴴ) (f (rep ab.1)) (f (rep ab.2)) at h
    rw [h]
    have mate (u v : S) : Jᴴ u (f (rep v)) = if v = u then α else 0 := by
      rw [Matrix.conjTranspose_apply,entry]
      split <;> simp only [α,hadamardClassScale_adjoint,star_zero]
    have inner (u : S) : (J * X) (f (rep ab.1)) u = α * X ab.1 u := by
      rw [Matrix.mul_apply]
      simp only [entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Matrix.mul_apply]
    simp only [inner,mate,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,coef]
    ring
  have norms := G.gadget.norm_eq_of_finite_binary_read finite embed pins coef s live read
    (i := (a,b)) (j := (c,d)) (mul_ne_zero (mul_ne_zero αLive αLive) live₁)
    (mul_ne_zero (mul_ne_zero αLive αLive) live₂)
  change ‖(α*α) * X a b‖ = ‖(α*α) * X c d‖ at norms
  have normalized :
      ‖α*α‖ * ‖X a b‖ = ‖α*α‖ * ‖X c d‖ := by
    simpa only [norm_mul] using norms
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (mul_ne_zero αLive αLive)) normalized

end SymPlGH.TwoSorted
