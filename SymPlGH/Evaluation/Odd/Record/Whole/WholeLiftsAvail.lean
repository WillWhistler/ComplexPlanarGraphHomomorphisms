module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeNeutral
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.Reflection
public import SymPlGH.Evaluation.Odd.Record.ElemAction
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.TransportPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The members as the available supports, the split of the scalar algebra and the supports of the whole words

Lemmas 15.16 and 15.17 (central cuts; available supports; the slot arrows act on them by bijections),
Theorem 15.1 (Lemma 15.24: the field splits the centre).

The scalar algebra of the whole lifts (the central elements whose left and right actions agree on every whole type)
is closed under products, sums, scalars, the unit and the involution (`WholeLifts.scalar_prod`, `scalar_add`,
`scalar_smul`, `scalar_unit`, `scalar_star`); as an algebra of central multiplications (`scalarAlgebra`) it splits
on its atoms when the field splits the centre (`WholeLifts.split`). The atoms are equal or orthogonal
(`atom_orth`); as the available supports of a verification input (`availSet`) they are self-adjoint central
idempotents, nonzero, finitely many, permuted by the slot automorphisms of the group of the whole lifts, and pairwise
orthogonal (`VerificationInput.availOrth_of_availSet`). A scalar passes the ranges of the whole words: equal actions
on the range of a whole type extend by balance to a word of whole types, and the range projection gives the test at
the unit (`passesOn_projWord`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Cuts by scalar multiples and the adjoint of a right cut -/

/-- The cut is linear in the central element under scalars. -/
theorem ocut_smul_left {u v : List (Fin R.letters)} (c : L.K) (z : R.Reg → L.K) (f : R.OMap u v) :
    ocut R (c • z) f = c • ocut R z f := by
  ext p q
  simp only [ocut, Matrix.of_apply, leftMul_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The right cut is linear in the central element under scalars. -/
theorem rcut_smul_left {u v : List (Fin R.letters)} (c : L.K) (k : R.Reg → L.K) (f : R.OMap u v) :
    rcut laws (c • k) f = c • rcut laws k f := by
  unfold rcut
  rw [ocut_smul_left, otensor_smul_right, ocast_smul]

/-- **The adjoint of a right cut** by a central element: `(f k)^* = f^* k^*`, for a right-linear map. -/
theorem oadj_rcut {u v : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k) (f : R.OMap u v)
    (hf : R.OLin laws f) : oadj laws (rcut laws k f) = rcut laws (R.star k) (oadj laws f) := by
  unfold rcut
  rw [← ocast_oadj, oadj_otensor laws f (ocut R k (oid laws [])) hf
      (obimod_ocut hk (obimod_oid laws [])).2.1,
    oadj_ocut laws hk (oid laws []) (obimod_oid laws []).2.1, oadj_oid (laws := laws)]

namespace WholeLifts

variable (W : R.WholeLifts laws)

/-! ## The scalar algebra -/

/-- **The scalar algebra is closed under products** (Lemma 15.16: a central cut passes from one end of a range to the
other through the actions). -/
theorem scalar_prod {z z' : R.Reg → L.K} (hz : W.Scalar z) (hz' : W.Scalar z') : W.Scalar (R.prod z z') := by
  refine ⟨R.isCentral_prod laws hz.1 hz'.1, fun t => ?_⟩
  rw [← ocut_ocut laws, hz'.2 t, ← rcut_ocut laws hz.1, hz.2 t, rcut_rcut hz.1 hz'.1]

/-- Scalar elements are closed under addition. -/
theorem scalar_add {z z' : R.Reg → L.K} (hz : W.Scalar z) (hz' : W.Scalar z') : W.Scalar (z + z') := by
  refine ⟨?_, fun t => by rw [ocut_add_cuts, rcut_add_cuts, hz.2 t, hz'.2 t]⟩
  have h1 := hz.1
  have h2 := hz'.1
  unfold RecordDatum.IsCentral at h1 h2 ⊢
  rw [leftMul_add, h1, h2]
  ext i a
  simp only [RecordDatum.rightMul, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar elements are closed under scalar multiplication. -/
theorem scalar_smul (c : L.K) {z : R.Reg → L.K} (hz : W.Scalar z) : W.Scalar (c • z) :=
  ⟨R.isCentral_smul c hz.1, fun t => by rw [ocut_smul_left, rcut_smul_left, hz.2 t]⟩

/-- The unit is a scalar element. -/
theorem scalar_unit (hW : W.Laws) : W.Scalar R.unit :=
  ⟨isCentral_unit laws, fun t => by rw [ocut_unit laws, rcut_unit_left (hW.obimod_proj t).1]⟩

/-- **The scalar algebra is closed under the involution**: the adjoint of the equality of the two cuts of a
self-adjoint range projection. -/
theorem scalar_star (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z) : W.Scalar (R.star z) := by
  refine ⟨R.star_central laws hz.1, fun t => ?_⟩
  have h := congrArg (oadj laws) (hz.2 t)
  rw [oadj_ocut laws hz.1 _ (hW.obimod_proj t).2.1, oadj_rcut hz.1 _ (hW.obimod_proj t).2.2, hW.proj_adj t] at h
  exact h

/-- **The scalar algebra as an algebra of central multiplications.** -/
def scalarAlgebra (hW : W.Laws) : Subalgebra L.K (Matrix R.Reg R.Reg L.K) where
  carrier := {M | ∃ z, W.Scalar z ∧ M = R.leftMul z}
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨R.prod z z', W.scalar_prod hz hz', leftMul_mul_leftMul laws z z'⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', W.scalar_add hz hz', (leftMul_add z z').symm⟩
  algebraMap_mem' c :=
    ⟨c • R.unit, W.scalar_smul c (W.scalar_unit hW), by
      rw [leftMul_smul, leftMul_unit laws, Algebra.algebraMap_eq_smul_one]⟩

/-- Left multiplication by `z` lies in the scalar algebra exactly when `z` is a scalar element. -/
theorem leftMul_mem_scalarAlgebra (hW : W.Laws) {z : R.Reg → L.K} :
    R.leftMul z ∈ W.scalarAlgebra hW ↔ W.Scalar z := by
  constructor
  · rintro ⟨z', hz', h⟩
    rwa [leftMul_injective laws h]
  · exact fun hz => ⟨z, hz, rfl⟩

/-- The scalar algebra is contained in the central multiplications. -/
theorem scalarAlgebra_le (hW : W.Laws) : W.scalarAlgebra hW ≤ centralMul laws := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.1, rfl⟩

/-- The scalar algebra is closed under the record adjoint. -/
theorem adj_mem_scalarAlgebra (hW : W.Laws) : ∀ M ∈ W.scalarAlgebra hW, R.adj M ∈ W.scalarAlgebra hW := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨R.star z, W.scalar_star hW hz, adj_leftMul' laws z⟩

/-- **The field splits the scalar algebra** when it splits the centre (Section 15): every scalar is a multiple
of each atom on it. -/
theorem split (hW : W.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) : W.Split := by
  intro z hz e
  refine prod_eq_smul_of_minimal_algebra laws (W.scalarAlgebra_le hW) (W.adj_mem_scalarAlgebra hW) hmin
    ((W.leftMul_mem_scalarAlgebra hW).2 e.2.1) e.2.2.2.1 e.2.2.2.2.1 (fun z' hz' hs hi hle => ?_)
    ((W.leftMul_mem_scalarAlgebra hW).2 hz)
  exact e.2.2.2.2.2 z' ((W.leftMul_mem_scalarAlgebra hW).1 hz') hs hi hle

/-! ## The members as the available supports -/

/-- **Distinct atoms are orthogonal**: their product is a self-adjoint idempotent scalar below both. -/
theorem atom_orth {e e' : R.Reg → L.K} (he : W.IsAtom e) (he' : W.IsAtom e') : e = e' ∨ R.prod e e' = 0 := by
  have hc : R.IsCentralIdem (R.prod e e') := prod_central_idem laws ⟨he.1.1, he.2.2.1⟩ ⟨he'.1.1, he'.2.2.1⟩
  have hs : R.star (R.prod e e') = R.prod e e' := by
    rw [star_prod laws, he.2.1, he'.2.1, prod_comm_of_central he'.1.1]
  have h1 : R.prod e (R.prod e e') = R.prod e e' := by rw [← R.prod_assoc laws, he.2.2.1]
  have h2 : R.prod e' (R.prod e e') = R.prod e e' := by
    rw [prod_comm_of_central he.1.1 e', ← R.prod_assoc laws, he'.2.2.1]
  rcases he.2.2.2.2 _ (W.scalar_prod he.1 he'.1) hs hc.2 h1 with h | h
  · exact Or.inr h
  · rcases he'.2.2.2.2 _ (W.scalar_prod he.1 he'.1) hs hc.2 h2 with h' | h'
    · exact Or.inr h'
    · exact Or.inl (h.symm.trans h')

/-- **The available supports of a verification input with whole lifts**: the members, the atoms of the scalar
algebra. -/
def availSet : Set (R.Reg → L.K) := {e | W.IsAtom e}

/-- There are finitely many available elements. -/
theorem availSet_finite : W.availSet.Finite :=
  (finite_centralIdem laws).subset fun _ hz => ⟨hz.1.1, hz.2.2.1⟩

/-- **The slot automorphisms of the group permute the members** (Lemma 15.17: the slot arrows act on them by
bijections). -/
theorem availSet_slot (hW : W.Laws) : ∀ g ∈ W.slotGroup, ∀ z ∈ W.availSet, R.slotAction g *ᵥ z ∈ W.availSet := by
  intro g hg e he
  refine ⟨W.scalar_slot hW g hg e he.1, ?_, ?_, ?_, fun z hz hs hi hle => ?_⟩
  · rw [← R.slotAction_star laws, he.2.1]
  · rw [← R.slotAction_prod laws, he.2.2.1]
  · intro h0
    apply he.2.2.2.1
    rw [← PhaseMember.slotAction_cancel_inv laws g e, h0, Matrix.mulVec_zero]
  · have hz' := W.scalar_slot hW g⁻¹ (W.slotGroup.inv_mem hg) z hz
    have hs' : R.star (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by rw [← R.slotAction_star laws, hs]
    have hi' : R.prod (R.slotAction g⁻¹ *ᵥ z) (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      rw [← R.slotAction_prod laws, hi]
    have hle' : R.prod e (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      have h : R.slotAction g⁻¹ *ᵥ R.prod (R.slotAction g *ᵥ e) z = R.slotAction g⁻¹ *ᵥ z := by rw [hle]
      rwa [R.slotAction_prod laws, PhaseMember.slotAction_cancel_inv laws] at h
    rcases he.2.2.2.2 _ hz' hs' hi' hle' with h | h
    · left
      rw [← PhaseMember.slotAction_inv_cancel laws g z, h, Matrix.mulVec_zero]
    · right
      rw [← PhaseMember.slotAction_inv_cancel laws g z, h]

/-! ## The supports of the whole words -/

/-- **A scalar passes the range projection of every word of whole types**, letter by letter (balance). -/
theorem projWord_ocut_eq_rcut (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z) :
    ∀ U : List W.T, ocut R z (W.projWord U) = rcut laws z (W.projWord U)
  | [] => (rcut_oid_nil hz.1).symm
  | t :: U => by
    show ocut R z (ocast R _ _ (otensor laws (W.proj t) (W.projWord U))) =
      rcut laws z (ocast R _ _ (otensor laws (W.proj t) (W.projWord U)))
    rw [ocut_ocast, rcut_ocast, ← otensor_ocut_left laws hz.1, hz.2 t,
      otensor_rcut_left laws hz.1 _ _ (W.leftLinear_projWord hW U), projWord_ocut_eq_rcut hW hz U,
      otensor_rcut_right]

/-- **A scalar passes the ranges of the whole words** (Section 15): equal actions on the range of every whole
type, extended by balance to the words, give the test at the unit on the range projection of every word. -/
theorem passesOn_projWord (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z) (U : List W.T) :
    PassesOn (R.leftMul z) (wordPassage (R.refPassage laws) (W.wword U))
      (atUnit (R.regAlgebra laws) (W.projWord U)) :=
  passesOn_of_ocut_eq_rcut (W.obimod_projWord hW U) (W.projWord_ocut_eq_rcut hW hz U)

end WholeLifts

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
