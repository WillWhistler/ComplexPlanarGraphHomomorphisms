module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowStates
public import SymPlGH.Evaluation.Odd.Record.GapLaw
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.Reflection
public import SymPlGH.Evaluation.Odd.Record.ElemAction
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPairing
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of a state in a gap

See Section 15.

The trace of the tensor product `f ⊗ g` of two opened endomorphisms is the trace of the partial trace of `f`, passed
across its word, against the partial trace of `g` over its word (`trace_atUnit_otensor`); with standard bends the
partial trace of `g` over its word is the bend trace of `g` (`atUnit_bendTrace_apply`). For the action of an actual
state `x` the bend trace is its counit `u₀^* x` (`bendTrace_act`), a scalar `c` on the component (`unit_scalar`), so
`tr (f ⊗ act x) = c · tr (f ⊗ e)` with `e` the component on the empty word (`trace_otensor_act`): a state of the gap
is traced against the readers before it through its counit only.

Two states `B`, `B'` of a window `UY`, acting at the member `k` reached from a member `i` along a word `Wl`, are paired
through the gap after `Wl` (`trace_window_pair_ne_zero_iff`). The trace of `act(e_k B)^* act(e_k B')` is `c tr(L_k)`,
`c` the counit of `(e_k B)^* (e_k B')`. Put in the gap of the unit state after `Wl` at `i` (`act_gapWordProd`), the two
states pair to the trace `c tr(P_Wl)` (`trace_otensor_act`), and in the fibre at `i` (`ω_gapWordProd`) to `cᵢ tr(L_i)`,
where `cᵢ` is the number of basis tuples of `Wl` times the pairing `Σ conj ρ ρ'` of the readings `ρ`, `ρ'` of the cuts
of `B`, `B'` by `i` (`sum_conj_gapOp_one`). Since `tr(L_k)`, `tr(L_i)` and `tr(P_Wl)` do not vanish, the trace vanishes
exactly when the pairing does.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Overlap (siteKron)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The partial trace over its word of the passed value of `f`**, a matrix on `R`: `Σ_y (c_u f c_u^{-1})(y s, y s')`.
-/
def passedTrace {u : List (Fin R.letters)} (f : R.OMap u u) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun s s₂ => ∑ y, ((wordPassage (R.refPassage laws) u).c *
    (atUnit (R.regAlgebra laws) f * (wordPassage (R.refPassage laws) u).cinv)) (y, s) (y, s₂)

/-- **The partial trace over its word of the value of `g` at the unit**, a matrix on `R`. -/
def wordTrace {u : List (Fin R.letters)} (g : R.OMap u u) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun s₂ s => ∑ v, atUnit (R.regAlgebra laws) g (s₂, v) (s, v)

/-- **The trace of a tensor product** of two opened endomorphisms: the partial trace of the first, passed across its
word, against the partial trace of the second. -/
theorem trace_atUnit_otensor {u u' : List (Fin R.letters)} (f : R.OMap u u) (g : R.OMap u' u') :
    Matrix.trace (atUnit (R.regAlgebra laws) (otensor laws f g)) =
      Matrix.trace (R.passedTrace laws f * R.wordTrace laws g) := by
  classical
  rw [atUnit_otensor]
  set P := wordPassage (R.refPassage laws) u
  set F := atUnit (R.regAlgebra laws) f
  set G := atUnit (R.regAlgebra laws) g
  have hsub : Matrix.trace ((tensorConj (R.regAlgebra laws) P f g).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))) =
      Matrix.trace (tensorConj (R.regAlgebra laws) P f g) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) _ _ fun _ => rfl
  rw [hsub]
  simp only [Matrix.trace, Matrix.diag_apply, tensorConj, Matrix.of_apply, passedTrace, wordTrace,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2),
      fun q => (q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.1, q.2.2.2.1, q.1, q.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring

/-- **The bend trace is the partial trace over the word** (Lemma 15.17: with standard bends the contractions are
ordinary traces): at the unit, `cup_w^* (A ⊗ 1) cup_w` has the entries `Σ_y A(r y, r' y)`. -/
theorem atUnit_bendTrace_apply (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters)) (A : R.OMap w w)
    (r r' : R.Reg) :
    atUnit (R.regAlgebra laws) (bendTrace laws w A) (r, ()) (r', ()) =
      ∑ y, atUnit (R.regAlgebra laws) A (r, y) (r', y) := by
  set C := atUnit (R.regAlgebra laws) (cupWord laws w)
  set Z := atUnit (R.regAlgebra laws) (otensor laws A (oid laws (R.revDual w)))
  have e1 : atUnit (R.regAlgebra laws) (bendTrace laws w A) = R.adj C * (Z * C) := by
    unfold bendTrace ocomp
    rw [atUnit_compNode, atUnit_compNode, atUnit_oadj]
  have hC : ∀ q p, C q p = (if q.1 = p.1 then 1 else 0) * R.cupFlat w q.2 p.2 := fun q p => by
    show atUnit (R.regAlgebra laws) (cupWord laws w) q p = _
    rw [atUnit_cupWord laws w]
    rfl
  rw [e1]
  simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, hC]
  simp only [apply_ite R.conj, map_zero, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  set E := appendEquiv R.letterDim w (R.revDual w)
  set Aa : WordIdx R.letterDim w → WordIdx R.letterDim w → L.K :=
    fun y y' => atUnit (R.regAlgebra laws) A (r, y) (r', y')
  have hZ : ∀ z z', Z (r, z) (r', z') = Aa (E z).1 (E z').1 * (if (E z).2 = (E z').2 then 1 else 0) :=
    fun z z' => atUnit_otensor_oid laws A (R.revDual w) (r, z) (r', z')
  have hM : ∀ z, R.cupFlat w z () = R.cupMat w (E z).1 (E z).2 := fun z => rfl
  calc ∑ x, R.conj (R.cupFlat w x ()) * ∑ x_1, Z (r, x) (r', x_1) * R.cupFlat w x_1 ()
      = ∑ p : WordIdx R.letterDim w × WordIdx R.letterDim (R.revDual w), R.conj (R.cupMat w p.1 p.2) *
          ∑ q : WordIdx R.letterDim w × WordIdx R.letterDim (R.revDual w),
            (Aa p.1 q.1 * (if p.2 = q.2 then 1 else 0)) * R.cupMat w q.1 q.2 := by
        refine Fintype.sum_equiv E _ _ (fun x => ?_)
        rw [hM]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Fintype.sum_equiv E _ _ (fun x' => by rw [hZ, hM])
    _ = ∑ y, ∑ y', R.conj (R.cupMat w y y') * ∑ y₂, Aa y y₂ * R.cupMat w y₂ y' := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
    _ = ∑ y, ∑ y₂, Aa y y₂ * ∑ y', R.cupMat w y₂ y' * R.conj (R.cupMat w y y') := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y' _ => by ring
    _ = ∑ y, Aa y y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [cupMat_isometry hs hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]

omit laws in
/-- The trace of the value at the unit is invariant under casting along an equality of words. -/
theorem trace_atUnit_ocast {u u' : List (Fin R.letters)} (h : u = u') (f : R.OMap u u) (A : RegAlgebra R.Reg L.K) :
    Matrix.trace (atUnit A (ocast R h h f)) = Matrix.trace (atUnit A f) := by
  subst h
  rfl

/-- **The tensor product with the cut on the empty word is the right cut**, up to the trace. -/
theorem trace_otensor_ocut_nil {u : List (Fin R.letters)} (f : R.OMap u u) (k : R.Reg → L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (otensor laws f (ocut R k (oid laws [])))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (rcut laws k f)) := by
  unfold rcut
  rw [trace_atUnit_ocast]

end RecordDatum

namespace VerificationData
open VerShared (idxParity opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The bend trace of the action of an actual state is its counit** `u₀^* x` (Section 15). -/
theorem bendTrace_act (snake : R.Snake) {U : List (Fin V.pieces)} (x : R.OMap [] (R.jflat V.base U))
    (hx : x ∈ V.actual [] U) :
    bendTrace laws (U.map V.base) (RecordDatum.act laws V.pass U x) =
      ocomp laws (oadj laws (RecordDatum.unitState laws V.proj U)) x := by
  have hxb := V.obimod_actual hx
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hPx : ocomp laws (projWord laws V.proj U) x = x := by
    have h1 := V.actual_proj [] U x hx
    change ocomp laws (projWord laws V.proj U) (ocomp laws x (oid laws [])) = x at h1
    rwa [ocomp_oid_right] at h1
  have e : ocomp laws (oadj laws (RecordDatum.unitState laws V.proj U)) x =
      ocomp laws (oadj laws (V.nestedCup U)) (ocomp laws (nest laws V.pass U) x) := by
    rw [← V.projWord_nest_cup U, oadj_ocomp, oadj_ocomp, projWord_adj laws V.proj V.obimod_proj V.proj_adj U,
      oadj_oadj laws _ hN.1, ← ocomp_assoc, hPx, ← ocomp_assoc]
  rw [bendTrace_eq_unbend, V.unbend_act snake x hxb, e]
  rfl

/-! ### The pieces of the pairing through a gap -/

include laws in
omit V in
/-- **The trace of a nonzero self-adjoint idempotent is nonzero.** -/
theorem trace_ne_zero_of_proj {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n L.K} (hP : R.adj P = P)
    (hPP : P * P = P) (h0 : P ≠ 0) : Matrix.trace P ≠ 0 := by
  intro h
  apply h0
  refine eq_zero_of_trace_adj_mul_self laws P ?_
  rw [hP, hPP]
  exact h

/-! ### The pairing of two window states through a gap -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **A word of pieces has a basis tuple**: the spin spaces are nonzero. -/
theorem wordIdx_nonempty : ∀ U : List (Fin V.pieces), Nonempty (WordIdx V.spin U)
  | [] => ⟨()⟩
  | a :: U => ⟨(⟨0, V.spin_pos a⟩, (wordIdx_nonempty U).some)⟩

end VerShared

namespace VerificationData
open VerShared (idxParity opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
