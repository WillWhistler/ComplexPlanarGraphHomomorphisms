module

public import SymPlGH.Evaluation.Odd.Record.RouteTransport

/-!
# The actual states as neutral tensors

Lemma 15.17 (the symmetric verification category), Lemma 15.24 (the neutral states in the free graded-commutative
algebra on the matrix units).

The tensors of the actual states of all words, reindexed along bijections of positions preserving the
letters (`stateSet`), satisfy the axioms of `NeutralData` over the matrix units of the sites
(`neutralData`): they are supported on their letters and even, contain the unit, and are closed under
graded reindexing (by definition), tensor products (`NMor.tensor`), contraction of a tail with a state
(`(id ⊗ g*) f`, after routing both to the letters of the contraction, `exists_route_state`) and class
parity signs (the curls, `parityMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix WordSiteIdx sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

namespace VerificationData
open VerShared (get_append_finCongr length_append_nil siteCls sitePar vOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

/-- The tensor of a state on the letters of its word. -/
abbrev stFactor {U : List (Fin V.pieces)} (f : V.NMor [] U) : Factor (Fin V.pieces) V.SiteVar :=
  ⟨U.length, U.get, stVec f⟩

variable (V) in
/-- **The tensors of the actual states**, reindexed along letter-preserving bijections of positions. -/
def stateSet : Set (Factor (Fin V.pieces) V.SiteVar) :=
  {F | ∃ (U : List (Fin V.pieces)) (f : V.NMor [] U), F.Reidx sitePar (stFactor f)}

/-- A factor is in the state set exactly when it is the vector of a neutral state reindexed along a
bijection matching the colours. -/
theorem mem_stateSet_iff {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ} :
    (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSet ↔
      ∃ (U : List (Fin V.pieces)) (f : V.NMor [] U) (e : Fin U.length ≃ Fin n),
        (∀ a, U.get a = col (e a)) ∧ x = permVecE sitePar e (stVec f) :=
  Iff.rfl

/-- The zero state. -/
def zeroState (U : List (Fin V.pieces)) : V.NMor [] U := ⟨0, (V.actual [] U).zero_mem⟩

/-- The vector of the zero state is zero. -/
theorem stVec_zeroState (U : List (Fin V.pieces)) : stVec (zeroState (V := V) U) = 0 := by
  have h : (fun z => (zeroState (V := V) U).ω z ()) = 0 := by
    funext z
    simp [zeroState, NMor.ω, cplx]
  unfold stVec
  rw [h, map_zero]

/-- The vector of the identity of the empty word is the constant one. -/
theorem stVec_id_nil : stVec (NMor.id V []) = fun _ => 1 := by
  funext v
  have hv : v = vOf (V := V.toShared) (U := []) () := funext fun i => i.elim0
  rw [hv, stVec_vOf, NMor.ω_id [] (VerComp.liveWord_nil _), Matrix.one_apply_eq]

/-- The unit factor is a reindexing of the factor of the identity of the empty word. -/
theorem unit_reidx : (Factor.unit (Fin V.pieces) V.SiteVar).Reidx sitePar (stFactor (NMor.id V [])) := by
  refine ⟨Equiv.refl _, fun a => a.elim0, ?_⟩
  show (fun _ => (1 : ℂ)) = permVecE sitePar (Equiv.refl (Fin 0)) (stVec (NMor.id V []))
  rw [permVecE_refl, stVec_id_nil]
  rfl

/-- The tensor product of the factors of two states is a reindexing of the factor of their tensor
product. -/
theorem stFactor_tensor {U U' : List (Fin V.pieces)} (f : V.NMor [] U) (g : V.NMor [] U') :
    ((stFactor f).tensor (stFactor g)).Reidx sitePar (stFactor (V := V) (U := U ++ U') (f.tensor g)) := by
  refine ⟨finCongr List.length_append, fun a => get_append_finCongr U U' a, ?_⟩
  show tensorVec (stVec f) (stVec g) =
    permVecE sitePar (finCongr List.length_append) (stVec (V := V) (U := U ++ U') (f.tensor g))
  funext u
  rw [permVecE_apply_of_strictMono (strictMono_finCongr _), stVec_tensor]
  simp only [Equiv.apply_symm_apply]

/-- Every factor in the state set is supported on its site classes. -/
theorem supp_of_mem {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ}
    (hF : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSet) : Supported siteCls col x := by
  obtain ⟨U, f, e, hc, hv⟩ := mem_stateSet_iff.mp hF
  have h := supported_permVecE (p := sitePar) (stVec_supported f) e
  have hcol : (fun i => U.get (e.symm i)) = col := funext fun i => by
    rw [hc (e.symm i), Equiv.apply_symm_apply]
  rw [hcol, ← hv] at h
  exact h

/-- Every factor in the state set is even. -/
theorem even_of_mem {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ}
    (hF : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSet) :
    (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar).Even siteCls sitePar := by
  obtain ⟨U, f, e, -, hv⟩ := mem_stateSet_iff.mp hF
  intro v hv'
  change x v ≠ 0 at hv'
  rw [hv, permVecE_apply] at hv'
  have h := sum_parZ_stVec f _ (right_ne_zero_of_mul hv')
  rwa [Finset.sum_congr rfl fun c _ => parZ_comp_equiv e v c] at h

end VerificationData

end SymPlGH.Evaluation.Odd.Record
