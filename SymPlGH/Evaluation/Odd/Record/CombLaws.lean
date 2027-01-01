module

public import SymPlGH.Evaluation.Odd.Record.CombStatic
public import SymPlGH.Evaluation.Odd.Record.PassSplit
public import SymPlGH.Evaluation.Odd.Record.ElemAction
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerProof
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFactor
public import SymPlGH.Evaluation.Odd.Record.Reflection
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRead
public import SymPlGH.Evaluation.Odd.Record.RouteExchange
public import SymPlGH.Evaluation.Odd.Record.NeutralPassAt

/-!
# The element laws of the combs over words

Lemma 15.24 (the placing of the generators, the passage coefficients, the return to columns, and
faithfulness on the corners), Lemma 15.17 (the transport through the pieces).

For the static data `combStatic` of the combs over words, the element laws `ElemLaws` of the comb of a word: the
split of the action of a tensor with a letter element over chain composites (`sAct_sTen_chainOn`, reindexed from the
frames of the letter to the members of the letter family), the receiver rule of the passage coefficients
(`passCoeff_append`), the corner rule (`stateMat_renew_passCoeff`, the corners being cuts of neutral states,
`corner_uncut`), the projected actions and the corner elements (the action of products of open-end elements,
`sAct_sMul_right`, and the faithfulness of the action, `eq_of_sAct_eq`), the faithfulness on the corners
(`corner_faith_classAverage`) and the transport along the prefixes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace VerificationData
open VerShared (chainOn_smul_right classAverageOp_of_length_le_one chainOn_zero_left chainOn_zero_right)
open VerShared (chainOn classAverageOp opCoords opCoords_one)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## Transport, corners and faithfulness -/

/-- **A read word reaches its next member.** -/
theorem trm_eq_some_nextMember {Fam : VerFamily V.toLetters} {i : Fam.ι} {A : List (Fin V.pieces)}
    (h : (Fam.trm i A).isSome) : Fam.trm i A = some (nextMember Fam i A) := by
  unfold nextMember
  cases e : Fam.trm i A with
  | none => rw [e] at h; exact absurd h (by simp)
  | some x => rfl

/-- **A corner of a class map is the cut of a neutral state** (Section 15): a rational combination
of structural states, each the cut of a neutral map (`IsStructural.uncut`). -/
theorem corner_uncut {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : ∃ s₀ ∈ V.neutral [] U, D.1 = ocut R V.comp s₀ := by
  obtain ⟨D', hω', ps, q, hs, he⟩ := V.cornerFacts' U C cls hcls (liveWord_of_corner hcls hD)
  have hDD : D = D' := NMor.ω_injective (hD.trans hω'.symm)
  subst hDD
  rw [he]
  have key : ∀ l : List (V.NMor [] U × ℚ), (∀ pq ∈ l, V.IsStructural pq.1) →
      ∃ s₀ ∈ V.neutral [] U, (l.map fun pq => (pq.2 : L.K) • pq.1.1).sum = ocut R V.comp s₀ := by
    intro l hl
    induction l with
    | nil => exact ⟨0, Submodule.zero_mem _, by rw [List.map_nil, List.sum_nil, ocut_zero]⟩
    | cons pq l ih =>
      obtain ⟨s₁, hs₁, he₁⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      obtain ⟨f₀, hf₀, hfv⟩ := (hl pq (List.mem_cons_self ..)).uncut
      refine ⟨(pq.2 : L.K) • f₀ + s₁, Submodule.add_mem _ (Submodule.smul_mem _ _ hf₀) hs₁, ?_⟩
      rw [List.map_cons, List.sum_cons, he₁, hfv, ocut_add, ocut_smul]
  exact key _ fun pq hpq => (hs pq.1 (List.of_mem_zip hpq).1).isStructural

/-- **Open-end elements with the same action are equal** (Lemma 15.24, the faithfulness of the action). -/
theorem eq_of_sAct_eq (snake : R.Snake) {U : List (Fin V.pieces)} {y z : V.St laws U} (hy : V.IsOE U y)
    (hz : V.IsOE U z) (h : V.sAct U y = V.sAct U z) : y = z := by
  have hsub : V.IsOE U (y - z) := by
    rw [sub_eq_add_neg, ← neg_one_smul L.K z]
    exact V.isOE_add hy (V.isOE_smul _ hz)
  have h0 := V.act_faithful_right snake (y - z) hsub.2.1 hsub.2.2 (by
    change V.sActL U (y - z) = 0
    rw [map_sub, sActL_apply, sActL_apply, h, sub_self])
  exact sub_eq_zero.mp h0

/-- **A corner idempotent at the unit is idempotent in the neutral algebra.** -/
theorem sMul_corner_self (snake : R.Snake) {U : List (Fin V.pieces)} (D : V.NMor [] U)
    (hD : V.stateMat U D * V.stateMat U D = V.stateMat U D) : V.sMul U D.1 D.1 = D.1 :=
  V.eq_of_sAct_eq snake (V.isOE_sMul U _ _ (V.isOE_nmor D) (V.isOE_nmor D)) (V.isOE_nmor D)
    ((V.sAct_sMul_right snake U _ _ (V.isOE_nmor D) (V.isOE_nmor D)).trans hD)

/-- **The corner of the empty word is the identity.** -/
theorem corner_nil_eq_id {C : Type} [DecidableEq C] (cls : Fin ([] : List (Fin V.pieces)).length → C)
    (D : V.NMor [] []) (hD : D.ω = opCoords [] (V.classAverageOp [] cls)) : D = NMor.id V [] := by
  apply NMor.ω_injective
  rw [hD, classAverageOp_of_length_le_one (V := V.toShared) (by simp), opCoords_one]
  exact (V.ω_unitState [] (VerComp.liveWord_nil _)).symm

/-! ## Linear helpers -/

/-- Renewing zero gives zero. -/
alias renew_zero := SymPlGH.Evaluation.Odd.Record.PhaseComp.renew_zero'

variable {V}

variable (V)

/-! ## The cut of the first letter -/

/-! ## The operations of a member are those of the verification data -/

/-! ## The element laws -/

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (labs : List (List (ℕ × ℕ))) (N : ℕ)
variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

/-! ## The laws of the passages of the letter elements -/

section Passages

variable {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])

end Passages

/-! ## The laws of the corners of a comb -/

section Corners

variable {a : ℕ → Fin V.pieces} {C : Type} [Fintype C] [DecidableEq C] {cl : ℕ → C}

end Corners

/-! ## The element laws of a comb -/

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (labs : List (List (ℕ × ℕ))) (N : ℕ)
variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
