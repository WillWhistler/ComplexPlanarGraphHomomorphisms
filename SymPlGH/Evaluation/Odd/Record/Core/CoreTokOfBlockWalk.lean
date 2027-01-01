module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegCalls
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment

/-!
# The root token of a composite on the walk of a core

Lemma 14.36 (the nested fold of an island core).

On the walk of a core with the first tokens of the subterms and the indices of their first definitions
(`CoreVisit.atCL`, `CoreVisit.atCR`, `CoreVisit.atTL`, `CoreVisit.atTR`), the root token of the composite whose
first arm has a block (`tokOfBlock`) depends only on the first token and the start of the root
(`coreTokOfBlock_eq_std`); at every composite called by the definitions of the root it is the root token of the
composite (`coreTokOfBlock_call`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Walk

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) (leafL : ℕ → Bool) (nC : ℕ)
  (carries : Fin S.coupons → Bool)

/-- **The walk of a core moves the starts as the blocks of `siteDefs`.** -/
theorem blockArms_coreAt :
    BlockArms carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.2) (CoreVisit.atCL Wk)
      (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries)
      (coreWidth M.blocks (coreDirN Ev.P) nC) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The root token of the composite whose first arm has a block depends only on the first token and the start of
the root** of the walk of a core. -/
theorem coreTokOfBlock_eq_std (p₀ : CoreVisit.Of Wk × ℕ × ℕ) (b : ℕ) :
    tokOfBlock carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (fun p => p.2.1)
        (fun p => p.2.2) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
        (CoreVisit.atTR Wk Ev leafL nC carries) (coreWidth M.blocks (coreDirN Ev.P) nC) p₀ b =
      (((armPairsStd carries (isLeafC leafL) (coreWidth M.blocks (coreDirN Ev.P) nC) p₀.1.row.node
        (p₀.2.1, p₀.2.2)).find? fun x => x.1 == b).map Prod.snd).getD 0 :=
  tokOfBlock_eq_std carries (isLeafC leafL) (coreWidth M.blocks (coreDirN Ev.P) nC) _ _ _ _ _ _ _
    (blockArms_coreAt Wk Ev leafL nC carries) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) p₀ b

/-- **At every composite called by the definitions of the root of the walk of a core, the block of its first arm
gives its root token** (Lemma 14.36): the definitions read from the node of the root at its first token and its
start. -/
theorem coreTokOfBlock_call (inProgram outP : CExpr S → H) (hW : 1 ≤ coreWidth M.blocks (coreDirN Ev.P) nC)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ) {off : ℕ} {ρ s : H} {f g : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ}
    (hc : SiteCall (coreWidth M.blocks (coreDirN Ev.P) nC) inProgram outP carries (isLeafC leafL) p₀.1.row.node p₀.2.1 off
      ρ s p₀.2.2 (.comp f g) q' off' ρ' s' st')
    (hni : (isLeafC leafL (.comp f g) || occReadNode carries f g) = false) :
    tokOfBlock carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (fun p => p.2.1)
        (fun p => p.2.2) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
        (CoreVisit.atTR Wk Ev leafL nC carries) (coreWidth M.blocks (coreDirN Ev.P) nC) p₀
        (st' + coreWidth M.blocks (coreDirN Ev.P) nC * evalVisits carries (isLeafC leafL) f -
          coreWidth M.blocks (coreDirN Ev.P) nC) =
      rootAt q' (.comp f g) := by
  rw [coreTokOfBlock_eq_std]
  exact siteCall_find_armPairsStd _ inProgram outP carries (isLeafC leafL) hW hc hni

end Walk

end SymPlGH.Evaluation.Odd.Record
