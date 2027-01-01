module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEval
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The nodes reached by the evaluator are good where the reached leaves are

See Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters (Lemmas 13.25 and 13.27).

The island-aware flow condition of the evaluator asks every node it reaches to be good (`VisitOKLI`): its words of line
letters and, where the island-aware condition of the occurrences holds, the selected parts kept. The nodes reached are
the nodes reached by the walk (`RouteWalkNode`), and a reached node is a leaf of the evaluator (a leaf, an island core,
an occurrence read at its output) or a composite read in two steps or a tensor product of reached nodes. When the
reached leaves of the evaluator are good, and the line words and the kept selected parts pass to composites and
tensor products, every reached node is good (`visitOKLI_of_reached`), in particular the root. At the lifts the line
words are those whose letters are lines at every lift and the kept parts those of `KeepsSelL`, which pass to
composites and tensor products (`keepsSelL_comp`, `keepsSelL_tensor`): `visitOKLI_lines_keeps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr RouteWalkNode)

section Visit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (ws : SymPlGH.Record.Direct.WordProgram)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (X : CompressedExpansion S)
  (Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop) (Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)

/-- **Every node reached by the walk is good where the reached leaves of the evaluator are** (Section 12), when the
line words and the kept selected parts at every lift pass to composites and tensor products. -/
theorem visitOKLI_of_reached (c : CExpr S)
    (hleaf : ∀ g, RouteWalkNode carries isIslandC c g → IsEvalLeaf carries isIslandC g →
      NodeOKLI ws carries isIslandC X Line Keeps g)
    (hcomp : ∀ {u v w : List (Fin n)} (e : OExpr S u v) (e' : OExpr S v w), (∀ ρ, Line ρ e) → (∀ ρ, Line ρ e') →
      ∀ ρ, Line ρ (Expr.comp e e'))
    (hcompK : ∀ {u v w : List (Fin n)} (e : OExpr S u v) (e' : OExpr S v w), (∀ ρ, Keeps ρ e) → (∀ ρ, Keeps ρ e') →
      ∀ ρ, Keeps ρ (Expr.comp e e'))
    (htens : ∀ {u v u' v' : List (Fin n)} (e : OExpr S u v) (e' : OExpr S u' v'), (∀ ρ, Line ρ e) →
      (∀ ρ, Line ρ e') → ∀ ρ, Line ρ (Expr.tensor e e'))
    (htensK : ∀ {u v u' v' : List (Fin n)} (e : OExpr S u v) (e' : OExpr S u' v'), (∀ ρ, Keeps ρ e) →
      (∀ ρ, Keeps ρ e') → ∀ ρ, Keeps ρ (Expr.tensor e e')) :
    ∀ s, RouteWalkNode carries isIslandC c s → VisitOKLI ws carries isIslandC X Line Keeps s := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro hs
      cases hb : (isIslandC (.comp f g) || occReadNode carries f g) with
      | true => exact And.intro (hleaf _ hs hb) (fun h => absurd (h.symm.trans hb) Bool.false_ne_true)
      | false =>
          have vf := ihf (RouteWalkNode.compL hs hb)
          have vg := ihg (RouteWalkNode.compR hs hb)
          refine And.intro (fun hE ρ => ?_) (fun _ => And.intro vf vg)
          obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
          have nf := nodeOKLI_of_visitOKLI ws carries isIslandC X Line Keeps vf hf
          have ng := nodeOKLI_of_visitOKLI ws carries isIslandC X Line Keeps vg hg
          refine ⟨hcomp e e' (fun ρ' => (nf ρ').1) (fun ρ' => (ng ρ').1) ρ, fun ho => ?_⟩
          have hOI := CExpr.occReadOI_comp carries isIslandC f g ho hb
          exact hcompK e e' (fun ρ' => (nf ρ').2 hOI.1) (fun ρ' => (ng ρ').2 hOI.2) ρ
  | tensor f g ihf ihg =>
      intro hs
      have vf := ihf (RouteWalkNode.tensorL hs)
      have vg := ihg (RouteWalkNode.tensorR hs)
      refine And.intro (fun hE ρ => ?_) (And.intro vf vg)
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      have nf := nodeOKLI_of_visitOKLI ws carries isIslandC X Line Keeps vf hf
      have ng := nodeOKLI_of_visitOKLI ws carries isIslandC X Line Keeps vg hg
      refine ⟨htens e e' (fun ρ' => (nf ρ').1) (fun ρ' => (ng ρ').1) ρ, fun ho => ?_⟩
      have hOI := CExpr.occReadOI_tensor carries isIslandC f g ho
      exact htensK e e' (fun ρ' => (nf ρ').2 hOI.1) (fun ρ' => (ng ρ').2 hOI.2) ρ
  | occ k => exact fun hs => hleaf _ hs trivial
  | read a => exact fun hs => hleaf _ hs trivial
  | table l a b => exact fun hs => hleaf _ hs trivial
  | identity w => exact fun hs => hleaf _ hs trivial
  | cup w => exact fun hs => hleaf _ hs trivial
  | cap w => exact fun hs => hleaf _ hs trivial
  | select ls => exact fun hs => hleaf _ hs trivial

end Visit

section Lifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  (ws : SymPlGH.Record.Direct.WordProgram) (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)
  (X : CompressedExpansion S)

end Lifts

end SymPlGH.Evaluation.Odd.Record
