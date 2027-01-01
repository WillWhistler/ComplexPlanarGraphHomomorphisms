module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrip
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafExpansions
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRowsOf
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The labels of the child of a word subdivision inside the labels of the subdivision

See Lemmas 14.34, 14.32 and 14.37 and Section 12, read in the labelled
frame of Lemmas 13.25 and 13.27.

The expansion of a word subdivision whose strip coupon reads the read gate of a word is the read gate followed by the
identities around the expansion of the child. The part of a labelling of the subdivision at the child is consistent at
the left lift of the reversed dual word, where the child is read; its labels at the variables of the child are the codes
of the child, and its labels at the word coordinates of the child are the turns of the oracle at the child, the oracle
of the subdivision fitting the strip coupon and the left outer identity. So when the labellings of the child consistent
at its lift are fixed by its codes and its turns, the labels of the child are those inside the labels of the subdivision
(`stripChild_labels_heq`, the premise `hlab` of the rows of a word subdivision and of its child).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "OX" => SymPlGH.Evaluation.Odd.Record.Expr
local notation "OXlabels" => SymPlGH.Evaluation.Odd.Record.Expr.Labels
local notation "OXarity" => SymPlGH.Evaluation.Odd.Record.Expr.arity
local notation "OXcomp" => SymPlGH.Evaluation.Odd.Record.Expr.comp
local notation "OXtensor" => SymPlGH.Evaluation.Odd.Record.Expr.tensor
local notation "OXid" => SymPlGH.Evaluation.Odd.Record.Expr.id

/-! ## Labelled expressions along equalities -/

section Transport

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **A labelling of an expression is a labelling of an equal expression.** -/
alias labels_heq_exists := SymPlGH.Record.Direct.exists_labels_heq

/-- Equal expressions have equal arities. -/
theorem arity_heq {u v u' v' : List (Fin n)} {e : OX S u v} {e' : OX S u' v'} (hu : u = u') (hv : v = v')
    (h : HEq e e') : OXarity e = OXarity e' := by
  subst hu hv
  cases h
  rfl

/-- **Equal labelled expressions agree with the same tuples at the same coordinates.** -/
theorem agreesG_heq {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v u' v' : List (Fin n)} {e : OX S u v}
    {e' : OX S u' v'} (hu : u = u') (hv : v = v') (h : HEq e e') {ℓ : OXlabels G readers e}
    {ℓ' : OXlabels G readers e'} (hℓ : HEq ℓ ℓ') (ps : List ℕ) (y : List (Fin d)) :
    Agrees code hr e ℓ ps y ↔ Agrees code hr e' ℓ' ps y := by
  subst hu hv
  cases h
  cases hℓ
  rfl

/-- **Equal labelled expressions are consistent at the same lifts.** -/
theorem liftConsistent_heq {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] (laws : R.Laws)
    (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K) (B : H → Matrix R.Reg R.Reg L.K)
    (act : H → R.Perms → R.Perms) (ρ : H) {u v u' v' : List (Fin n)} {e : OX S u v} {e' : OX S u' v'}
    (hu : u = u') (hv : v = v') (h : HEq e e') {ℓ : OXlabels R.Perms readers e}
    {ℓ' : OXlabels R.Perms readers e'} (hℓ : HEq ℓ ℓ') :
    R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ ↔
      R.LiftConsistentNode laws dim σ P mat B act readers ρ e' ℓ' := by
  subst hu hv
  cases h
  cases hℓ
  rfl

end Transport

/-! ## The child inside the subdivision -/

section Child

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm R} {laws : (C.datum f conj).Laws} {q : ℕ}
  {CL : RecordCodeLegs (C.datum f conj) laws q} {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (2 * names.length) → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a}
  {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q)}
  {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm R → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **The labels of the child of a word subdivision are those inside the labels of the subdivision**
(Lemmas 14.34, 14.32 and 14.37 in the labelled frame of Lemmas 13.25 and 13.27): when the strip
coupon of the subdivision reads the read gate
of a word `W` (the shape of the expansion `hshape`, with its input and output `hE1`, `hE21`, and the strip entry
`htab`), the right outer word is the reversed dual word (`hp₂`), the labels of the subdivision and of its child agree
with their codes and with the turns of the oracle at their word coordinates (`hyw`, `hww`, `hyc`, `hwc`), the oracle
fits the subdivision (`hfit`), the word coordinates of the word nodes are their reader slots (`hwp`), and two labellings
of the child consistent at a lift with the same codes and turns are equal (`huniq`), then the labels of the child are
the labels at the child inside the labels of the subdivision. -/
theorem stripChild_labels_heq {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      OX (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    {X : CompressedExpansion (routeSignatureM C₀ f conj)} {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)}
    (hn : w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    (hu : Rw.u = E.1) (hv : Rw.v = E.2.1) (heN : HEq Rw.eN E.2.2)
    {Ec : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {pc : List ℕ}
    (hEc : CExpr.expandVars X Wk.ws Cc = some (Ec, pc))
    (hcu : Rc.u = Ec.1) (hcv : Rc.v = Ec.2.1) (hceN : HEq Rc.eN Ec.2.2)
    (W : List (Fin (2 * names.length)))
    (htab : ∀ e, X.table l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e →
      ∃ hv : W.map far ++ (innerPort nextPort W ((portWordAt Wk.ws a).map X.letterOf) ++ (W.map dualL).reverse) =
          (portWordAt Wk.ws b).map X.letterOf,
        e = castTarget hv (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W
          ((portWordAt Wk.ws a).map X.letterOf)))
    (hE1 : E.1 = (portWordAt Wk.ws a).map X.letterOf)
    (hE21 : E.2.1 = W.map far ++ (Ec.2.1 ++ (W.map dualL).reverse))
    (hEc1 : Ec.1 = innerPort nextPort W ((portWordAt Wk.ws a).map X.letterOf))
    (hshape : ∃ eC : OX (routeSignatureM C₀ f conj) (innerPort nextPort W ((portWordAt Wk.ws a).map X.letterOf))
        Ec.2.1, HEq Ec.2.2 eC ∧
      HEq E.2.2 (OXcomp (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W
          ((portWordAt Wk.ws a).map X.letterOf))
        (OXtensor (OXid (W.map far)) (OXtensor eC (OXid (W.map dualL).reverse)))))
    (hp₂ : (portWordAt Wk.ws w₂).map X.letterOf = (W.map dualL).reverse)
    (houtP : Wk.outP (.identity w₂) = wordPerm (routeLifted C f conj s).σ ((portWordAt Wk.ws w₂).map X.letterOf))
    {hrL : ∀ a, readers a ≤ d'} {hrT : ∀ a, (C.datum f conj).readerCount a ≤ d'}
    {wp : CExpr (routeSignatureM C₀ f conj) → List ℕ} {Asel : SelAlg (C.datum f conj)}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Q : (Fin N → Fin q) → CExpr (routeSignatureM C₀ f conj) → Asel.Sel → Prop}
    (hwp : ∀ c : CExpr (routeSignatureM C₀ f conj), IsWordNode c →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
        CExpr.expandVars X Wk.ws c = some (E, ps) → wp c = readSlots E.2.2)
    (hyw : ∀ z, D z → Agrees Wk.code hrL Rw.eN (Rw.ℓ₀ z) ps (w.row.y z))
    (hww : ∀ z, D z → Agrees Wk.code hrL Rw.eN (Rw.ℓ₀ z) (wordCoords Wk.ws X wp w.row.node)
      (oracleTurns hrT Asel (O z) w.row.node w.row.off))
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) (Q z) w.row.node w.row.off)
    (hyc : ∀ z, D z → Agrees Wk.code hrL Rc.eN (Rc.ℓ₀ z) pc ((stripChildOf Wk w).row.y z))
    (hwc : ∀ z, D z → Agrees Wk.code hrL Rc.eN (Rc.ℓ₀ z) (wordCoords Wk.ws X wp (stripChildOf Wk w).row.node)
      (oracleTurns hrT Asel (O z) (stripChildOf Wk w).row.node (stripChildOf Wk w).row.off))
    (huniq : ∀ (ρ : Equiv.Perm R) (ℓ ℓ' : OXlabels (C.datum f conj).Perms readers Ec.2.2)
      (y t : List (Fin d')),
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
        ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ Ec.2.2 ℓ →
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
        ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ Ec.2.2 ℓ' →
      Agrees Wk.code hrL Ec.2.2 ℓ pc y → Agrees Wk.code hrL Ec.2.2 ℓ' pc y →
      Agrees Wk.code hrL Ec.2.2 ℓ (wordCoords Wk.ws X wp Cc) t →
      Agrees Wk.code hrL Ec.2.2 ℓ' (wordCoords Wk.ws X wp Cc) t → ℓ = ℓ') :
    ∀ z, D z → ∀ (eC : OX (routeSignatureM C₀ f conj)
        (innerPort nextPort W ((portWordAt Wk.ws a).map X.letterOf)) Ec.2.1)
      (ℓ : OXlabels (C.datum f conj).Perms readers
        (OXcomp (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W
            ((portWordAt Wk.ws a).map X.letterOf))
          (OXtensor (OXid (W.map far)) (OXtensor eC (OXid (W.map dualL).reverse))))),
      HEq Ec.2.2 eC → HEq (Rw.ℓ₀ z) ℓ → HEq (Rc.ℓ₀ z) ℓ.2.2.2.2.2.1 := by
  intro z hz eC ℓ heC hℓ
  obtain ⟨eC₀, heC₀, hEN⟩ := hshape
  obtain rfl : eC = eC₀ := eq_of_heq (heC.symm.trans heC₀)
  -- the child visit: its node, offset, codes and lift
  have hcn : (stripChildOf Wk w).row.node = Cc := by
    unfold stripChildOf
    rw [hn]
    rfl
  have hcoff : (stripChildOf Wk w).row.off = w.row.off + 1 + 1 := by
    unfold stripChildOf
    rw [hn]
    rfl
  have hcy : (stripChildOf Wk w).row.y z = (w.row.y z).take (nVars Cc) := by
    unfold stripChildOf
    rw [hn]
    simp [CoreVisit.stripChild, CoreVisit.armCR, CoreVisit.armTL, CoreVisit.armTR, RowVisit.compR,
      RowVisit.tensorL, RowVisit.tensorR, nVars, CExpr.varKinds]
  have hcρ : (stripChildOf Wk w).row.ρ = leftLift (routeLifted C f conj s).σ (W.map dualL).reverse w.row.ρ := by
    unfold stripChildOf
    rw [hn]
    simp only [CoreVisit.stripChild, CoreVisit.armCR, CoreVisit.armTL, CoreVisit.armTR, RowVisit.compR,
      RowVisit.tensorL, RowVisit.tensorR, permLift, houtP, hp₂, leftLift]
  -- the parts of the expansion of the subdivision
  obtain ⟨u₀, v₀, w₀, e₀, e', pf, pg, hf, hg, -, hps⟩ := expandVars_comp_inv hE
  obtain ⟨et, het, hEt, -, -⟩ := expandVars_table_size hf
  have hpf : pf = [] := by
    simp only [CExpr.expandVars, het, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    exact hf.2.symm
  have harT : OXarity e₀ = OXarity (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W
      ((portWordAt Wk.ws a).map X.letterOf)) := by
    obtain ⟨hv', rfl⟩ := htab et het
    have h₀ := congrArg (fun E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v => OXarity E.2.2) hEt
    simp only at h₀
    have hcast : ∀ {u v v' : List (Fin (2 * names.length))} (h : v = v') (e : OX (routeSignatureM C₀ f conj) u v),
        OXarity (castTarget h e) = OXarity e := fun h _ => by subst h; rfl
    rw [h₀]
    exact hcast _ _
  obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, -, hpg⟩ := expandVars_tensor_inv hg
  obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, h₃, h₄, -, hp₂'⟩ := expandVars_tensor_inv h₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h₁ h₄
  rw [hEc, Option.some.injEq, Prod.mk.injEq] at h₃
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₄, rfl⟩ := h₄
  obtain ⟨-, rfl⟩ := h₃
  have ha₁ : OXarity e₁ = 1 := by
    have h₀ := congrArg (fun E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v => OXarity E.2.2) h₁
    simp only at h₀
    rw [← h₀]
    rfl
  -- the labels of the subdivision read on its explicit shape
  have hu' : Rw.u = (portWordAt Wk.ws a).map X.letterOf := hu.trans hE1
  have hv' : Rw.v = W.map far ++ (Ec.2.1 ++ (W.map dualL).reverse) := hv.trans hE21
  have heN' := heN.trans hEN
  have hcons := (liftConsistent_heq laws _ _ _ _ A act _ hu' hv' heN' hℓ).mp (Rw.hcons z hz)
  have hy := (agreesG_heq Wk.code hrL hu' hv' heN' hℓ _ _).mp (hyw z hz)
  have hw := (agreesG_heq Wk.code hrL hu' hv' heN' hℓ _ _).mp (hww z hz)
  -- the codes of the child inside the codes of the subdivision
  have hpc : ∀ p ∈ pc, p < OXarity eC := fun p hp => by
    rw [← arity_heq hEc1 rfl heC]
    exact (CExpr.expandVars_spec X Wk.ws Cc hEc).2 p hp
  have hyC : Agrees Wk.code hrL eC ℓ.2.2.2.2.2.1 pc ((w.row.y z).take pc.length) := by
    rw [hps, hpf, hpg, hp₂', harT, ha₁] at hy
    have k₁ := (agrees_arms Wk.code hrL (pf := []) (fun _ h => absurd h List.not_mem_nil) hy).2
    have k₂ := (agrees_arms Wk.code hrL (pf := []) (fun _ h => absurd h List.not_mem_nil) k₁).2
    rw [show (List.map (fun x => x + (1 + OXarity e₃)) [] : List ℕ) =
      List.map (fun x => x + (1 + OXarity eC)) [] from rfl] at k₂
    have k₃ := (agrees_arms Wk.code hrL hpc k₂).1
    simpa using k₃
  -- the turns of the child inside the turns of the subdivision
  have hfz := hfit z hz
  rw [hn] at hfz hw
  have hlT : (oracleTurns hrT Asel (O z) (.table l a b : CExpr (routeSignatureM C₀ f conj)) w.row.off).length =
      (wp (.table l a b)).length := by
    simpa [oracleTurns] using hfz.1.1
  have hlI : (oracleTurns hrT Asel (O z) (.identity w₁ : CExpr (routeSignatureM C₀ f conj))
      (w.row.off + 1)).length = (wp (.identity w₁)).length := by
    simpa [oracleTurns, nWord] using hfz.2.1.1
  have hlC : (oracleTurns hrT Asel (O z) Cc (w.row.off + 1 + 1)).length = (wordCoords Wk.ws X wp Cc).length := by
    have h₀ := length_oracleTurns hrT Cc _ hfz.2.2.1
    simp only [nWord] at h₀
    rw [length_wordCoords, h₀]
  have hwT : ∀ p ∈ wp (.table l a b), p < OXarity (readFold (R := (C₀.datum f conj).withMirrors) far dualL
      nextPort gate W ((portWordAt Wk.ws a).map X.letterOf)) := fun p hp => by
    rw [hwp (.table l a b) trivial hf] at hp
    rw [← harT]
    exact readSlots_lt _ p hp
  have hwI : ∀ p ∈ wp (.identity w₁ : CExpr (routeSignatureM C₀ f conj)),
      p < OXarity (OXid (W.map far) : OX (routeSignatureM C₀ f conj) _ _) :=
    fun p hp => by
      have hI : CExpr.expandVars X Wk.ws (.identity w₁) =
          some (⟨_, _, (OXid ((portWordAt Wk.ws w₁).map X.letterOf) : OX (routeSignatureM C₀ f conj) _ _)⟩, []) :=
        rfl
      rw [hwp (.identity w₁) trivial hI] at hp
      exact absurd hp List.not_mem_nil
  have hwbC : ∀ p ∈ wordCoords Wk.ws X wp Cc, p < OXarity eC := fun p hp => by
    rw [← arity_heq hEc1 rfl heC]
    refine wordCoords_lt Wk.ws (fun c hc _ _ hE' p hp => ?_) Cc hEc p hp
    rw [hwp c hc hE'] at hp
    exact readSlots_lt _ p hp
  have hwC : Agrees Wk.code hrL eC ℓ.2.2.2.2.2.1 (wordCoords Wk.ws X wp Cc)
      (oracleTurns hrT Asel (O z) Cc (w.row.off + 1 + 1)) := by
    have hot : oracleTurns hrT Asel (O z)
        (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) : CExpr (routeSignatureM C₀ f conj))
        w.row.off = oracleTurns hrT Asel (O z) (.table l a b : CExpr (routeSignatureM C₀ f conj)) w.row.off ++
          (oracleTurns hrT Asel (O z) (.identity w₁ : CExpr (routeSignatureM C₀ f conj)) (w.row.off + 1) ++
            (oracleTurns hrT Asel (O z) Cc (w.row.off + 1 + 1) ++
              oracleTurns hrT Asel (O z) (.identity w₂ : CExpr (routeSignatureM C₀ f conj))
                (w.row.off + 1 + 1 + nWord Cc))) := rfl
    have haI : arityC Wk.ws X (.identity w₁ : CExpr (routeSignatureM C₀ f conj)) = 1 := rfl
    rw [hot] at hw
    simp only [wordCoords, arityC_eq Wk.ws hf, haI, harT] at hw
    have k₁ := (agrees_arms Wk.code hrL hwT hw).2
    rw [← hlT, List.drop_left] at k₁
    have k₂ := (agrees_arms Wk.code hrL hwI k₁).2
    rw [← hlI, List.drop_left, arityC_eq Wk.ws hEc, arity_heq hEc1 rfl heC] at k₂
    have k₃ := (agrees_arms Wk.code hrL hwbC k₂).1
    rw [← hlC, List.take_left] at k₃
    exact k₃
  -- both labellings of the child read on its expansion
  obtain ⟨m, hm⟩ := labels_heq_exists hEc1.symm rfl heC.symm ℓ.2.2.2.2.2.1
  obtain ⟨mc, hmc⟩ := labels_heq_exists hcu hcv hceN (Rc.ℓ₀ z)
  have hconsC : (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers
      (leftLift (routeLifted C f conj s).σ (W.map dualL).reverse w.row.ρ) Ec.2.2 m :=
    (liftConsistent_heq laws _ _ _ _ A act _ hEc1.symm rfl heC.symm hm).mp hcons.2.1.2.1.1
  have hconsc := (liftConsistent_heq laws _ _ _ _ A act _ hcu hcv hceN hmc).mp (Rc.hcons z hz)
  rw [show id (stripChildOf Wk w).row.ρ = (stripChildOf Wk w).row.ρ from rfl, hcρ] at hconsc
  have hyc' := (agreesG_heq Wk.code hrL hcu hcv hceN hmc _ _).mp (hyc z hz)
  rw [hcy, show nVars Cc = pc.length from CExpr.length_varKinds X Wk.ws Cc hEc] at hyc'
  have hwc' := (agreesG_heq Wk.code hrL hcu hcv hceN hmc _ _).mp (hwc z hz)
  rw [hcn, hcoff] at hwc'
  have key : mc = m := huniq _ mc m _ _ hconsc hconsC hyc'
    ((agreesG_heq Wk.code hrL hEc1.symm rfl heC.symm hm _ _).mp hyC) hwc'
    ((agreesG_heq Wk.code hrL hEc1.symm rfl heC.symm hm _ _).mp hwC)
  subst key
  exact hmc.trans hm.symm

end Child

end SymPlGH.Record.Direct
