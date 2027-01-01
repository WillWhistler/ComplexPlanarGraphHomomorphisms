module

public import SymPlGH.Even.Direct.Elim.ElimOwnerSides
public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerValue
public import SymPlGH.Even.Direct.TerminalThread

/-!
# The sides of the atoms of an owner of a terminal state

Lemmas 14.34, 14.35 and 14.37, at the typed datum (Lemma 14.37).

At an owner of a terminal state the values of the ends of its letters are the owner values (`ownerVal`): carried by the
factors of the steps of the cut strands (`ownerVal_step`) and by the flow of the recipe (`flowLaws_terminal`), its
creators those of the decorated replay. So the sides of its atoms are typed at the leaves at twist one and the frames at
`ν` when the anchors of its cut strands are typed by their values and its rail letters at every lift
(`sidesTypedH_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Terminal

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {H : Type} [Group H]
  {NT : NodeTables R.signature} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {p : MacroState}

/-- **The owner value of an end is carried to every partner by the factor of the step**, read at any values of the
variables and the frames. -/
theorem eval_ownerVal_step (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc) (ws : WordProgram) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (anchorVal : (ℕ × ℕ) × Bool → AccTerm) (leaf fr : ℕ → H) :
    ∀ u x y, Expr.cutPartner p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r u x = some y →
      (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r y).eval leaf fr =
        (if u then 1 else (joinFactor NT ws ra cutsAt segs p.1.1 listOne tsrc r 0 x).eval leaf fr) *
          (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r x).eval leaf fr := by
  intro u x y h
  rw [ownerVal_step (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) (rail := rail) hF hv hr hOnce
    anchorVal h _ leaf fr]
  cases u <;> simp [ownerFac, AccTerm.eval]

set_option quotPrecheck false in
local notation "Dd" => derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p

/-- **The sides of the atoms of an owner of a terminal state are typed** (Lemmas 14.34, 14.35 and 14.37): read at the
leaves at `lf`, the twists of the occurrences, and the frames at `ν`, with the owner values, when the anchors of the
cut strands of the owner (the target ends of its entering runs and its inner starts) are typed by their values and its
rail letters at every lift. -/
theorem sidesTypedH_terminal (hF : SegFacts listOne tsrc p) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc)
    (T : LiftedLetters RT R.letters H) (st : ℕ × ℕ → H × Fin R.letters) (tw : ℕ → H)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hS : OwnerWalkShape T X ((Dd).words p) NT ((Dd).raOf p) ((Dd).cutsAt p) ((Dd).prog p) ((Dd).segsAt p)
      ((Dd).addrOf p)
      ((Dd).segsAt p) p.1.1 listOne tsrc rail r v.2)
    (ent : ℕ × Bool → List Bool) (ν lf : ℕ → H) (ρ : H)
    (hleaf : ∀ j < (CExpr.varKinds (recipeC NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) r)).length,
      lf j = varTwist T ((CExpr.occLifts (outPC T X ((Dd).words p)) ρ
        (recipeC NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) r)).getD j none))
    (Inner : (ℕ × ℕ) × Bool → Prop)
    (hanc : ∀ e, e.1 ∈ Expr.positions p.1.1 r →
      rail ((((Dd).words p).word ((Dd).raOf p e.1.1)).getD e.1.2 (0, false)) = false →
      Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
          (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e) ∧
        Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
          (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e) e ∧
        (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e).1 ∈ Expr.positions p.1.1 r ∧
        ((∃ k i, ∃ hk : k < v.2.length, i < (portSegsAt ((Dd).segsAt p) ((Dd).addrOf p) v.2[k]).length ∧
          RunEnt ent v.2 k i ∧ ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e =
            runEnd ((Dd).addrOf p) ((Dd).segsAt p) p.1.1 r v.2 k i) ∨
          Inner (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e)))
    (hinner : ∀ a, Inner a → EndTyped T X ((Dd).words p) NT ((Dd).raOf p) ((Dd).cutsAt p) st tw ((Dd).prog p)
      ((Dd).segsAt p) r ρ
      ((ownerVal listOne tsrc rail NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) ((Dd).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r a).eval lf ν) a)
    (hent : ∀ k i (hk : k < v.2.length), i < (portSegsAt ((Dd).segsAt p) ((Dd).addrOf p) v.2[k]).length →
      RunEnt ent v.2 k i →
      EndTyped T X ((Dd).words p) NT ((Dd).raOf p) ((Dd).cutsAt p) st tw ((Dd).prog p) ((Dd).segsAt p) r ρ
        ((ownerVal listOne tsrc rail NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) ((Dd).segsAt p) p
          (anchorValue listOne tsrc rail NT p v r) v r (runEnd ((Dd).addrOf p) ((Dd).segsAt p) p.1.1 r v.2 k i)).eval
            lf ν)
        (runEnd ((Dd).addrOf p) ((Dd).segsAt p) p.1.1 r v.2 k i))
    (hrail : ∀ (x : ℕ × ℕ) (b : Bool), x.1 ∈ r.addresses → x.2 < (p.1.1.word x.1).length →
      rail ((((Dd).words p).word ((Dd).raOf p x.1)).getD x.2 (0, false)) = true → ∀ u : H,
        TypesPort T X.letterOf st tw ((Dd).prog p) (endPort ((Dd).raOf p) ((Dd).segsAt p) r (x, b)) u) :
    SidesTypedH T X.letterOf st tw ((Dd).prog p) X NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) ((Dd).segsAt p)
      (cwDecoOf NT (Dd).progOf (Dd).addrOf (Dd).raOf (Dd).cutsAt (Dd).segsAt (Dd).memOf p v)
      (cvDecoOf NT (Dd).progOf (Dd).addrOf (Dd).raOf (Dd).cutsAt (Dd).segsAt (Dd).memOf p v) (fun m => m.eval lf ν) ρ
      r 0 0 [] := by
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  have hcw : cwDecoOf NT (Dd).progOf (Dd).addrOf (Dd).raOf (Dd).cutsAt (Dd).segsAt (Dd).memOf p v =
      cwAt NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) ((Dd).segsAt p) ((Dd).memOf p v) r 0 := by
    simp only [cwDecoOf, hr]
  have hcv : cvDecoOf NT (Dd).progOf (Dd).addrOf (Dd).raOf (Dd).cutsAt (Dd).segsAt (Dd).memOf p v =
      cvAt NT ((Dd).words p) ((Dd).raOf p) ((Dd).cutsAt p) ((Dd).segsAt p) ((Dd).memOf p v) r 0 := by
    simp only [cvDecoOf, hr]
  rw [hcw, hcv]
  exact sidesTypedH_owner hmate hS hTy ent _ ν lf ρ hleaf
    (eval_ownerVal_step hF hv hr hOnce _ _ _ _ _ lf ν) _ Inner hanc hinner hent hrail
    (creatorsAt_self NT _ _ _ _ _ r) (flowLaws_terminal hF X carries hC hv hr hOnce) hsrc0

end Terminal

end SymPlGH.Record.Direct
