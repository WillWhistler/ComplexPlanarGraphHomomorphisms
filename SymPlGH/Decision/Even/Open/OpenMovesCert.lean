module

public import SymPlGH.Decision.Even.Open.WhiteLaws
public import SymPlGH.Decision.Even.Open.VacPlaneCert
public import SymPlGH.Decision.Even.Open.ReaderCert

/-!
# The moves of the open induction at the certificates

Lemma 14.5 and Theorem 42.1 (the moves are chosen with the marked vertices protected; the moves M2, the
black and white bigons, the black and white leaf petals and the separating bigon) and Lemmas 14.8, 14.9 and 14.11
and Theorem 14.10: a move
of the open selector is a transition of the open induction by the colour of its face
(`MoveTransitionsQ.of_colours`). At a passing
certificate the white moves read the plane maps as they need, with and without remainders (`whiteLaws_cert`,
`whiteLaws_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open SymPlGH.Decision.Even (PlaneMaps)

/-- **A move as transitions by the colour of its face** (for Theorem 42.1): its instances at black
faces and at white faces. -/
theorem MoveTransitionsQ.of_colours {Kt : OpenKit} {Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop}
    {Move : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → D → Prop}
    (hb : MoveTransitionsQ Kt Inv fun st d => Move st d ∧ st.C.faceColour d = true)
    (hw : MoveTransitionsQ Kt Inv fun st d => Move st d ∧ st.C.faceColour d = false) :
    MoveTransitionsQ Kt Inv Move := by
  intro D _ _ st hst d move
  cases h : st.C.faceColour d
  · exact hw st hst d ⟨move, h⟩
  · exact hb st hst d ⟨move, h⟩

section Cert

variable {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- **What the white moves read of the plane maps, at a certificate with remainders.** -/
theorem whiteLaws_cert (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    WhiteLaws (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (decsOf (Cert.rolesOf s))
      (planeOf hv hlits hex ha hD hl hs hok hpos) (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (RGenMap (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).d (Shape.slotModel ha).r
        (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
        (Shape.slotModel ha).slotDt.G) where
  nf := oldNF_planeOf hv hlits hex ha hD hl hs hok hpos
  vacOpp := vacOpposite_cert hv hlits hex
  vacPlane := vacPlane_cert hv hlits hex ha hD hl hs hok hpos
  emitL := emissionPlane_cert hv hlits hex ha hD hl hs hok hpos
  emitR := emissionPlaneR_cert hv hlits hex ha hD hl hs hok hpos
  fold := foldedEmission_cert hv hlits hex

/-- **What the white moves read of the plane maps, at a certificate without remainders.** -/
theorem whiteLaws_zero (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    WhiteLaws (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (decsOf (Cert.rolesOf s))
      (planeZero hv hlits hex ha hs hok h0) (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (ScalarMap (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim) where
  nf := oldNF_zero hv hlits hex ha hs hok h0
  vacOpp := vacOpposite_cert hv hlits hex
  vacPlane := vacPlane_zero hv hlits hex ha hs hok h0
  emitL := emissionPlane_zero hv hlits hex ha hs hok h0
  emitR := emissionPlaneR_zero hv hlits hex ha hs hok h0
  fold := foldedEmission_cert hv hlits hex

end Cert

end SymPlGH.Decision.Even.Open
