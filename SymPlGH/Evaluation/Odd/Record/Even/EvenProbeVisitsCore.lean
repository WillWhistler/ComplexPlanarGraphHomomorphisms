module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeVisitsPL
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFamily

/-!
# The visits of the nested walk of an island core read by the probe programs at the lifts

Lemma 14.36 (an island coefficient, the support of the enlarged root row and the labels of the directions computed
at a complete assignment by the fixed banks), Lemma 14.37, read in the labelled frame of Lemmas 13.25 and 14.24.

The nested walk of an island core visits the nodes of its enlarged root with their right lifts, labels, twists and
output selected words at the tuples (`CoreVisit`). At a tuple `z`, with the tuple `Y` of the variables of the term,
a visit with the first token of its subterm corresponds to the frame of the probe walk at the lifts at the root token
of the subterm, with the variable offset of its codes, its offset, the state `(ρ, h, s)` and the output selected word
of the visit (`CoreFrameRel`); the four arms of the nested walk and of the probe walk keep the correspondence, so the
visits listed by the two walks correspond place by place (`coreVisits_frames`). Hence at every visit of the nested
walk the probe programs at the lifts read its frame (`probeFramePL_core`), the entry of the probe evaluator at the
lifts at the visit (`probeColAtL_core`, `CoreVisit.entryOf`), and its top label and label (`probeDirPL_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The visits of the nested walk and the frames of the probe walk -/

section Bridge

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z) {V : Type} (vis : V → CoreVisit.Of Wk) (tok : V → ℕ)
  (armCL' armCR' armTL' armTR' : V → CExpr S → CExpr S → V)

/-- **The arms of a walk of visits with the first tokens of their subterms**: the visits are moved by the arms of the
nested walk, the first token kept at the first arms and moved past the first arm at the second arms. -/
structure CoreFrameArms : Prop where
  cl : ∀ p f g, vis (armCL' p f g) = CoreVisit.armCL Wk (vis p) f g ∧ tok (armCL' p f g) = tok p
  cr : ∀ p f g, vis (armCR' p f g) = CoreVisit.armCR Wk (vis p) f g ∧ tok (armCR' p f g) = tok p + f.tokens.length
  tl : ∀ p f g, vis (armTL' p f g) = CoreVisit.armTL Wk (vis p) f g ∧ tok (armTL' p f g) = tok p
  tr : ∀ p f g, vis (armTR' p f g) = CoreVisit.armTR Wk (vis p) f g ∧ tok (armTR' p f g) = tok p + f.tokens.length

/-- **A visit of the nested walk and a frame of the probe walk at the lifts at a node**, at a tuple `z` with the
tuple `Y` of the variables of the term: the frame is at the root token of the node, at the offset of the visit, at
the state `(ρ, h, s)` of the visit and its output selected word, and the codes of the visit are the part of `Y` at
the variable offset of the frame. -/
def CoreFrameRel (z : Z) (Y : List (Fin d)) (p : V) (fr : WFrame (LiftSt H R.Perms) (Wk.AL z).Sel) (u : CExpr S) :
    Prop :=
  (vis p).row.node = u ∧ fr.1 = 0 ∧ fr.2.1 = rootAt (tok p) u ∧ fr.2.2.2.1 = (vis p).row.off ∧
    fr.2.2.2.2.1 = ((vis p).row.ρ, (vis p).tw z, (vis p).s) ∧ fr.2.2.2.2.2 = (vis p).sv z ∧
    (vis p).row.y z = yseg Y fr.2.2.1 u

variable {Wk vis tok armCL' armCR' armTL' armTR'}

/-- **The visits listed by the nested walk and by the probe walk at the lifts correspond place by place**
(Lemma 14.36, at an island coefficient; Lemmas 13.25 and 14.24): the arms of both walks keep the correspondence
of a visit and a frame, the first arm of a tensor product `f ⊗ g` at the left lift of the output of `g`, the
label `top g · act t h` and the twist `t s`, the second arm of a composite at `(ρ, 1, 1)`. -/
theorem coreVisits_frames (ha : CoreFrameArms Wk vis tok armCL' armCR' armTL' armTR')
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (z : Z) (Y : List (Fin d)) :
    ∀ (u : CExpr S) (p : V) (fr : WFrame (LiftSt H R.Perms) (Wk.AL z).Sel), CoreFrameRel Wk vis tok z Y p fr u →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ CoreFrameRel Wk vis tok z Y a.2 b.2 a.1)
        (walkVisitList carries island armCL' armCR' armTL' armTR' u p)
        (walkVisitList carries island pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
          (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
          u fr) := by
  refine walkVisitList_forall₂ carries island armCL' armCR' armTL' armTR' _ _ _ _ (CoreFrameRel Wk vis tok z Y)
    ?_ ?_ ?_ ?_
  · rintro p ⟨k, t, vo, off, st, σ⟩ f g ⟨hn, hk, ht, ho, hst, hσ, hy⟩
    obtain ⟨hv, htk⟩ := ha.cl p f g
    have h1 := tokens_length_pos f
    have h2 := tokens_length_pos g
    simp only at hk ht ho hst hσ hy ⊢
    refine ⟨by rw [hv]; rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pArmCLG, ht, htk, rootAt, tokens_length_comp]
      omega
    · simp only [pArmCLG, hv, ho]
      rfl
    · simp only [pArmCLG, hv, hst]
      rfl
    · simp only [pArmCLG, hv, hσ]
      rfl
    · simp only [pArmCLG, hv]
      show ((vis p).row.y z).take (nVars f) = _
      rw [hy]
      exact yseg_comp_left Y vo f g
  · rintro p ⟨k, t, vo, off, st, σ⟩ f g ⟨hn, hk, ht, ho, hst, hσ, hy⟩
    obtain ⟨hv, htk⟩ := ha.cr p f g
    have h2 := tokens_length_pos g
    simp only at hk ht ho hst hσ hy ⊢
    refine ⟨by rw [hv]; rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pArmCRG, ht, htk, rootAt, tokens_length_comp]
      omega
    · simp only [pArmCRG, hv, ho]
      rfl
    · simp only [pArmCRG, hv, hst]
      rfl
    · simp only [pArmCRG, hv, hσ]
      rfl
    · simp only [pArmCRG, hv]
      show ((vis p).row.y z).drop (nVars f) = _
      rw [hy]
      exact yseg_comp_right Y vo f g
  · rintro p ⟨k, t, vo, off, st, σ⟩ f g ⟨hn, hk, ht, ho, hst, hσ, hy⟩
    obtain ⟨hv, htk⟩ := ha.tl p f g
    have h1 := tokens_length_pos f
    have h2 := tokens_length_pos g
    simp only at hk ht ho hst hσ hy ⊢
    refine ⟨by rw [hv]; rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pArmTLG, ht, htk, rootAt, tokens_length_tensor]
      omega
    · simp only [pArmTLG, hv, ho]
      rfl
    · simp only [pArmTLG, hv, hst, liftTenSt]
      have e : (vis p).row.y z = yseg Y vo (.tensor f g) := hy
      show _ = (permLift (Wk.outP g) (vis p).row.ρ, topCL Wk.code Wk.act Wk.inProgram Wk.outP g
        (((vis p).row.y z).drop (nVars f)) (vis p).row.ρ * Wk.act (permTwist (Wk.inProgram g) (Wk.outP g) (vis p).row.ρ)
          ((vis p).tw z), permTwist (Wk.inProgram g) (Wk.outP g) (vis p).row.ρ * (vis p).s)
      rw [e, yseg_tensor_right]
    · simp only [pArmTLG, hv, hσ]
      rfl
    · simp only [pArmTLG, hv]
      show ((vis p).row.y z).take (nVars f) = _
      rw [hy]
      exact yseg_tensor_left Y vo f g
  · rintro p ⟨k, t, vo, off, st, σ⟩ f g ⟨hn, hk, ht, ho, hst, hσ, hy⟩
    obtain ⟨hv, htk⟩ := ha.tr p f g
    have h2 := tokens_length_pos g
    simp only at hk ht ho hst hσ hy ⊢
    refine ⟨by rw [hv]; rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pArmTRG, ht, htk, rootAt, tokens_length_tensor]
      omega
    · simp only [pArmTRG, hv, ho]
      rfl
    · simp only [pArmTRG, hv, hst]
      rfl
    · simp only [pArmTRG, hv, hσ]
      rfl
    · simp only [pArmTRG, hv]
      show ((vis p).row.y z).drop (nVars f) = _
      rw [hy]
      exact yseg_tensor_right Y vo f g

/-- **Every visit of the nested walk has a frame of the probe walk at the lifts** listed at its place. -/
theorem coreVisit_frame (ha : CoreFrameArms Wk vis tok armCL' armCR' armTL' armTR')
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (z : Z) (Y : List (Fin d)) {U : CExpr S} {p₀ : V}
    {fr₀ : WFrame (LiftSt H R.Perms) (Wk.AL z).Sel} (h₀ : CoreFrameRel Wk vis tok z Y p₀ fr₀ U) {u : CExpr S} {p : V}
    (hmem : (u, p) ∈ walkVisitList carries island armCL' armCR' armTL' armTR' U p₀) :
    ∃ fr, (u, fr) ∈ walkVisitList carries island pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
        (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
        U fr₀ ∧ CoreFrameRel Wk vis tok z Y p fr u := by
  have hf := coreVisits_frames ha carries island z Y U p₀ fr₀ h₀
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have hl := hf.length_eq
  have hrel := List.forall₂_iff_get.mp hf
  obtain ⟨hlen, hget⟩ := hrel
  have hb := hget i hi (by rw [← hlen]; exact hi)
  refine ⟨((walkVisitList carries island pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
    (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
    U fr₀)[i]'(by rw [← hlen]; exact hi)).2, ?_, ?_⟩
  · have hm := List.getElem_mem (l := walkVisitList carries island pArmCLG
      (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
      (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
      U fr₀) (by rw [← hlen]; exact hi)
    have e1 : (walkVisitList carries island armCL' armCR' armTL' armTR' U p₀)[i] = (u, p) := he
    simp only [List.get_eq_getElem, e1] at hb
    rw [show (walkVisitList carries island pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
      (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
      U fr₀)[i]'(by rw [← hlen]; exact hi) = (u, ((walkVisitList carries island pArmCLG
        (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
      (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
      U fr₀)[i]'(by rw [← hlen]; exact hi)).2) from Prod.ext hb.1.symm rfl] at hm
    exact hm
  · have e1 : (walkVisitList carries island armCL' armCR' armTL' armTR' U p₀)[i] = (u, p) := he
    simp only [List.get_eq_getElem, e1] at hb
    exact hb.2

end Bridge

/-! ## The probe programs at the visits of the nested walk -/

section Core

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {Wk : CoreWalk R S H d mv Z} {V : Type} {vis : V → CoreVisit.Of Wk} {tok : V → ℕ}
  {armCL' armCR' armTL' armTR' : V → CExpr S → CExpr S → V}
  {St : Type} {eSt : BitEncoding St} {E : Type} {eE : BitEncoding E}
  {sitesP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (List (Option (WFrame (LiftSt H R.Perms) St)))
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits R H) eSt)))}
  {isLocal isStripP isLeafP : CExpr S → Bool} {carries : Fin S.coupons → Bool} {c : CExpr S} {z : Z}
  {Y : List (Fin d)} {enc : (Wk.AL z).Sel → St} {xI : E × (WFrame (LiftSt H R.Perms) St × St)}
  {cl U : CExpr S} {qJ vJ oJ : ℕ} {ρ₀ : H} {sv : (Wk.AL z).Sel} {p₀ : V}

/-- **The visit frame at a visit of the nested walk of an island core at the lifts** (Lemma 14.36, at an
island coefficient): for an island
core `cl ; U` walked through its arms, whose program of visit frames gives its visit frames at the lifts, and a root
visit of the nested walk at the enlarged root `U` corresponding to the frame of the second arm of the core, the frame
at the root token of the subterm of every visit listed by the nested walk is at the offset, the state `(ρ, h, s)` and
the output selected word of the visit, at a variable offset whose part of the tuple are the codes of the visit. -/
theorem probeFramePL_core (ha : CoreFrameArms Wk vis tok armCL' armCR' armTL' armTR')
    (hsites : sitesP.run xI = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (liftCompR 0) (Wk.AL z).take (Wk.AL z).drop Wk.ws
        isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H R.Perms) sv).map (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP isLeafP (.comp cl U))
    (hwalk : (isLeafP (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : CoreFrameRel Wk vis tok z Y p₀ (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _)
      (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H R.Perms), sv) cl U) U)
    {u : CExpr S} {p : V} (hmem : (u, p) ∈ walkVisitList carries isLeafP armCL' armCR' armTL' armTR' U p₀) :
    ∃ fr, CoreFrameRel Wk vis tok z Y p fr u ∧
      (u, fr) ∈ walkVisitList carries isLeafP pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
        (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
        (.comp cl U) (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H R.Perms), sv) ∧
      (probeFramePL eSt eE sitesP).run (xI, rootAt (tok p) u) = some (frEnc enc fr) := by
  obtain ⟨fr, hfr, hrel⟩ := coreVisit_frame ha carries isLeafP z Y h₀ hmem
  have hmemJ : (u, fr) ∈ walkVisitList carries isLeafP pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
      (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
      (.comp cl U) (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H R.Perms), sv) := by
    rw [walkVisitList_comp_walk carries isLeafP _ _ _ _ hwalk]
    exact List.mem_append_left _ (List.mem_append_right _ hfr)
  refine ⟨fr, hrel, hmemJ, ?_⟩
  rw [← hrel.2.2.1]
  exact probeFramePG_visit eE (liftStBits R H) eSt sitesP c hsites hloc hstrip hJ hpf hmemJ

end Core

section CoreEntries

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {Wk : CoreWalk R S H d mv Z} {V : Type} {vis : V → CoreVisit.Of Wk} {tok : V → ℕ} {z : Z} {Y : List (Fin d)}
  {p : V} {fr : WFrame (LiftSt H R.Perms) (Wk.AL z).Sel} {u : CExpr S}

/-- **At the frame of a visit the probe evaluator at the lifts gives the entry of the visit** (`CoreVisit.entryOf`). -/
theorem evalPL_frame_eq (Ev : CoreEval Wk M hsize Λ val) (hrel : CoreFrameRel Wk vis tok z Y p fr u)
    (col : Fin M.blocks) :
    evalPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) Ev.P Ev.isLocal Ev.isStripP (Ev.LH z) (Ev.SH z) (Ev.PH z) u
      (yseg Y fr.2.2.1 u) fr.2.2.2.1 fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1 fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col =
      CoreVisit.entryOf Wk Ev (vis p) z col := by
  obtain ⟨hn, -, -, ho, hst, hσ, hy⟩ := hrel
  rw [CoreVisit.entryOf, CoreEval.eval, hn, ← hy, ho, hst, hσ]

/-- **At the frame of a visit the top label of the node at the lift of the frame is the top label of the visit**
(`CoreVisit.topOf`), and the label of the frame is the label of the visit. -/
theorem topCL_frame_eq (hrel : CoreFrameRel Wk vis tok z Y p fr u) :
    topCL Wk.code Wk.act Wk.inProgram Wk.outP u (yseg Y fr.2.2.1 u) fr.2.2.2.2.1.1 = CoreVisit.topOf Wk (vis p) z ∧
      fr.2.2.2.2.1.2.1 = (vis p).tw z := by
  obtain ⟨hn, -, -, -, hst, -, hy⟩ := hrel
  rw [CoreVisit.topOf, hn, ← hy, hst]
  exact ⟨rfl, rfl⟩

end CoreEntries

end SymPlGH.Evaluation.Odd.Record.EvenProg
