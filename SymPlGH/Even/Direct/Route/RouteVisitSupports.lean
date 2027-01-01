module

public import SymPlGH.Even.Direct.Route.RouteColumnRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowSlotCodes
public import SymPlGH.Even.Direct.Route.RouteVisibleClasses
public import SymPlGH.Evaluation.Odd.Record.WordClassesRestrict

/-!
# The supports of the nodes of the walk of the route at a reached column are preserved

See Lemma 14.36: the supports at a column and the direction fibres are the supports of the positive tests at
that column in the independent readings of the node, pulled back to `Z_*` through the positions and lists of the
node, slot images of group words, which commute with the operation; with Lemma 14.34 (the labelling of a tuple),
read in the labelled frame of Lemmas 13.25 and 14.37, in which all other selections are forced.

At a node of the walk the support of the row at a column is read at one labelling of its expansion at every tuple of
the domain: the consistent labelling agreeing with the codes of the node and the turns of the oracle, unique when every
coordinate is a variable, a word coordinate or fixed by consistency (`LiftedLetters.eq_of_cons_of_agrees`), with legs
commuting with the operation (the restriction of the labelling of the root, `rowVisits_labelled`). Read in the
signature with mirrors (`LiftedLetters.cons_mapSig`,
`WordLines.fullRowOfL_mapSig`), the support at a reached column is the support of the column probe of the node
(`routeRow_column_support_preserved`), hence preserved (`routeVisit_suppAt_preserved`). The output classes of a node
at a reached column are the pullback of the native supports of the visible classes through the positions of its output
selected word (`routeVisit_outCls_preserved`): the words of line letters carry the reached column into reached blocks,
where the visible classes of the reached pairs are the visible classes re-numbered
(`WordClasses.exists_restrict_classOf_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.WordClasses

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} {VC : WordClasses T M} {p : H → Fin M.blocks → Prop}
  (hconst : ∀ l c l' c', VC.classOf l c = VC.classOf l' c' → (VC.classOf l c).isSome → p l c → p l' c')
  (hclosed : ∀ (a : Fin n) (l : H) (i : Fin (R.readerCount (T.lo l a))), M.isLine (T.lo l a) →
    ∀ c d : Fin M.blocks, p (T.σ a * l) c → M.leftOf [⟨T.lo l a, i⟩] c = some d → p l d)

/-- **A restricted class is a class re-numbered**: at the pairs satisfying the predicate, it is the restricted class
exactly where the class is the class of its representative. -/
theorem exists_restrict_classOf_iff (K : Fin (VC.restrict hconst hclosed).classes) :
    ∃ K₀ : Fin VC.classes, ∀ {l : H} {c : Fin M.blocks}, p l c →
      ((VC.restrict hconst hclosed).classOf l c = some K ↔ VC.classOf l c = some K₀) := by
  refine ⟨((restrictIdx VC p).symm K).1, fun {l c} hp => ?_⟩
  have hK : restrictCode VC p ((restrictIdx VC p).symm K).1 = some K := by
    rw [restrictCode_of VC p ((restrictIdx VC p).symm K).2, Subtype.coe_eta]
    exact congrArg some ((restrictIdx VC p).apply_symm_apply K)
  rw [restrict_classOf hconst hclosed hp]
  constructor
  · intro h
    obtain ⟨K₁, hK₁, hc⟩ := Option.bind_eq_some_iff.mp h
    rw [hK₁, restrictCode_inj VC p hc hK]
  · intro h
    rw [h, Option.bind_some, hK]

end SymPlGH.Evaluation.Odd.Record.WordClasses

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)

include laws₀ in
/-- **The support of a node of the walk of the route at a reached column is preserved** (Lemma 14.36): on a preserved
domain, when the expansion of the node keeps its selections and has words of line letters at every lift, every
coordinate of it is a variable, a word coordinate or fixed by consistency, a family of consistent labellings agrees
with the codes of the node and the turns of the oracle on the domain with legs commuting with the operation, the input
selection of the node has the letters of the input word at positions whose codes combine under the operation, the code
legs are the slot legs and the line letters are total lines. -/
theorem routeVisit_suppAt_preserved {M : MoritaLines (C.datum f conj) laws} (WL : WordLines M)
    (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (hdd : ∀ a, K.dual (K.dual a) = a) {dual : Fin (2 * names.length) → Fin (2 * names.length)}
    (hL : (routeLifted C f conj s).TotalLines M dual)
    (X : CompressedExpansion (routeSignature C₀ f conj)) (ws : WordProgram)
    (wp : CExpr (routeSignature C₀ f conj) → List ℕ) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
    {N : ℕ} (O : (Fin N → Fin q) → ℕ → Asel.Sel)
    {mv : (C.datum f conj).Perms → Equiv.Perm R → List (Σ a : Fin (2 * names.length), Fin (readers a)) →
      List (Σ a : Fin (2 * names.length), Fin (readers a))}
    (AL : (Fin N → Fin q) → LiftSelAlg (2 * names.length) readers (C.datum f conj).Perms (Equiv.Perm R) mv)
    (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    {couponOutL : Equiv.Perm R → Fin (routeSignature C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {couponOutLM : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms →
      TSel readers → TSel readers}
    (hco : ∀ ρ k g tu, couponOutLM ρ ((C₀.datum f conj).embedIdx k) g tu = couponOutL ρ k g tu)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignature C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignature C₀ f conj).output k)
    (v : RowVisit (routeSignature C₀ f conj) (Equiv.Perm R) (Fin N → Fin q) (fun z => (AL z).Sel) d)
    {E : Σ u v, OExpr (routeSignature C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws v.node = some (E, ps))
    (hcover : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ ps ∨ j ∈ wordCoords ws X wp v.node) ∨
        (routeLifted C f conj s).FreeCoord laws (routeMat C₀ f conj) A v.ρ E.2.2 j)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2)
    (hℓ₀ : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
        (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMat C₀ f conj) A act readers v.ρ E.2.2
        (ℓ₀ z) ∧
      Agrees code hr E.2.2 (ℓ₀ z) ps (v.y z) ∧
      Agrees code hr E.2.2 (ℓ₀ z) (wordCoords ws X wp v.node) (oracleTurns hrd Asel (O z) v.node v.off))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMat C₀ f conj) A op v.ρ E.2.2 D ℓ₀)
    (hpos : ∀ a, 0 < readers a) (hletters : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = E.1)
    (hs : (routeLifted C f conj s).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2)
    (hlu : ∀ a ∈ E.1, ∀ l, M.isLine ((routeLifted C f conj s).lo l a))
    (hlv : ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLifted C f conj s).lo l a))
    (hq : (C.datum f conj).slotWidth ≤ q) (hCL : CL = RecordCodeLegs.ofSlots (C.datum f conj) hq laws)
    (hposIn : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq ((routeLifted C f conj s).word E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ))
          ((routeLifted C f conj s).posOfReads hreaders E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ)
            (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) E.1
              (TSel.orFirst hpos E.1 ((AL fun x => op (z₁ x) (z₂ x) (z₃ x)).den (v.σ fun x => op (z₁ x) (z₂ x) (z₃ x))))
              (TSel.letters_orFirst hpos E.1 _))) j =
        op (posCode hq ((routeLifted C f conj s).word E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ))
            ((routeLifted C f conj s).posOfReads hreaders E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ)
              (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) E.1
                (TSel.orFirst hpos E.1 ((AL z₁).den (v.σ z₁))) (TSel.letters_orFirst hpos E.1 _))) j)
          (posCode hq ((routeLifted C f conj s).word E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ))
            ((routeLifted C f conj s).posOfReads hreaders E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ)
              (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) E.1
                (TSel.orFirst hpos E.1 ((AL z₂).den (v.σ z₂))) (TSel.letters_orFirst hpos E.1 _))) j)
          (posCode hq ((routeLifted C f conj s).word E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ))
            ((routeLifted C f conj s).posOfReads hreaders E.1 (leftLift (routeLifted C f conj s).σ E.1 v.ρ)
              (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) E.1
                (TSel.orFirst hpos E.1 ((AL z₃).den (v.σ z₃))) (TSel.letters_orFirst hpos E.1 _))) j))
    (col : Fin M.blocks) :
    PreservesRelation op (fun z => v.suppAt WL (routeLifted C f conj s) readers hreaders (routeMat C₀ f conj) A act
      couponOutL hsize code hrd hr X ws wp Asel O AL D col z) := by
  classical
  have hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op v.ρ
      (readsOn (S := routeSignatureM C₀ f conj) E.1) D
      (fun z => SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn E.1 (TSel.orFirst hpos E.1 ((AL z).den (v.σ z)))
        (TSel.letters_orFirst hpos E.1 _)) := by
    subst hCL
    exact (routeLifted C f conj s).commutingLegs_readsOn_of_posCode (laws := laws) hreaders code hr
      (routeMatM C₀ f conj) A op D hq E.1 v.ρ _ rfl (fun z => SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn
        (S := routeSignatureM C₀ f conj) E.1 (TSel.orFirst hpos E.1 ((AL z).den (v.σ z)))
        (TSel.letters_orFirst hpos E.1 _)) hposIn
  by_cases hreach : (routeLifted C f conj s).Reached M v.ρ col
  swap
  · intro z₁ _ _ h₁
    exact absurd h₁.1 hreach
  obtain ⟨u, v', eb⟩ := E
  dsimp only at hcover ℓ₀ hℓ₀ hcomm hletters hs hlu hlv hreads hposIn
  obtain ⟨w, rfl⟩ : ∃ w, dualRev K.dual w = u := ⟨_, dualRev_dualRev K.dual hdd u⟩
  have huniq : ∀ z, D z → ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eb,
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
          ((routeLifted C f conj s).passage laws) (routeMat C₀ f conj) A act readers v.ρ eb ℓ →
      Agrees code hr eb ℓ ps (v.y z) →
      Agrees code hr eb ℓ (wordCoords ws X wp v.node) (oracleTurns hrd Asel (O z) v.node v.off) → ℓ = ℓ₀ z :=
    fun z hz ℓ hc hy' hτ' => (routeLifted C f conj s).eq_of_cons_of_agrees code hr v.ρ eb ps _ hcover ℓ (ℓ₀ z) _ _ hc
      (hℓ₀ z hz).1 hy' (hℓ₀ z hz).2.1 hτ' (hℓ₀ z hz).2.2
  -- the node read in the signature with mirrors
  have hmat := (C₀.datum f conj).signatureMat_embedIdx
  have hcommM := (routeLifted C f conj s).commutingLegs_mapSig CL code hr op (routeMat C₀ f conj)
    (routeMatM C₀ f conj) (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
    (C₀.datum f conj).output_embedIdx hmat v.ρ eb D ℓ₀ hcomm
  have hsM := (routeLifted C f conj s).keepsSelL_mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
    (C₀.datum f conj).output_embedIdx hmat A hreaders couponOutL couponOutLM hco eb hs
  have htv : ∀ z, (routeLifted C f conj s).outSelL readers hreaders couponOutLM v.ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
        (C₀.datum f conj).output_embedIdx eb)
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (C.datum f conj).Perms readers (C₀.datum f conj).embedIdx
        (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx eb (ℓ₀ z))
      ((routeLifted C f conj s).moveSel readers hreaders 1 (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) v.ρ)
        (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z)))) =
      (routeLifted C f conj s).outSelL readers hreaders couponOutL v.ρ eb (ℓ₀ z)
        ((routeLifted C f conj s).moveSel readers hreaders 1
          (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) v.ρ)
          (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z)))) := fun z =>
    (routeLifted C f conj s).outSelL_mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
      (C₀.datum f conj).output_embedIdx hreaders couponOutL couponOutLM hco v.ρ eb (ℓ₀ z) _
  have ev : ∀ z, ((routeLifted C f conj s).outSelL readers hreaders couponOutL v.ρ eb (ℓ₀ z)
      ((routeLifted C f conj s).moveSel readers hreaders 1
        (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) v.ρ)
        (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z))))).letters = v' := fun z =>
    (routeLifted C f conj s).letters_outSelL hcl v.ρ eb (ℓ₀ z) _
      (by rw [(routeLifted C f conj s).letters_moveSel]; exact TSel.letters_orFirst hpos _ _)
  have evM : ∀ z, ((routeLifted C f conj s).outSelL readers hreaders couponOutLM v.ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
        (C₀.datum f conj).output_embedIdx eb)
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (C.datum f conj).Perms readers (C₀.datum f conj).embedIdx
        (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx eb (ℓ₀ z))
      ((routeLifted C f conj s).moveSel readers hreaders 1 (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) v.ρ)
        (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z))))).letters = v' := fun z => by
    rw [htv z]
    exact ev z
  obtain ⟨ν, hν⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_isOnes (G := (C.datum f conj).Perms)
    (readers := readers) (Bend.cupW K.dual K.cupE w)
    (SymPlGH.Evaluation.Odd.Record.Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE w)
  have hB := routeRow_column_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K WL hsize hA
    hT hR mate hf₀ hf φ hφ H hrd hmal hfam hreach w (fun z => TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z)))
    (fun z => TSel.letters_orFirst hpos _ _)
    (SymPlGH.Evaluation.Odd.Record.Expr.mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
      (C₀.datum f conj).output_embedIdx eb) ν hν hsM D hD _
    (fun z hz => ((routeLifted C f conj s).cons_mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
      (C₀.datum f conj).output_embedIdx hmat A v.ρ eb (ℓ₀ z)).mpr (hℓ₀ z hz).1) hcommM hreads evM
    (fun z _ => (routeLifted C f conj s).isLine_of_mem_selWord readers hreaders _ (by rw [evM z]; exact hlv) _)
    (fun z _ => (routeLifted C f conj s).isLine_of_mem_selWord readers hreaders _
      (by rw [TSel.letters_orFirst]; exact hlu) _)
    hL
  have hrow : ∀ z, WL.fullRowOfL (routeLifted C f conj s) readers hreaders (routeMatM C₀ f conj) A hsize v.ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
        (C₀.datum f conj).output_embedIdx eb)
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (C.datum f conj).Perms readers (C₀.datum f conj).embedIdx
        (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx eb (ℓ₀ z)) 1 1
      (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z))) _ (TSel.letters_orFirst hpos _ _) (evM z) col =
      WL.fullRowOfL (routeLifted C f conj s) readers hreaders (routeMat C₀ f conj) A hsize v.ρ eb (ℓ₀ z) 1 1
        (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z))) _ (TSel.letters_orFirst hpos _ _) (ev z)
        col := fun z =>
    (WL.fullRowOfL_congr_out (routeLifted C f conj s) readers hreaders hsize v.ρ _ _ 1 1 _ _ _
      (TSel.letters_orFirst hpos _ _) (htv z) (evM z) (ev z) col).trans
      (WL.fullRowOfL_mapSig (routeLifted C f conj s) readers hreaders (C₀.datum f conj).embedIdx
        (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx hmat A hsize v.ρ eb (ℓ₀ z) 1 1 _ _
        (TSel.letters_orFirst hpos _ _) (ev z) col)
  have key : (fun z => D z ∧ WL.fullRowOfL (routeLifted C f conj s) readers hreaders (routeMatM C₀ f conj) A hsize
      v.ρ (SymPlGH.Evaluation.Odd.Record.Expr.mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
        (C₀.datum f conj).output_embedIdx eb)
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (C.datum f conj).Perms readers (C₀.datum f conj).embedIdx
        (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx eb (ℓ₀ z)) 1 1
      (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z))) _ (TSel.letters_orFirst hpos _ _) (evM z) col ≠ 0) =
      (fun z => v.suppAt WL (routeLifted C f conj s) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code
        hrd hr X ws wp Asel O AL D col z) := by
    funext z
    apply propext
    rw [hrow z]
    constructor
    · rintro ⟨hz, hne⟩
      have hr : rowNZ WL (routeLifted C f conj s) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hr
          X ws wp v.ρ v.node (v.y z) (oracleTurns hrd Asel (O z) v.node v.off)
          (TSel.orFirst hpos (dualRev K.dual w) ((AL z).den (v.σ z))) col :=
        ⟨⟨_, v', eb⟩, ps, hE, ℓ₀ z, TSel.letters_orFirst hpos _ _, ev z, (hℓ₀ z hz).1, (hℓ₀ z hz).2.1,
          (hℓ₀ z hz).2.2, hne⟩
      rw [TSel.orFirst_of_letters hpos (hletters z hz)] at hr
      exact ⟨hreach, hz, hr⟩
    · rintro ⟨-, hz, hr⟩
      rw [← TSel.orFirst_of_letters hpos (hletters z hz)] at hr
      obtain ⟨E', ps', hE', ℓ, eu, ev', hc, hy', hτ', hne⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hE'.symm.trans hE))
      obtain rfl := huniq z hz ℓ hc hy' hτ'
      exact ⟨hz, hne⟩
  rw [← key]
  exact hB

/-- **The output classes of a node of the walk of the route at a reached column are preserved** (proof of Lemma 14.36: a
relabelled table is the pullback of a preserved support), for the visible classes of the reached
pairs: on a preserved domain, on the slot legs, when the output selected word of the node has the letters of a word of
line letters at every position of the walk, whose permutation is the output permutation of the node, at positions whose
codes combine under the operation. -/
theorem routeVisit_outCls_preserved {M : MoritaLines (C.datum f conj) laws} (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (hq : (C.datum f conj).slotWidth ≤ q) (hCL : CL = RecordCodeLegs.ofSlots (C.datum f conj) hq laws)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    (inProgram outP : CExpr (routeSignature C₀ f conj) → Equiv.Perm R) (ws : WordProgram) {N : ℕ}
    {mv : (C.datum f conj).Perms → Equiv.Perm R → List (Σ a : Fin (2 * names.length), Fin (readers a)) →
      List (Σ a : Fin (2 * names.length), Fin (readers a))}
    (AL : (Fin N → Fin q) → LiftSelAlg (2 * names.length) readers (C.datum f conj).Perms (Equiv.Perm R) mv)
    (HoutL : (z : Fin N → Fin q) → CExpr (routeSignature C₀ f conj) → List (Fin d) → ℕ → Equiv.Perm R →
      (AL z).Sel → (AL z).Sel)
    (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (v : RowVisit (routeSignature C₀ f conj) (Equiv.Perm R) (Fin N → Fin q) (fun z => (AL z).Sel) d)
    {w : List (Fin (2 * names.length))} (houtP : outP v.node = wordPerm (routeLifted C f conj s).σ w)
    (hpos : ∀ a, 0 < readers a) (hletO : ∀ z, D z → TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = w)
    (hlines : ∀ x ∈ (routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ), M.isLine x)
    (hposOut : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq ((routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ))
          ((routeLifted C f conj s).posOfReads hreaders w (leftLift (routeLifted C f conj s).σ w v.ρ)
            (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) w
              (TSel.orFirst hpos w (v.outSel readers code act inProgram outP ws AL HoutL fun x => op (z₁ x) (z₂ x) (z₃ x)))
              (TSel.letters_orFirst hpos w _))) j =
        op (posCode hq ((routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ))
            ((routeLifted C f conj s).posOfReads hreaders w (leftLift (routeLifted C f conj s).σ w v.ρ)
              (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) w
                (TSel.orFirst hpos w (v.outSel readers code act inProgram outP ws AL HoutL z₁))
                (TSel.letters_orFirst hpos w _))) j)
          (posCode hq ((routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ))
            ((routeLifted C f conj s).posOfReads hreaders w (leftLift (routeLifted C f conj s).σ w v.ρ)
              (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) w
                (TSel.orFirst hpos w (v.outSel readers code act inProgram outP ws AL HoutL z₂))
                (TSel.letters_orFirst hpos w _))) j)
          (posCode hq ((routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ))
            ((routeLifted C f conj s).posOfReads hreaders w (leftLift (routeLifted C f conj s).σ w v.ρ)
              (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) w
                (TSel.orFirst hpos w (v.outSel readers code act inProgram outP ws AL HoutL z₃))
                (TSel.letters_orFirst hpos w _))) j))
    (col : Fin M.blocks)
    (K : Fin ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT
      hL).classes) :
    PreservesRelation op (v.outCls (routeLifted C f conj s) readers hreaders code act inProgram outP ws AL HoutL
      ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL) D col K) := by
  by_cases hreach : (routeLifted C f conj s).Reached M v.ρ col
  swap
  · intro z₁ _ _ h₁
    exact absurd h₁.2.1 hreach
  obtain ⟨U, posU, hUρ, hU, hUc⟩ := id hreach
  have hl : permLift (outP v.node) v.ρ = leftLift (routeLifted C f conj s).σ w v.ρ := by
    rw [houtP, permLift_wordPerm]
  have hop : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0) := fun m F hF => hfam m F (by subst hCL; exact hF)
  refine RowVisit.outCls_preserved (routeLifted C f conj s) readers hreaders code act inProgram outP ws AL HoutL _ D hD hq v
    col K ((routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ))
    (fun z => (routeLifted C f conj s).posOfReads hreaders w _
      (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := routeSignatureM C₀ f conj) w
        (TSel.orFirst hpos w (v.outSel readers code act inProgram outP ws AL HoutL z)) (TSel.letters_orFirst hpos w _)))
    (fun z hz => by
      rw [hl]
      exact (congrArg (fun t => (routeLifted C f conj s).selWord readers hreaders t
        (leftLift (routeLifted C f conj s).σ w v.ρ)) (TSel.orFirst_of_letters hpos (hletO z hz))).symm.trans
        ((routeLifted C f conj s).selectedAt_posOfReads hreaders w _ _ (TSel.letters_orFirst hpos w _)).symm)
    hposOut ?_
  rw [hl]
  obtain ⟨K₀, hK₀⟩ := WordClasses.exists_restrict_classOf_iff _ _ K
  have key : ∀ pos, (M.leftOf (selectedAt ((routeLifted C f conj s).word w
        (leftLift (routeLifted C f conj s).σ w v.ρ)) pos) col).bind
        (((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL).classOf
          (leftLift (routeLifted C f conj s).σ w v.ρ)) = some K ↔
      (M.leftOf (selectedAt ((routeLifted C f conj s).word w (leftLift (routeLifted C f conj s).σ w v.ρ)) pos)
        col).bind ((routeVisibleClasses C C₀ f conj s laws A readers hreaders M mate hA1 hf₀ hf hA hT hL).classOf
          (leftLift (routeLifted C f conj s).σ w v.ρ)) = some K₀ := by
    intro pos
    cases hd : M.leftOf (selectedAt ((routeLifted C f conj s).word w
        (leftLift (routeLifted C f conj s).σ w v.ρ)) pos) col with
    | none => simp
    | some c₁ =>
        simp only [Option.bind_some]
        exact hK₀ (LiftedLetters.Reached.append hreach w pos hlines hd)
  simp only [key]
  exact routeWordClassTest_preserved C C₀ f conj s laws A readers hreaders M hq hA hT mate hA1 hf₀ hf φ hφ H code hrd
    hL hmal hop U w hUρ posU hU hUc hlines K₀

end SymPlGH.Record.Direct
