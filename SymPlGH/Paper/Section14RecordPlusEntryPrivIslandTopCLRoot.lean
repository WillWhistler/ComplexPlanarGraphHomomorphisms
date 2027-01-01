module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLNodes
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRestMatch
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesBank

/-!
# The top label of a detached tree and of its island core (Section 14.10; proof of Lemma 14.23)

The expansion of a detached tree in `D⁺` is its inclusion (a forced local tensor), then the equality tensor of one
leg followed by its tree, between the identities of the two colour wires, then its rail (the crossing of the colour
wire with its string and the equality tensor of two legs). Its evaluation is the island core after the legs of the
bank wire, beside the identity of the empty word: the closure, the unit of the enlarged COPY and the enlarged tree.

At tuples matched on the island sites with the bank start (`islandSitesB`), the two top labels are those of the tree
and of the enlarged tree (`topCL_detached_root`): the forced local tensors carry the label `1`, every other node
carries no occurrence, and the rail keeps the permutation. So when the tree and the enlarged tree have the same top
labels (`TopRel`), so do the detached tree and its island core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)

/-- **A forced local tensor with its legs carries the label `1`**: its legs carry no occurrence and its coupon is read
at the forced label `c₁`, which decodes to `1`. -/
theorem topCL_forcedWrap (hactOne : ∀ t, act t 1 = 1) {c₁ : Fin d} (hc₁ : Expr.decodePerm code c₁ = some 1)
    (r₀ r₁ : CExpr S) (k : Fin S.coupons) (h₀ : OccFree r₀ = true) (h₁ : OccFree r₁ = true) (y : List (Fin d))
    (hy : y[nVars r₀]? = some c₁) (ρ : H) :
    topCL code act inProgram outP (.comp r₀ (.comp (.occ k) r₁)) y ρ = 1 := by
  simp only [topCL]
  rw [topCL_occFree code act inProgram outP hactOne r₀ h₀, topCL_occFree code act inProgram outP hactOne r₁ h₁, hactOne,
    mul_one, one_mul]
  have e : ((List.take (nVars (CExpr.occ (S := S) k)) (List.drop (nVars r₀) y)).head?) = some c₁ := by
    rw [List.head?_take]
    simp [nVars, CExpr.varKinds, List.head?_drop, hy]
  rw [e]
  simp [hc₁, hactOne]

end Forced

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem occFree_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word), OccFree (Cat.readsAt ws lg o w) = true
  | _, [] => rfl
  | o, a :: rest => by
      simp only [PlusCatalogue.readsAt, OccFree, occFree_of_legPiece _ (hlg o a), occFree_readsAt lg hlg (o + 1) rest,
        Bool.and_self]

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion P.R.signature} {ws₁ ws' : WordProgram} {fc : Fin P.R.signature.coupons → Bool}
  {c₁ : Fin d}

set_option maxHeartbeats 1000000 in
/-- **The top label of a detached tree and of its island core** at tuples matched on the island sites with the bank
start: when the tree `tm` and the enlarged tree `body` have the same top labels, the detached tree `.comp incl rest`
and its evaluation have the same top label at every right lift. -/
theorem topCL_detached_root (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1)
    (hc₁ : Expr.decodePerm code c₁ = some 1)
    (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (x cT cF : Letter) (hx : IsBankLeg (lg 0 x))
    (hT : ∃ p, lg 1 cT = .identity p) (hF : ∃ p, lg 2 cF = .identity p)
    {one tm RL RR body : CExpr P.R.signature} (pCv pC : ℕ × Bool)
    (uo ut : WrapUnit P.R.signature) (hfo : fc uo.1 = true) (hno : uo.nVars = 1) (hft : fc ut.1 = true)
    (hnt : ut.nVars = 1)
    (hWU : wrapUnits (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)) =
      [uo] ++ (wrapUnits tm ++ [ut]))
    (hoN : nVars one = 1) (hoTop : ∀ ρ : H, topCL code act (inPC T X ws₁) (outPC T X ws₁) one [c₁] ρ = 1)
    (hRL : cexprNoVars RL = true) (hRRN : nVars RR = 1)
    (hRRTop : ∀ ρ : H, topCL code act (inPC T X ws₁) (outPC T X ws₁) RR [c₁] ρ = 1)
    (hpC : outPC T X ws₁ (.identity pC) = 1)
    (hPQ : outPC T X ws₁ (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) =
      outPC T X ws₁ (.comp RL RR))
    (e : ℕ × Bool) (l : ℕ) (pN root : ℕ × Bool) (lcu : ℕ) (pr pl : ℕ × Bool)
    (hTR : TopRel T code act X X' ws₁ ws' fc c₁ tm body)
    (y y' : List (Fin d))
    (hy : y.length = nVars (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))))
    (hy' : y'.length = nVars (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
      (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))))
    (hok : ForcedOK (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))).2 y)
    (hsrc : SrcMatch (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))).1 y y') (ρ : H) :
    topCL code act (inPC T X' ws') (outPC T X' ws') (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) y' ρ =
      topCL code act (inPC T X ws₁) (outPC T X ws₁) (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
        (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))) y ρ := by
  obtain ⟨-, -, -, hls, hlf, hbd, hrd, Ht⟩ := hTR
  -- the sites
  rw [islandSitesB_detached Cat ws X ws₁ fc c₁ lg hlg k hk x cT cF hx hT hF _ _ _ e l pN root] at hok hsrc
  have hD : decoderUnits (CExpr.comp (.table lcu pr pl) body) = [] ++ (decoderUnits body ++ []) := by
    simp [decoderUnits]
  have hRo : (readoutUnits fc 0 [uo]).length = ([] : List (Fin P.R.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfo]
  have hS : islandSites fc c₁ (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
      (.comp (.table lcu pr pl) body) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁])) := by
    rw [islandSites_eq_U, hWU, hD, islandSitesU_append _ _ _ _ _ _ hRo, islandSitesU_append _ _ _ _ _ _ hrd]
    simp [islandSitesU, unitsForced_forced_single fc c₁ uo hfo hno, unitsForced_forced_single fc c₁ ut hft hnt]
    rfl
  rw [hS] at hok hsrc
  generalize islandSites fc c₁ tm body = sT at hls hlf hbd Ht hok hsrc
  obtain ⟨sb, fb⟩ := sT
  simp only at hls hlf hbd Ht
  -- the bank leg
  have hbank := reflSites_bankLeg (d := d) X ws₁ hx (Cat.emptyAddr ws, false)
  have hr : Cat.readsAt ws lg 0 [x] = .tensor (lg 0 x) (.identity (Cat.emptyAddr ws, false)) := rfl
  rw [← hr] at hbank
  set bS := reflSrc X ws₁ (Cat.readsAt ws lg 0 [x]) with hbS
  set bF := (reflForced (d := d) X ws₁ (Cat.readsAt ws lg 0 [x])) with hbF
  have hbN : nVars (Cat.readsAt ws lg 0 [x]) = bF.length ∧ bS.length = bF.length ∧ ∀ s ∈ bS, ∀ i ∈ s, i < bF.length := by
    have h1 := congrArg Prod.fst hbank
    have h2 := congrArg Prod.snd hbank
    simp only at h1 h2
    rcases hx with ⟨a, ha⟩ | ⟨p, hp⟩
    · have hread : isReadLeg (lg 0 x) = true := by rw [ha]; rfl
      rw [hread] at h1 h2
      simp only [if_true] at h1 h2
      rw [h1, h2, hr, ha]
      refine ⟨by simp [nVars, CExpr.varKinds], rfl, ?_⟩
      intro s hs i hi
      simp only [List.mem_singleton] at hs
      subst hs
      simp only [Option.mem_def, Option.some.injEq] at hi
      subst hi
      simp
    · have hread : isReadLeg (lg 0 x) = false := by rw [hp]; rfl
      rw [hread] at h1 h2
      simp only [Bool.false_eq_true, if_false] at h1 h2
      rw [h1, h2, hr, hp]
      refine ⟨by simp [nVars, CExpr.varKinds], rfl, ?_⟩
      intro s hs
      simp at hs
  obtain ⟨hbN, hbSl, hbSb⟩ := hbN
  clear_value bS bF
  -- the variables
  have nIncl : nVars (Cat.wrapOcc ws lg k [x] [cT, cF]) = bF.length + 1 := by
    obtain ⟨pT, hpT⟩ := hT
    obtain ⟨pF, hpF⟩ := hF
    simp only [PlusCatalogue.wrapOcc, EvenProg.nVars_comp, hbN]
    simp [PlusCatalogue.readsAt, hpT, hpF, EvenProg.nVars_tensor, nVars, CExpr.varKinds]
  have nRest : nVars (CExpr.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)) =
      1 + nVars tm + 1 := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hoN, hRRN, nVars_of_cexprNoVars RL hRL]
    simp [nVars, CExpr.varKinds]; try omega
  rw [EvenProg.nVars_comp, nIncl, nRest] at hy
  have nPriv : nVars (CExpr.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
      (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) = bS.length + nVars body := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hbN, hbSl]
    simp [nVars, CExpr.varKinds]
  rw [nPriv] at hy'
  obtain ⟨yb, y₁, rfl, hyb⟩ : ∃ yb y₁, y = yb ++ y₁ ∧ yb.length = bF.length :=
    ⟨y.take bF.length, y.drop bF.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨yb', z', rfl, hyb'⟩ : ∃ yb' z', y' = yb' ++ z' ∧ yb'.length = bS.length :=
    ⟨y'.take bS.length, y'.drop bS.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  have hz' : z'.length = nVars body := by simp at hy'; omega
  rcases y₁ with _ | ⟨t₀, y₂⟩
  · simp at hy; omega
  rcases y₂ with _ | ⟨t₁, y₃⟩
  · simp at hy; omega
  rcases List.eq_nil_or_concat y₃ with rfl | ⟨ytm, t₂, rfl⟩
  · simp at hy; omega
  rw [List.concat_eq_append] at hy hok hsrc ⊢
  have hytm : ytm.length = nVars tm := by simp at hy; omega
  -- the forced labels and the sources
  have hok' : ForcedOK (catSites (bS, bF) (catSites ([], [some c₁])
      (catSites ([], [some c₁]) (catSites (sb, fb) ([], [some c₁]))))).2 (yb ++ t₀ :: t₁ :: (ytm ++ [t₂])) := hok
  have hsrc' : SrcMatch (catSites (bS, bF) (catSites ([], [some c₁])
      (catSites ([], [some c₁]) (catSites (sb, fb) ([], [some c₁]))))).1 (yb ++ t₀ :: t₁ :: (ytm ++ [t₂]))
      (yb' ++ z') := hsrc
  clear hok hsrc
  simp only [catSites, List.nil_append] at hok'
  rw [forcedOK_append_iff (by omega), forcedOK_forced_cons_iff, forcedOK_forced_cons_iff,
    forcedOK_append_iff (by omega)] at hok'
  obtain ⟨-, ht₀, ht₁, hokT, hlast⟩ := hok'
  rw [forcedOK_single_iff] at hlast
  subst t₀ t₁ t₂
  rw [srcMatch_catSites_iff (bS, bF) _ (by simp only; omega) (by simp only; omega) (by simpa [hyb] using hbSb),
    srcMatch_forced_cons_iff, srcMatch_forced_cons_iff, ← List.append_nil z',
    srcMatch_catSites_iff (sb, fb) ([], [some c₁]) (by simp only; omega) (by simp only; omega)
      (fun s hs i hi => by have := hbd s hs i hi; omega)] at hsrc'
  obtain ⟨-, hsT, -⟩ := hsrc'
  have hT' := Ht ytm z' hytm hz' hokT hsT ρ
  -- the private top label
  have hpriv : topCL code act (inPC T X' ws') (outPC T X' ws') (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
      (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) (yb' ++ z') ρ =
      topCL code act (inPC T X' ws') (outPC T X' ws') body z' ρ := by
    rw [topCL_tensor_free_left code act (inPC T X' ws') (outPC T X' ws') hact1 hactOne _ _ rfl rfl]
    simp only [topCL]
    rw [topCL_occFree code act _ _ hactOne _ (occFree_readsAt Cat ws lg hlg 0 [x]), hactOne, mul_one]
    rw [hactOne, hactOne, mul_one, mul_one]
    simp only [nVars_table, List.drop_zero, hbN]
    rw [show nVars (CExpr.identity (S := P.R.signature) e) = 0 from by simp [nVars, CExpr.varKinds], List.drop_zero,
      ← hbSl, ← hyb', List.drop_left]
  -- the public top label
  have hpub : topCL code act (inPC T X ws₁) (outPC T X ws₁) (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (yb ++ c₁ :: c₁ :: (ytm ++ [c₁])) ρ = topCL code act (inPC T X ws₁) (outPC T X ws₁) tm ytm ρ := by
    have eT : (yb ++ c₁ :: c₁ :: (ytm ++ [c₁])).take (nVars (Cat.wrapOcc ws lg k [x] [cT, cF])) = yb ++ [c₁] := by
      rw [nIncl, show yb ++ c₁ :: c₁ :: (ytm ++ [c₁]) = (yb ++ [c₁]) ++ (c₁ :: (ytm ++ [c₁])) by simp,
        List.take_left' (by simp; omega)]
    have eD : (yb ++ c₁ :: c₁ :: (ytm ++ [c₁])).drop (nVars (Cat.wrapOcc ws lg k [x] [cT, cF])) =
        c₁ :: (ytm ++ [c₁]) := by
      rw [nIncl, show yb ++ c₁ :: c₁ :: (ytm ++ [c₁]) = (yb ++ [c₁]) ++ (c₁ :: (ytm ++ [c₁])) by simp,
        List.drop_left' (by simp; omega)]
    have hincl : topCL code act (inPC T X ws₁) (outPC T X ws₁) (Cat.wrapOcc ws lg k [x] [cT, cF]) (yb ++ [c₁]) ρ = 1 := by
      unfold PlusCatalogue.wrapOcc
      refine topCL_forcedWrap code act _ _ hactOne hc₁ _ _ k (occFree_readsAt Cat ws lg hlg 0 [x])
        (occFree_readsAt Cat ws lg hlg _ _) _ ?_ ρ
      rw [hbN, List.getElem?_append_right (by omega)]
      simp [hyb]
    rw [topCL_comp_eq, eT, eD, hincl, hactOne, mul_one]
    rw [topCL_comp_eq, topCL_comp_eq, topCL_occFree code act _ _ hactOne RL (occFree_of_cexprNoVars RL hRL), hactOne,
      mul_one, hPQ, permTwist_self, hact1, nVars_of_cexprNoVars RL hRL, List.drop_zero]
    have nP1 : nVars (CExpr.tensor (S := P.R.signature) (.identity pCv) (.tensor (.comp one tm) (.identity pC))) =
        (c₁ :: ytm).length := by
      simp [EvenProg.nVars_tensor, EvenProg.nVars_comp, hoN, nVars, CExpr.varKinds, hytm]; omega
    rw [nP1, show c₁ :: (ytm ++ [c₁]) = (c₁ :: ytm) ++ [c₁] by simp, List.drop_left, List.take_left, hRRTop, one_mul]
    rw [topCL_tensor_free_left code act (inPC T X ws₁) (outPC T X ws₁) hact1 hactOne _ _ rfl rfl,
      topCL_tensor_free_right code act (inPC T X ws₁) (outPC T X ws₁) hactOne _ _ rfl, hpC,
      show permLift (1 : H) ρ = ρ by simp [permLift]]
    rw [show nVars (CExpr.identity (S := P.R.signature) pCv) = 0 by simp [nVars, CExpr.varKinds], List.drop_zero,
      show nVars (CExpr.comp (S := P.R.signature) one tm) = (c₁ :: ytm).length by
        simp [EvenProg.nVars_comp, hoN, hytm]; omega, List.take_length, topCL_comp_forced hactOne one tm hoN hoTop]
  rw [hpriv, hpub]
  exact hT'

end Root

end SymPlGH.Paper.Section14Record
