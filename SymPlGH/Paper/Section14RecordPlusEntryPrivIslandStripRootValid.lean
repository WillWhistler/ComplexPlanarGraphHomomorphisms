module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTree

/-!
# The tuples of a detached tree and of its island core matched on the island sites (Section 14.10; Lemma 14.37)

At tuples matched on the island sites with the bank start (`islandSitesB`), the tuple of the detached tree is the
tuple of its inclusion, two forced labels, the tuple of its tree and a forced label; the tuple of its evaluation is the
tuple of the legs of the bank wire and the tuple of the enlarged tree; and the tuples of the tree and of the enlarged
tree are matched on their island sites (`validT_detached_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion P.R.signature} {ws₁ ws' : WordProgram} {fc : Fin P.R.signature.coupons → Bool}
  {c₁ : Fin d}

set_option maxHeartbeats 1000000 in
/-- **Tuples matched on the island sites with the bank start of a detached tree and of its island core** split into
the variables of the inclusion, the forced labels of the equality tensors and tuples matched on the island sites of
the tree `tm` and of the enlarged tree `body` (the variables of the evaluation after those of the legs of the bank
wire). -/
theorem validT_detached_root (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1)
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
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))).1 y y') :
    ∃ (yb ytm yb' z' : List (Fin d)), y = yb ++ c₁ :: c₁ :: (ytm ++ [c₁]) ∧ y' = yb' ++ z' ∧
      yb.length + 1 = nVars (Cat.wrapOcc ws lg k [x] [cT, cF]) ∧ yb'.length = nVars (Cat.readsAt ws lg 0 [x]) ∧
      ValidT fc c₁ tm body ytm z' := by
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
  unfold ValidT
  generalize islandSites fc c₁ tm body = sT at hls hlf hbd Ht hok hsrc ⊢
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
  exact ⟨yb, ytm, yb', z', rfl, rfl, by rw [nIncl, hyb], by rw [hbN, hyb', hbSl], hytm, hz', hokT, hsT⟩

end Root

end SymPlGH.Paper.Section14Record
