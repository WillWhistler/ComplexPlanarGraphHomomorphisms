module

public import SymPlGH.Even.Direct.OwnerStartReaders
public import SymPlGH.Even.Direct.TerminalFlip

/-!
# The carried variables and the leaving letters of a route owner reach starts

Lemma 14.34 (a strand is a path through the nodes with one start; every strand of the expansion has a chosen start,
at an end or at a cut of a circle, with a variable
x_tau. Its position at a piece is x_tau carried along the strand).

An end of a route recipe read by a variable has no partner (`readerEnd_free`). A carried variable of the recipe that is
not a start variable reads an end at which its strand arrives; the other end without a partner of the strand is the
start of the strand: a place of the target at which the strand enters, or an end read by a start variable
(`resolve_start`). On a strand meeting no place the start is the preferred end, so an output end or the current
argument of a transport when the end read is one (`Expr.argEnd_iff_transportArg`: at the route the current arguments
of the shifting tables are those of the transports), and a free output end off the rails is read
(`Expr.outEnd_reader`). So every carried variable is linked off the pairs of the cuts to
an output letter or a start variable (`carried_conn`), and every leaving output letter off the rails to an entering
output letter or a start variable (`leaving_conn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **At the route the current arguments of the shifting tables are those of the transports** (Lemma 14.34): with the
table sources of the route, the only table of list `1` shifting its letters by one with its first output fresh is the
transport. -/
theorem Expr.argEnd_iff_transportArg {ws : WordProgram} {listOne : ℕ → Bool} {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {r : Recipe}
    (htl : ∀ c ∈ recipeTriples r, c.1 = transportLabel → listOne c.1 = true) (e : (ℕ × ℕ) × Bool) :
    Expr.ArgEnd ws listOne (letterSrcAt transportLabel coreOf) r e ↔ Expr.TransportArg ws transportLabel r e := by
  constructor
  · rintro ⟨c, hc, -, hsh, h1, h2, h3⟩
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    by_contra hne
    have key0 := hsh 1 1 0
    have key1 := hsh 1 1 1
    cases hco : coreOf c.1 with
    | none => simp [letterSrcAt, tableSrcAt, hne, hco] at key1
    | some k => cases k <;> simp [letterSrcAt, tableSrcAt, hne, hco, cuSrc, dpSrc, slLetterSrc] at key0 key1
  · rintro ⟨c, hc, h0, h1, h2, h3⟩
    refine ⟨c, hc, htl c hc h0, fun n m j => ?_, h1, h2, h3⟩
    simp [letterSrcAt, tableSrcAt, h0]

/-- **The free output ends off the rails are read** (Lemma 14.34): when a free output of a table of list `1`
is the new current of a transport or lies on the rails, an end without a partner inside a coupon of an output letter
off the rails is the output of an occurrence or the new current of a transport. -/
theorem Expr.outEnd_reader {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {transportLabel : ℕ} {rail : Letter → Bool} {r : Recipe} (hnd : r.addresses.Nodup)
    (hfree : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ j < (ws.word c.2.2).length,
      Expr.joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) ((c.2.2, j), false) = none →
      (c.1 = transportLabel ∧ j = 0) ∨ rail (Expr.letterOf ws (c.2.2, j)) = true)
    {e : (ℕ × ℕ) × Bool} (he : Expr.joinPartner ws listOne tsrc r e = none) (hpos : e.1 ∈ Expr.positions ws r)
    (hoff : rail (Expr.letterOf ws e.1) = false) (hout : Expr.OutEnd r e) :
    Expr.OccOut ws listOne r e ∨ Expr.TransportOut ws transportLabel r e := by
  obtain ⟨c, hc, h1, h2⟩ := hout
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only at h1 h2 hoff hpos
  subst h1 h2
  obtain ⟨w, -, hxw⟩ := List.mem_flatMap.mp hpos
  obtain ⟨hw, hlt⟩ := (Expr.mem_posWord ws).mp hxw
  simp only at hw hlt
  subst hw
  cases hl : listOne c.1
  · exact Or.inl ⟨c, hc, hl, rfl, hlt, rfl⟩
  · rw [Expr.joinPartner_insideEnd ws listOne tsrc r hnd c hc ((c.2.2, i), false) (Or.inl ⟨rfl, rfl⟩)] at he
    rcases hfree c hc hl i hlt he with ⟨htc, hj0⟩ | hr
    · exact Or.inr ⟨c, hc, htc, rfl, hj0, by omega, rfl⟩
    · rw [hr] at hoff
      exact absurd hoff (by decide)

section Conn

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL : ℕ → Bool) (lab : ℕ → List LabelSeg)

/-- **An end of a route recipe read by a variable has no partner** (Lemma 14.34): the end inside an
occurrence of an output letter, the new current of a transport (continuing no letter) and its current argument (which
no output letter continues). -/
theorem readerEnd_free {r : Recipe} (hnd : r.addresses.Nodup)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) {y : ℕ × ℕ} {b : Bool} (hy : ReaderEnd NT rail ws0 transportLabel c y b) :
    Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r (y, b) = none := by
  rcases hy with ⟨hL, hy1, hy2, rfl, -⟩ | ⟨htl, hy1, hy2, ht0, rfl⟩ | ⟨htl, hy1, hy2, rfl⟩
  · exact Expr.joinPartner_of_occOut hnd ⟨c, hc, (hLL c hc).trans hL, hy1, hy2, rfl⟩
  · rw [Expr.joinPartner_insideEnd ws0 listOne _ r hnd c hc (y, false) (Or.inl ⟨hy1, rfl⟩)]
    obtain ⟨l, s, t⟩ := c
    obtain ⟨y1, j⟩ := y
    simp only at htl hy1 hy2 ht0
    subst hy1 hy2
    subst l
    have hl1 : listOne transportLabel = true := (hLL _ hc).trans (H.tl _ hc rfl)
    simp [Expr.joinPartner, hl1, ht0, letterSrcAt, tableSrcAt]
  · rw [Expr.joinPartner_insideEnd ws0 listOne _ r hnd c hc (y, true) (Or.inr ⟨hy1, rfl⟩)]
    obtain ⟨l, s, t⟩ := c
    obtain ⟨y1, j⟩ := y
    simp only at htl hy1 hy2
    subst hy1
    subst l
    have hl1 : listOne transportLabel = true := (hLL _ hc).trans (H.tl _ hc rfl)
    have hst : y1 ≠ t := ne_of_mem_recipeTriples r hnd _ hc
    obtain ⟨hsr, htr⟩ := recipeTriples_addresses r _ hc
    obtain ⟨Xs, μ, ν, hs, ht⟩ := (H.shape _ hc (H.tl _ hc rfl)).transport rfl
    have hlt : (ws0.word t).length = (ws0.word y1).length := by
      rw [← H.len t htr, ← H.len y1 hsr, hs, ht]
      simp
    simp only [Expr.joinPartner, hl1, ↓reduceIte, hst, false_and, Option.map_eq_none_iff,
      show j < (ws0.word y1).length by omega, and_self]
    rw [List.find?_eq_none]
    intro j' hj'
    rw [List.mem_range] at hj'
    simp only [letterSrcAt, ↓reduceIte, tableSrcAt, decide_eq_true_eq]
    split_ifs
    · simp
    · simp only [Option.some.injEq]
      omega

/-- The places before a place of a list of letters of one letter each count its letters. -/
theorem runStart_one {L : List ((ℕ × ℕ) × Bool)} (h : ∀ xa ∈ L, letLen ws ra segs xa.1 = 1) {K : ℕ}
    (hK : K ≤ L.length) : runStart ws ra segs L K = K := by
  unfold runStart
  have hm : (L.take K).map (fun xa => letLen ws ra segs xa.1) = List.replicate K 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [Nat.min_eq_left hK], fun b hb => ?_⟩
    obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp hb
    exact h xa (List.mem_of_mem_take hxa)
  rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_one]

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The other end without a partner of a strand arriving at an end is its start** (for
Lemma 14.24): a place of the target
of the recipe, whose output letter has the origin of the end, or an end read by a start variable linked to its origin.
-/
theorem resolve_start {r : Recipe} (hnd : r.addresses.Nodup) (hR : OccInputsEmpty NT ws ra r)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 [])
    (hsrc : r.segSrc segs ra = []) (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hcl : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hdir : ∀ a ∈ r.addresses, ∀ i < (ws0.word a).length,
      ((segs (ra a)).getD i (0, false, false, 0)).2.2.1 = (Expr.labOf lab (a, i)).2.2)
    {e₁ : (ℕ × ℕ) × Bool} (hpos : e₁.1 ∈ Expr.positions ws0 r)
    (hread : e₁ ∈ Expr.tgtEnds ws0 r ∨ ∃ c ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c e₁.1 e₁.2)
    (hout : Expr.endOut lab e₁ = false)
    (hne : endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e₁ 0 ≠ .occOut)
    (hoL : (outLettersC X ws (recipeC NT ws ra cutsAt r)).length = (Expr.tgtPos ws0 r).length) :
    ∃ a, ((∃ K x b, (Expr.tgtPos ws0 r)[K]? = some (x, b) ∧ e₁ = (x, !b) ∧ a = .inr K) ∨
        ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
          recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true ∧ a = .inl (.var e'.2.2)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e₁ 0)) a := by
  have hl0 : ([] : List AccTerm).length = (r.segSrc segs ra).length := by rw [hsrc]; rfl
  have hletOne : ∀ x ∈ Expr.positions ws0 r, letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact letLen_eq_one ws ra segs (H.one _ ha) (by rw [H.len _ ha]; exact hlt)
  rcases hread with ht | hy
  · -- a place of the target
    obtain ⟨K, hK⟩ := List.mem_iff_getElem?.mp ht
    unfold Expr.tgtEnds at hK
    rw [List.getElem?_map] at hK
    obtain ⟨⟨x, b⟩, hxb, he⟩ := Option.map_eq_some_iff.mp hK
    simp only at he
    subst he
    have hKl : K < (Expr.tgtPos ws0 r).length := (List.getElem?_eq_some_iff.mp hxb).1
    have hall : ∀ xa ∈ Expr.tgtPos ws0 r, letLen ws ra segs xa.1 = 1 := fun xa hxa =>
      hletOne _ (Expr.tgtPos_mem ws0 r xa hxa)
    have hx1 : letLen ws ra segs x = 1 := hletOne x hpos
    have ho := endOrig_tgt NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws r hnd H.len hW hcl 0 0 K x b
      hxb 0 (by omega)
    rw [runStart_one ws ra segs hall hKl.le, hx1, show flipOff b 1 0 = 0 by cases b <;> rfl, Nat.add_zero] at ho
    refine ⟨.inr K, Or.inl ⟨K, x, b, hxb, rfl, rfl⟩, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)⟩
    refine ⟨?_, hne, ho.symm⟩
    rw [hoL]; exact hKl
  · obtain ⟨y, b⟩ := e₁
    obtain ⟨c, hc, hy⟩ := hy
    obtain ⟨e', he', hst, hlink⟩ := readerEnd_entry NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) tabV rail TableOK ws0
      transportLabel coreOf chartL hws hNT hIn r 0 0 0 [] id _ hnd hR hW hA hl0 H posCtx_id
      (linksLift_self X ws letterCup carries tabOrig tabSteps _ _ 0 0) c hc y b hy
    have hd : ((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 = (Expr.labOf lab y).2.2 := by
      obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hpos
      obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hya
      exact hdir _ ha _ hlt
    have hstart : recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true := by
      rw [hst, hd]
      simp only [Expr.endOut] at hout
      revert hout
      cases (Expr.labOf lab y).2.2 <;> cases b <;> simp
    refine ⟨.inl (.var e'.2.2), Or.inr ⟨e', he', hstart, rfl⟩, ?_⟩
    exact Relation.EqvGen.symm _ _ (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ (hlink hne))

include hws in
/-- **Every carried variable of a route owner reaches an output letter or a start variable** (Lemma 14.34: the position
at a piece is the variable of the start of the strand, carried along it): a start variable reaches itself; any other
carried variable reads an end at which its strand arrives, and the strand leads, off the pairs of the cuts, to its
start. -/
theorem carried_conn {r : Recipe} (hnd : r.addresses.Nodup) (hR : OccInputsEmpty NT ws ra r)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 [])
    (hsrc : r.segSrc segs ra = []) (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hcl : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hdir : ∀ a ∈ r.addresses, ∀ i < (ws0.word a).length,
      ((segs (ra a)).getD i (0, false, false, 0)).2.2.1 = (Expr.labOf lab (a, i)).2.2)
    (hF1 : ∀ e, Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r e = none →
      e.1 ∈ Expr.positions ws0 r → rail (Expr.letterOf ws0 e.1) = false → Expr.OutEnd r e →
      Expr.OccOut ws0 listOne r e ∨ Expr.TransportOut ws0 transportLabel r e)
    (hArgT : ∀ e, Expr.TransportArg ws0 transportLabel r e →
      Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e)
    (hArgE : ∀ e, Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e →
      Expr.TransportArg ws0 transportLabel r e)
    (hOS : Expr.OutStarts ws0 listOne (letterSrcAt transportLabel coreOf) lab r)
    (hsrc0 : Expr.srcEnds ws0 r = [])
    (hTO : r.TablesOnce ws0 listOne (letterSrcAt transportLabel coreOf))
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r) (hTy : r.Typed ws0)
    (hlab : r.LabelTyped lab ws0 listOne (letterSrcAt transportLabel coreOf))
    (hraild : ∀ a, rail (dualLetter a) = rail a)
    (htabJ : ∀ free, TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne
      (letterSrcAt transportLabel coreOf) (fun y => rail (Expr.letterOf ws0 y) = false) r)
    (hout : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → x.2 < (ws0.word x.1).length →
      rail (Expr.letterOf ws0 x) = false → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne (letterSrcAt transportLabel coreOf) c x k vb tb)
    (hcut : ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w,
      (w, c.1) ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r)
    (hcapT : ∀ x ∈ Expr.capLetters ws0 rail r,
      nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length)
    (hoL : (outLettersC X ws (recipeC NT ws ra cutsAt r)).length = (Expr.tgtPos ws0 r).length) :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r 0 0 [], ∃ a,
      ((∃ K, K < (Expr.tgtPos ws0 r).length ∧ a = .inr K) ∨
        ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
          recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true ∧ a = .inl (.var e'.2.2)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inl (.var e.2.2)) a := by
  intro e he
  have hl0 : ([] : List AccTerm).length = (r.segSrc segs ra).length := by rw [hsrc]; rfl
  have hletOne : ∀ x ∈ Expr.positions ws0 r, letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact letLen_eq_one ws ra segs (H.one _ ha) (by rw [H.len _ ha]; exact hlt)
  obtain ⟨e', he', hv⟩ := passCarried_var_passCarriedR NT ws ra cutsAt segs P cw cv r 0 0 [] e he
  rw [← hv]
  have hself : (∃ a, ((∃ K, K < (Expr.tgtPos ws0 r).length ∧ a = .inr K) ∨
      ∃ e'' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
        recipeStartF NT ws ra cutsAt segs r 0 e''.2.2 = true ∧ a = .inl (.var e''.2.2)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inl (.var e'.2.2)) a) ∨ recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = false := by
    cases hs : recipeStartF NT ws ra cutsAt segs r 0 e'.2.2
    · exact Or.inr rfl
    · exact Or.inl ⟨.inl (.var e'.2.2), Or.inr ⟨e', he', hs, rfl⟩, .refl _⟩
  rcases hself with h | hs
  · exact h
  rcases entry_readerEnd NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) tabV rail TableOK ws0
      transportLabel coreOf chartL hws hNT hIn r 0 0 0 [] id _ hnd hR hW hA hl0 H posCtx_id
      (linksLift_self X ws letterCup carries tabOrig tabSteps _ _ 0 0) e' he' with h | ⟨c, hc, y, b, hy, hst, hlink⟩
  · rw [hs] at h
    cases h
  -- the end read by the variable, at which its strand arrives
  have hfree := readerEnd_free NT ws ra segs rail ws0 listOne transportLabel coreOf chartL hnd hLL H hc hy
  obtain ⟨hc1, hc2⟩ := recipeTriples_addresses r c hc
  have hpos : y ∈ Expr.positions ws0 r := by
    refine List.mem_flatMap.mpr ⟨y.1, ?_, (Expr.mem_posWord ws0).mpr ⟨rfl, ?_⟩⟩
    · rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
    · rcases hy with ⟨-, h, h2, -⟩ | ⟨-, h, h2, h3, -⟩ | ⟨-, h, h2, -⟩
      · rw [h]; exact h2
      · rw [h, h2]; exact h3
      · rw [h]; omega
  have hoff : rail (Expr.letterOf ws0 y) = false := by
    rcases hy with ⟨-, -, -, -, h⟩ | ⟨h0, h1, h2, -⟩ | ⟨h0, h1, h2, -⟩
    · exact h
    · obtain ⟨y1, j⟩ := y
      simp only at h1 h2
      subst h1 h2
      exact (H.offTr c hc h0).1
    · obtain ⟨y1, j⟩ := y
      simp only at h1 h2
      subst h1
      rw [show j = (ws0.word c.2.1).length - 1 by omega]
      exact (H.offTr c hc h0).2
  have hd : ((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 = (Expr.labOf lab y).2.2 := by
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hpos
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hya
    exact hdir _ ha _ hlt
  have hendOut : Expr.endOut lab (y, b) = true := by
    rw [hs, hd] at hst
    simp only [Expr.endOut]
    revert hst
    cases (Expr.labOf lab y).2.2 <;> cases b <;> simp
  -- the walk to the other end of the strand
  obtain ⟨e₁, hne₁, hfree₁, hlink₁, hout₁, hoff₁, hneAll, φ, hll, hk⟩ := otherEnd_joined NT ws ra cutsAt segs cw cv X
    letterCup carries tabOrig tabSteps ws0 P listOne (letterSrcAt transportLabel coreOf) rail lab hws hnd H.len hW hcl
    hTO hTC hTy hlab hraild htabJ hout hcut hcapT hfree hpos hoff
  have hy1 := hletOne y hpos
  have hjoin := hk 0 (by simp only; omega)
  rw [hy1, show flipOff φ 1 0 = 0 by cases φ <;> rfl] at hjoin
  have hne0 := hneAll (y, b) (Relation.EqvGen.refl _) 0 (by simp only; omega)
  have hpos₁ : e₁.1 ∈ Expr.positions ws0 r := Expr.mem_positions_of_endLinked hlink₁ hpos
  have hne1 := hneAll e₁ hlink₁ 0 (by rw [hletOne _ hpos₁]; omega)
  have hout₁' : Expr.endOut lab e₁ = false := by rw [hout₁, hendOut]; rfl
  -- the other end is the start of the strand: a place of the target, or an end read by a variable
  have hread : e₁ ∈ Expr.tgtEnds ws0 r ∨ ∃ c ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c e₁.1 e₁.2 := by
    by_cases ht : e₁ ∈ Expr.tgtEnds ws0 r
    · exact Or.inl ht
    right
    -- the end read is inside its coupon, so the strand meets no place: its start is its preferred end, an output end
    have hins : Expr.InsideEnd c (y, b) := by
      rcases hy with ⟨-, h1, -, h3, -⟩ | ⟨-, h1, -, -, h3⟩ | ⟨-, h1, -, h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3⟩
    have hnb := Expr.insideEnd_not_boundary ws0 r hnd c hc (y, b) hins
    have hpref := hOS.1 e₁ (y, b) hne₁ hfree₁ hfree hpos₁ (Relation.EqvGen.symm _ _ hlink₁) (by rw [hsrc0]; simp) ht
      hnb.1 hnb.2 hout₁'
    -- the end read is an output end or the current argument of a transport, so the start is one too
    have hyk : Expr.OutEnd r (y, b) ∨ Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r (y, b) := by
      rcases hy with ⟨-, h1, -, h3, -⟩ | ⟨-, h1, -, -, h3⟩ | ⟨h0, h1, h2, h3⟩
      · exact Or.inl ⟨c, hc, h1, h3⟩
      · exact Or.inl ⟨c, hc, h1, h3⟩
      · exact Or.inr (hArgT (y, b) ⟨c, hc, h0, h1, h2, h3⟩)
    have hk₁ : Expr.OutEnd r e₁ ∨ Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e₁ := by
      rcases hpref with ⟨h1, -⟩ | ⟨hi, hrest⟩
      · exact Or.inl h1
      · rcases hyk with h | h
        · exact Or.inl (hi.mpr h)
        · rcases hrest with ⟨ha, -⟩ | ⟨hai, -⟩
          · exact Or.inr ha
          · exact Or.inr (hai.mpr h)
    rcases hk₁ with hO | hA'
    · rcases hF1 e₁ hfree₁ hpos₁ hoff₁ hO with ⟨c', hc', hl, h1, h2, h3⟩ | ⟨c', hc', h0, h1, h2, h3, h4⟩
      · exact ⟨c', hc', Or.inl ⟨(hLL c' hc').symm.trans hl, h1, h2, h3, hoff₁⟩⟩
      · exact ⟨c', hc', Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)⟩
    · obtain ⟨c', hc', h0, h1, h2, h3⟩ := hArgE e₁ hA'
      exact ⟨c', hc', Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)⟩
  obtain ⟨a, ha, hla⟩ := resolve_start NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail
    TableOK ws0 transportLabel coreOf chartL lab hws hnd hR hW hA hsrc H hNT hIn hcl hdir hpos₁ hread hout₁' hne1 hoL
  refine ⟨a, ?_, ?_⟩
  · rcases ha with ⟨K, x, b', hK, -, rfl⟩ | h
    · exact Or.inl ⟨K, lt_length_of_getElem? hK, rfl⟩
    · exact Or.inr h
  · exact Relation.EqvGen.trans _ _ _
      (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ (hlink hne0))
      (Relation.EqvGen.trans _ _ _ (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ hjoin) hla)

include hws in
/-- **Every leaving output letter of a route owner off the rails reaches an entering output letter or a start variable**
(for Lemma 14.24): the strand leaving at a place of the target arrives there from its start, the other end of the strand
without a partner. -/
theorem leaving_conn {r : Recipe} (hnd : r.addresses.Nodup) (hR : OccInputsEmpty NT ws ra r)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 [])
    (hsrc : r.segSrc segs ra = []) (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hcl : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hdir : ∀ a ∈ r.addresses, ∀ i < (ws0.word a).length,
      ((segs (ra a)).getD i (0, false, false, 0)).2.2.1 = (Expr.labOf lab (a, i)).2.2)
    (hIA : Expr.InputsAnchored ws0 listOne (letterSrcAt transportLabel coreOf) rail transportLabel lab r)
    (hTO : r.TablesOnce ws0 listOne (letterSrcAt transportLabel coreOf))
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r) (hTy : r.Typed ws0)
    (hlab : r.LabelTyped lab ws0 listOne (letterSrcAt transportLabel coreOf))
    (hraild : ∀ a, rail (dualLetter a) = rail a)
    (htabJ : ∀ free, TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne
      (letterSrcAt transportLabel coreOf) (fun y => rail (Expr.letterOf ws0 y) = false) r)
    (hout : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → x.2 < (ws0.word x.1).length →
      rail (Expr.letterOf ws0 x) = false → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne (letterSrcAt transportLabel coreOf) c x k vb tb)
    (hcut : ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w,
      (w, c.1) ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r)
    (hcapT : ∀ x ∈ Expr.capLetters ws0 rail r,
      nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length)
    (hoL : (outLettersC X ws (recipeC NT ws ra cutsAt r)).length = (Expr.tgtPos ws0 r).length)
    {K : ℕ} {x : ℕ × ℕ} {b : Bool} (hK : (Expr.tgtPos ws0 r)[K]? = some (x, b))
    (hoff : rail (Expr.letterOf ws0 x) = false) (hleave : Expr.endOut lab (x, !b) = true) :
    ∃ a, ((∃ K' x' b', (Expr.tgtPos ws0 r)[K']? = some (x', b') ∧ Expr.endOut lab (x', !b') = false ∧
        a = .inr K') ∨
        ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
          recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true ∧ a = .inl (.var e'.2.2)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inr K) a := by
  have hletOne : ∀ x ∈ Expr.positions ws0 r, letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact letLen_eq_one ws ra segs (H.one _ ha) (by rw [H.len _ ha]; exact hlt)
  have hmem : (x, !b) ∈ Expr.tgtEnds ws0 r := List.mem_of_getElem? (Expr.tgtEnds_of_tgtPos ws0 hK)
  have hfree := Expr.joinPartner_boundary ws0 listOne (letterSrcAt transportLabel coreOf) r hnd (x, !b)
    (Or.inr hmem)
  have hpos : x ∈ Expr.positions ws0 r := Expr.tgtPos_mem ws0 r (x, b) (List.mem_of_getElem? hK)
  obtain ⟨e₁, hne₁, hfree₁, hlink₁, hout₁, hoff₁, hneAll, φ, hll, hk⟩ := otherEnd_joined NT ws ra cutsAt segs cw cv X
    letterCup carries tabOrig tabSteps ws0 P listOne (letterSrcAt transportLabel coreOf) rail lab hws hnd H.len hW hcl
    hTO hTC hTy hlab hraild htabJ hout hcut hcapT (e₀ := (x, !b)) hfree hpos hoff
  have hx1 := hletOne x hpos
  have hjoin := hk 0 (by simp only; omega)
  simp only at hjoin
  rw [hx1, show flipOff φ 1 0 = 0 by cases φ <;> rfl] at hjoin
  have hne0 := hneAll (x, !b) (Relation.EqvGen.refl _) 0 (by simp only; omega)
  have hpos₁ : e₁.1 ∈ Expr.positions ws0 r := Expr.mem_positions_of_endLinked hlink₁ hpos
  have hne1 := hneAll e₁ hlink₁ 0 (by rw [hletOne _ hpos₁]; omega)
  -- the strand leaving at the place ends at a start or at a place at which it enters
  have hoffAll := Expr.offRails_of_letter hlab hTy hTC hraild (e := (x, !b)) hoff
  have hCL : Expr.CutLinked ws0 listOne (letterSrcAt transportLabel coreOf)
      (Expr.ownerCut ws0 listOne (letterSrcAt transportLabel coreOf) rail r) r (x, !b) e₁ :=
    Expr.cutLinked_of_endLinked (fun e'' h => Expr.not_ownerCut_of_free hfree hoffAll h) hlink₁
  have hCF : Expr.CutFree ws0 listOne (letterSrcAt transportLabel coreOf)
      (Expr.ownerCut ws0 listOne (letterSrcAt transportLabel coreOf) rail r) r e₁ :=
    Or.inl (by simpa [Expr.cutPartner] using hfree₁)
  have hread : e₁ ∈ Expr.tgtEnds ws0 r ∨ ∃ c ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c e₁.1 e₁.2 := by
    rcases hIA (x, !b) (Or.inr ⟨hmem, hleave⟩) hoff e₁ hCF hCL hne₁ with
      (⟨c', hc', hl, h1, h2, h3⟩ | ⟨c', hc', h0, h1, h2, h3, h4⟩ | ⟨c', hc', h0, h1, h2, h3⟩) | ⟨ht, -⟩
    · exact Or.inr ⟨c', hc', Or.inl ⟨(hLL c' hc').symm.trans hl, h1, h2, h3, hoff₁⟩⟩
    · exact Or.inr ⟨c', hc', Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)⟩
    · exact Or.inr ⟨c', hc', Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)⟩
    · exact Or.inl ht
  obtain ⟨a, ha, hla⟩ := resolve_start NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail
    TableOK ws0 transportLabel coreOf chartL lab hws hnd hR hW hA hsrc H hNT hIn hcl hdir hpos₁ hread
    (by rw [hout₁, hleave]; rfl) hne1 hoL
  -- the output letter at the place has the origin of its end
  have hall : ∀ xa ∈ Expr.tgtPos ws0 r, letLen ws ra segs xa.1 = 1 := fun xa hxa =>
    hletOne _ (Expr.tgtPos_mem ws0 r xa hxa)
  have hKl : K < (Expr.tgtPos ws0 r).length := lt_length_of_getElem? hK
  have ho := endOrig_tgt NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws r hnd H.len hW hcl 0 0 K x b
    hK 0 (by omega)
  rw [runStart_one ws ra segs hall hKl.le, hx1, show flipOff b 1 0 = 0 by cases b <;> rfl, Nat.add_zero] at ho
  have hstep : StrandLinkF X ws letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r)
      (.inr K) (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 (x, !b) 0)) :=
    ⟨by rw [hoL]; exact hKl, hne0, ho.symm⟩
  refine ⟨a, ?_, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
    (Relation.EqvGen.trans _ _ _ (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ hjoin) hla)⟩
  rcases ha with ⟨K', x', b', hK', he, rfl⟩ | h
  · refine Or.inl ⟨K', x', b', hK', ?_, rfl⟩
    rw [← he, hout₁, hleave]
    rfl
  · exact Or.inr h

end Conn

end SymPlGH.Record.Direct
