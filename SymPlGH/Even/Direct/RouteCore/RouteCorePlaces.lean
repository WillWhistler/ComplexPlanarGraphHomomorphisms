module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreDirs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegTokens
public import SymPlGH.Even.Direct.Route.RouteLegSegment
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL
public import SymPlGH.Even.Direct.Route.RouteBaseOracle
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCoords
public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadTurns
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The places of the readings of an island core at the route

Lemma 14.36 (at an island core, the readings at the bounded legs and the labels of the direction fibres),
Lemma 14.37, at the lifts of the letters (Section 14), with Lemma 12.4.

The program of the visit frames at the lifts gives the visit frames of a core within every cap that bounds its states
at a monotone bound of the sizes of the environment and of the output selected word (`probeSitesPL_runF`). On the
environment of the walk at the lifts the first tokens, the numbers of variables and of word nodes are read within the
size of the environment, a cut adds at most `6 |P| + 2` tokens, and a token of the output term is within the bound of
the annotated small tokens at the size of its encoding; so the program of the visit frames at the route
(`routeSitesLP`), at the cap of the bound `routeSitesB`, gives the visit frames of every core (`routeSitesLP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-! ## The visit frames at the lifts within a cap of a bound of the sizes -/

section SitesF

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram} {AL : LiftSelAlg n readers R.Perms H mv}
  {isLocal isStripP : CExpr S → Bool} {c : CExpr S} {y : List (Fin d)}
  {E St : Type} [Inhabited E] [Inhabited St] {eE : BitEncoding E} {eSt : BitEncoding St}
  {tagP startP nVP nWP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {blkProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB}
  {inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)}
  {topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits}
  {tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt}
  {toksP : Program E (List CToken) eE (listBitEncoding ctokenBits)} {env : E}
  {enc : AL.Sel → St} {Inv Q : AL.Sel → Prop} {sz : AL.Sel → ℕ} {Kn tB : ℕ}

/-- **The program of the visit frames at the lifts gives the visit frames of the core within a cap of a bound of the
sizes** (Lemmas 14.36 and 14.37): as `probeSitesPL_run`, with the first tokens, the numbers of variables and of
word nodes read, the growth of the sizes per cut, the bits per unit of size and the size of the output selected word
`sv` within a monotone bound `F` (at least the identity) of the sizes of the environment and of the encoding of `sv`,
at a cap `C (n + 1)^ex` of the bound of the states at `F`. -/
theorem probeSitesPL_runF
    (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y (fun p => tagP.run (env, p))
      (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p))
      (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ)))
      (fun p => blkProgram.run (env, p)))
    (hstartR : ∀ s q v, SubAt c 0 0 s q v → startP.run (env, rootAt q s) = q)
    (hnWR : ∀ s q v, SubAt c 0 0 s q v → nWP.run (env, rootAt q s) = nWord s)
    (tk_enc : ∀ σ k, Inv σ → tkP.run (env, (enc σ, k)) = enc (AL.take k σ))
    (dr_enc : ∀ σ k, Inv σ → drP.run (env, (enc σ, k)) = enc (AL.drop k σ))
    (inv_take : ∀ k σ, Inv σ → Inv (AL.take k σ)) (inv_drop : ∀ k σ, Inv σ → Inv (AL.drop k σ))
    (sz_take : ∀ k a, Inv a → sz (AL.take k a) ≤ sz a + Kn) (sz_drop : ∀ k a, Inv a → sz (AL.drop k a) ≤ sz a + Kn)
    (q_take : ∀ k a, Inv a → Q a → Q (AL.take k a)) (q_drop : ∀ k a, Inv a → Q a → Q (AL.drop k a))
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1))
    (F : ℕ → ℕ) (hF : Monotone F) (hFid : ∀ m, m ≤ F m) (C ex : ℕ)
    (hC : ∀ m, psCapL R H (F m) ≤ C * (m + 1) ^ ex)
    {J : CExpr S} {qJ vJ : ℕ} (hJ : SubAt c 0 0 J qJ vJ) (hlt : rootAt qJ J + 1 ≤ (toksP.run env).length)
    (tg oJ : ℕ) (st₀ : LiftSt H R.Perms) (σ₀ : St) (sv : AL.Sel) (hsv : Inv sv) (hq : Q sv)
    (hstart : ∀ x, Nat.size (startP.run (env, x)) ≤ F (eE.size env + eSt.size (enc sv)))
    (hnV : ∀ x, Nat.size (nVP.run (env, x)) ≤ F (eE.size env + eSt.size (enc sv)))
    (hnW : ∀ x, Nat.size (nWP.run (env, x)) ≤ F (eE.size env + eSt.size (enc sv)))
    (hKn : Kn ≤ F (eE.size env + eSt.size (enc sv))) (htB : tB ≤ F (eE.size env + eSt.size (enc sv)))
    (hsz : sz sv ≤ F (eE.size env + eSt.size (enc sv))) :
    (probeSitesPLC eE eSt act tagP startP nVP nWP iLP blkProgram inPP outPP topP tkP drP toksP C ex).run
        (env, ((tg, rootAt qJ J, vJ, oJ, st₀, σ₀), enc sv)) =
      List.replicate qJ none ++ (probeSitesOfG (liftTenSt code act inProgram outP y) (liftCompR 0) AL.take AL.drop ws
        isLocal isStripP J qJ vJ oJ (st₀.1, 1, 1) sv).map (Option.map (frEnc enc)) := by
  refine probeSitesPG_run eE (liftStBits R H) eSt tagP startP nVP nWP iLP blkProgram (liftTenLP eE act inPP outPP topP)
    (liftCompRP (R := R) eE) tkP drP pDfltFrL toksP (liftTenSt code act inProgram outP y) (liftCompR 0) AL.take AL.drop ws
    isLocal isStripP c C ex env ?_ tk_enc dr_enc inv_take inv_drop hJ tg oJ st₀ σ₀ sv hsv hlt ?_
  · have h := ProbeLayoutL.sites (nW := fun p => nWP.run (env, p)) lay hstartR hnWR
    have e1 : (fun p h => (liftTenLP eE act inPP outPP topP).run (env, (p, h))) =
        liftTenL act (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ))) :=
      funext fun p => funext fun h => liftTenLP_run eE act inPP outPP topP env p h
    have e2 : (fun p h => (liftCompRP (R := R) eE).run (env, (p, h))) = (liftCompR : ℕ → LiftSt H R.Perms → _) :=
      funext fun p => funext fun h => liftCompRP_run eE env p h
    rw [e1, e2]
    exact h
  · intro k hk
    set init : PSiteSt (LiftSt H R.Perms) St :=
      ([(0, rootAt qJ J, vJ, oJ, (liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀)), enc sv)], rootAt qJ J + 1, [])
      with hinit
    set ts : List ℕ := (List.range (rootAt qJ J + 1)).reverse with hts
    set m := (prodBitEncoding (prodBitEncoding eE (psBitsG (liftStBits R H) eSt)) (listBitEncoding NB)).size
      ((env, init), ts) with hm
    have hsplit : m = 2 * (2 * eE.size env + 1 + (psBitsG (liftStBits R H) eSt).size init) + 1 +
        (listBitEncoding NB).size ts := by
      rw [hm, prodBitEncoding_size, prodBitEncoding_size]
    have hinitsz : (psBitsG (liftStBits R H) eSt).size init = 2 * (listBitEncoding (wgFrBits (liftStBits R H) eSt)).size
        [(0, rootAt qJ J, vJ, oJ, (liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀)), enc sv)] + 1 +
          (2 * Nat.size (rootAt qJ J + 1) + 1 +
            (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits R H) eSt))).size []) := by
      simp only [hinit, psBitsG, prodBitEncoding_size, NB, natBitEncoding_size_eq_natSize]
    have hfr := bitEncoding_size_le_listBitEncoding_size_of_mem (wgFrBits (liftStBits R H) eSt)
      [(0, rootAt qJ J, vJ, oJ, (liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀)), enc sv)]
      (0, rootAt qJ J, vJ, oJ, (liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀)), enc sv) List.mem_cons_self
    have hfr' : (wgFrBits (liftStBits R H) eSt).size
        (0, rootAt qJ J, vJ, oJ, (liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀)), enc sv) =
        2 * Nat.size 0 + 1 + (2 * Nat.size (rootAt qJ J) + 1 + (2 * Nat.size vJ + 1 + (2 * Nat.size oJ + 1 +
          (2 * (liftStBits R H).size ((liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀))) + 1 +
            eSt.size (enc sv))))) := by
      simp only [wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
    have hlen := length_le_listBitEncodingSize NB ts
    have hts' : ∀ t ∈ ts, Nat.size t ≤ F m := by
      intro t ht
      have h1 : Nat.size t ≤ (listBitEncoding NB).size ts := by
        have := elementSize_le_listBitEncodingSize NB ht
        rwa [show NB.size t = Nat.size t from natBitEncoding_size_eq_natSize t] at this
      have := hFid m
      omega
    have hBm : eE.size env + eSt.size (enc sv) ≤ m := by omega
    have hFB := hF hBm
    have hmF := hFid m
    have hcap := psites_state_le_capL (tagP := tagP) (nVP := nVP) (iLP := iLP) (blkProgram := blkProgram) (inPP := inPP)
      (outPP := outPP) (topP := topP) (act := act) tk_enc dr_enc inv_take inv_drop sz_take sz_drop q_take q_drop hSt
      (F m) (by omega) (fun x => (hstart x).trans hFB) (fun x => (hnV x).trans hFB)
      (fun x => (hnW x).trans hFB) (rootAt qJ J) vJ oJ
      ((liftCompRP (R := R) eE).run (env, (rootAt qJ J, st₀))) sv hsv hq (hsz.trans hFB) (hKn.trans hFB)
      (htB.trans hFB) (by omega) (by omega) (by omega) ts hts' (by omega) k
      (by rw [hts, List.length_reverse, List.length_range]; exact hk)
    exact hcap.trans (hC m)

end SitesF

/-! ## The leaf test on the tokens -/

section LeafTok

variable {L : ExactFieldPresentation} {R : RecordDatum L} (localL stripL leafL : ℕ → Bool)

/-- **A node passes the leaf test exactly when its kind is a leaf.** -/
theorem isLeafC_iff_kind (s : CExpr R.signature) :
    isLeafC leafL s = true ↔ coreKind localL stripL leafL s = .leaf := by
  constructor
  · intro h
    cases s with
    | table l a b =>
        simp only [isLeafC] at h
        simp [coreKind, h]
    | comp f g =>
        have hf : ∀ l a b, f ≠ .table l a b := by
          rintro l a b rfl
          simp [isLeafC] at h
        rw [coreKind_comp_of_ne_table localL stripL leafL hf]
        simp [h]
    | _ => simp [isLeafC] at h
  · intro h
    rcases coreKind_leaf localL stripL leafL h with ⟨l, a, b, rfl⟩ | ⟨f, l, a, b, rfl⟩
    · by_cases hl : leafL l = true
      · simpa [isLeafC] using hl
      · simp [coreKind, hl] at h
    · by_cases hft : ∃ l' a' b', f = .table l' a' b'
      · obtain ⟨l', a', b', rfl⟩ := hft
        simp only [coreKind] at h
        split_ifs at h
      · rw [coreKind_comp_of_ne_table localL stripL leafL (fun l' a' b' e => hft ⟨l', a', b', e⟩)] at h
        split_ifs at h with hl
        exact hl

end LeafTok

section LeafTokP

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (locLP stripLP leafLP : Program ℕ Bool NB BB)

/-- **The leaf test as a program** on the tokens of a subterm: its kind is a leaf. -/
def leafTestTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB :=
  isNatProgram (kindTokProgram code locLP stripLP leafLP) (coreNodeKindCode .leaf)

/-- **The leaf test program reads the leaf test** on the tokens of every subterm. -/
theorem leafTestTokProgram_tokens {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l) (s : CExpr R.signature) :
    (leafTestTokProgram code locLP stripLP leafLP).run s.tokens = isLeafC leafL s := by
  rw [leafTestTokProgram, isNatProgram_run, kindTokProgram_tokens code locLP stripLP leafLP hlocL hstripL hleafL]
  cases h : isLeafC leafL s
  · have hk : coreKind localL stripL leafL s ≠ .leaf := fun hk => by
      have := (isLeafC_iff_kind localL stripL leafL s).mpr hk
      rw [h] at this
      exact absurd this (by simp)
    simpa using coreNodeKindCode_ne_leaf hk
  · simp [(isLeafC_iff_kind localL stripL leafL s).mp h]

end LeafTokP

/-! ## The blocks of the first arms of the local composites and word subdivisions -/

section KindBlock

variable {L : ExactFieldPresentation} {R : RecordDatum L} (localL stripL leafL : ℕ → Bool)

/-- **A local composite or a word subdivision is neither a leaf nor an occurrence read at its output.** -/
theorem notBlock_of_kind (carries : Fin R.signature.coupons → Bool) {f g : CExpr R.signature}
    (h : coreKind localL stripL leafL (.comp f g) = .local ∨ coreKind localL stripL leafL (.comp f g) = .strip) :
    (isLeafC leafL (.comp f g) || occReadNode carries f g) = false := by
  have hl : isLeafC leafL (.comp f g) = false := by
    cases hc : isLeafC leafL (.comp f g)
    · rfl
    · have := (isLeafC_iff_kind localL stripL leafL _).mp hc
      rcases h with h | h <;> rw [h] at this <;> cases this
  have ho : occReadNode carries f g = false := by
    by_cases hft : ∃ l a b, f = .table l a b
    · obtain ⟨l, a, b, rfl⟩ := hft
      simp [occReadNode]
    · rw [coreKind_comp_of_ne_table localL stripL leafL (fun l a b e => hft ⟨l, a, b, e⟩)] at h
      split_ifs at h <;> rcases h with h | h <;> cases h
  rw [hl, ho]
  rfl

end KindBlock

/-! ## The sites of the cores reached by the walk -/

section VisitSites

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The sites of the tokens of a reached node lie among those of the root** from its first token, at its right lift
and some twist. -/
theorem tokenSites_rowVisit {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) (σ₀ : H) :
    ∃ s pre post, tokenSitesOf inProgram outP carries island v₀.node v₀.ρ σ₀ =
      pre ++ tokenSitesOf inProgram outP carries island v.node v.ρ s ++ post ∧ pre.length = q := by
  induction hv with
  | root => exact ⟨σ₀, [], [], by simp, rfl⟩
  | @compL v f g q _ hn hi ih =>
      obtain ⟨s, pre, post, h, hl⟩ := ih
      rw [hn] at h
      simp only [tokenSitesOf.eq_1, hi, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨s, pre, tokenSitesOf inProgram outP carries island g v.ρ 1 ++ [some (v.ρ, s)] ++ post, ?_, hl⟩
      rw [h]
      simp only [List.append_assoc]
      rfl
  | @compR v f g q _ hn hi ih =>
      obtain ⟨s, pre, post, h, hl⟩ := ih
      rw [hn] at h
      simp only [tokenSitesOf.eq_1, hi, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨1, pre ++ tokenSitesOf inProgram outP carries island f v.ρ s, [some (v.ρ, s)] ++ post, ?_, ?_⟩
      · rw [h]
        simp only [List.append_assoc]
        rfl
      · rw [List.length_append, length_tokenSitesOf, hl]
  | @tensorL v f g q _ hn ih =>
      obtain ⟨s, pre, post, h, hl⟩ := ih
      rw [hn] at h
      simp only [tokenSitesOf.eq_2] at h
      refine ⟨permTwist (inProgram g) (outP g) v.ρ * s, pre,
        tokenSitesOf inProgram outP carries island g v.ρ s ++ [some (v.ρ, s)] ++ post, ?_, hl⟩
      rw [h]
      simp only [List.append_assoc]
      rfl
  | @tensorR v f g q _ hn ih =>
      obtain ⟨s, pre, post, h, hl⟩ := ih
      rw [hn] at h
      simp only [tokenSitesOf.eq_2] at h
      refine ⟨s, pre ++ tokenSitesOf inProgram outP carries island f (permLift (outP g) v.ρ)
        (permTwist (inProgram g) (outP g) v.ρ * s), [some (v.ρ, s)] ++ post, ?_, ?_⟩
      · rw [h]
        simp only [List.append_assoc]
        rfl
      · rw [List.length_append, length_tokenSitesOf, hl]

/-- **An island core reached by the walk is a visited core** (Lemma 14.36): its root token, its second arm, the first
token of the second arm and its right lift. -/
theorem rowVisit_mem_visitedCores {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) {cl U : CExpr S}
    (hn : v.node = .comp cl U) (hI : island (.comp cl U) = true) (σ₀ : H) :
    (rootAt q (.comp cl U), U, q + cl.tokens.length, v.ρ) ∈
      visitedCores inProgram outP carries island v₀.node v₀.ρ σ₀ := by
  obtain ⟨vb, hs⟩ := hv.subAt
  rw [hn] at hs
  obtain ⟨s, pre, post, h, hl⟩ := tokenSites_rowVisit hv σ₀
  rw [hn] at h
  obtain ⟨l, hl'⟩ := tokenSitesOf_eq_append inProgram outP carries island (.comp cl U) v.ρ s
  have hlen : l.length + 1 = (CExpr.comp cl U : CExpr S).tokens.length := by
    have := length_tokenSitesOf inProgram outP carries island (.comp cl U) v.ρ s
    rw [hl'] at this
    simpa using this
  have hr : rootAt q (.comp cl U) = pre.length + l.length := by
    simp only [rootAt]
    omega
  have hsite : (tokenSitesOf inProgram outP carries island v₀.node v₀.ρ σ₀).getD (rootAt q (.comp cl U)) none =
      some (v.ρ, s) := by
    rw [h, hl', List.getD_eq_getElem?_getD, hr, List.getElem?_append_left (by simp),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_concat_length]
    rfl
  have hnode : (nodesAt v₀.node 0).getD (rootAt q (.comp cl U)) none = some (.comp cl U, q) := by
    rw [List.getD_eq_getElem?_getD, nodesAt_entry hs]
    rfl
  unfold visitedCores
  refine List.mem_filterMap.mpr ⟨rootAt q (.comp cl U), List.mem_range.mpr ?_, ?_⟩
  · have hb := SubAt.bounds hs
    have hp := tokens_length_pos (CExpr.comp cl U : CExpr S)
    simp only [rootAt]
    omega
  · rw [hnode, hsite]
    simp [visitedCoreAt, hI]

end VisitSites

/-! ## Hereditary conditions along the walks -/

section Hered

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} {P : CExpr S → ℕ → Prop}

/-- **A condition at a node and its offset passing to the arms** (the first arm at the offset, the second after the
word nodes of the first) **holds at every node reached by the walk** where it holds at the root. -/
theorem rowVisit_hered (hcomp : ∀ f g off, P (.comp f g) off → P f off ∧ P g (off + nWord f))
    (htens : ∀ f g off, P (.tensor f g) off → P f off ∧ P g (off + nWord f))
    {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) (h0 : P v₀.node v₀.off) :
    P v.node v.off := by
  induction hv with
  | root => exact h0
  | @compL v f g q _ hn _ ih => exact (hcomp f g v.off (hn ▸ ih)).1
  | @compR v f g q _ hn _ ih => exact (hcomp f g v.off (hn ▸ ih)).2
  | @tensorL v f g q _ hn ih => exact (htens f g v.off (hn ▸ ih)).1
  | @tensorR v f g q _ hn ih => exact (htens f g v.off (hn ▸ ih)).2

end Hered

section HeredCore

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {P : CExpr S → ℕ → Prop}

/-- **A hereditary condition holds at every visit of the walk of a core** where it holds at the root. -/
theorem coreReachedAt_hered (hcomp : ∀ f g off, P (.comp f g) off → P f off ∧ P g (off + nWord f))
    (htens : ∀ f g off, P (.tensor f g) off → P f off ∧ P g (off + nWord f)) {p₀ p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries p₀ p) (h0 : P p₀.1.row.node p₀.1.row.off) :
    P p.1.row.node p.1.row.off := by
  induction h with
  | root => exact h0
  | @compL p f g _ hc _ ih => exact (hcomp f g _ (hc ▸ ih)).1
  | @compR p f g _ hc _ ih => exact (hcomp f g _ (hc ▸ ih)).2
  | @tensorL p f g _ hc ih => exact (htens f g _ (hc ▸ ih)).1
  | @tensorR p f g _ hc ih => exact (htens f g _ (hc ▸ ih)).2

/-- An enlarged root with independent leg addresses is in the enlarged form. -/
theorem enlargedC_of_enlargedCK {localL stripL : ℕ → Bool} {U : CExpr S}
    (h : SymPlGH.Record.Direct.EnlargedCK localL stripL leafL U) : EnlargedC localL stripL leafL U := by
  induction h with
  | node hl _ ih => exact .node hl ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hl _ ih => exact .strip hl ih
  | leaf hl => exact .leaf hl
  | decLeaf hl => exact .decLeaf hl

/-- An island core with independent leg addresses is an island core. -/
theorem islandCoreC_of_islandCoreCK {closeL localL stripL : ℕ → Bool} {c : CExpr S}
    (h : SymPlGH.Record.Direct.IslandCoreCK closeL localL stripL leafL c) :
    IslandCoreC closeL localL stripL leafL c := by
  cases c with
  | comp f U =>
      cases f with
      | table l s t => exact ⟨h.1, enlargedC_of_enlargedCK h.2⟩
      | _ => exact h.elim
  | _ => exact h.elim

/-- The enlarged root of an island core is in the enlarged form. -/
theorem enlargedC_of_islandCoreC {closeL localL stripL : ℕ → Bool} {cl U : CExpr S}
    (h : IslandCoreC closeL localL stripL leafL (.comp cl U)) : EnlargedC localL stripL leafL U := by
  cases cl with
  | table l s t => exact h.2
  | _ => exact h.elim

/-- **The output selected words of the walk of a core have the lengths of the output words of their nodes**, or the
node is a table entry off the leaf labels: the first arm of a composite of the enlarged form is a local or strip
coupon, off the leaf labels; the second arm keeps the output of the composite, whose output word is that of its second
arm; the arms of a tensor product take and drop the output word of the first arm. -/
theorem coreReachedAt_sv_length {D : (Fin N → Fin q) → Prop} {localL stripL : ℕ → Bool}
    (hdisj : ∀ l, leafL l = true → localL l = false ∧ stripL l = false) {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (hU : EnlargedC localL stripL leafL U) (h0 : ∀ z, D z → ((Wk.AL z).den (v.sv z)).length = outLenC Wk.ws U)
    {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    (∃ l a b, p.1.row.node = .table l a b ∧ leafL l = false) ∨
      ∀ z, D z → ((Wk.AL z).den (p.1.sv z)).length = outLenC Wk.ws p.1.row.node := by
  have hnt : ∀ (p : CoreVisit.Of Wk × ℕ × ℕ) (c : CExpr S), (∀ l a b, c ≠ .table l a b) → p.1.row.node = c →
      ((∃ l a b, p.1.row.node = .table l a b ∧ leafL l = false) ∨
        ∀ z, D z → ((Wk.AL z).den (p.1.sv z)).length = outLenC Wk.ws p.1.row.node) →
      ∀ z, D z → ((Wk.AL z).den (p.1.sv z)).length = outLenC Wk.ws c := by
    intro p c hc hn ih
    rcases ih with ⟨l, a, b, he, -⟩ | ih
    · exact absurd (hn.symm.trans he) (hc l a b)
    · intro z hz
      rw [← hn]
      exact ih z hz
  induction h with
  | root => exact Or.inr h0
  | @compL p f g hp hc hni _ =>
      left
      have hok : CoreNodeOK localL stripL leafL (.comp f g) := hc ▸ coreNodeOK_of_reachedAt hU hp
      rcases hok with he | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩
      · cases he with
        | @node l s t _ hl _ =>
            refine ⟨l, s, t, rfl, ?_⟩
            cases hL : leafL l
            · rfl
            · rw [(hdisj l hL).1] at hl
              exact absurd hl Bool.false_ne_true
        | @strip l s t _ _ _ hl _ =>
            refine ⟨l, s, t, rfl, ?_⟩
            cases hL : leafL l
            · rfl
            · rw [(hdisj l hL).2] at hl
              exact absurd hl Bool.false_ne_true
        | decLeaf hl => simp [isLeafC, SymPlGH.Record.Direct.decoderExpr, hl] at hni
      all_goals exact absurd he nofun
  | @compR p f g _ hc _ ih =>
      right
      exact hnt p (.comp f g) (fun _ _ _ => nofun) hc ih
  | @tensorL p f g _ hc ih =>
      right
      intro z hz
      have hl := hnt p (.tensor f g) (fun _ _ _ => nofun) hc ih z hz
      show ((Wk.AL z).den ((Wk.AL z).take (outLenC Wk.ws f) (p.1.sv z))).length = outLenC Wk.ws f
      rw [(Wk.AL z).den_take, List.length_take, hl, outLenC]
      omega
  | @tensorR p f g _ hc ih =>
      right
      intro z hz
      have hl := hnt p (.tensor f g) (fun _ _ _ => nofun) hc ih z hz
      show ((Wk.AL z).den ((Wk.AL z).drop (outLenC Wk.ws f) (p.1.sv z))).length = outLenC Wk.ws g
      rw [(Wk.AL z).den_drop, List.length_drop, hl, outLenC]
      omega

/-- **The output selected word at every leaf of the walk of a core has the length of its output word**, when that of
the core has it and no leaf label is a local or strip label (`coreReachedAt_sv_length`). -/
theorem coreReachedAt_sv_leaf {D : (Fin N → Fin q) → Prop} {localL stripL : ℕ → Bool}
    (hdisj : ∀ l, leafL l = true → localL l = false ∧ stripL l = false) {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (hU : EnlargedC localL stripL leafL U) (h0 : ∀ z, D z → ((Wk.AL z).den (v.sv z)).length = outLenC Wk.ws U)
    {tq β : ℕ} {w : CoreVisit.Of Wk} {tv st : ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st))
    {localK stripK : ℕ → Bool} (hk : coreKind localK stripK leafL w.row.node = .leaf) :
    ∀ z, D z → ((Wk.AL z).den (w.sv z)).length = outLenC Wk.ws w.row.node := by
  rcases coreReachedAt_sv_length hdisj hU h0 h with ⟨l, a, b, hn, hl⟩ | h'
  · rw [hn] at hk
    simp [coreKind, hl] at hk
  · exact h'

end HeredCore

/-! ## The turn tuples of the oracle at the word nodes -/

section TurnLens

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {d : ℕ}
  {hr : ∀ a, R.readerCount a ≤ d} {A : SelAlg R} {O : ℕ → A.Sel} {wp : CExpr S → List ℕ} {KT : ℕ}

/-- The oracle fitting a node with at most `KT` turn slots at every word node off the tables of the skipped labels,
at the node and its offset. -/
abbrev TurnFit (wp : CExpr S → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel) (KT : ℕ) (skip : ℕ → Bool) (s : CExpr S)
    (off : ℕ) : Prop :=
  OracleFits wp A O (fun _ _ => True) s off ∧ CoordsLeOff wp KT skip s

theorem turnFit_comp {skip : ℕ → Bool} {f g : CExpr S} {off : ℕ} (h : TurnFit wp A O KT skip (.comp f g) off) :
    TurnFit wp A O KT skip f off ∧ TurnFit wp A O KT skip g (off + nWord f) :=
  ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

theorem turnFit_tensor {skip : ℕ → Bool} {f g : CExpr S} {off : ℕ}
    (h : TurnFit wp A O KT skip (.tensor f g) off) :
    TurnFit wp A O KT skip f off ∧ TurnFit wp A O KT skip g (off + nWord f) :=
  ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

/-- **Where the oracle fits a node with at most `KT` turn slots at every word node, the turn tuple of the oracle has
the turn slots of the node.** -/
theorem length_oracleTurnsK_of_fit {s : CExpr S} {off : ℕ} (h : OracleFits wp A O (fun _ _ => True) s off)
    (hw : WordCoordsLe wp KT s) :
    (oracleTurnsK hr A O KT s off).length = turnLen wp s := by
  rw [oracleTurnsK_eq s off h hw]
  exact length_oracleTurns hr s off h

end TurnLens

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef)

/-! ## The cap of the visit frames at the route -/

section SitesCap

variable {L : ExactFieldPresentation} (RT : RecordDatum L) (H : Type) [Fintype H] (K1 : ℕ)

/-- **The bound of the sizes of the pass of the visit frames at the route**, at a bound `n` of the sizes of the
environment and of the output term: the environment, the growth `20 (n + K1) + 6` of a cut, and the bound of the
annotated small tokens at `n + 1`. -/
def routeSitesB (n : ℕ) : ℕ := n + (20 * (n + K1) + 6) + wcTokL RT H 0 (n + 1)

theorem routeSitesB_mono : Monotone (routeSitesB RT H K1) := by
  intro a b h
  unfold routeSitesB wcTokL EvenProg.wcTok EvenProg.wcLW
  gcongr

theorem le_routeSitesB (m : ℕ) : m ≤ routeSitesB RT H K1 m := by
  unfold routeSitesB
  omega

/-- The bound of the states of the pass at the route is a fixed polynomial. -/
theorem routeSitesB_poly :
    PolynomiallyBoundedBy (fun m => EvenProg.psCapL RT H (routeSitesB RT H K1 m)) (fun m => m) := by
  have hcap : PolynomiallyBoundedBy (fun m => EvenProg.psCapL RT H (routeSitesB RT H K1 m))
      (fun m => routeSitesB RT H K1 m) := by
    obtain ⟨C0, e0, h0⟩ := EvenProg.psCapL_poly (R := RT) (H := H)
    exact ⟨C0, e0, fun m => h0 _⟩
  have hsucc : PolynomiallyBoundedBy (fun m : ℕ => m + 1) (fun m => m) :=
    PolynomiallyBoundedBy.add (polynomiallyBoundedBy_refl _) (PolynomiallyBoundedBy.const 1)
  have htok : PolynomiallyBoundedBy (fun m => wcTokL RT H 0 (m + 1)) (fun m => m) := by
    refine PolynomiallyBoundedBy.trans (middleSize := fun m : ℕ => m + 1) ?_ hsucc
    obtain ⟨C0, e0, h0⟩ := wcTokL_poly RT H 0
    exact ⟨C0, e0, fun m => h0 _⟩
  refine hcap.trans ?_
  unfold routeSitesB
  exact PolynomiallyBoundedBy.add (PolynomiallyBoundedBy.add (polynomiallyBoundedBy_refl _)
    (PolynomiallyBoundedBy.add (PolynomiallyBoundedBy.mul (PolynomiallyBoundedBy.const 20)
      (PolynomiallyBoundedBy.add (polynomiallyBoundedBy_refl _) (PolynomiallyBoundedBy.const K1)))
      (PolynomiallyBoundedBy.const 6))) htok

/-- The constant of the cap of the visit frames at the route. -/
def routeSitesC : ℕ := Classical.choose (routeSitesB_poly RT H K1)

/-- The exponent of the cap of the visit frames at the route. -/
def routeSitesE : ℕ := Classical.choose (Classical.choose_spec (routeSitesB_poly RT H K1))

theorem routeSitesB_le_cap (m : ℕ) :
    EvenProg.psCapL RT H (routeSitesB RT H K1 m) ≤ routeSitesC RT H K1 * (m + 1) ^ routeSitesE RT H K1 :=
  Classical.choose_spec (Classical.choose_spec (routeSitesB_poly RT H K1)) m

end SitesCap

/-! ## The program of the visit frames at the route -/

section Sites

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP : Program ℕ Bool NB BB)

without_info_trees
local notation "AL" => (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons)
without_info_trees
local notation "EL" => (WEnvL Tb Gl R₀ H d)

/-- **The number of the word nodes of the subterm rooted at a token**, on the environment of the walk at the lifts. -/
def routeWordNodesProgram : Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  naturalListSum.comp ((mapFramedList EvenProg.wordIndProgram).comp (EvenProg.sliceELP Tb LB Gl R₀ H d))

omit [Group H] [RT.PrincipalReaders] in
theorem routeWordNodesProgram_run (x : EL × ℕ) :
    (routeWordNodesProgram Tb LB Gl R₀ d).run x = ((EvenProg.sliceAt x.1.1.1.1 x.1.1.1.2 x.2).map EvenProg.wordInd).sum := by
  have h : EvenProg.wordIndProgram.run = EvenProg.wordInd := funext EvenProg.wordIndProgram_run
  simp [routeWordNodesProgram, EvenProg.sliceELP_run, h]

/-- **The length of a port word of the word program, read off the base of the environment** at the typed copy of its
node at the lift `1`. -/
def routeWordLenProgram : Program (EL × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB BB))
    NB :=
  EvenProg.getDP ((projectFirst _ _).comp (projectSecond _ _)) ((EvenProg.lensUELP Tb LB Gl R₀ H d).comp
    ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))) 0

omit [RT.PrincipalReaders] in
theorem routeWordLenProgram_run (x : EL × (ℕ × Bool)) :
    (routeWordLenProgram Tb LB Gl R₀ d).run x = x.1.2.2.1.1.1.2.1.getD (typedAddr x.2.1 (1 : H)) 0 := by
  simp only [routeWordLenProgram, EvenProg.getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  exact EvenProg.lensUELP_getD Tb LB Gl R₀ H d _ _

/-- **The program of the visit frames of a core at the route** (Lemmas 14.36 and 14.37): the pass of the
visit frames at the lifts with the programs of the walk at the lifts on its environment, the block test of the probe
walk, the cuts of the annotated tokens at the typed program, at the cap of the bound `routeSitesB`. -/
def routeSitesLP (K1 : ℕ) :
    Program (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H))))
      (List (Option (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H)))
      (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)))) :=
  EvenProg.probeSitesPLC (wenvLBits Tb LB Gl R₀ H d) (aToksBits RT H) act (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (routeWordNodesProgram Tb LB Gl R₀ d)
    (EvenProg.oLELP Tb LB Gl R₀ H d) (EvenProg.islELP Tb LB Gl R₀ H d (EvenProg.blkTokProgram code₀ locLP stripLP))
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (EvenProg.elToks Tb LB Gl R₀ H d)
    (routeSitesC RT H K1) (routeSitesE RT H K1)

without_info_trees
/-- **At the route the program of the visit frames gives the visit frames of every core**, at a selection algebra
`A` with terms `tm` whose cuts are those of the annotated tokens, grow the terms by at most `Kc` tokens and keep
small tokens (Lemmas 14.36 and 14.37; `probeSitesPL_run` at the cap of the route). -/
theorem routeSitesLP_run_alg (A : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (tm : A.Sel → DecoSel RT RT.Perms) (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (htk : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.take k σ)))
    (hdr : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.drop k σ)))
    {Kc : ℕ} (hcut : ∀ k (a : A.Sel), ntok (tm (A.take k a)) + ntok (tm (A.drop k a)) ≤ ntok (tm a) + Kc)
    (hsmt : ∀ {LW JB : ℕ} k (a : A.Sel), SmallToks LW JB (tm a) → SmallToks LW JB (tm (A.take k a)))
    (hsmd : ∀ {LW JB : ℕ} k (a : A.Sel), SmallToks LW JB (tm a) → SmallToks LW JB (tm (A.drop k a)))
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {closeL localL stripL : ℕ → Bool}
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    {K1 : ℕ} (hKn : Kc + 1 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6)
    {J : CExpr R₀.signature} {qJ vJ : ℕ} (hJ : EvenProg.SubAt c 0 0 J qJ vJ) (tg oJ : ℕ) (st₀ : LiftSt H RT.Perms)
    (σ₀ : List (Tok RT × (H × H))) (sv : A.Sel) :
    (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1).run
        (e, ((tg, EvenProg.rootAt qJ J, vJ, oJ, st₀, σ₀), encTyped T un e.2.1.2 (tm sv))) =
      List.replicate qJ none ++ (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X
          (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) y) (EvenProg.liftCompR 0) A.take
        A.drop (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) J qJ vJ oJ (st₀.1, 1, 1) sv).map
          (Option.map (EvenProg.frEnc fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ))) := by
  have lay := EvenProg.probeLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b hlocL hstripL hlen hc
  rw [he] at lay
  set s := (aToksBits RT H).size (encTyped T un e.2.1.2 (tm sv)) with hs
  set B := (wenvLBits Tb LB Gl R₀ H d).size e + s with hB
  have hrecs := EvenProg.envLRecs_size_le (LB := LB) e
  have htoks := EvenProg.envLToks_size_le (LB := LB) e
  have hBF : B ≤ routeSitesB RT H K1 B := le_routeSitesB RT H K1 B
  have hntok : ntok (tm sv) ≤ s := by
    have h := length_le_listBitEncodingSize (aTokBits RT H) (encTyped T un e.2.1.2 (tm sv))
    have hl : (encTyped T un e.2.1.2 (tm sv)).length = ntok (tm sv) := by simp [encTyped, ntok]
    rw [hl] at h
    exact h
  have htB : tokBL RT H s (2 ^ s) ≤ routeSitesB RT H K1 B := by
    have h1 := tokBL_le_cap (RT := RT) (H := H) (K0 := 0) (LW := s) (JB := 2 ^ s) (N := s + 1) (by omega)
      (by rw [Nat.size_pow])
    have h2 : wcTokL RT H 0 (s + 1) ≤ wcTokL RT H 0 (B + 1) := by
      unfold wcTokL EvenProg.wcTok EvenProg.wcLW
      gcongr
      all_goals omega
    unfold routeSitesB
    omega
  have hlt : EvenProg.rootAt qJ J + 1 ≤ ((EvenProg.elToks Tb LB Gl R₀ H d).run e).length := by
    rw [routeTok_len he]
    have hb := EvenProg.SubAt.bounds hJ
    have hp := EvenProg.tokens_length_pos J
    simp only [EvenProg.rootAt]
    omega
  refine EvenProg.probeSitesPL_runF (Inv := fun _ => True) (Q := fun σ : A.Sel => SmallToks s (2 ^ s) (tm σ))
    (sz := fun σ : A.Sel => ntok (tm σ)) (Kn := Kc) (tB := tokBL RT H s (2 ^ s)) lay
    (fun s' q v hs' => routeTok_start he hs') (fun s' q v hs' => ?_) (fun σ k _ => htk σ k) (fun σ k _ => hdr σ k)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun k a _ => ?_) (fun k a _ => ?_)
    (fun k a _ hq => hsmt k a hq)
    (fun k a _ hq => hsmd k a hq)
    (fun σ hq => aToksBits_size_le T un e.2.1.2 (tm σ) hq) (routeSitesB RT H K1) (routeSitesB_mono RT H K1)
    (le_routeSitesB RT H K1) (routeSitesC RT H K1) (routeSitesE RT H K1) (routeSitesB_le_cap RT H K1) hJ hlt tg oJ
    st₀ σ₀ sv trivial (smallToks_encTyped T un e.2.1.2 (tm sv)) (fun x => ?_) (fun x => ?_) (fun x => ?_) ?_ htB ?_
  · rw [routeWordNodesProgram_run, ← he, EvenProg.envLP_run]
    dsimp only
    rw [EvenProg.sliceAt_root code₀ (eraseDecorated P₀) [] c hs', ← EvenProg.nWord_tokens]
  · have := hcut k a
    omega
  · have := hcut k a
    omega
  · show _ ≤ routeSitesB RT H K1 B
    have := (EvenProg.recAt_size_le e.1.1.2 x).1
    simp only [EvenProg.startELP_run]
    omega
  · show _ ≤ routeSitesB RT H K1 B
    have := (EvenProg.recAt_size_le e.1.1.2 x).2
    simp only [EvenProg.nVELP_run]
    omega
  · show _ ≤ routeSitesB RT H K1 B
    rw [routeWordNodesProgram_run]
    dsimp only
    have h1 := EvenProg.sum_wordInd_le (EvenProg.sliceAt e.1.1.1 e.1.1.2 x)
    have h2 := EvenProg.sliceAt_length_le e.1.1.1 e.1.1.2 x
    have h3 := length_le_listBitEncodingSize ctokenBits e.1.1.1
    have h5 := natSize_le_self ((EvenProg.sliceAt e.1.1.1 e.1.1.2 x).map EvenProg.wordInd).sum
    omega
  · show _ ≤ routeSitesB RT H K1 B
    unfold routeSitesB
    omega
  · show _ ≤ routeSitesB RT H K1 B
    omega


end Sites

/-! ## The turn slots at a token from its shape key -/

section Turns

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ) (KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

without_info_trees
local notation "EL" => (WEnvL Tb Gl R₀ H d)
without_info_trees
local notation "KB" => (prodBitEncoding (listBitEncoding ctokenBits)
  (listBitEncoding (prodBitEncoding CompileProg.RB CompileProg.RB)))

/-- **The shape key of the subterm rooted at a token, on the environment of the walk at the lifts**: its tokens with
the addresses erased and the port words of its word nodes, off the windows `uW` of the short port words. -/
def routeKeyProgram : Program (EL × ℕ) (List CToken × List (Word × Word)) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    KB :=
  ((mapFramedList EvenProg.eraseTokProgram).comp (EvenProg.sliceELP Tb LB Gl R₀ H d)).fanout
    ((flattenFramedList (prodBitEncoding CompileProg.RB CompileProg.RB)).comp
      ((mapFramedList (EvenProg.tokWordsProgram KW)).comp ((attachRetainedToFramedList ctokenBits wIsB).comp
        ((EvenProg.sliceELP Tb LB Gl R₀ H d).fanout (uW.comp (projectFirst _ _))))))

omit [RT.PrincipalReaders] in
theorem routeKeyProgram_run (x : EL × ℕ) :
    (routeKeyProgram Tb LB Gl R₀ H d KW uW).run x =
      ((EvenProg.sliceAt x.1.1.1.1 x.1.1.1.2 x.2).map CExpr.eraseTok,
        (EvenProg.sliceAt x.1.1.1.1 x.1.1.1.2 x.2).flatMap (tokWords KW (uW.run x.1))) := by
  rw [List.flatMap_def]
  simp only [routeKeyProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, EvenProg.sliceELP_run, projectFirst_run, List.map_map]
  congr 1
  · exact List.map_congr_left fun t _ => EvenProg.eraseTokProgram_run t
  · congr 1
    exact List.map_congr_left fun t _ => EvenProg.tokWordsProgram_run KW t _

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (KLF : List (List CToken × List (Word × Word))) (KLE : List (ℕ × Word × Word))

/-- The shape key of a table entry at its label and its port words. -/
def tableKey (k : ℕ × Word × Word) : List CToken × List (Word × Word) :=
  ([(2, k.1, (0, false), (0, false))], [(k.2.1, k.2.2)])

theorem shapeKey_table (l : ℕ) (s t : ℕ × Bool) :
    shapeKey ws (CExpr.table l s t : CExpr R₀.signature) = tableKey (l, portWordAt ws s, portWordAt ws t) := by
  simp [shapeKey, tableKey, CExpr.tokens, CExpr.eraseTok, CExpr.portWords]

/-- **The turn slots of the subterm rooted at a token, at a coordinate function on the shape keys**
(Lemmas 14.36 and 14.37): the number of the coordinates `coordsK` at its shape key, a fixed finite table at the
listed shape keys of the leaves and of the table entries of the listed local keys. With a coordinate
function fixed before any word program
the program is fixed before any input. -/
def routeTurnLU (coordsK : List CToken × List (Word × Word) → List ℕ) :
    Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  (fixedFiniteValueTableProgram KB NB (KLF ++ KLE.map tableKey) (fun k => (coordsK k).length) 0).comp
    (routeKeyProgram Tb LB Gl R₀ H d KW uW)

omit [RT.PrincipalReaders] in
/-- **The turn slots at the root of a subterm** whose shape key is listed and whose port words are short, read off
windows agreeing with those of the short port words, at a coordinate function giving at the shape key of the subterm
the coordinates of its word nodes. -/
theorem routeTurnLU_run {coordsK : List CToken × List (Word × Word) → List ℕ} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {c : CExpr R₀.signature} {P₀ : DecoProgram} {e : EL}
    (htoks : e.1.1.1 = c.tokens) (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 s q v)
    (hco : coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hag : ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW)
    (hmem : shapeKey (eraseDecorated P₀) s ∈ KLF ++ KLE.map tableKey) :
    (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK).run (e, EvenProg.rootAt q s) = turnLen wp s := by
  have hsl : EvenProg.sliceAt e.1.1.1 e.1.1.2 (EvenProg.rootAt q s) = s.tokens := by
    rw [htoks, hrecs]
    exact EvenProg.sliceAt_root code₀ _ [] c hs
  have hkey : (routeKeyProgram Tb LB Gl R₀ H d KW uW).run (e, EvenProg.rootAt q s) = shapeKey (eraseDecorated P₀) s := by
    rw [routeKeyProgram_run]
    dsimp only
    rw [hsl, shapeKey, ← flatMap_tokWords KW _ s hKW, List.flatMap_def, List.flatMap_def,
      List.map_congr_left fun t ht => EvenProg.tokWords_congr (hag t ht)]
  rw [routeTurnLU, Program.comp_run, hkey, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem, hco,
    length_wordCoords]

end Turns

/-! ## The tokens of the annotated tokens -/

section TermToks

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {n : ℕ} {H : Type} [Group H]
    [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n)

variable (RT H) in
/-- **The tokens of annotated tokens, as a program.** -/
def termToksProgram : Program (List (Tok RT × (H × H))) (List (Tok RT)) (aToksBits RT H) (EvenProg.termBits RT) :=
  mapFramedList (projectFirst _ _)

omit [RT.PrincipalReaders] in
theorem termToksProgram_encTyped (tab : List (H × H)) (σ : DecoSel RT RT.Perms) :
    (termToksProgram RT H).run (encTyped T un tab σ) = σ.tokens := by
  simp [termToksProgram, encTyped, annTok, Function.comp_def]

end TermToks

/-! ## The places of the readings of an island core at the route -/

section PlacesA

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (PT : DecoProgram) {N : ℕ} (DZ : (Fin N → Fin d) → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))
  (A : (Fin N → Fin d) → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Fin N → Fin d) → (A z).Sel → DecoSel RT RT.Perms)
  (sliceLP : Program (WEnvL Tb Gl R₀ H d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
local notation "EL" => (WEnvL Tb Gl R₀ H d)
without_info_trees
local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)
without_info_trees
local notation "ILF" => (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
without_info_trees
local notation "IXF" => (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run
  (((c, P₀), List.ofFn z), bZ z)

omit [RT.PrincipalReaders] in
/-- **The island inputs of a visited island core at every tuple of the domain**, at a selection algebra `A` with
terms `tm` and a move program `mvProgram` (Lemma 14.37;
`tdIslandInLP_run_visit` at each tuple under the facts of the walk at the lifts there, `TDLegFrames`): codes, states
and input selections at the tuples at which the core is visited by the walk at the lifts and the input of its hook is
its environment, frame and output selected word. -/
theorem routeIslandIn_choose_alg
    (hlit : ∀ z, tm z ((A z).lit []) = DecoSel.lit (retypeSel T readers hreaders [])) (Cw ew : ℕ) (x : I) (c : CExpr
      R₀.signature) (P₀ : DecoProgram)
    {D : (Fin N → Fin d) → Prop} (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr R₀.signature → Bool)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀
        mvProgram PT DZ (A) tm Cw ew x (List.ofFn z) c P₀ (bZ z)
      z HoutL isIslandC)
    (v₀ : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0) (hρ₀ : v₀.ρ = 1) (hy₀ : ∀ z, v₀.y z = List.ofFn z) (hσ₀ : ∀ z, v₀.σ z = (A z).lit [])
    {v : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ v q) {f g : CExpr R₀.signature}
    (hn : v.node = .comp f g) (hI : isIslandC (.comp f g) = true)
    (hslice : ∀ z, D z → sliceLP.run ((EZ z), EvenProg.rootAt q v.node) = v.node.tokens) :
    ∃ (vbZ : (Fin N → Fin d) → ℕ) (stZ : (Fin N → Fin d) → LiftSt H RT.Perms)
      (σZ : (z : Fin N → Fin d) → (A z).Sel), ∀ z, D z →
      EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (A) v₀ z (fun _ => True) (List.ofFn z) v q (vbZ z)
          (stZ z) (σZ z) ∧
        (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀
              mvProgram
              sliceLP Cw ew).run ((x, List.ofFn z), EvenProg.rootAt q v.node) =
          ((EZ z), ((10, EvenProg.rootAt q v.node, vbZ z, v.off, stZ z, encTyped T un (EZ z).2.1.2 (tm z (σZ z))),
            encTyped T un (EZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (A z) (HoutL z) v.node (v.y z) v.off v.ρ
                (v.σ z))))) := by
  have h : ∀ z, ∃ (vb : ℕ) (st : LiftSt H RT.Perms) (σ : (A z).Sel), D z →
      EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (A) v₀ z (fun _ => True) (List.ofFn z) v q vb st σ ∧
        (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀
              mvProgram
              sliceLP Cw ew).run ((x, List.ofFn z), EvenProg.rootAt q v.node) =
          ((EZ z), ((10, EvenProg.rootAt q v.node, vb, v.off, st, encTyped T un (EZ z).2.1.2 (tm z σ)),
            encTyped T un (EZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (A z) (HoutL z) v.node (v.y z) v.off v.ρ
                (v.σ z))))) := by
    intro z
    by_cases hz : D z
    · obtain ⟨K0, K1, henv, hy, e, he, HL, hisl, C, C', LW, JB, Kn, lv, ops, so, hfl, hCw, hew, hLW, hJB, hKn, hact1,
        hact', hmv₀, hone, -, -, -, -, -, -, -⟩ := frames z hz
      subst he
      obtain ⟨vb, st, σ, h1, h2⟩ := tdIslandInLP_run_visit_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP
        leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram sliceLP A tm hlit K0 K1 Cw
        ew x (List.ofFn z) c P₀ (bZ z) henv hy _ rfl z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn
        hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ (hy₀ z) (hσ₀ z) hv hn hI (hslice z hz)
      exact ⟨vb, st, σ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, (1, 1, 1), (A z).lit [], fun h => absurd h hz⟩
  choose vbZ stZ σZ hZ using h
  exact ⟨vbZ, stZ, σZ, fun z hz => hZ z hz⟩

/-- **The labels of the readings of the island cores at the route**, at a move program `mvProgram`
(Lemmas 12.4 and 14.36;
`coreKLabels`): the read descriptors and the direction descriptors of the visited cores on the environment of the
walk at the lifts of the input at the empty tuple, with the kinds `routeKindP` and the shapes `routeShapeProgram` at their
tokens and the leaf test in the walk of a core; the codes of the values of a shape; the labels of the readings read
off the island inputs of the cores at the tuples by the program of the kind of the shape (`routeKq`) and the labels
of the directions (`coreDirQ` at `routeDirLP`), both at the visit frames `routeSitesLP`. -/
def routeCoreLabelsM (Pt : ProbeTables M hsize Λ val) (locLP stripLP leafLP : Program ℕ Bool NB BB) (K0 K1 Cw ew : ℕ)
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ)
    (unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a))
    (tokP : Program (List (Tok RT × (H × H))) (List (Tok RT)) (aToksBits RT H) (EvenProg.termBits RT))
    (inLP : Program (VisitIn RT (EL × ℕ) (List (Tok RT × (H × H))) H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
      (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) H) (lettersBits readers))
    {r : ℕ} (hr0 : 0 < r) (hdir : coreDirN Pt + 1 ≤ r) (Kmax Omax : ℕ)
    (turnLP : Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
    (wlenP : Program (EL × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB BB)) NB)
    (ρ₀ σ₀ : H) (ξIn : CoreShape Kmax Omax) (dD : ℕ × ℕ × Fin M.blocks) :
    DescLabels eI d r (fun _ => N) (readDescBits (finTypeBits (CoreShape Kmax Omax))) (dirDescBits M.blocks) :=
  coreKLabels (wenvLBits Tb LB Gl R₀ H d) ctokenBits (EvenProg.elToks Tb LB Gl R₀ H d) (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) ρ₀ σ₀
    (routeIslOccP Tb LB Gl R₀ H d (EvenProg.leafTestTokProgram code₀ locLP stripLP leafLP) carriesC)
    (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP) (finTypeBits (CoreShape Kmax Omax))
    (EvenProg.routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP) ξIn M.blocks eI d r
    (fun _ => N) (routeWalkEnvP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀)
    (shapeCodes readers d r) coreKindOf
    (EvenProg.routeKq Tb LB Gl R₀ H d (aToksBits RT H) (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1)
      code₀ locLP stripLP leafLP hr KT readers unL Omax tokP eI (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un
        hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀
          mvProgram sliceLP Cw ew)
      inLP code r hr0 (Kmax := Kmax))
    (fun k x' dsc a => (EvenProg.routeKq Tb LB Gl R₀ H d (aToksBits RT H)
      (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1) code₀ locLP stripLP leafLP hr KT readers unL Omax
      tokP eI (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC
        eI envInP X letterP letter_run code code₀
          mvProgram sliceLP Cw ew) inLP code r hr0 (Kmax := Kmax) k).run
      ((x', dsc), List.ofFn a))
    (fun _ _ _ _ => rfl)
    (coreDirQ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) eI d
      (EvenProg.routeIslInProgram Tb LB Gl R₀ H d (aToksBits RT H) eI (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un
        hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀
          mvProgram sliceLP Cw ew))
      (EvenProg.upToRootProgram Tb LB Gl R₀ H d) Pt LB
      ((routeDirLP Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 locHPL leafHPL stripVPL K1
        (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1)).comp
          (EvenProg.dropTcProgram Tb LB Gl R₀ H d (aToksBits RT H))) r (Fin.castLE hdir))
    (fun x' t a => (coreDirQ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) eI d
      (EvenProg.routeIslInProgram Tb LB Gl R₀ H d (aToksBits RT H) eI (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un
        hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀
          mvProgram sliceLP Cw ew))
      (EvenProg.upToRootProgram Tb LB Gl R₀ H d) Pt LB
      ((routeDirLP Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 locHPL leafHPL stripVPL K1
        (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1)).comp
          (EvenProg.dropTcProgram Tb LB Gl R₀ H d (aToksBits RT H))) r (Fin.castLE hdir)).run ((x', t), List.ofFn a))
    (fun _ _ _ => rfl) dD

without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => (EvenProg.routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d))

without_info_trees
set_option hygiene false in
local notation "WkR" => (routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL)

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => (EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KTk KW uW)

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => (EvenProg.leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons
  prowL KLF NV NW KTk KO KW uW expK coordsK)

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT (DZ z)) Pt X (OZ z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT (DZ z)) Pt X (OZ z) wt Cons
  (A z) prowL KTk

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin R₀.letters, Fin (readers a))

without_info_trees
set_option hygiene false in
local notation "EvR" => (routeCoreEval R₀ d T readers hreaders Pt WkR closeL localL stripL LHK SHZ PHK)

without_info_trees
set_option hygiene false in
local notation "E0" => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), []), b₀)

without_info_trees
set_option hygiene false in
local notation "WS" => (withStrips (routeCoreLabelsM Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram sliceLP Pt locLP stripLP leafLP K0 K1
    Cw ew
  LOCP LEAFP stripVPL hr KT UNL (termToksProgram RT H) inLP hr0 hdir Kmax Omax
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead)

without_info_trees
set_option hygiene false in
/-- The labels of the readings with the oracle values read up to `KTk + 1` slots. -/
local notation "WSK" => (withStrips (routeCoreLabelsM Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram sliceLP Pt locLP stripLP leafLP K0 K1
    Cw ew
  LOCP LEAFP stripVPL hr KTk UNL (termToksProgram RT H) inLP hr0 hdir Kmax Omax
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead)

without_info_trees
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => (tokOfBlock carriesC (isLeafC leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0)

without_info_trees
set_option hygiene false in
local notation "OUT" => fun z => outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
  (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z)

without_info_trees
omit [RT.PrincipalReaders] in
set_option maxHeartbeats 400000 in
/-- **The shapes of the readings of a visited island core at their tokens, at the route**, at a selection algebra
`A` (Lemma 14.36: the readings at the bounded legs; `coreReadShapes_route` at the walk `routeCoreWalkA`): the codes
of the core have the length of its variables, the turn tuples of the oracle at its leaves and local coupons have the
turn slots of their shape keys (`routeTurnLU_run`), and the output selected words at its leaves have the lengths of
their output words; and at every local composite of the walk of the core the turn tuple of the oracle read off the
first `KT + 1` slots is the turn tuple of the oracle (`oracleTurnsK_eq`), the oracle fitting the node with at most
`KT` turn slots, and so it is at the closure of the core. -/
theorem routeCoreReadShapes_alg (Pt : ProbeTables M hsize Λ val) (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ) (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
    (wp : CExpr R₀.signature → List ℕ)
    (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
    (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
    (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
    (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
      RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
        M.PRow)
    (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KTk KO KW : ℕ)
    (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
    (Kmax Omax : ℕ) (dD : ℕ × ℕ × Fin M.blocks)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (b₀ : EvenProg.TDBase Tb Gl)
    {D : (Fin N → Fin d) → Prop}
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr R₀.signature → Bool)
    (v₀ : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0)
    {vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ vR q) {cl U : CExpr R₀.signature}
    (hn : vR.node = .comp cl U)
    {closeL localL stripL leafL : ℕ → Bool}
    (SHZ : (z : Fin N → Fin d) → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature →
      CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (A z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ} (hcoreK : SymPlGH.Record.Direct.IslandCoreCK closeL localL stripL leafL (.comp cl U))
    (hdisjS : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (OZ : (z : Fin N → Fin d) → ℕ → (decoAlg PT (DZ z)).Sel)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hco : ∀ s : CExpr R₀.signature, coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hties : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      LeafTie (eraseDecorated P₀) s)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      LeafTie (eraseDecorated P₀) s → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
        CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
        shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s,
          p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (hag₀ : ∀ s q v, EvenProg.SubAt c 0 0 s q v → (isLeafC leafL s = true ∨ isLocalC closeL localL s = true) →
      ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run E0) (windowsOf KW (eraseDecorated P₀)) t)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hfitO : ∀ z, D z → OracleFits wp (decoAlg PT (DZ z)) (OZ z) (fun _ _ => True) c 0)
    (hwco : CoordsLeOff wp KT stripL (.comp cl U))
    (hleafK : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → LeafTie (eraseDecorated P₀) s →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
        WordCoordsLe wp KT s)
    (hKmax : NV + KT * NW + KT ≤ Kmax) (hOmax : KO ≤ Omax)
    (hsvR : ∀ z, D z → ((A z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U)) :
    CoreReadShapes WkR EvR D (fun l => closeL l || localL l) stripL leafL nC carriesC
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
      (fun t => (SHP).run (E0, (t, 1))) TOB (EvenProg.rowCoreVisit WkR vR) cl U (q + cl.tokens.length) β ∧
    (∀ w tv st f g, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) → w.row.node = .comp f g →
      coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .local → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT f w.row.off = oracleTurns hr (decoAlg PT (DZ z)) (OZ z) f
          w.row.off) ∧
    (∀ z, D z → oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT cl vR.off = oracleTurns hr (decoAlg PT (DZ z)) (OZ z) cl
      vR.off) ∧
    (∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => closeL l || localL l) stripL leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) (OZ z) w.row.node w.row.off) ∧
    (∃ k : Fin (Kmax + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k ∧
      ∀ z, D z → ((vR.y z).take (nVars cl) ++ oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT cl vR.off).length = k) := by
  obtain ⟨vJ, hJ⟩ := hv.subAt
  rw [hv₀, hn] at hJ
  have hcoreF : IslandCoreC closeL localL stripL leafL (.comp cl U) :=
    EvenProg.islandCoreC_of_islandCoreCK hcoreK
  have hU : EvenProg.SubAt c 0 0 U (q + cl.tokens.length) (vJ + nVars cl) := EvenProg.SubAt.compR hJ
  have hwlen : ∀ w, (routeWordLenProgram Tb LB Gl R₀ d).run (E0, w) = (portWordAt (eraseDecorated P₀) w).length :=
    fun w => by
      rw [routeWordLenProgram_run, EvenProg.envLP_run]
      exact (hlen₀ w).symm
  have hW : 1 ≤ coreWidth M.blocks (coreDirN Pt) nC := by
    have := dD.2.2.pos
    simp only [coreWidth]
    omega
  have htok : ∀ w tv st f g, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) → w.row.node = .comp f g →
      (coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .local ∨
        coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .strip) →
          TOB (coreArmBlock WkR EvR leafL nC carriesC st f) = EvenProg.rootAt tv (.comp f g) :=
    fun w tv st f g hR hn' hk => tokOfBlock_arm carriesC (isLeafC leafL)
      (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1)
      (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR) (CoreVisit.atCR WkR EvR leafL nC carriesC)
      (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR leafL nC carriesC) (coreWidth M.blocks (coreDirN Pt) nC)
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hW (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hR hn'
      (EvenProg.notBlock_of_kind (fun l => closeL l || localL l) stripL leafL carriesC hk)
  -- the turn slots and the lengths at the visits of the core
  have hwcR : CoordsLeOff wp KT stripL vR.node := by rw [hn]; exact hwco
  have hfitR : ∀ z, D z → EvenProg.TurnFit wp (decoAlg PT (DZ z)) (OZ z) KT stripL vR.node vR.off := fun z hz =>
    ⟨EvenProg.rowVisit_hered (P := fun s off => OracleFits wp (decoAlg PT (DZ z)) (OZ z) (fun _ _ => True) s off)
      (fun f g off h => ⟨h.1, h.2⟩) (fun f g off h => ⟨h.1, h.2⟩) hv (by rw [hv₀, hoff₀]; exact hfitO z hz), hwcR⟩
  have hfitW : ∀ z, D z → ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      EvenProg.TurnFit wp (decoAlg PT (DZ z)) (OZ z) KT stripL w.row.node w.row.off := fun z hz w tv st hR =>
    EvenProg.coreReachedAt_hered
      (P := fun s off => EvenProg.TurnFit wp (decoAlg PT (DZ z)) (OZ z) KT stripL s off)
      (fun f g off h => EvenProg.turnFit_comp h) (fun f g off h => EvenProg.turnFit_tensor h) hR
      (EvenProg.turnFit_comp (hn ▸ hfitR z hz)).2
  have hcoW : ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      CoordsLeOff wp KT stripL w.row.node :=
    fun w tv st hR => EvenProg.coreReachedAt_hered (P := fun s _ => CoordsLeOff wp KT stripL s)
      (fun f g off h => ⟨h.1, h.2⟩) (fun f g off h => ⟨h.1, h.2⟩) hR (by
        have h := hwcR
        rw [hn] at h
        exact h.2)
  have hsubW : ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      ∃ vv, EvenProg.SubAt c 0 0 w.row.node tv vv := fun w tv st hR =>
    EvenProg.walkVisits_subAt carriesC (isLeafC leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
      (fun p => p.2.1) (CoreVisit.atCL WkR) (CoreVisit.atCR WkR EvR leafL nC carriesC) (CoreVisit.atTL WkR)
      (CoreVisit.atTR WkR EvR leafL nC carriesC) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) ⟨_, hU⟩ hR
  -- the word coordinates at the leaves and at the local coupons
  have hleafW : ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => closeL l || localL l) stripL leafL w.row.node = .leaf → WordCoordsLe wp KT w.row.node := by
    intro w tv st hR hk
    obtain ⟨vv, hs⟩ := hsubW w tv st hR
    have hl := (EvenProg.isLeafC_iff_kind (fun l => closeL l || localL l) stripL leafL _).mpr hk
    obtain ⟨E, ps, hE⟩ := EvenProg.SubAt.expands hs hc
    exact hleafK _ _ _ hs hl (hties _ _ _ hs hl) E ps hE
  have hlocW : ∀ w tv st f g, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) → w.row.node = .comp f g →
      coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .local → WordCoordsLe wp KT f := by
    intro w tv st f g hR hn' hk
    obtain ⟨l, a, b', rfl, hl⟩ := EvenProg.coreKind_local_label hk
    have hw := hcoW w tv st hR
    rw [hn'] at hw
    have hs : stripL l = false := by
      cases h : stripL l
      · rfl
      · have := hdisjS l h
        rw [this.1, this.2] at hl
        exact absurd hl (by decide)
    exact CoordsLeOff.table hw.1 hs
  have hTP : ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => closeL l || localL l) stripL leafL w.row.node = .leaf → ∀ z, D z →
        (oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT w.row.node w.row.off).length = turnLen wp w.row.node :=
    fun w tv st hR hk z hz => EvenProg.length_oracleTurnsK_of_fit (hfitW z hz w tv st hR).1 (hleafW w tv st hR hk)
  have hTL : ∀ w tv st f g, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) → w.row.node = .comp f g →
      coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .local → ∀ z, D z →
        (oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT f w.row.off).length = turnLen wp f :=
    fun w tv st f g hR hn' hk z hz =>
      EvenProg.length_oracleTurnsK_of_fit (EvenProg.turnFit_comp (hn' ▸ hfitW z hz w tv st hR)).1.1
        (hlocW w tv st f g hR hn' hk)
  have hK : ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => closeL l || localL l) stripL leafL w.row.node = .leaf →
        nVars w.row.node + turnLen wp w.row.node ≤ Kmax ∧ outLenC (eraseDecorated P₀) w.row.node ≤ Omax := by
    intro w tv st hR hk
    obtain ⟨vv, hs⟩ := hsubW w tv st hR
    have hl := (EvenProg.isLeafC_iff_kind (fun l => closeL l || localL l) stripL leafL _).mpr hk
    obtain ⟨E, ps, hE⟩ := EvenProg.SubAt.expands hs hc
    obtain ⟨-, -, hNV, hNW, hKO⟩ := hfin _ _ _ hs hl (hties _ _ _ hs hl) E ps hE
    have ht := EvenProg.turnLen_le_of_wordCoordsLe _ (hleafW w tv st hR hk)
    have hm : KT * nWord w.row.node ≤ KT * NW := Nat.mul_le_mul_left _ hNW
    refine ⟨by omega, ?_⟩
    rw [← outLenC_spec X (eraseDecorated P₀) _ hE]
    omega
  have hKl : ∀ w tv st f g, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) → w.row.node = .comp f g →
      coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .local →
        nVars f + turnLen wp f ≤ Kmax := by
    intro w tv st f g hR hn' hk
    have hw := hlocW w tv st f g hR hn' hk
    obtain ⟨l, a, b', rfl, -⟩ := EvenProg.coreKind_local_label hk
    have h1 : turnLen wp (CExpr.table l a b' : CExpr R₀.signature) ≤ KT := hw
    have h0 : nVars (CExpr.table l a b' : CExpr R₀.signature) = 0 := rfl
    omega
  -- the turn slots at the leaves and the local coupons, from their shape keys
  have htoks₀ : E0.1.1.1 = c.tokens := by rw [EvenProg.envLP_run]
  have hrecs₀ : E0.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0 := by rw [EvenProg.envLP_run]
  have hturn : ∀ s q' v', EvenProg.SubAt c 0 0 s q' v' →
      (coreKind (fun l => closeL l || localL l) stripL leafL s = .leaf ∨
        ∃ l a b, s = .table l a b ∧ (closeL l || localL l) = true) →
        (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK).run (E0, EvenProg.rootAt q' s) =
          turnLen wp s := by
    intro s q' v' hs hk
    obtain ⟨E, ps, hE⟩ := EvenProg.SubAt.expands hs hc
    rcases hk with hk | ⟨l, a, b', rfl, hl⟩
    · have hl := (EvenProg.isLeafC_iff_kind (fun l => closeL l || localL l) stripL leafL _).mpr hk
      obtain ⟨hmem, hKW, -⟩ := hfin _ _ _ hs hl (hties _ _ _ hs hl) E ps hE
      exact routeTurnLU_run Tb LB Gl R₀ H d KW uW X wp KLF KLE code₀ htoks₀ hrecs₀ hs (hco _)
        (hag₀ _ _ _ hs (Or.inl hl)) hKW (List.mem_append_left _ hmem)
    · obtain ⟨e', he', -, -, -⟩ := expandVars_table_size hE
      have hk' := hKLE l hl _ _ e' he'
      obtain ⟨h1, h2⟩ := hKLEK _ hk'
      refine routeTurnLU_run Tb LB Gl R₀ H d KW uW X wp KLF KLE code₀ htoks₀ hrecs₀ hs (hco _)
        (hag₀ _ _ _ hs (Or.inr hl)) ?_ ?_
      · intro p hp
        simp only [CExpr.portWords, List.mem_singleton] at hp
        subst hp
        exact ⟨h1, h2⟩
      · rw [shapeKey_table]
        exact List.mem_append_right _ (List.mem_map_of_mem hk')
  -- the output selected words at the leaves of the walk of the core
  have hSV : ∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => closeL l || localL l) stripL leafL w.row.node = .leaf → ∀ z, D z →
        ((A z).den (w.sv z)).length = outLenC (eraseDecorated P₀) w.row.node :=
    fun w tv st hR hk => EvenProg.coreReachedAt_sv_leaf (localL := localL) (stripL := stripL)
      (fun l hl => ⟨by have := (hdisjF l hl).1; simp only [Bool.or_eq_false_iff] at this; exact this.2,
        (hdisjF l hl).2⟩) (EvenProg.enlargedC_of_islandCoreC hcoreF) hsvR hR hk
  -- the shapes of the readings
  have hsh := EvenProg.coreReadShapes_route
    (turnsL := fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
    (turnsProgram := fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off) (Kmax := Kmax) (Omax := Omax)
    hlocL hstripL hleafL (rfl : E0 = E0) hturn (eraseDecorated P₀) hwlen ⟨_, hU⟩ hlenY
    (fun w tv st hR => coreReachedAt_y_length (v := EvenProg.rowCoreVisit WkR vR) hlenY hR) hTP hSV hTL hK hKl
    (fun w tv st f g hR hn' hk => htok w tv st f g hR hn' (Or.inl hk))
  refine ⟨hsh, fun w tv st f g hR hn' hk z hz => ?_, fun z hz => ?_, fun w tv st hR hk z hz =>
    oracleTurnsK_eq w.row.node w.row.off (hfitW z hz w tv st hR).1 (hleafW w tv st hR hk), ?_⟩
  · exact oracleTurnsK_eq f w.row.off (EvenProg.turnFit_comp (hn' ▸ hfitW z hz w tv st hR)).1.1
      (hlocW w tv st f g hR hn' hk)
  · have hf := (EvenProg.turnFit_comp (hn ▸ hfitR z hz)).1
    have hwc := hwco
    cases cl with
    | table l s t =>
        have hs : stripL l = false := by
          cases h : stripL l
          · rfl
          · have h' := (hdisjS l h).1
            rw [hcoreF.1] at h'
            exact absurd h' (by decide)
        exact oracleTurnsK_eq _ _ hf.1 (CoordsLeOff.table hwc.1 hs)
    | _ => exact hcoreF.elim
  · cases cl with
    | table l s t =>
        have hs : stripL l = false := by
          cases h : stripL l
          · rfl
          · have h' := (hdisjS l h).1
            rw [hcoreF.1] at h'
            exact absurd h' (by decide)
        have hlf : leafL l = false := by
          cases h : leafL l
          · rfl
          · have h' := (hdisjF l h).1
            rw [hcoreF.1, Bool.true_or] at h'
            exact absurd h' (by decide)
        have hsc : EvenProg.SubAt c 0 0 (.table l s t) q vJ := EvenProg.SubAt.compL hJ
        have hwT : WordCoordsLe wp KT (.table l s t : CExpr R₀.signature) := CoordsLeOff.table hwco.1 hs
        have h0 : nVars (CExpr.table l s t : CExpr R₀.signature) = 0 := rfl
        obtain ⟨k, hk1, hk2⟩ := EvenProg.routeShapeP_closure (Kmax := Kmax) (Omax := Omax) hlocL hstripL hleafL
          (rfl : E0 = E0) hsc
          (hturn _ _ _ hsc (Or.inr ⟨l, s, t, rfl, by rw [hcoreF.1, Bool.true_or]⟩)) (by simp [hcoreF.1]) hlf
          (by
            have h1 : (wp (.table l s t)).length ≤ KT := hwT
            simp only [turnLen, h0]
            omega) vR.ρ
        refine ⟨k, hk1, fun z hz => ?_⟩
        have hf := (EvenProg.turnFit_comp (hn ▸ hfitR z hz)).1
        rw [List.length_append, EvenProg.length_oracleTurnsK_of_fit hf.1 hwT, hk2]
        simp [h0]
    | _ => exact hcoreF.elim


without_info_trees
set_option maxHeartbeats 400000 in
/-- **The places of the readings of a visited island core among the labels, at the route**, at a selection algebra
`A` with terms `tm` and a move program `mvProgram` (Lemmas 12.4, 14.36 and 14.37; `coreReadPlaces_route` at
`routeCoreLabels`): at the walk `routeCoreWalk`, the probe evaluator `routeCoreEval` and the visit `rowCoreVisit` of
an island core `cl; U` reached by the walk at the lifts, the read descriptors and the direction descriptors of the
visited cores on the environment of the input (`readDescsProgram_run`, `dirDescsProgram_run` at `routeSegTokens`), the shapes
`routeShapeProgram` (`coreReadShapes_route`), and the labels of the readings and of the directions read off the island
inputs of the core at the tuples of the domain (`routeLabLeaf`, `routeLabLocal`, `routeLabDir_route`), the island
inputs given by the walk at the lifts at each tuple (`tdIslandInLP_run_visit` under the facts of the walk at the
lifts at each tuple, `TDLegFrames`) and the visit frames by `routeSitesLP` (`routeSitesLP_run`). The
core is a visited core (`rowVisit_mem_visitedCores`), the blocks of
the first arms of its local composites and word subdivisions are read at their root tokens (`tokOfBlock_arm`), and
the codes of its visits have the lengths of their variables (`coreReachedAt_y_length`). The core is an island core with
independent leg addresses (`islandCoreC_of_islandCoreCK`); the turn slots of its leaves and local coupons are read off
their shape keys (`routeTurnLU_run`), and the output selected words at its leaves have the lengths of their output
words, from that of the core (`coreReachedAt_sv_leaf`). -/
theorem routeCoreReadPlaces_alg (Pt : ProbeTables M hsize Λ val) (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ) (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ) (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
    (wp : CExpr R₀.signature → List ℕ)
    (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
    (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
    (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
    (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
      RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
        M.PRow)
    (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KTk KO KW : ℕ)
    (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
    (inLP : Program (VisitIn RT (EL × ℕ) (List (Tok RT × (H × H))) H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
      (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) H) (lettersBits readers))
    {r : ℕ} (hr0 : 0 < r) (hdir : coreDirN Pt + 1 ≤ r) (Kmax Omax : ℕ) (σ₀ : H)
    (ξIn : CoreShape Kmax Omax) (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program I (List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape Kmax Omax)))))
    (valsS : List (Fin r)) (stripLab : (x : I) → ℕ → (Fin N → Fin d) → Fin r)
    (stripQ : Program ((I × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x p (a : Fin N → Fin d), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
    (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : envInP.run (x, []) = (((c, P₀), []), b₀))
    {D : (Fin N → Fin d) → Prop} (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr R₀.signature → Bool) (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀
        mvProgram PT DZ (A) tm Cw ew x (List.ofFn z) c P₀ (bZ z)
      z HoutL isIslandC)
    (v₀ : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0) (hρ₀ : v₀.ρ = 1) (hy₀ : ∀ z, v₀.y z = List.ofFn z) (hσ₀ : ∀ z, v₀.σ z = (A z).lit [])
    {vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ vR q) {cl U : CExpr R₀.signature}
    (hn : vR.node = .comp cl U) (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    {closeL localL stripL leafL : ℕ → Bool}
    (SHZ : (z : Fin N → Fin d) → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature →
      CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (A z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ} (hcoreK : SymPlGH.Record.Direct.IslandCoreCK closeL localL stripL leafL (.comp cl U))
    (hdisjS : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carriesC cl U) = false)
    (valsZ : (Fin N → Fin d) → List RT.Perms) (tl : Letter → H → Letter)
    (hPT : PT = typedDecoProgram T X.letterOf tl P₀)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (KsZ : (Fin N → Fin d) → ℕ) (OZ : (z : Fin N → Fin d) → ℕ → (decoAlg PT (DZ z)).Sel)
    (hB : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (bZ z))
    (hturns : ∀ z, D z → ∀ off, EvenProg.otAt (bZ z).2.2.1 off = DecoSel.tokens (OZ z off))
    (hO : ∀ z off, NoDupRef (OZ z off))
    (hlit : ∀ z, tm z ((A z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenA : ∀ z σ, (A z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hndA : ∀ z σ, NoDupRef (tm z σ))
    (htmT : ∀ z k σ, tm z ((A z).take k σ) = ((ALZ z).take k ⟨tm z σ, hndA z σ⟩).1)
    (htmD : ∀ z k σ, tm z ((A z).drop k σ) = ((ALZ z).drop k ⟨tm z σ, hndA z σ⟩).1)
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : (A z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped T un (EZ z).2.1.2 (tm z σ))))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col x)
    (hwpT : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hexp : ∀ s : CExpr R₀.signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr R₀.signature, coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hKT : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KTk)
    (hagL : ∀ z, D z → ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, EvenProg.PortsAgree KW (uW.run (EZ z)) (windowsOf KW (eraseDecorated P₀)) t)
    (hagF : ∀ z, D z → ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run (EZ z)) (windowsOf KW (eraseDecorated P₀)) t)
    (hties : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      LeafTie (eraseDecorated P₀) s)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      LeafTie (eraseDecorated P₀) s → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
        CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
        shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s,
          p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (hKn : ∀ z, D z → 6 * PT.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size (EZ z) + K1) + 6)
    (ok : H → Fin M.blocks → Prop)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (hag₀ : ∀ s q v, EvenProg.SubAt c 0 0 s q v → (isLeafC leafL s = true ∨ isLocalC closeL localL s = true) →
      ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run E0) (windowsOf KW (eraseDecorated P₀)) t)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hfitO : ∀ z, D z → OracleFits wp (decoAlg PT (DZ z)) (OZ z) (fun _ _ => True) c 0)
    (hwco : CoordsLeOff wp KT stripL (.comp cl U))
    (hleafK : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → LeafTie (eraseDecorated P₀) s →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
        WordCoordsLe wp KT s)
    (hKmax : NV + KT * NW + KT ≤ Kmax) (hOmax : KO ≤ Omax)
    (hsvR : ∀ z, D z → ((A z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U)) :
    CoreReadPlaces WkR EvR ok D (fun l => closeL l || localL l) stripL leafL nC carriesC
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
      (fun t => (SHP).run (E0, (t, 1)))
      (fun t => descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U)) t)
      (fun blk col => dirDescPos ((WS).dirP.run x) (EvenProg.rootAt q (.comp cl U)) (TOB blk) col)
      TOB ((WS).readP.run x) (WS).valsProgram.run ((WS).labR x) ((WS).dirP.run x) ((WS).labD x) hdir P0 := by
  -- the core and its form
  obtain ⟨vJ, hJ⟩ := hv.subAt
  rw [hv₀, hn] at hJ
  have hcoreF : IslandCoreC closeL localL stripL leafL (.comp cl U) :=
    EvenProg.islandCoreC_of_islandCoreCK hcoreK
  have hpf := probeForm_of_islandCoreC hdisjS hcoreF
  -- the base and the handles at the tuples
  have hlen : ∀ z, D z → ∀ w,
      (portWordAt (eraseDecorated P₀) w).length = (bZ z).1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0 := fun z hz w => by
    have h := hB z hz
    rw [hPT] at h
    exact lens_typedAddr_of_baseOK hmate hdual h w 1
  have hbZ : ∀ z, (EZ z).2.2 = bZ z := fun z => by rw [EvenProg.envLP_run]
  have hBZ : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (EZ z).2.2 := fun z hz => by
    rw [hbZ z]
    exact hB z hz
  have hturnsZ : ∀ z, D z → ∀ off, EvenProg.otAt (EZ z).2.2.2.2.1 off = DecoSel.tokens (OZ z off) :=
    fun z hz off => by rw [hbZ z]; exact hturns z hz off
  have htoksZ : ∀ z, (EZ z).1.1.1 = c.tokens := fun z => by rw [EvenProg.envLP_run]
  have hrecsZ : ∀ z, (EZ z).1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0 := fun z => by
    rw [EvenProg.envLP_run]
  have hyZ : ∀ z, (EZ z).1.2 = List.ofFn z := fun z => by rw [EvenProg.envLP_run]
  have hctx : ∀ z, D z → (EZ z).2.2.1.1.1 = (PT, lensOf PT, valsZ z) := fun z hz => (hBZ z hz).ctx
  have hloc := fun z (hz : D z) => EvenProg.locHPKL_sub Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE
    KTk KW uW (htoksZ z) (hyZ z) (hBZ z hz) (hturnsZ z hz) (hO z) hwpT hKLE hKLEK hKT (hagL z hz)
    (fun σ : (A z).Sel => encTyped T un (EZ z).2.1.2 (tm z σ)) (fun _ => True)
  have hleafv : ∀ z, D z → ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      (∀ f g, s ≠ CExpr.tensor f g) →
      (∀ f g, s = CExpr.comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H RT.Perms) (σ : (A z).Sel), True →
        (LEAFP).run (EZ z, (0, EvenProg.rootAt q s, v, off, st, encTyped T un (EZ z).2.1.2 (tm z σ))) =
          fun col => (PHK) z s (EvenProg.yseg (List.ofFn z) v s) off st.1 st.2.1 st.2.2 σ col := by
    intro z hz s q v hs hl _ _ off st σ _
    refine (EvenProg.leafHPKU_sub Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wp Cons prowL KLF NV NW KTk KO KW uW
      expK coordsK code₀ (htoksZ z) (hrecsZ z) (hyZ z) (hBZ z hz) (hturnsZ z hz) (hO z) hexp hco (hagF z hz)
      (fun s q v hs hl => hfin s q v hs hl (hties s q v hs hl)) T hreaders act hunlo hS
      (hconsZ z) (fun _ => True) s q v hs hl off st ⟨tm z σ, hndA z σ⟩ trivial).trans ?_
    funext col
    unfold leafHKL
    beta_reduce
    rw [hdenA z σ]
    rfl
  have htkZ : ∀ z, D z → ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run
      (EZ z, (encTyped T un (EZ z).2.1.2 (tm z σ), k)) = encTyped T un (EZ z).2.1.2 (tm z ((A z).take k σ)) :=
    fun z hz σ k => by
      rw [htmT z k σ, cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx z hz]
      exact cutATok_take_encTyped T un PT (DZ z) (valsZ z) (hBZ z hz).fits (EZ z).2.1.2 (tm z σ) (hndA z σ) k
  have hdrZ : ∀ z, D z → ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run
      (EZ z, (encTyped T un (EZ z).2.1.2 (tm z σ), k)) = encTyped T un (EZ z).2.1.2 (tm z ((A z).drop k σ)) :=
    fun z hz σ k => by
      rw [htmD z k σ, cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx z hz]
      exact cutATok_drop_encTyped T un PT (DZ z) (valsZ z) (hBZ z hz).fits (EZ z).2.1.2 (tm z σ) (hndA z σ) k
  have hcutZ : ∀ z k (a : (A z).Sel), ntok (tm z ((A z).take k a)) + ntok (tm z ((A z).drop k a)) ≤
      ntok (tm z a) + (6 * PT.length + 2) := fun z k a => by
    rw [htmT, htmD]
    exact ntok_liftSelTyped_cut T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z) k ⟨tm z a, hndA z a⟩
  have hsmtZ : ∀ z {LW JB : ℕ} k (a : (A z).Sel), SmallToks LW JB (tm z a) → SmallToks LW JB (tm z ((A z).take k a)) :=
    fun z _ _ k a h => by
      rw [htmT]
      exact smallToks_liftSelTyped_take T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z) k ⟨tm z a, hndA z
        a⟩ h
  have hsmdZ : ∀ z {LW JB : ℕ} k (a : (A z).Sel), SmallToks LW JB (tm z a) → SmallToks LW JB (tm z ((A z).drop k a)) :=
    fun z _ _ k a h => by
      rw [htmD]
      exact smallToks_liftSelTyped_drop T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z) k ⟨tm z a, hndA z
        a⟩ h
  have hden : ∀ z, D z → ∀ o, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1 (EvenProg.otAt (bZ z).2.2.1 o)
      (List.range (KT + 1)) = ((decoAlg PT (DZ z)).den (OZ z o)).take (KT + 1) := fun z hz o => by
    rw [hturns z hz o]
    exact (hB z hz).denPrefix (OZ z o) (hO z o) (KT + 1)
  have hsvd : ∀ z, D z → ∀ σ : (A z).Sel, ∃ s : SelWord RT, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1
      ((termToksProgram RT H).run (encTyped T un (EZ z).2.1.2 (tm z σ))) (List.range (Omax + 1)) = s.take (Omax + 1) ∧
        s.map (UNL) = (A z).den σ := fun z hz σ =>
    ⟨DecoSel.den PT (DZ z) (tm z σ), by
      rw [termToksProgram_encTyped]; exact (hB z hz).denPrefix (tm z σ) (hndA z σ) (Omax + 1), by rw [hdenA z σ]; rfl⟩
  -- the island inputs of the core at the tuples
  obtain ⟨vbZ, stZ, σZ, hZ⟩ := routeIslandIn_choose_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP
    leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram PT DZ A tm sliceLP hlit Cw ew
    x c P₀ bZ HoutL isIslandC frames v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ hv hn hI hslice
  have hvis := fun z (hz : D z) => (hZ z hz).1
  have hroot : EvenProg.rootAt q vR.node = EvenProg.rootAt q (.comp cl U) := by rw [hn]
  have hJz : ∀ z, D z → EvenProg.SubAt c 0 0 (.comp cl U) q (vbZ z) := fun z hz => by
    have h := (hvis z hz).1
    rw [hv₀, hn] at h
    exact h
  -- the visited core and the blocks of the first arms
  have hcore := EvenProg.rowVisit_mem_visitedCores hv hn hI σ₀
  rw [hv₀, hρ₀] at hcore
  have hW : 1 ≤ coreWidth M.blocks (coreDirN Pt) nC := by
    have := dD.2.2.pos
    simp only [coreWidth]
    omega
  have htok : ∀ w tv st f g, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) → w.row.node = .comp f g →
      (coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .local ∨
        coreKind (fun l => closeL l || localL l) stripL leafL (.comp f g) = .strip) →
          TOB (coreArmBlock WkR EvR leafL nC carriesC st f) = EvenProg.rootAt tv (.comp f g) :=
    fun w tv st f g hR hn' hk => tokOfBlock_arm carriesC (isLeafC leafL)
      (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1)
      (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR) (CoreVisit.atCR WkR EvR leafL nC carriesC)
      (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR leafL nC carriesC) (coreWidth M.blocks (coreDirN Pt) nC)
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hW (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hR hn'
      (EvenProg.notBlock_of_kind (fun l => closeL l || localL l) stripL leafL carriesC hk)
  have hsh := (routeCoreReadShapes_alg (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R₀) (H := H) (d := d) (T := T)
    (readers := readers) (hreaders := hreaders) (act := act) (carriesC := carriesC) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (code₀ := code₀) (PT := PT) (DZ := DZ) (A := A) (Pt := Pt)
    (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (hr := hr) (KT := KT) (hrL := hrL) (wt := wt) (wp := wp)
    (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (KLE := KLE) (KLF := KLF) (NV := NV)
    (NW := NW) (KTk := KTk) (KO := KO) (KW := KW) (uW := uW) (Kmax := Kmax) (Omax := Omax) (dD := dD) (c := c)
    (P₀ := P₀) (b₀ := b₀) (D := D) (HoutL := HoutL) (isIslandC := isIslandC) (v₀ := v₀) (hv₀ := hv₀)
    (hoff₀ := hoff₀) (hv := hv) (hn := hn) (SHZ := SHZ) (β := β) (nC := nC) (hcoreK := hcoreK) (hdisjS := hdisjS)
    (OZ := OZ) (hc := hc) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hdisjF := hdisjF)
    (coordsK := coordsK) (hco := hco) (hKLE := hKLE) (hKLEK := hKLEK) (hties := hties) (hfin := hfin) (hag₀ := hag₀)
    (hlen₀ := hlen₀) (hlenY := hlenY) (hfitO := hfitO) (hwco := hwco) (hleafK := hleafK) (hKmax := hKmax)
    (hOmax := hOmax) (hsvR := hsvR)).1
  generalize TOB = tob at htok hsh ⊢
  -- the visit frames at the tuples
  have hsites := fun z (hz : D z) => routeSitesLP_run_alg Tb LB Gl R₀ d T readers hreaders un act code₀ locLP stripLP
    (A z) (tm z) X letterP letter_run code c P₀ (List.ofFn z) (bZ z) (EZ z) rfl (htkZ z hz) (hdrZ z hz) (hcutZ z)
    (hsmtZ z) (hsmdZ z) (hlen z hz) hc hlocL hstripL (hKn z hz) (hJz z hz) 10 vR.off
    (stZ z) (encTyped T un (EZ z).2.1.2 (tm z (σZ z)))
    (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))
  obtain ⟨hpc, hU, hsites', h₀⟩ := routeCore_inputs_alg Tb LB Gl R₀ d T readers hreaders un act A tm X code c P₀
    HoutL (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1)
    (fun z => EZ z) vbZ stZ σZ v₀ vR hv₀ hn
    hJ
    hvis hsites (β := β)
  have hcoreP : ∀ f g q' v', EvenProg.SubAt c 0 0 (.comp f g) q' v' →
      (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (E0, EvenProg.rootAt q' (.comp f g)) =
        isIslandC (.comp f g) := by
    intro f g q' v' hs
    rw [EvenProg.islELP_run, EvenProg.envLP_run]
    dsimp only
    rw [EvenProg.sliceAt_root code₀ (eraseDecorated P₀) [] c hs, hisl]
  have hsegC : ∀ cl' U' q' v', EvenProg.SubAt c 0 0 (.comp cl' U') q' v' → isIslandC (.comp cl' U') = true →
      SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d)
        (EvenProg.envOffProgram Tb LB Gl R₀ H d)
        (routeIslOccP Tb LB Gl R₀ H d (EvenProg.leafTestTokProgram code₀ locLP stripLP leafLP) carriesC)
        (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC (isLeafC leafL) E0
        U' (q' + cl'.tokens.length) (v' + nVars cl') := fun cl' U' q' v' hs _ =>
    routeSegTokens (rfl : E0 = E0) (EvenProg.leafTestTokProgram code₀ locLP stripLP leafLP) (isLeafC leafL)
      (EvenProg.leafTestTokProgram_tokens code₀ locLP stripLP leafLP hlocL hstripL hleafL) carriesC (EvenProg.SubAt.compR hs)
  refine EvenProg.coreReadPlaces_route (rfl : E0 = E0) hlocL hstripL hleafL isIslandC 1 σ₀ ok D
    (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
    (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KT s off)
    (fun t => (SHP).run (E0, (t, 1)))
    (fun t ρ => (SHP).run
      (E0, (t, ρ))) ξIn _ ?_ ?_ ?_ sP valsS stripLab stripQ stripRead hcore hU (fun _ _ _ _ _ => ?_) tob htok ?_ ?_
    hdir ?_
  · simp only [routeCoreLabelsM]
    rw [coreKLabels_readP_run, routeWalkEnvProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ x c
      P₀ b₀ henv₀]
    exact readDescsProgram_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC (isLeafC leafL) _ c (routeTok_len (rfl : E0 = E0))
      (routeSegTokens (rfl : E0 = E0) islandTokProgram isIslandC hisl carriesC EvenProg.SubAt.refl) hcoreP hsegC
  · simp only [routeCoreLabelsM]
    rw [coreKLabels_dirP_run, routeWalkEnvProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ x c
      P₀ b₀ henv₀]
    exact dirDescsProgram_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC (isLeafC leafL) _ c (routeTok_len (rfl : E0 = E0))
      (routeSegTokens (rfl : E0 = E0) islandTokProgram isIslandC hisl carriesC EvenProg.SubAt.refl) hcoreP hsegC
  · intro dsc
    simp [routeCoreLabelsM, coreKLabels]
  · simp [EvenProg.routeShapeProgram, EvenProg.coreShapeProgram_run]
  · intro w tv st hR hk z hz
    dsimp only [routeCoreLabelsM, coreKLabels]
    exact EvenProg.routeLabLeaf (Wk := WkR) (Ev := EvR)
      (ξ := (fun t => (SHP).run
        (E0, (t, 1)))) (fun z => EZ z)
      (fun z => (10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (EZ z).2.1.2 (tm z (σZ z))))
      (fun z => encTyped T un (EZ z).2.1.2 (tm z (OUT z))) bZ (fun _ => vR.off) (fun _ => vR.ρ) OUT
      (fun z σ => encTyped T un (EZ z).2.1.2 (tm z σ)) hpc (fun z hz => by rw [← hroot]; exact (hZ z hz).2)
      (fun _ _ => rfl) hsites'
      (fun f h => EvenProg.isLocalC_arms f h) (fun f g h => EvenProg.isStripC_arms f g h) hJ hpf hwalk h₀ hU hlocL
      hstripL hleafL (fun z => decoAlg PT (DZ z)) OZ hden hcount hsvd hsh.hshapeLeaf w tv st hR hk z hz
  · intro w tv st f g hR hn' hk z hz
    dsimp only [routeCoreLabelsM, coreKLabels]
    exact EvenProg.routeLabLocal (Wk := WkR) (Ev := EvR)
      (ξ := (fun t => (SHP).run
        (E0, (t, 1)))) (fun z => EZ z)
      (fun z => (10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (EZ z).2.1.2 (tm z (σZ z))))
      (fun z => encTyped T un (EZ z).2.1.2 (tm z (OUT z))) bZ (fun _ => vR.off) (fun _ => vR.ρ) OUT
      (fun z σ => encTyped T un (EZ z).2.1.2 (tm z σ)) hpc (fun z hz => by rw [← hroot]; exact (hZ z hz).2)
      (fun _ _ => rfl) hsites'
      (fun f h => EvenProg.isLocalC_arms f h) (fun f g h => EvenProg.isStripC_arms f g h) hJ hpf hwalk h₀ hU hlocL
      hstripL hleafL (fun z => decoAlg PT (DZ z)) OZ hden hcount tob
      (fun w tv st f g hR hn' hk => htok w tv st f g hR hn' (Or.inl hk))
      hsh.hshapeLocal w tv st f g hR hn' hk z hz
  · intro w tv st f g hR hn' hk col z hz
    dsimp only [routeCoreLabelsM, coreKLabels]
    exact routeLabDir_route_alg Tb LB Gl R₀ d T readers hreaders un hun act A tm Pt code₀ locLP stripLP K0 X letterP
      letter_run code c P₀ HoutL LHK SHZ PHK LOCP LEAFP stripVPL K1
      (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1)
      (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP
        X letterP letter_run code code₀ mvProgram sliceLP Cw ew) x (fun z => EZ z) bZ vbZ stZ σZ v₀ vR hv₀ hn hJ hvis
      (fun z hz => by rw [← hroot]; exact (hZ z hz).2) (fun _ _ => rfl) hsites hpf hwalk htkZ hdrZ hcutZ hsmtZ hsmdZ
        hact
      hlen hc hlocL hstripL hdisjF hloc hsv hleafv hKn ok hdir w tv st f g hR hn' hk col z hz

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The core-read facts of a visited island core at the route**, at a selection algebra `A` with terms `tm` and a
move program `mvProgram` (Lemmas 14.36 and 14.37): with the closures and the local coupons together as the local labels,
the tables of the probe evaluator at the values of the readings (`coreEvalTables_keyedZ`), the places of the
readings among the labels (`routeCoreReadPlaces_alg`) and their shapes (`routeCoreReadShapes_alg`), at the turn
tuples of the oracle at the local composites and those read off the first `KTk + 1` slots at the leaves, the handles
reading `KTk + 1` slots; and the turn tuple of the closure of the core read off the first `KTk + 1` slots is that of
the oracle. -/
theorem routeCoreLeafReads_alg (Pt : ProbeTables M hsize Λ val) (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ) (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, RT.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
    (wp : CExpr R₀.signature → List ℕ)
    (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
    (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
    (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
    (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
      RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
        M.PRow)
    (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KTk KO KW : ℕ)
    (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
    (inLP : Program (VisitIn RT (EL × ℕ) (List (Tok RT × (H × H))) H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
      (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) H) (lettersBits readers))
    {r : ℕ} (hr0 : 0 < r) (hdir : coreDirN Pt + 1 ≤ r) (Kmax Omax : ℕ) (σ₀ : H)
    (ξIn : CoreShape Kmax Omax) (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program I (List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape Kmax Omax)))))
    (valsS : List (Fin r)) (stripLab : (x : I) → ℕ → (Fin N → Fin d) → Fin r)
    (stripQ : Program ((I × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x p (a : Fin N → Fin d), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
    (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : envInP.run (x, []) = (((c, P₀), []), b₀))
    {D : (Fin N → Fin d) → Prop} (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr R₀.signature → Bool) (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀
        mvProgram PT DZ (A) tm Cw ew x (List.ofFn z) c P₀ (bZ z)
      z HoutL isIslandC)
    (v₀ : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0) (hρ₀ : v₀.ρ = 1) (hy₀ : ∀ z, v₀.y z = List.ofFn z) (hσ₀ : ∀ z, v₀.σ z = (A z).lit [])
    {vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ vR q) {cl U : CExpr R₀.signature}
    (hn : vR.node = .comp cl U) (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    {closeL localL stripL leafL : ℕ → Bool}
    (SHZ : (z : Fin N → Fin d) → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature →
      CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (A z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ} (hcoreK : SymPlGH.Record.Direct.IslandCoreCK closeL localL stripL leafL (.comp cl U))
    (hdisjS : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carriesC cl U) = false)
    (valsZ : (Fin N → Fin d) → List RT.Perms) (tl : Letter → H → Letter)
    (hPT : PT = typedDecoProgram T X.letterOf tl P₀)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (KsZ : (Fin N → Fin d) → ℕ) (OZ : (z : Fin N → Fin d) → ℕ → (decoAlg PT (DZ z)).Sel)
    (hB : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (bZ z))
    (hturns : ∀ z, D z → ∀ off, EvenProg.otAt (bZ z).2.2.1 off = DecoSel.tokens (OZ z off))
    (hO : ∀ z off, NoDupRef (OZ z off))
    (hlit : ∀ z, tm z ((A z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenA : ∀ z σ, (A z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hndA : ∀ z σ, NoDupRef (tm z σ))
    (htmT : ∀ z k σ, tm z ((A z).take k σ) = ((ALZ z).take k ⟨tm z σ, hndA z σ⟩).1)
    (htmD : ∀ z k σ, tm z ((A z).drop k σ) = ((ALZ z).drop k ⟨tm z σ, hndA z σ⟩).1)
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : (A z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped T un (EZ z).2.1.2 (tm z σ))))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col x)
    (hwpT : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hexp : ∀ s : CExpr R₀.signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr R₀.signature, coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hKT : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KTk)
    (hagL : ∀ z, D z → ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, EvenProg.PortsAgree KW (uW.run (EZ z)) (windowsOf KW (eraseDecorated P₀)) t)
    (hagF : ∀ z, D z → ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run (EZ z)) (windowsOf KW (eraseDecorated P₀)) t)
    (hties : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      LeafTie (eraseDecorated P₀) s)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      LeafTie (eraseDecorated P₀) s → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
        CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
        shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s,
          p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (hKn : ∀ z, D z → 6 * PT.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size (EZ z) + K1) + 6)
    (ok : H → Fin M.blocks → Prop)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (hag₀ : ∀ s q v, EvenProg.SubAt c 0 0 s q v → (isLeafC leafL s = true ∨ isLocalC closeL localL s = true) →
      ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run E0) (windowsOf KW (eraseDecorated P₀)) t)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hfitO : ∀ z, D z → OracleFits wp (decoAlg PT (DZ z)) (OZ z) (fun _ _ => True) c 0)
    (hwco : CoordsLeOff wp KTk stripL (.comp cl U))
    (hleafK : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → LeafTie (eraseDecorated P₀) s →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
        WordCoordsLe wp KTk s)
    (hKmax : NV + KTk * NW + KTk ≤ Kmax) (hOmax : KO ≤ Omax)
    (hsvR : ∀ z, D z → ((A z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U)) :
    CoreEvalTables WkR EvR D closeL (fun l => closeL l || localL l) stripL leafL
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) (OZ z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KTk s off)
      (coreLTL code hrL (eraseDecorated P₀) wp Pt X wt Cons lift ty lmatL (coreTwistOf code))
      (corePTL code hrL (eraseDecorated P₀) wp Pt X wt Cons prowL (coreTwistOf code)) ∧
    CoreReadPlaces WkR EvR ok D (fun l => closeL l || localL l) stripL leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) (OZ z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KTk s off)
      (fun t => (SHP).run (E0, (t, 1)))
      (fun t => descPos ((WSK).readP.run x) (EvenProg.rootAt q (.comp cl U)) t)
      (fun blk col => dirDescPos ((WSK).dirP.run x) (EvenProg.rootAt q (.comp cl U)) (TOB blk) col)
      TOB ((WSK).readP.run x) (WSK).valsProgram.run ((WSK).labR x) ((WSK).dirP.run x) ((WSK).labD x) hdir P0 ∧
    CoreReadShapes WkR EvR D (fun l => closeL l || localL l) stripL leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) (OZ z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KTk s off)
      (fun t => (SHP).run (E0, (t, 1))) TOB (EvenProg.rowCoreVisit WkR vR) cl U (q + cl.tokens.length) β ∧
    (∀ z, D z → oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KTk cl vR.off = oracleTurns hr (decoAlg PT (DZ z)) (OZ z) cl
      vR.off) ∧
    (∀ w tv st, CoreReachedAt WkR EvR leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => closeL l || localL l) stripL leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KTk w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) (OZ z) w.row.node w.row.off) ∧
    (∃ k : Fin (Kmax + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k ∧
      ∀ z, D z → ((vR.y z).take (nVars cl) ++
        oracleTurnsK hr (decoAlg PT (DZ z)) (OZ z) KTk cl vR.off).length = k) := by
  have hPl := routeCoreReadPlaces_alg (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R₀) (H := H) (d := d) (T := T)
    (readers := readers) (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI)
    (envInP := envInP) (X := X) (letterP := letterP) (letter_run := letter_run) (code := code) (code₀ := code₀)
    (mvProgram := mvProgram) (PT := PT) (DZ := DZ) (hunlo := hunlo) (hS := hS) (hconsZ := hconsZ) (A := A) (tm := tm)
    (sliceLP := sliceLP) (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1)
    (Cw := Cw) (ew := ew) (stripVPL := stripVPL) (hr := hr) (KT := KTk) (hrL := hrL) (wt := wt) (wp := wp)
    (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (KLE := KLE) (KLF := KLF) (NV := NV)
    (NW := NW) (KTk := KTk) (KO := KO) (KW := KW) (uW := uW) (inLP := inLP) (r := r) (hr0 := hr0) (hdir := hdir)
    (Kmax := Kmax) (Omax := Omax) (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS)
    (stripLab := stripLab) (x := x) (stripQ := stripQ) (stripRead := stripRead) (c := c) (P₀ := P₀) (b₀ := b₀)
    (henv₀ := henv₀) (D := D) (bZ := bZ) (HoutL := HoutL) (isIslandC := isIslandC) (hisl := hisl) (frames := frames)
    (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀) (vR := vR) (q := q) (hv := hv)
    (cl := cl) (U := U) (hn := hn) (hI := hI) (hslice := hslice) (closeL := closeL) (localL := localL)
    (stripL := stripL) (leafL := leafL) (SHZ := SHZ) (β := β) (nC := nC) (hcoreK := hcoreK) (hdisjS := hdisjS)
    (hwalk := hwalk) (valsZ := valsZ) (tl := tl) (hPT := hPT) (hmate := hmate) (hdual := hdual) (KsZ := KsZ)
    (OZ := OZ) (hB := hB) (hturns := hturns) (hO := hO) (hlit := hlit) (hdenA := hdenA) (hndA := hndA) (htmT := htmT)
    (htmD := htmD) (hact := hact) (hc := hc) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL)
    (hdisjF := hdisjF) (hsv := hsv) (hwpT := hwpT) (expK := expK) (coordsK := coordsK) (hexp := hexp) (hco := hco)
    (hKLE := hKLE) (hKLEK := hKLEK) (hKT := hKT)
    (hagL := hagL) (hagF := hagF) (hties := hties) (hfin := hfin) (hKn := hKn) (ok := ok) (hcount := hcount)
    (hag₀ := hag₀) (hlen₀ := hlen₀) (hlenY := hlenY) (hfitO := hfitO) (hwco := hwco) (hleafK := hleafK)
    (hKmax := hKmax) (hOmax := hOmax) (hsvR := hsvR)
  have hSh := routeCoreReadShapes_alg (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R₀) (H := H) (d := d) (T := T)
    (readers := readers) (hreaders := hreaders) (act := act) (carriesC := carriesC) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (code₀ := code₀) (PT := PT) (DZ := DZ) (A := A) (Pt := Pt)
    (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (hr := hr) (KT := KTk) (hrL := hrL) (wt := wt) (wp := wp)
    (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (KLE := KLE) (KLF := KLF) (NV := NV)
    (NW := NW) (KTk := KTk) (KO := KO) (KW := KW) (uW := uW) (Kmax := Kmax) (Omax := Omax) (dD := dD) (c := c)
    (P₀ := P₀) (b₀ := b₀) (D := D) (HoutL := HoutL) (isIslandC := isIslandC) (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀)
    (vR := vR) (q := q) (hv := hv) (cl := cl) (U := U) (hn := hn) (closeL := closeL) (localL := localL)
    (stripL := stripL) (leafL := leafL) (SHZ := SHZ) (β := β) (nC := nC) (hcoreK := hcoreK) (hdisjS := hdisjS)
    (OZ := OZ) (hc := hc) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hdisjF := hdisjF)
    (coordsK := coordsK) (hco := hco)
    (hKLE := hKLE) (hKLEK := hKLEK) (hties := hties) (hfin := hfin) (hag₀ := hag₀) (hlen₀ := hlen₀) (hlenY := hlenY)
    (hfitO := hfitO) (hwco := hwco) (hleafK := hleafK) (hKmax := hKmax) (hOmax := hOmax) (hsvR := hsvR)
  exact ⟨coreEvalTables_keyedZ WkR EvR D closeL (fun l => closeL l || localL l) stripL leafL hr hrL wp
    (fun z => decoAlg PT (DZ z)) X wt Cons lift ty prowL lmatL OZ KTk (isLocalC_or_self closeL localL).symm rfl
    (fun _ => rfl) (fun _ => rfl), hPl.congr_turns hSh.2.1 (fun _ _ _ _ _ _ _ => rfl),
    hSh.1.congr_turns hSh.2.1 (fun _ _ _ _ _ _ _ => rfl), hSh.2.2.1, hSh.2.2.2.1, hSh.2.2.2.2⟩

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The island inputs of a visited island core at the route**, at a selection algebra `A` with terms `tm` and a
move program `mvProgram` (Lemmas 14.36 and 14.37): the core sits at its root token inside the expression; at every tuple
of the domain the island input of the core is its environment, its visit frame at its input selection and its output
selected word (`routeIslandIn_choose_alg`); the visit frames of the core there are those of the probe sites of the
core at its input selection (`routeSitesLP_run_alg`); the base reads the selected words up to `Omax + 1` letters and
the oracle values up to `KT + 1` slots; and the word of the frame moved by the label of the frame at the left lift
of the input word of the core is the input selection of the visit (`VisitAt`). -/
theorem routeCoreIslandInputs_alg (locLP stripLP : Program ℕ Bool NB BB) (K1 Cw ew : ℕ) (KT Omax : ℕ)
    (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    {D : (Fin N → Fin d) → Prop} (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr R₀.signature → Bool)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀
        mvProgram PT DZ (A) tm Cw ew x (List.ofFn z) c P₀ (bZ z)
      z HoutL isIslandC)
    (v₀ : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0) (hρ₀ : v₀.ρ = 1) (hy₀ : ∀ z, v₀.y z = List.ofFn z) (hσ₀ : ∀ z, v₀.σ z = (A z).lit [])
    {vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ vR q) {cl U : CExpr R₀.signature}
    (hn : vR.node = .comp cl U) (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    {closeL localL stripL : ℕ → Bool}
    (valsZ : (Fin N → Fin d) → List RT.Perms) (tl : Letter → H → Letter)
    (hPT : PT = typedDecoProgram T X.letterOf tl P₀)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (KsZ : (Fin N → Fin d) → ℕ) (OZ : (z : Fin N → Fin d) → ℕ → (decoAlg PT (DZ z)).Sel)
    (hB : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (bZ z))
    (hturns : ∀ z, D z → ∀ off, EvenProg.otAt (bZ z).2.2.1 off = DecoSel.tokens (OZ z off))
    (hO : ∀ z off, NoDupRef (OZ z off))
    (hlit : ∀ z, tm z ((A z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenA : ∀ z σ, (A z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hndA : ∀ z σ, NoDupRef (tm z σ))
    (htmT : ∀ z k σ, tm z ((A z).take k σ) = ((ALZ z).take k ⟨tm z σ, hndA z σ⟩).1)
    (htmD : ∀ z k σ, tm z ((A z).drop k σ) = ((ALZ z).drop k ⟨tm z σ, hndA z σ⟩).1)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hKn : ∀ z, D z → 6 * PT.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size (EZ z) + K1) + 6) :
    ∃ (vJ : ℕ) (vbZ : (Fin N → Fin d) → ℕ) (stZ : (Fin N → Fin d) → LiftSt H RT.Perms)
      (σZ : (z : Fin N → Fin d) → (A z).Sel),
      EvenProg.SubAt c 0 0 (.comp cl U) q vJ ∧ EvenProg.rootAt q (.comp cl U) < c.tokens.length ∧ ∀ z, D z →
        (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀ mvProgram sliceLP Cw ew).run
            ((x, List.ofFn z), EvenProg.rootAt q (.comp cl U)) =
          ((EZ z), ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z,
            encTyped T un (EZ z).2.1.2 (tm z (σZ z))), encTyped T un (EZ z).2.1.2 (tm z (OUT z)))) ∧
        (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1).run ((EZ z), ((10, EvenProg.rootAt q (.comp cl U),
            vbZ z, vR.off, stZ z, encTyped T un (EZ z).2.1.2 (tm z (σZ z))),
            encTyped T un (EZ z).2.1.2 (tm z (OUT z)))) =
          List.replicate q none ++
            (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (EvenProg.liftCompR 0) (A z).take (A z).drop
              (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) (.comp cl U) q vJ vR.off
              ((vR.ρ, 1, 1) : LiftSt H RT.Perms) (OUT z)).map
              (Option.map (EvenProg.frEnc fun σ : (A z).Sel => encTyped T un (EZ z).2.1.2 (tm z σ))) ∧
        (∀ σ : (A z).Sel, ∃ s : SelWord RT, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1
          ((termToksProgram RT H).run (encTyped T un (EZ z).2.1.2 (tm z σ))) (List.range (Omax + 1)) = s.take (Omax + 1) ∧
            s.map (UNL) = (A z).den σ) ∧
        (∀ o, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1 (EvenProg.otAt (bZ z).2.2.1 o) (List.range (KT + 1)) =
          ((decoAlg PT (DZ z)).den (OZ z o)).take (KT + 1)) ∧
        (A z).move (stZ z).2.1 (permLift (EvenProg.inPC T X (eraseDecorated P₀) (.comp cl U)) (stZ z).1) (σZ z) =
          vR.σ z := by
  obtain ⟨vJ, hJ⟩ := hv.subAt
  rw [hv₀, hn] at hJ
  have hlen : ∀ z, D z → ∀ w,
      (portWordAt (eraseDecorated P₀) w).length = (bZ z).1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0 := fun z hz w => by
    have h := hB z hz
    rw [hPT] at h
    exact lens_typedAddr_of_baseOK hmate hdual h w 1
  have hbZ : ∀ z, (EZ z).2.2 = bZ z := fun z => by rw [EvenProg.envLP_run]
  have hBZ : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (EZ z).2.2 := fun z hz => by
    rw [hbZ z]
    exact hB z hz
  have hctx : ∀ z, D z → (EZ z).2.2.1.1.1 = (PT, lensOf PT, valsZ z) := fun z hz => (hBZ z hz).ctx
  have htkZ : ∀ z, D z → ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run
      (EZ z, (encTyped T un (EZ z).2.1.2 (tm z σ), k)) = encTyped T un (EZ z).2.1.2 (tm z ((A z).take k σ)) :=
    fun z hz σ k => by
      rw [htmT z k σ, cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx z hz]
      exact cutATok_take_encTyped T un PT (DZ z) (valsZ z) (hBZ z hz).fits (EZ z).2.1.2 (tm z σ) (hndA z σ) k
  have hdrZ : ∀ z, D z → ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run
      (EZ z, (encTyped T un (EZ z).2.1.2 (tm z σ), k)) = encTyped T un (EZ z).2.1.2 (tm z ((A z).drop k σ)) :=
    fun z hz σ k => by
      rw [htmD z k σ, cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx z hz]
      exact cutATok_drop_encTyped T un PT (DZ z) (valsZ z) (hBZ z hz).fits (EZ z).2.1.2 (tm z σ) (hndA z σ) k
  have hcutZ : ∀ z k (a : (A z).Sel), ntok (tm z ((A z).take k a)) + ntok (tm z ((A z).drop k a)) ≤
      ntok (tm z a) + (6 * PT.length + 2) := fun z k a => by
    rw [htmT, htmD]
    exact ntok_liftSelTyped_cut T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z) k ⟨tm z a, hndA z a⟩
  have hsmtZ : ∀ z {LW JB : ℕ} k (a : (A z).Sel), SmallToks LW JB (tm z a) → SmallToks LW JB (tm z ((A z).take k a)) :=
    fun z _ _ k a h => by
      rw [htmT]
      exact smallToks_liftSelTyped_take T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z) k ⟨tm z a, hndA z
        a⟩ h
  have hsmdZ : ∀ z {LW JB : ℕ} k (a : (A z).Sel), SmallToks LW JB (tm z a) → SmallToks LW JB (tm z ((A z).drop k a)) :=
    fun z _ _ k a h => by
      rw [htmD]
      exact smallToks_liftSelTyped_drop T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z) k ⟨tm z a, hndA z
        a⟩ h
  have hden : ∀ z, D z → ∀ o, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1 (EvenProg.otAt (bZ z).2.2.1 o)
      (List.range (KT + 1)) = ((decoAlg PT (DZ z)).den (OZ z o)).take (KT + 1) := fun z hz o => by
    rw [hturns z hz o]
    exact (hB z hz).denPrefix (OZ z o) (hO z o) (KT + 1)
  have hsvd : ∀ z, D z → ∀ σ : (A z).Sel, ∃ s : SelWord RT, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1
      ((termToksProgram RT H).run (encTyped T un (EZ z).2.1.2 (tm z σ))) (List.range (Omax + 1)) = s.take (Omax + 1) ∧
        s.map (UNL) = (A z).den σ := fun z hz σ =>
    ⟨DecoSel.den PT (DZ z) (tm z σ), by
      rw [termToksProgram_encTyped]; exact (hB z hz).denPrefix (tm z σ) (hndA z σ) (Omax + 1), by rw [hdenA z σ]; rfl⟩
  obtain ⟨vbZ, stZ, σZ, hZ⟩ := routeIslandIn_choose_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP
    leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram PT DZ A tm sliceLP hlit Cw ew
    x c P₀ bZ HoutL isIslandC frames v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ hv hn hI hslice
  have hvis := fun z (hz : D z) => (hZ z hz).1
  have hroot : EvenProg.rootAt q vR.node = EvenProg.rootAt q (.comp cl U) := by rw [hn]
  have hJz : ∀ z, D z → EvenProg.SubAt c 0 0 (.comp cl U) q (vbZ z) := fun z hz => by
    have h := (hvis z hz).1
    rw [hv₀, hn] at h
    exact h
  have hsites := fun z (hz : D z) => routeSitesLP_run_alg Tb LB Gl R₀ d T readers hreaders un act code₀ locLP stripLP
    (A z) (tm z) X letterP letter_run code c P₀ (List.ofFn z) (bZ z) (EZ z) rfl (htkZ z hz) (hdrZ z hz) (hcutZ z)
    (hsmtZ z) (hsmdZ z) (hlen z hz) hc hlocL hstripL (hKn z hz) (hJz z hz) 10 vR.off
    (stZ z) (encTyped T un (EZ z).2.1.2 (tm z (σZ z)))
    (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))
  obtain ⟨hpc, -, hsites', -⟩ := routeCore_inputs_alg Tb LB Gl R₀ d T readers hreaders un act A tm X code c P₀
    HoutL (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1) (fun z => EZ z) vbZ stZ σZ v₀ vR hv₀ hn hJ
    hvis hsites (β := 0)
  refine ⟨vJ, vbZ, stZ, σZ, hJ, hpc, fun z hz => ⟨?_, hsites' z hz, hsvd z hz, hden z hz, ?_⟩⟩
  · rw [← hroot]
    exact (hZ z hz).2
  · have h := (hvis z hz).2.2.2.1
    rw [hn] at h
    exact h

omit [RT.PrincipalReaders] in
/-- **The read descriptors and the values of the labels of the readings of the island cores at the route**
(Lemmas 12.4 and 14.36; `readDescsProgram_run` at `routeSegTokens`): on the environment of the walk at the lifts of the
input at the empty tuple, the read descriptors of the labels are those of the visited cores, with the kinds
`routeKindP` and the shapes `routeShapeProgram` at their tokens, and the values of a descriptor are the codes of the
values of its shape. -/
theorem routeCoreLabelsM_reads (Pt : ProbeTables M hsize Λ val) (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ) (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ)
    (unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a))
    (tokP : Program (List (Tok RT × (H × H))) (List (Tok RT)) (aToksBits RT H) (EvenProg.termBits RT))
    (inLP : Program (VisitIn RT (EL × ℕ) (List (Tok RT × (H × H))) H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
      (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) H) (lettersBits readers))
    {r : ℕ} (hr0 : 0 < r) (hdir : coreDirN Pt + 1 ≤ r) (Kmax Omax : ℕ)
    (turnLP : Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
    (wlenP : Program (EL × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB BB)) NB)
    (σ₀ : H) (ξIn : CoreShape Kmax Omax) (dD : ℕ × ℕ × Fin M.blocks)
    (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : envInP.run (x, []) = (((c, P₀), []), b₀))
    (isIslandC : CExpr R₀.signature → Bool) (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    {localL stripL leafL : ℕ → Bool}
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) :
    (routeCoreLabelsM (N := N) Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
        carriesC eI envInP X letterP letter_run code code₀ mvProgram sliceLP Pt locLP stripLP leafLP K0 K1 Cw ew locHPL
        leafHPL stripVPL hr KT unL tokP inLP hr0 hdir Kmax Omax turnLP wlenP 1 σ₀ ξIn dD).readP.run x =
      (visitedCores (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC
        c 1 σ₀).flatMap
        (coreReadDescs (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC
          (isLeafC leafL) (fun t => (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (E0, t))
          (fun t ρ => (EvenProg.routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run
            (E0, (t, ρ))) ξIn) ∧
    ∀ dsc, (routeCoreLabelsM (N := N) Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
        carriesC eI envInP X letterP letter_run code code₀ mvProgram sliceLP Pt locLP stripLP leafLP K0 K1 Cw ew locHPL
        leafHPL stripVPL hr KT unL tokP inLP hr0 hdir Kmax Omax turnLP wlenP 1 σ₀ ξIn dD).valsProgram.run dsc =
      shapeCodes readers d r dsc.2.2 := by
  have hcoreP : ∀ f g q' v', EvenProg.SubAt c 0 0 (.comp f g) q' v' →
      (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (E0, EvenProg.rootAt q' (.comp f g)) =
        isIslandC (.comp f g) := by
    intro f g q' v' hs
    rw [EvenProg.islELP_run, EvenProg.envLP_run]
    dsimp only
    rw [EvenProg.sliceAt_root code₀ (eraseDecorated P₀) [] c hs, hisl]
  have hsegC : ∀ cl' U' q' v', EvenProg.SubAt c 0 0 (.comp cl' U') q' v' → isIslandC (.comp cl' U') = true →
      SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d)
        (EvenProg.envOffProgram Tb LB Gl R₀ H d)
        (routeIslOccP Tb LB Gl R₀ H d (EvenProg.leafTestTokProgram code₀ locLP stripLP leafLP) carriesC)
        (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC (isLeafC leafL) E0
        U' (q' + cl'.tokens.length) (v' + nVars cl') := fun cl' U' q' v' hs _ =>
    routeSegTokens (rfl : E0 = E0) (EvenProg.leafTestTokProgram code₀ locLP stripLP leafLP) (isLeafC leafL)
      (EvenProg.leafTestTokProgram_tokens code₀ locLP stripLP leafLP hlocL hstripL hleafL) carriesC (EvenProg.SubAt.compR hs)
  refine ⟨?_, fun dsc => ?_⟩
  · simp only [routeCoreLabelsM]
    rw [coreKLabels_readP_run, routeWalkEnvProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ x c
      P₀ b₀ henv₀]
    exact readDescsProgram_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC (isLeafC leafL) _ c (routeTok_len (rfl : E0 = E0))
      (routeSegTokens (rfl : E0 = E0) islandTokProgram isIslandC hisl carriesC EvenProg.SubAt.refl) hcoreP hsegC
  · simp [routeCoreLabelsM, coreKLabels]

end PlacesA

section Places

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (PT : DecoProgram) {N : ℕ} (DZ : (Fin N → Fin d) → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))
  (sliceLP : Program (WEnvL Tb Gl R₀ H d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
local notation "EL" => (WEnvL Tb Gl R₀ H d)
without_info_trees
local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)
without_info_trees
local notation "ILF" => (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
without_info_trees
local notation "IXF" => (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run
  (((c, P₀), List.ofFn z), bZ z)

/-- `routeCoreLabelsM` at the typed move `moveATokSP`. -/
def routeCoreLabels (Pt : ProbeTables M hsize Λ val) (locLP stripLP leafLP : Program ℕ Bool NB BB) (K0 K1 Cw ew : ℕ)
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ)
    (unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a))
    (tokP : Program (List (Tok RT × (H × H))) (List (Tok RT)) (aToksBits RT H) (EvenProg.termBits RT))
    (inLP : Program (VisitIn RT (EL × ℕ) (List (Tok RT × (H × H))) H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
      (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) H) (lettersBits readers))
    {r : ℕ} (hr0 : 0 < r) (hdir : coreDirN Pt + 1 ≤ r) (Kmax Omax : ℕ)
    (turnLP : Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
    (wlenP : Program (EL × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB BB)) NB)
    (ρ₀ σ₀ : H) (ξIn : CoreShape Kmax Omax) (dD : ℕ × ℕ × Fin M.blocks) :
    DescLabels eI d r (fun _ => N) (readDescBits (finTypeBits (CoreShape Kmax Omax))) (dirDescBits M.blocks) :=
  routeCoreLabelsM Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
    envInP X
    letterP letter_run code code₀ (moveATokSP T readers hreaders un hun act) sliceLP Pt locLP stripLP leafLP K0 K1 Cw ew
    locHPL leafHPL stripVPL hr KT unL tokP inLP hr0 hdir Kmax Omax turnLP wlenP ρ₀ σ₀ ξIn dD

without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => (EvenProg.routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d))

without_info_trees
set_option hygiene false in
local notation "WkR" => (routeCoreWalk R₀ d T readers hreaders un hun act PT DZ hunlo hS hconsZ X code P₀ HoutL)

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => (EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KTk KW uW)

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => (EvenProg.leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons
  prowL KLF NV NW KTk KO KW uW expK coordsK)

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT (DZ z)) Pt X (OZ z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT (DZ z)) Pt X (OZ z) wt Cons
  (ALZ z) prowL KTk

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin R₀.letters, Fin (readers a))

without_info_trees
set_option hygiene false in
local notation "EvR" => (routeCoreEval R₀ d T readers hreaders Pt WkR closeL localL stripL LHK SHZ PHK)

without_info_trees
set_option hygiene false in
local notation "E0" => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), []), b₀)

without_info_trees
set_option hygiene false in
local notation "WS" => (withStrips (routeCoreLabels Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ sliceLP Pt locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr KT UNL (termToksProgram RT H) inLP hr0 hdir Kmax Omax
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead)

without_info_trees
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => (tokOfBlock carriesC (isLeafC leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0)

without_info_trees
set_option hygiene false in
local notation "OUT" => fun z => outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
  (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z)

end Places

/-! ## The places of the readings at the relifting algebra -/

section PlacesR

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) {N : ℕ}
  (D₀Z : (Fin N → Fin d) → DecoReading R₀) (hcountR : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
  (vZ : (Fin N → Fin d) → ℕ → RT.Perms) (κ : ℕ → H) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (sliceLP : Program (WEnvL Tb Gl R₀ H d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
local notation "EL" => (WEnvL Tb Gl R₀ H d)
without_info_trees
set_option hygiene false in
local notation "PT" => (typedDecoProgram T X.letterOf tl P₀)
without_info_trees
open scoped Notation.DZ
without_info_trees
set_option hygiene false in
local notation "ARZ" => fun z => liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀Z z) un hcountR (vZ z) κ hun hunlo hlo hdual
  hmate hS
without_info_trees
set_option hygiene false in
local notation "HCZ" z => (refCons_typed T un X.letterOf tl P₀ (DZ z) hmate hdual hlo hunlo)
without_info_trees
local notation "ILF" => (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
without_info_trees
local notation "IXF" => (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run
  (((c, P₀), List.ofFn z), bZ z)

without_info_trees
set_option hygiene false in
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => (EvenProg.routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d))

without_info_trees
set_option hygiene false in
local notation "WkR" => (routeCoreWalkR R₀ d T readers hreaders un hun act X tl loT hτ P₀ D₀Z hcountR vZ κ hunlo hlo
  hdual hmate hS
  code HoutL)

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => (EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KTk KW uW)

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => (EvenProg.leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons
  prowL KLF NV NW KTk KO KW uW expK coordsK)

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT (DZ z)) Pt X (OZ z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT (DZ z)) Pt X (OZ z) wt Cons
  (ARZ z) prowL KTk

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin R₀.letters, Fin (readers a))

without_info_trees
set_option hygiene false in
local notation "EvR" => (routeCoreEval R₀ d T readers hreaders Pt WkR closeL localL stripL LHK SHZ PHK)

without_info_trees
set_option hygiene false in
local notation "E0" => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), []), b₀)

without_info_trees
set_option hygiene false in
local notation "WS" => (withStrips (routeCoreLabelsM Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ (moveRtProgram T readers hreaders un hun act)
    sliceLP Pt locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr KT UNL (termToksProgram RT H) inLP hr0 hdir Kmax Omax
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead)

without_info_trees
set_option hygiene false in
/-- The labels of the readings with the oracle values read up to `KTk + 1` slots. -/
local notation "WSK" => (withStrips (routeCoreLabelsM Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ (moveRtProgram T readers hreaders un hun act)
    sliceLP Pt locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr KTk UNL (termToksProgram RT H) inLP hr0 hdir Kmax Omax
  (routeTurnLU Tb LB Gl R₀ H d KW uW KLF KLE coordsK) (routeWordLenProgram Tb LB Gl R₀ d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead)

without_info_trees
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => (tokOfBlock carriesC (isLeafC leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0)

without_info_trees
set_option hygiene false in
local notation "OUT" => fun z => outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
  (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ARZ z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z)

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The island inputs of a visited island core at the route, at the relifting algebra** (`routeCoreIslandInputs_alg`
at `liftSelReliftTD` and its move `moveRtProgram`, over the typed program and the typed readings of the tuples). -/
theorem route_core_island_inputs_r (locLP stripLP : Program ℕ Bool NB BB) (K1 Cw ew : ℕ) (KT Omax : ℕ)
    (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    {D : (Fin N → Fin d) → Prop} (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ARZ z).Sel → (ARZ z).Sel)
    (isIslandC : CExpr R₀.signature → Bool)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀
        (moveRtProgram T readers hreaders un hun act) PT DZ (ARZ) (fun _ σ => σ.1) Cw ew x (List.ofFn z) c P₀ (bZ z)
      z HoutL isIslandC)
    (v₀ : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (ARZ z).Sel) d) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0) (hρ₀ : v₀.ρ = 1) (hy₀ : ∀ z, v₀.y z = List.ofFn z) (hσ₀ : ∀ z, v₀.σ z = (ARZ z).lit [])
    {vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (ARZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ARZ) HoutL carriesC isIslandC v₀ vR q) {cl U : CExpr R₀.signature}
    (hn : vR.node = .comp cl U) (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    {closeL localL stripL : ℕ → Bool}
    (valsZ : (Fin N → Fin d) → List RT.Perms)
    (KsZ : (Fin N → Fin d) → ℕ) (OZ : (z : Fin N → Fin d) → ℕ → (decoAlg PT (DZ z)).Sel)
    (hB : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (bZ z))
    (hturns : ∀ z, D z → ∀ off, EvenProg.otAt (bZ z).2.2.1 off = DecoSel.tokens (OZ z off))
    (hO : ∀ z off, NoDupRef (OZ z off))
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size (EZ z) + K1) + 6) :
    ∃ (vJ : ℕ) (vbZ : (Fin N → Fin d) → ℕ) (stZ : (Fin N → Fin d) → LiftSt H RT.Perms)
      (σZ : (z : Fin N → Fin d) → (ARZ z).Sel),
      EvenProg.SubAt c 0 0 (.comp cl U) q vJ ∧ EvenProg.rootAt q (.comp cl U) < c.tokens.length ∧ ∀ z, D z →
        (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀ (moveRtProgram T readers hreaders un hun act) sliceLP Cw ew).run
            ((x, List.ofFn z), EvenProg.rootAt q (.comp cl U)) =
          ((EZ z), ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (EZ z).2.1.2 ((σZ z).1)),
            encTyped T un (EZ z).2.1.2 ((OUT z).1))) ∧
        (routeSitesLP Tb LB Gl R₀ d T un act code₀ locLP stripLP K1).run ((EZ z), ((10, EvenProg.rootAt q (.comp cl U),
            vbZ z, vR.off, stZ z, encTyped T un (EZ z).2.1.2 ((σZ z).1)), encTyped T un (EZ z).2.1.2 ((OUT z).1))) =
          List.replicate q none ++
            (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (EvenProg.liftCompR 0) (ARZ z).take (ARZ z).drop
              (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) (.comp cl U) q vJ vR.off
              ((vR.ρ, 1, 1) : LiftSt H RT.Perms) (OUT z)).map
              (Option.map (EvenProg.frEnc fun σ : (ARZ z).Sel => encTyped T un (EZ z).2.1.2 (σ.1))) ∧
        (∀ σ : (ARZ z).Sel, ∃ s : SelWord RT, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1
          ((termToksProgram RT H).run (encTyped T un (EZ z).2.1.2 (σ.1))) (List.range (Omax + 1)) = s.take (Omax + 1) ∧
            s.map (UNL) = (ARZ z).den σ) ∧
        (∀ o, EvenProg.denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1 (EvenProg.otAt (bZ z).2.2.1 o) (List.range (KT + 1)) =
          ((decoAlg PT (DZ z)).den (OZ z o)).take (KT + 1)) ∧
        (ARZ z).move (stZ z).2.1 (permLift (EvenProg.inPC T X (eraseDecorated P₀) (.comp cl U)) (stZ z).1) (σZ z) =
          vR.σ z := by
  exact routeCoreIslandInputs_alg (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R₀) (H := H) (d := d) (T := T)
    (readers := readers) (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI)
    (envInP := envInP) (X := X) (letterP := letterP) (letter_run := letter_run) (code := code) (code₀ := code₀)
    (sliceLP := sliceLP) (locLP := locLP) (stripLP := stripLP) (K1 := K1) (Cw := Cw) (ew := ew) (KT := KT)
    (Omax := Omax) (x := x) (c := c) (P₀ := P₀) (D := D) (bZ := bZ) (HoutL := HoutL) (isIslandC := isIslandC)
    (frames := frames) (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀) (vR := vR)
    (q := q) (hv := hv) (cl := cl) (U := U) (hn := hn) (hI := hI) (hslice := hslice) (closeL := closeL)
    (localL := localL) (stripL := stripL) (valsZ := valsZ) (KsZ := KsZ) (OZ := OZ) (hB := hB) (hturns := hturns)
    (hO := hO) (hc := hc) (hlocL := hlocL) (hstripL := hstripL) (hKn := hKn) (tl := tl) (hmate := hmate)
    (hdual := hdual) (mvProgram := moveRtProgram T readers hreaders un hun act) («PT» := typedDecoProgram T X.letterOf tl P₀)
    («DZ» := fun z => tdReading (D₀Z z) loT un hcountR (vZ z) P₀ act κ) (hunlo := hunlo) (hS := hS)
    (hconsZ := fun z => HCZ z) (A := ARZ) (tm := fun _ σ => σ.1) (hPT := rfl) (hlit := fun _ => rfl)
    (hdenA := fun _ _ => rfl) (hndA := fun _ σ => σ.2) (htmT := fun _ _ _ => rfl) (htmD := fun _ _ _ => rfl)

end PlacesR

end SymPlGH.Record.Direct
