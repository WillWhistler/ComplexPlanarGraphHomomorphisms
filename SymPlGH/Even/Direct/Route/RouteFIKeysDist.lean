module

public import SymPlGH.Even.Direct.Route.RouteFISitesJ
public import SymPlGH.Even.Direct.Route.RouteFICoresSorted
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLookup

/-!
# The keys of the word tables at one positive offset are one key

For Lemma 14.36 (the supports and witnesses at every node) and Lemma 14.37 (the word offsets).

The pass of the sites gives one site per token (`length_tokenSites`), so the sites of the walk of a core `(p, a, m, ρ)`
are read at the tokens `a + i` with `i < m`, each at most once (`mem_coreStripSitesP_lt`, `coreStripSitesProgram_pairwise`).
A visited island core lies before the first token of the enlarged root of every later visited core: the tokens of
an island core below its root have no site, while the root token of a visited core has one
(`visitedCores_pairwise_disjoint`, `coreDataProgram_pairwise_disjoint`). When the offsets of the tokens of the kind `2` are
injective, two keys of the segment of the word tables at one positive offset are therefore one key
(`coreWtKeysProgram_stripSites_dist`; at the island cores of the walk `routeFIKeys_dist`, with
`fiCoresProgram_pairwise_disjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg (SubAt rootAt)

section Pass

variable {H : Type} [Group H] (tag start : ℕ → ℕ) (isl : ℕ → Bool) (inPt outPt : ℕ → H)

/-- Every step of the pass of the sites gives one site. -/
theorem length_foldr_sitesStep : ∀ (l : List ℕ) (st : List (H × H) × ℕ × List (Option (H × H))),
    (l.foldr (sitesStep tag start isl inPt outPt) st).2.2.length = l.length + st.2.2.length
  | [], _ => by simp
  | p :: l, st => by
      rw [List.foldr_cons]
      have ih := length_foldr_sitesStep l st
      generalize l.foldr (sitesStep tag start isl inPt outPt) st = st' at ih
      obtain ⟨K, b, out⟩ := st'
      dsimp only at ih
      unfold sitesStep
      rcases K with _ | ⟨⟨ρ, s⟩, K⟩ <;> dsimp only <;> split_ifs <;> (simp only [List.length_cons, ih]; omega)

/-- **The pass of the sites gives one site per token.** -/
theorem length_tokenSites (N : ℕ) (ρ σ : H) : (tokenSites tag start isl inPt outPt N ρ σ).length = N := by
  unfold tokenSites
  rw [length_foldr_sitesStep]
  simp

end Pass

section SitePrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

variable {G : Type} (eG : BitEncoding G)
  (offAtP mAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (jbP : Program (E × ℕ) G (prodBitEncoding eE NB) eG)

/-- The sites of the walk of a core `(p, a, m, ρ)` are at most `m`. -/
theorem length_coreSitesAtP_le (y : ℕ × ℕ × ℕ × H) (e : E) :
    ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (y, e)).length ≤ y.2.2.1 := by
  simp only [coreSitesAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rw [EvenProg.segSitesProgram_run, length_tokenSites, List.length_take]
  exact Nat.min_le_left _ _

/-- **A listed word subdivision of a core `(p, a, m, ρ)` is read at a token `a + i` with `i < m` of the kind
`2`**, at the offset of that token. -/
theorem mem_coreStripSitesP_lt {y : ℕ × ℕ × ℕ × H} {e : E} {s : ℕ × H × G × ℕ}
    (hs : s ∈ (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e)) :
    ∃ i < y.2.2.1, kindP.run (e, y.2.1 + i) = 2 ∧ s.1 = offAtP.run (e, y.2.1 + i) := by
  simp only [coreStripSitesProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run] at hs
  obtain ⟨i, hi, hs'⟩ := List.mem_flatMap.mp hs
  rw [List.mem_range] at hi
  have hlt := length_coreSitesAtP_le eE eA toksP tagP startP inPtP outPtP islCP y e
  rw [visitStripSiteProgram_run] at hs'
  dsimp only at hs'
  split_ifs at hs' with hc
  · rw [List.mem_singleton] at hs'
    subst hs'
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨i, by omega, hc.2, rfl⟩
  · simp at hs'

/-- **The sites of a core at one positive offset are one site** when the offsets of the tokens of the kind `2` of
the core are injective. -/
theorem coreStripSitesProgram_pairwise (y : ℕ × ℕ × ℕ × H) (e : E) (N : ℕ) (hN : ∀ i < y.2.2.1, y.2.1 + i < N)
    (hinj : ∀ t < N, kindP.run (e, t) = 2 → ∀ t' < N, kindP.run (e, t') = 2 → offAtP.run (e, t') = offAtP.run (e, t) →
      t' = t) :
    ((coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e)).Pairwise
      fun s s' => s.1 ≠ 0 → s.1 ≠ s'.1 := by
  have hlt := length_coreSitesAtP_le eE eA toksP tagP startP inPtP outPtP islCP y e
  simp only [coreStripSitesProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run]
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [visitStripSiteProgram_run]
    dsimp only
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := _))
    intro i i' hi hi' hii s hs s' hs' _ heq
    rw [List.mem_range] at hi hi'
    rw [visitStripSiteProgram_run] at hs hs'
    dsimp only at hs hs'
    split_ifs at hs with hc
    · split_ifs at hs' with hc'
      · rw [List.mem_singleton] at hs hs'
        subst hs hs'
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc hc'
        have := hinj _ (hN i (by omega)) hc.2 _ (hN i' (by omega)) hc'.2 heq.symm
        omega
      · simp at hs'
    · simp at hs

variable {Xc : Type} {eX : BitEncoding Xc}

/-- **Two keys of the segment of the word tables at one positive offset are one key** when the sites of every core
`(p, a, m, ρ)` are listed by `coreStripSitesProgram`, the tokens `a + i` (`i < m`) lie below `N` and below `p`, every core
lies before the first token of every later core, the offsets of the tokens of the kind `2` below `N` are injective,
and the closing key has the offset `0`. -/
theorem coreWtKeysProgram_stripSites_dist
    (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
    (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding (coreDataBits H) eE)
      (listBitEncoding (stripSiteBits eG)))
    (e : E)
    (hsites : ∀ y, sitesP.run (y, e) =
      (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e))
    (dummy : ℕ × H × G × ℕ) (hd : dummy.1 = 0) (N : ℕ)
    (hspan : ∀ y ∈ coresP.run e, ∀ i < y.2.2.1, y.2.1 + i < N ∧ y.2.1 + i < y.1)
    (hord : (coresP.run e).Pairwise fun y y' => y.1 ≤ y'.2.1)
    (hinj : ∀ t < N, kindP.run (e, t) = 2 → ∀ t' < N, kindP.run (e, t') = 2 → offAtP.run (e, t') = offAtP.run (e, t) →
      t' = t) :
    ∀ j (hj : j < ((coreWtKeysProgram coresP sitesP dummy).run e).length) k
      (hk : k < ((coreWtKeysProgram coresP sitesP dummy).run e).length),
      ((coreWtKeysProgram coresP sitesP dummy).run e)[j].1 = ((coreWtKeysProgram coresP sitesP dummy).run e)[k].1 →
        ((coreWtKeysProgram coresP sitesP dummy).run e)[k].1 ≠ 0 → j = k := by
  have hP : ((coreWtKeysProgram coresP sitesP dummy).run e).Pairwise fun s s' => s.1 ≠ 0 → s.1 ≠ s'.1 := by
    rw [coreWtKeysProgram_run, List.pairwise_flatMap]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [List.pairwise_append, hsites]
      refine ⟨coreStripSitesProgram_pairwise eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP y e N
        (fun i hi => (hspan y hy i hi).1) hinj, List.pairwise_singleton _ _, fun s _ s' hs' h => ?_⟩
      rw [List.mem_singleton.mp hs', hd]
      exact h
    · refine List.Pairwise.imp_of_mem ?_ hord
      intro y y' hy hy' hyy s hs s' hs' h0 heq
      rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs' with hs' | hs'
        · rw [hsites] at hs hs'
          obtain ⟨i, hi, hk, ho⟩ := mem_coreStripSitesP_lt eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP
            mAtP jbP hs
          obtain ⟨i', hi', hk', ho'⟩ := mem_coreStripSitesP_lt eE eA toksP tagP startP inPtP outPtP islCP kindP eG
            offAtP mAtP jbP hs'
          have h1 := hspan y hy i hi
          have h2 := hspan y' hy' i' hi'
          have := hinj _ h1.1 hk _ h2.1 hk' (ho'.symm.trans (heq.symm.trans ho))
          omega
        · rw [List.mem_singleton.mp hs', hd] at heq
          exact h0 heq
      · rw [List.mem_singleton.mp hs, hd] at h0
        exact h0 rfl
  intro j hj k hk he hk0
  rcases Nat.lt_trichotomy j k with h | h | h
  · exact absurd he (List.pairwise_iff_getElem.mp hP j k hj hk h (he ▸ hk0))
  · exact h
  · exact absurd he.symm (List.pairwise_iff_getElem.mp hP k j hk hj h hk0)

end SitePrograms

section Cores

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **A visited core lies before the enlarged root of every later visited core**: the tokens of an island core
below its root have no site, and the root token of a visited core has one. -/
theorem visitedCores_pairwise_disjoint (c : CExpr S) (ρ₀ σ₀ : H) :
    (visitedCores inProgram outP carries island c ρ₀ σ₀).Pairwise fun x y => x.1 < y.2.2.1 := by
  refine List.Pairwise.imp_of_mem ?_ (pairwise_visitedCores inProgram outP carries island c ρ₀ σ₀)
  intro x y hx hy hxy
  by_contra hn
  have h0 := visitedCores_inner_none inProgram outP carries island hy (Nat.le_of_not_lt hn) hxy
  obtain ⟨_, _, _, σ, -, -, -, -, hs⟩ := mem_visitedCores inProgram outP carries island hx
  rw [h0] at hs
  exact absurd hs (by simp)

end Cores

section CorePrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)

/-- **The tokens of the enlarged root of a listed core** `(p, a, m, ρ)` lie below `p` and below the tokens. -/
theorem coreDataProgram_span (e : E) :
    ∀ y ∈ (coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run e, ∀ i < y.2.2.1,
      y.2.1 + i < (toksP.run e).length ∧ y.2.1 + i < y.1 := by
  intro y hy i hi
  simp only [coreDataProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run] at hy
  obtain ⟨p, hp, hy⟩ := List.mem_flatMap.mp hy
  rw [List.mem_range] at hp
  rw [coreAtProgram_run] at hy
  split_ifs at hy
  · rw [List.mem_singleton] at hy
    subst hy
    dsimp only at hi ⊢
    omega
  · simp at hy

/-- **A listed core lies before the enlarged root of every later listed core**, when the data at the tokens are those
of the subterms and `coreP` is the island test at the root token of every composite. -/
theorem coreDataProgram_pairwise_disjoint {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (e : E) (c : CExpr S)
    (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g)) :
    ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run e).Pairwise fun y y' => y.1 ≤ y'.2.1 := by
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.pairwise_map]
  exact (visitedCores_pairwise_disjoint inProgram outP carries island c ρ₀ σ₀).imp fun h => Nat.le_of_lt h

end CorePrograms

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Keys

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {I : Type} (eI : BitEncoding I)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)

/-- **The tokens of the enlarged roots of the visited island cores** on the paired environment lie below their root
tokens and below the tokens of the walk. -/
theorem routeFICoresProgram_span (e : I × WEnvL Tb Gl R₀ H d) :
    ∀ y ∈ (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀).run e, ∀ i < y.2.2.1,
      y.2.1 + i < ((pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d)).run e).length ∧ y.2.1 + i < y.1 := by
  unfold routeFICoresProgram fiCoresProgram
  rw [Program.comp_run, projectSecond_run, pairOnProgram_run]
  apply coreDataProgram_span

/-- **A visited island core lies before the enlarged root of every later one** in the list of `fiCoresProgram`, when the
data at the tokens are those of the subterms and the island test is read at the root tokens of the composites. -/
theorem fiCoresProgram_pairwise_disjoint
    (offP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
    (inProgram outP : CExpr R₀.signature → H) (island : CExpr R₀.signature → Bool) (E0 : WEnvL Tb Gl R₀ H d)
    (c : CExpr R₀.signature) (hlen : ((EvenProg.elToks Tb LB Gl R₀ H d).run E0).length = c.tokens.length)
    (Ht : SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) offP
      (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
      (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) inProgram outP carriesC island E0 c 0 0)
    (hcore : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v →
      (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (E0, EvenProg.rootAt q (.comp f g)) = island (.comp f g)) :
    ((fiCoresProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run E0).Pairwise fun y y' => y.1 ≤ y'.2.1 := by
  unfold fiCoresProgram
  exact coreDataProgram_pairwise_disjoint _ _ _ _ _ offP _ _ _ _ ρ₀ σ₀ inProgram outP carriesC island E0 c hlen Ht hcore

variable (lenP : Program I ℕ eI NB) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)

/-- **The keys of the word tables of the visited island cores at one positive offset are one key** on the paired
environment, when the visited cores lie one before the enlarged root of the next and the offsets of the tokens of the
kind `2` are injective (Lemmas 14.36 and 14.37). -/
theorem routeFIKeys_dist (e : I × WEnvL Tb Gl R₀ H d)
    (hord : ((routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀).run e).Pairwise fun y y' => y.1 ≤ y'.2.1)
    (hinj : ∀ t < ((pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d)).run e).length,
      (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)).run (e, t) = 2 →
      ∀ t' < ((pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d)).run e).length,
      (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)).run (e, t') = 2 →
      (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)).run (e, t') = (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)).run (e, t) →
      t' = t) :
    ∀ j (hj : j < ((coreWtKeysProgram (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀)
        (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0)).run e).length)
      k (hk : k < ((coreWtKeysProgram (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀)
        (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0)).run e).length),
      ((coreWtKeysProgram (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀)
        (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0)).run e)[j].1 =
      ((coreWtKeysProgram (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀)
        (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0)).run e)[k].1 →
      ((coreWtKeysProgram (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀)
        (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0)).run e)[k].1 ≠
        0 → j = k :=
  coreWtKeysProgram_stripSites_dist (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) ctokenBits
    (pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d)) (pairAtProgram eI _ (EvenProg.tagELP Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.startELP Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
    (pairAtProgram eI _ (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))) (pairAtProgram eI _ islCP)
    (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)) (prodBitEncoding NB BB)
    (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)) (constant _ NB 0) (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP)
    (routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀)
    (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) e (fun _ => rfl) (0, 1, (0, false), 0)
    rfl _ (routeFICoresProgram_span Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀ e) hord hinj

end Keys

end SymPlGH.Record.Direct
