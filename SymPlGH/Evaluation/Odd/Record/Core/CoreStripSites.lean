module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripReads

/-!
# The word subdivisions of the walks of the island cores, listed

Lemmas 14.36 and 14.37: for every visited core, the word subdivisions of its walk in the
order of their root tokens, each with its offset, the right lift of its site, a datum read at its root token and the
length of its word (`coreStripSites`, as programs `coreStripSitesProgram` and `stripSitesP`), listed as the readings of
the word subdivisions are (`coreStripDescs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (SubAt rootAt)

section Sites

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) (kindAt : ℕ → ℕ)

variable {G : Type} (offAt : ℕ → ℕ) (jbAt : ℕ → G) (mAt : ℕ → ℕ)

/-- **The word subdivisions of the walk of a core** `(p, U, a, ρ)`, in the order of their root tokens: the offset, the
right lift of the site, the datum `jbAt` and the length `mAt` at every visit with the kind code `2`. -/
def coreStripSites (x : ℕ × CExpr S × ℕ × H) : List (ℕ × H × G × ℕ) :=
  (coreVisitSites inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2).flatMap fun ts =>
    if kindAt ts.1 = 2 then [(offAt ts.1, ts.2.1, jbAt ts.1, mAt ts.1)] else []

/-- A word subdivision of the walk of a core is listed. -/
theorem visit_mem_coreStripSites (y : ℕ × CExpr S × ℕ × H) {ts : ℕ × H × H}
    (hts : ts ∈ coreVisitSites inProgram outP carries islC y.2.1 y.2.2.1 y.2.2.2) (hk : kindAt ts.1 = 2) :
    (offAt ts.1, ts.2.1, jbAt ts.1, mAt ts.1) ∈ coreStripSites inProgram outP carries islC kindAt offAt jbAt mAt y := by
  unfold coreStripSites
  exact List.mem_flatMap.mpr ⟨ts, hts, by simp [hk]⟩

/-- A listed word subdivision is a visit of the walk with the kind code `2`. -/
theorem mem_coreStripSites (y : ℕ × CExpr S × ℕ × H) {ent : ℕ × H × G × ℕ}
    (hd : ent ∈ coreStripSites inProgram outP carries islC kindAt offAt jbAt mAt y) :
    ∃ ts ∈ coreVisitSites inProgram outP carries islC y.2.1 y.2.2.1 y.2.2.2, kindAt ts.1 = 2 ∧
      ent = (offAt ts.1, ts.2.1, jbAt ts.1, mAt ts.1) := by
  unfold coreStripSites at hd
  obtain ⟨ts, hts, hd'⟩ := List.mem_flatMap.mp hd
  by_cases hk : kindAt ts.1 = 2
  · simp only [hk, ↓reduceIte, List.mem_singleton] at hd'
    exact ⟨ts, hts, hk, hd'⟩
  · simp [hk] at hd'

end Sites

section SitePrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

variable {G : Type} (eG : BitEncoding G)
  (offAtP mAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (jbP : Program (E × ℕ) G (prodBitEncoding eE NB) eG)

/-- The bits of a listed word subdivision. -/
abbrev stripSiteBits : BitEncoding (ℕ × H × G × ℕ) :=
  prodBitEncoding NB (prodBitEncoding (liftBits H) (prodBitEncoding eG NB))

/-- **The word subdivision at the token `a + i` of a core, as a program.** -/
def visitStripSiteProgram : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (List (ℕ × H × G × ℕ))
    (prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)) (listBitEncoding (stripSiteBits eG)) :=
  let I := prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)
  let iP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := projectFirst _ _
  let xeP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ((ℕ × ℕ × ℕ × H) × E) I (prodBitEncoding (coreDataBits H) eE) :=
    projectSecond _ _
  let aP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp xeP))
  let eP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) E I eE := (projectSecond _ _).comp xeP
  let tP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := EvenProg.addP aP iP
  let stP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (Option (H × H)) I (optionBitEncoding (liftPairBits H)) :=
    EvenProg.getDP iP ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).comp xeP) none
  let testP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) Bool I BB :=
    EvenProg.andBP ((optionIsSome (liftPairBits H)).comp stP) (EvenProg.isNatProgram (kindP.comp (eP.fanout tP)) 2)
  let ρP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) H I (liftBits H) :=
    (projectFirst _ _).comp ((optionGetD (liftPairBits H) (1, 1)).comp stP)
  ifProgram testP (EvenProg.singleProgram ((offAtP.comp (eP.fanout tP)).fanout (ρP.fanout ((jbP.comp (eP.fanout tP)).fanout
      (mAtP.comp (eP.fanout tP))))))
    (constant _ _ [])

/-- The strip site visit program computes the visit. -/
theorem visitStripSiteProgram_run (i : ℕ) (x : ℕ × ℕ × ℕ × H) (e : E) :
    (visitStripSiteProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (i, (x, e)) =
      let st := ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (x, e)).getD i none
      if (st.isSome && decide (kindP.run (e, x.2.1 + i) = 2)) = true then
        [(offAtP.run (e, x.2.1 + i), (st.getD (1, 1)).1, jbP.run (e, x.2.1 + i), mAtP.run (e, x.2.1 + i))]
      else [] := by
  simp only [visitStripSiteProgram, ifProgram_run, EvenProg.andBP_run, EvenProg.isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, optionIsSome_run, optionGetD_run, EvenProg.getDP_run, EvenProg.addP_run,
    constant_run, EvenProg.singleProgram_run]

/-- **The word subdivisions of the walk of a core, as a program.** -/
def coreStripSitesProgram : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (stripSiteBits eG)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram
    ((EvenProg.rangeOfProgram (optionBitEncoding (liftPairBits H))).comp
      (coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP))
    (visitStripSiteProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP)

/-- **The program of the word subdivisions of a core gives them** (`coreStripSites`). -/
theorem coreStripSitesProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (islC : CExpr S → Bool) (e : E) (p : ℕ) (U : CExpr S) (a w : ℕ) (ρ : H)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U a w)
    (hlen : a + U.tokens.length ≤ (toksP.run e).length) :
    (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run
        ((p, a, U.tokens.length, ρ), e) =
      coreStripSites inProgram outP carries islC (fun t => kindP.run (e, t)) (fun t => offAtP.run (e, t))
        (fun t => jbP.run (e, t)) (fun t => mAtP.run (e, t)) (p, U, a, ρ) := by
  have hs := coreSitesAtProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP inProgram outP carries islC e U a w p ρ Ht hlen
  simp only [coreStripSitesProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run, visitStripSiteProgram_run, hs, length_tokenSitesOf, coreStripSites, coreVisitSites]
  rw [flatMap_filterMap_eq]
  refine List.flatMap_congr fun i _ => ?_
  rcases (tokenSitesOf inProgram outP carries islC U ρ 1).getD i none with _ | ⟨ρt, st⟩
  · simp
  · simp

end SitePrograms

end SymPlGH.Evaluation.Odd.Record
