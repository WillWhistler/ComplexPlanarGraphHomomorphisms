module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLabelSegment

/-!
# The labels of the readings of the island cores

Lemma 14.36 (at an island coefficient, the fibres of the readings of the bounded legs and of
the directions), with the quotient lemma of Section 12; the second of the three segments of the
labels of the fold of the supports.

The readings of the island cores visited by the walk are listed by descriptors, in the order of the root tokens of the
cores: for every core its input letter and the codes of its closure, then the readings of the local composites and of
the leaves of the walk of the core, in the order of their root tokens, which is the order of the blocks of the nested
fold; the direction labels of the word subdivisions, at every column, are listed apart. A read descriptor names the root
token of its core, the token of its reading and its shape, which alone fixes the list of the codes of its values.

* `coreVisitSites`: the visits of the walk of a core, at their root tokens, with their sites;
* `coreReadDescs`, `coreDirDescs`: the descriptors of a core;
* `readDescsProgram`, `dirDescsProgram`, `readDescsProgram_run`, `dirDescsProgram_run`: the descriptors of the visited cores as programs;
* `coreKLabels`: **the labels of the descriptors** (`DescLabels`): the codes of the values of a read descriptor read
  off a table of its shape, its label dispatched by the kind of the shape to programs reading the readings at a point;
* `flatMap_drop_take`: the descriptors of the core `i` follow those of the earlier cores;
* `readDescs_keys_nodup`, `descPos`, `descPos_spec`, `readDescsP_pos`: the tokens of a read descriptor (the root token
  of its core and the token of its reading) fix its position among the read descriptors; `mem_readDescs`,
  `visit_mem_coreReadDescs`: the descriptors of the visits of a core are among them; `dirDescPos`, `dirDescPos_spec`,
  `mem_dirDescs`, `visit_mem_coreDirDescs`: the same for the direction descriptors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (SubAt rootAt tokens_length_pos tokens_length_comp)

/-! ## The descriptors of a core -/

section Descs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool)

/-- **The visits of the walk of a core**: the tokens of its enlarged root `U`, from its first token `a`, with a site in
the walk of the core from the site `(ρ, 1)`, with the site. -/
def coreVisitSites (U : CExpr S) (a : ℕ) (ρ : H) : List (ℕ × H × H) :=
  (List.range U.tokens.length).filterMap fun i =>
    ((tokenSitesOf inProgram outP carries islC U ρ 1).getD i none).map fun st => (a + i, st)

variable {Ξ : Type} (kindAt : ℕ → ℕ) (shapeAt : ℕ → H → Ξ) (ξIn : Ξ)

/-- **The read descriptors of a core** `(p, U, a, ρ)`: its input letter at its root token, the codes of its closure at
the root token of the closure (the token before `a`), then the local composites and the leaves of its walk (the kind
codes `1` and `0`) at their root tokens, each with its shape. -/
def coreReadDescs (x : ℕ × CExpr S × ℕ × H) : List (ℕ × ℕ × Ξ) :=
  (x.1, x.1, ξIn) :: (x.1, x.2.2.1 - 1, shapeAt (x.2.2.1 - 1) x.2.2.2) ::
    (coreVisitSites inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2).filterMap fun ts =>
      if (decide (kindAt ts.1 = 0) || decide (kindAt ts.1 = 1)) = true then some (x.1, ts.1, shapeAt ts.1 ts.2.1)
      else none

/-- **The direction descriptors of a core**: the word subdivisions of its walk (the kind code `2`) at their root
tokens, at every column. -/
def coreDirDescs (nb : ℕ) (x : ℕ × CExpr S × ℕ × H) : List (ℕ × ℕ × Fin nb) :=
  (coreVisitSites inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2).flatMap fun ts =>
    if kindAt ts.1 = 2 then (List.finRange nb).map fun col => (x.1, ts.1, col) else []

end Descs

/-- **A map of a list keeping one value at the entries that pass a test** is an optional map of the list. -/
theorem flatMap_cond_eq_filterMap {α β : Type} (T : α → Bool) (D : α → β) :
    ∀ l : List α, (l.flatMap fun a => if T a = true then [D a] else []) =
      l.filterMap fun a => if T a = true then some (D a) else none
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filterMap_cons, flatMap_cond_eq_filterMap T D l]
      cases T a <;> simp

/-- A concatenation over the values of an optional map of a list is a concatenation over the list. -/
theorem flatMap_filterMap_eq {α β γ : Type} (G : α → Option β) (K : β → List γ) :
    ∀ l : List α, (l.filterMap G).flatMap K = l.flatMap fun x => match G x with
      | some y => K y
      | none => []
  | [] => rfl
  | x :: l => by
      rw [List.filterMap_cons, List.flatMap_cons, ← flatMap_filterMap_eq G K l]
      cases G x <;> simp

/-- **A concatenation of lists is the lists placed one after the other.** -/
theorem flatMap_eq_placeAll {α β : Type} (f : α → List β) :
    ∀ (l : List α) (b : ℕ), l.flatMap f = placeAll (fun x _ => f x) (fun x => (f x).length) l b
  | [], _ => rfl
  | x :: l, b => by rw [List.flatMap_cons, placeAll, flatMap_eq_placeAll f l]

/-! ## The descriptors as programs -/

/-- The bits of a read descriptor: the root token of its core, the token of its reading and its shape. -/
abbrev readDescBits {Ξ : Type} (eΞ : BitEncoding Ξ) : BitEncoding (ℕ × ℕ × Ξ) :=
  prodBitEncoding NB (prodBitEncoding NB eΞ)

/-- The bits of a direction descriptor: the root token of its core, the token of its word subdivision and a column. -/
abbrev dirDescBits (nb : ℕ) : BitEncoding (ℕ × ℕ × Fin nb) :=
  prodBitEncoding NB (prodBitEncoding NB (finBitEncoding nb))

section DescPrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) {Ξ : Type} (eΞ : BitEncoding Ξ)
  (shapeP : Program (E × (ℕ × H)) Ξ (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) eΞ) (ξIn : Ξ) (nb : ℕ)

/-- **The sites of the walk of a core, as a program**: at the data `(p, a, m, ρ)` of the core, the pass of the sites
over the `m` tokens from `a`, from the site `(ρ, 1)`, with the block test of the walk of the core (`segSitesProgram`). -/
def coreSitesAtProgram : Program ((ℕ × ℕ × ℕ × H) × E) (List (Option (H × H))) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
  let I := prodBitEncoding (coreDataBits H) eE
  let xP : Program ((ℕ × ℕ × ℕ × H) × E) (ℕ × ℕ × ℕ × H) I (coreDataBits H) := projectFirst _ _
  let eP : Program ((ℕ × ℕ × ℕ × H) × E) E I eE := projectSecond _ _
  (EvenProg.segSitesProgram eE eA toksP tagP startP islCP inPtP outPtP).comp
    ((eP.fanout (((projectFirst _ _).comp ((projectSecond _ _).comp xP)).fanout
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))))).fanout
      (((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))).fanout
        (constant _ (liftBits H) 1)))

/-- **The program of the sites of a core gives the sites of the walk of the core** over its enlarged root, when the
data at the tokens of the enlarged root are those of its subterms for that walk. -/
theorem coreSitesAtProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (islC : CExpr S → Bool) (e : E) (U : CExpr S) (a w p : ℕ) (ρ : H)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U a w)
    (hlen : a + U.tokens.length ≤ (toksP.run e).length) :
    (coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run ((p, a, U.tokens.length, ρ), e) =
      tokenSitesOf inProgram outP carries islC U ρ 1 := by
  simp only [coreSitesAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rw [EvenProg.segSitesProgram_run]
  have hN : (((toksP.run e).drop a).take U.tokens.length).length = U.tokens.length := by
    rw [List.length_take, List.length_drop]
    omega
  rw [hN]
  have Hs := TokenFacts.shift Ht
  exact tokenSites_eq inProgram outP carries islC _ _ _ _ _ U Hs.tagC Hs.tagT Hs.tagL Hs.isl Hs.start Hs.inPt Hs.outPt ρ 1

/-- The read descriptor of the visit at the token `a + i` of a core: at a token with a site and the kind code `0` or
`1`, the root token of the core, the token and its shape at the right lift of the site; nothing otherwise. -/
def visitReadProgram : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (List (ℕ × ℕ × Ξ))
    (prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)) (listBitEncoding (readDescBits eΞ)) :=
  let I := prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)
  let iP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := projectFirst _ _
  let xeP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ((ℕ × ℕ × ℕ × H) × E) I (prodBitEncoding (coreDataBits H) eE) :=
    projectSecond _ _
  let pP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := (projectFirst _ _).comp ((projectFirst _ _).comp xeP)
  let aP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp xeP))
  let eP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) E I eE := (projectSecond _ _).comp xeP
  let tP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := EvenProg.addP aP iP
  let stP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (Option (H × H)) I (optionBitEncoding (liftPairBits H)) :=
    EvenProg.getDP iP ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).comp xeP) none
  let kP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := kindP.comp (eP.fanout tP)
  let testP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) Bool I BB :=
    EvenProg.andBP ((optionIsSome (liftPairBits H)).comp stP)
      (EvenProg.orBP (EvenProg.isNatProgram kP 0) (EvenProg.isNatProgram kP 1))
  let ρtP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) H I (liftBits H) :=
    (projectFirst _ _).comp ((optionGetD (liftPairBits H) (1, 1)).comp stP)
  ifProgram testP (EvenProg.singleProgram (pP.fanout (tP.fanout (shapeP.comp (eP.fanout (tP.fanout ρtP))))))
    (constant _ _ [])

/-- The visit program reads the readings. -/
theorem visitReadProgram_run (i : ℕ) (x : ℕ × ℕ × ℕ × H) (e : E) :
    (visitReadProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ shapeP).run (i, (x, e)) =
      let st := ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (x, e)).getD i none
      if (st.isSome && (decide (kindP.run (e, x.2.1 + i) = 0) || decide (kindP.run (e, x.2.1 + i) = 1))) = true then
        [(x.1, x.2.1 + i, shapeP.run (e, (x.2.1 + i, (st.getD (1, 1)).1)))]
      else [] := by
  simp only [visitReadProgram, ifProgram_run, EvenProg.andBP_run, EvenProg.orBP_run, EvenProg.isNatProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, optionIsSome_run, optionGetD_run, EvenProg.getDP_run,
    EvenProg.addP_run, constant_run, EvenProg.singleProgram_run]

/-- **The read descriptors of a core, as a program**: its input letter, the codes of its closure, and the read
descriptors of the visits of its walk at the tokens of its enlarged root. -/
def coreReadDescsProgram : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × ℕ × Ξ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (readDescBits eΞ)) :=
  let I := prodBitEncoding (coreDataBits H) eE
  let xP : Program ((ℕ × ℕ × ℕ × H) × E) (ℕ × ℕ × ℕ × H) I (coreDataBits H) := projectFirst _ _
  let eP : Program ((ℕ × ℕ × ℕ × H) × E) E I eE := projectSecond _ _
  let pP : Program ((ℕ × ℕ × ℕ × H) × E) ℕ I NB := (projectFirst _ _).comp xP
  let aP : Program ((ℕ × ℕ × ℕ × H) × E) ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp xP)
  let ρP : Program ((ℕ × ℕ × ℕ × H) × E) H I (liftBits H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))
  let clP : Program ((ℕ × ℕ × ℕ × H) × E) ℕ I NB := EvenProg.subP aP (constant _ NB 1)
  EvenProg.consP (pP.fanout (pP.fanout (constant _ eΞ ξIn)))
    (EvenProg.consP (pP.fanout (clP.fanout (shapeP.comp (eP.fanout (clP.fanout ρP)))))
      (SymPlGH.Record.Direct.CoreProg.flatMapWithProgram
        ((EvenProg.rangeOfProgram (optionBitEncoding (liftPairBits H))).comp
          (coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP))
        (visitReadProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ shapeP)))

/-- **The program of the read descriptors of a core gives its read descriptors** (`coreReadDescs`), the kinds and the
shapes read by their programs, when the data at the tokens of its enlarged root are those of its subterms for the walk
of the core. -/
theorem coreReadDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (islC : CExpr S → Bool) (e : E) (p : ℕ) (U : CExpr S) (a w : ℕ) (ρ : H)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U a w)
    (hlen : a + U.tokens.length ≤ (toksP.run e).length) :
    (coreReadDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ shapeP ξIn).run
        ((p, a, U.tokens.length, ρ), e) =
      coreReadDescs inProgram outP carries islC (fun t => kindP.run (e, t)) (fun t ρ' => shapeP.run (e, (t, ρ'))) ξIn
        (p, U, a, ρ) := by
  have hs := coreSitesAtProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP inProgram outP carries islC e U a w p ρ Ht hlen
  simp only [coreReadDescsProgram, EvenProg.consP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, EvenProg.subP_run, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run,
    EvenProg.rangeOfProgram_run, visitReadProgram_run, hs, length_tokenSitesOf, coreReadDescs, coreVisitSites]
  congr 2
  rw [flatMap_cond_eq_filterMap, List.filterMap_filterMap]
  refine List.filterMap_congr rfl fun i _ => ?_
  rcases (tokenSitesOf inProgram outP carries islC U ρ 1).getD i none with _ | ⟨ρt, st⟩
  · simp
  · simp only [Option.isSome_some, Bool.true_and, Option.map_some, Option.bind_some, Option.getD_some]

/-- The direction descriptors of the visit at the token `a + i` of a core: at a token with a site and the kind code
`2`, the root token of the core and the token at every column; nothing otherwise. -/
def visitDirProgram : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (List (ℕ × ℕ × Fin nb))
    (prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)) (listBitEncoding (dirDescBits nb)) :=
  let I := prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)
  let iP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := projectFirst _ _
  let xeP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ((ℕ × ℕ × ℕ × H) × E) I (prodBitEncoding (coreDataBits H) eE) :=
    projectSecond _ _
  let pP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := (projectFirst _ _).comp ((projectFirst _ _).comp xeP)
  let aP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp xeP))
  let eP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) E I eE := (projectSecond _ _).comp xeP
  let tP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := EvenProg.addP aP iP
  let stP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (Option (H × H)) I (optionBitEncoding (liftPairBits H)) :=
    EvenProg.getDP iP ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).comp xeP) none
  let testP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) Bool I BB :=
    EvenProg.andBP ((optionIsSome (liftPairBits H)).comp stP) (EvenProg.isNatProgram (kindP.comp (eP.fanout tP)) 2)
  let colsP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (List (ℕ × ℕ × Fin nb)) I (listBitEncoding (dirDescBits nb)) :=
    SymPlGH.Record.Direct.CoreProg.mapWithProgram (constant I (listBitEncoding (finBitEncoding nb)) (List.finRange nb))
      (((pP.comp (projectSecond _ _)).fanout ((tP.comp (projectSecond _ _)).fanout (projectFirst _ _))))
  ifProgram testP colsP (constant _ _ [])

/-- The visit program reads the directions. -/
theorem visitDirProgram_run (i : ℕ) (x : ℕ × ℕ × ℕ × H) (e : E) :
    (visitDirProgram eE eA toksP tagP startP inPtP outPtP islCP kindP nb).run (i, (x, e)) =
      if ((((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (x, e)).getD i none).isSome &&
          decide (kindP.run (e, x.2.1 + i) = 2)) = true then
        (List.finRange nb).map fun col => (x.1, x.2.1 + i, col)
      else [] := by
  simp only [visitDirProgram, ifProgram_run, EvenProg.andBP_run, EvenProg.isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, optionIsSome_run, EvenProg.getDP_run, EvenProg.addP_run, constant_run,
    SymPlGH.Record.Direct.CoreProg.mapWithProgram_run]

/-- **The direction descriptors of a core, as a program.** -/
def coreDirDescsProgram : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × ℕ × Fin nb)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (dirDescBits nb)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram
    ((EvenProg.rangeOfProgram (optionBitEncoding (liftPairBits H))).comp
      (coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP))
    (visitDirProgram eE eA toksP tagP startP inPtP outPtP islCP kindP nb)

/-- **The program of the direction descriptors of a core gives its direction descriptors** (`coreDirDescs`). -/
theorem coreDirDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (islC : CExpr S → Bool) (e : E) (p : ℕ) (U : CExpr S) (a w : ℕ) (ρ : H)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U a w)
    (hlen : a + U.tokens.length ≤ (toksP.run e).length) :
    (coreDirDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP nb).run ((p, a, U.tokens.length, ρ), e) =
      coreDirDescs inProgram outP carries islC (fun t => kindP.run (e, t)) nb (p, U, a, ρ) := by
  have hs := coreSitesAtProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP inProgram outP carries islC e U a w p ρ Ht hlen
  simp only [coreDirDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run, visitDirProgram_run, hs, length_tokenSitesOf, coreDirDescs, coreVisitSites]
  rw [flatMap_filterMap_eq]
  refine List.flatMap_congr fun i _ => ?_
  rcases (tokenSitesOf inProgram outP carries islC U ρ 1).getD i none with _ | ⟨ρt, st⟩
  · simp
  · simp

/-- **The read descriptors of the visited cores, as a program**: those of every core, in the order of the root tokens
of the cores. -/
def readDescsProgram : Program E (List (ℕ × ℕ × Ξ)) eE (listBitEncoding (readDescBits eΞ)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram (coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀)
    (coreReadDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ shapeP ξIn)

/-- **The direction descriptors of the visited cores, as a program.** -/
def dirDescsProgram : Program E (List (ℕ × ℕ × Fin nb)) eE (listBitEncoding (dirDescBits nb)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram (coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀)
    (coreDirDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP nb)

/-- **The program of the read descriptors gives the read descriptors of the visited cores** (`coreReadDescs` over
`visitedCores`), when the data at the tokens are those of the subterms, `coreP` is the island test at the composites,
and the data at the tokens of the enlarged root of every island core are those of its subterms for the walk of the
core. -/
theorem readDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island islC : CExpr S → Bool) (e : E) (c : CExpr S) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U (q + cl.tokens.length) (v + nVars cl)) :
    (readDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP eΞ shapeP ξIn).run e =
      (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
        (coreReadDescs inProgram outP carries islC (fun t => kindP.run (e, t)) (fun t ρ' => shapeP.run (e, (t, ρ')))
          ξIn) := by
  simp only [readDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island hx
  have hT := htok cl x.2.1 q v hsub hisl
  rw [← ha] at hT
  exact coreReadDescsProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP kindP eΞ shapeP ξIn inProgram outP carries islC
    e x.1 x.2.1 x.2.2.1 _ x.2.2.2 hT (by rw [hlen]; exact subAt_tokens_le hU)

/-- **The program of the direction descriptors gives the direction descriptors of the visited cores.** -/
theorem dirDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island islC : CExpr S → Bool) (e : E) (c : CExpr S) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U (q + cl.tokens.length) (v + nVars cl)) :
    (dirDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP nb).run e =
      (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
        (coreDirDescs inProgram outP carries islC (fun t => kindP.run (e, t)) nb) := by
  simp only [dirDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island hx
  have hT := htok cl x.2.1 q v hsub hisl
  rw [← ha] at hT
  exact coreDirDescsProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP kindP nb inProgram outP carries islC e x.1 x.2.1
    x.2.2.1 _ x.2.2.2 hT (by rw [hlen]; exact subAt_tokens_le hU)

end DescPrograms

/-! ## The labels of the descriptors -/

section KLabels

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) {Ξ : Type} [Fintype Ξ] (eΞ : BitEncoding Ξ)
  (shapeP : Program (E × (ℕ × H)) Ξ (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) eΞ) (ξIn : Ξ) (nb : ℕ)
  {Context : Type} (bits : BitEncoding Context) (q r : ℕ) (arity : Context → ℕ) (envProgram : Program Context E bits eE)
  (vals : Ξ → List (Fin r)) (kindOf : Ξ → Fin 4)
  (kq : Fin 4 → Program ((Context × (ℕ × ℕ × Ξ)) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits (readDescBits eΞ)) (listBitEncoding (finBitEncoding q))) (finBitEncoding r))
  (klab : Fin 4 → (x : Context) → ℕ × ℕ × Ξ → (Fin (arity x) → Fin q) → Fin r)
  (kread : ∀ k x d (a : Fin (arity x) → Fin q), (kq k).run ((x, d), List.ofFn a) = klab k x d a)
  (dirQ : Program ((Context × (ℕ × ℕ × Fin nb)) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits (dirDescBits nb)) (listBitEncoding (finBitEncoding q))) (finBitEncoding r))
  (dirLab : (x : Context) → ℕ × ℕ × Fin nb → (Fin (arity x) → Fin q) → Fin r)
  (dirRead : ∀ x t (a : Fin (arity x) → Fin q), dirQ.run ((x, t), List.ofFn a) = dirLab x t a)
  (dD : ℕ × ℕ × Fin nb)

omit [Group H] in
/-- **The query of a read descriptor**: the program of the kind of its shape (`kindOf`: the input letter `0`, the
codes of the closure `1`, a local composite `2`, a leaf `3`). -/
def readQueryProgram : Program ((Context × (ℕ × ℕ × Ξ)) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits (readDescBits eΞ)) (listBitEncoding (finBitEncoding q)))
    (finBitEncoding r) :=
  let I := prodBitEncoding (prodBitEncoding bits (readDescBits eΞ)) (listBitEncoding (finBitEncoding q))
  let shP : Program ((Context × (ℕ × ℕ × Ξ)) × List (Fin q)) Ξ I eΞ :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
  let isK : Fin 4 → Program ((Context × (ℕ × ℕ × Ξ)) × List (Fin q)) Bool I BB := fun k =>
    (ofFiniteDomain eΞ BB fun ξ => decide (kindOf ξ = k)).comp shP
  ifProgram (isK 0) (kq 0) (ifProgram (isK 1) (kq 1) (ifProgram (isK 2) (kq 2) (kq 3)))

omit [Group H] in
include kread in
/-- **The query of a read descriptor reads the label of the program of its kind.** -/
theorem readQueryProgram_run (x : Context) (d : ℕ × ℕ × Ξ) (a : Fin (arity x) → Fin q) :
    (readQueryProgram eΞ bits q r kindOf kq).run ((x, d), List.ofFn a) = klab (kindOf d.2.2) x d a := by
  simp only [readQueryProgram, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run]
  have hk : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk (kindOf d.2.2) with h | h | h | h <;> simp [h, kread]

/-- **The labels of the readings of the island cores** (Section 12), as labels given by descriptors:
the read descriptors and the direction descriptors of the visited cores of the context, the codes of the values of a
read descriptor read off the table `vals` of its shape, its label that of the program of the kind of its shape, and the
direction labels with their program. -/
def coreKLabels : DescLabels bits q r arity (readDescBits eΞ) (dirDescBits nb) where
  readP := (readDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP eΞ shapeP ξIn).comp envProgram
  dirP := (dirDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP nb).comp envProgram
  valsProgram := (ofFiniteDomain eΞ (listBitEncoding (finBitEncoding r)) vals).comp
    ((projectSecond _ _).comp (projectSecond _ _))
  labR x d := klab (kindOf d.2.2) x d
  labD := dirLab
  queryR := readQueryProgram eΞ bits q r kindOf kq
  queryD := dirQ
  readR := readQueryProgram_run eΞ bits q r arity kindOf kq klab kread
  readD := dirRead
  dR := (0, 0, ξIn)
  dD := dD

/-- The read descriptors of the labels at a context are those of the environment of the context. -/
theorem coreKLabels_readP_run (x : Context) :
    (coreKLabels eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP eΞ shapeP ξIn nb bits q r arity
      envProgram vals kindOf kq klab kread dirQ dirLab dirRead dD).readP.run x =
      (readDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP eΞ shapeP ξIn).run
        (envProgram.run x) := by
  simp [coreKLabels]

/-- The direction descriptors of the labels at a context are those of the environment of the context. -/
theorem coreKLabels_dirP_run (x : Context) :
    (coreKLabels eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP eΞ shapeP ξIn nb bits q r arity
      envProgram vals kindOf kq klab kread dirQ dirLab dirRead dD).dirP.run x =
      (dirDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP nb).run (envProgram.run x) := by
  simp [coreKLabels]

end KLabels

/-! ## The places of the descriptors -/

/-- **The descriptors of the entry `i` of a concatenation** follow those of the earlier entries. -/
theorem flatMap_drop_take {α β : Type} (f : α → List β) (l : List α) (i : ℕ) (hi : i < l.length) :
    ((l.flatMap f).drop ((l.take i).map fun x => (f x).length).sum).take (f l[i]).length = f l[i] := by
  rw [flatMap_eq_placeAll f l 0]
  exact placeAll_drop_take (seg := fun x _ => f x) (len := fun x => (f x).length) (fun _ _ => rfl) l 0 i hi

/-- **The position of a descriptor** by the root token of its core and the token of its reading: the first position
with these tokens. -/
def descPos {Ξ : Type} (l : List (ℕ × ℕ × Ξ)) (tc t : ℕ) : ℕ := l.findIdx fun d => decide (d.1 = tc ∧ d.2.1 = t)

/-- **At the position of its tokens lies the descriptor**, when the tokens of the descriptors are distinct. -/
theorem descPos_spec {Ξ : Type} {l : List (ℕ × ℕ × Ξ)} (hnd : (l.map fun d => (d.1, d.2.1)).Nodup)
    {d : ℕ × ℕ × Ξ} (hd : d ∈ l) : ∃ h : descPos l d.1 d.2.1 < l.length, l[descPos l d.1 d.2.1] = d := by
  have hex : ∃ x ∈ l, decide (x.1 = d.1 ∧ x.2.1 = d.2.1) = true := ⟨d, hd, by simp⟩
  have hlt : descPos l d.1 d.2.1 < l.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have hp : decide ((l[descPos l d.1 d.2.1]).1 = d.1 ∧ (l[descPos l d.1 d.2.1]).2.1 = d.2.1) = true :=
    List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at hp
  obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd
  have hkey : (l.map fun d => (d.1, d.2.1))[descPos l d.1 d.2.1]'(by simpa using hlt) =
      (l.map fun d => (d.1, d.2.1))[k]'(by simpa using hk) := by
    simp only [List.getElem_map, hkd]
    exact Prod.ext hp.1 hp.2
  have e := (List.Nodup.getElem_inj_iff hnd).mp hkey
  simp only [e, hkd]

section DescKeys

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island islC : CExpr S → Bool) {Ξ : Type} (kindAt : ℕ → ℕ) (shapeAt : ℕ → H → Ξ)
  (ξIn : Ξ)

/-- The visits of the walk of a core lie at the tokens of its enlarged root, in increasing order. -/
theorem coreVisitSites_props (U : CExpr S) (a : ℕ) (ρ : H) :
    (∀ ts ∈ coreVisitSites inProgram outP carries islC U a ρ, a ≤ ts.1 ∧ ts.1 < a + U.tokens.length) ∧
      (coreVisitSites inProgram outP carries islC U a ρ).Pairwise fun x y => x.1 < y.1 := by
  refine ⟨fun ts hts => ?_, ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hts
    rw [List.mem_range] at hi
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨by simp, by simp; omega⟩
  · unfold coreVisitSites
    rw [List.pairwise_filterMap]
    refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := U.tokens.length))
    intro i j hij y hy y' hy'
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨st', -, rfl⟩ := Option.map_eq_some_iff.mp hy'
    simp only
    omega

/-- **The tokens of the read descriptors of the visited cores are distinct**: those of different cores by the root
tokens of the cores, those of one core by the tokens of its readings (the root token of the core, the token before the
enlarged root, and the visits inside the enlarged root). -/
theorem readDescs_keys_nodup (c : CExpr S) (ρ₀ σ₀ : H) :
    (((visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
        (coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn)).map fun d => (d.1, d.2.1)).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨cl, q, v, σ, hsub, -, hp, ha, -⟩ := mem_visitedCores inProgram outP carries island hx
    have hcl := tokens_length_pos cl
    have hp' : x.1 = x.2.2.1 + x.2.1.tokens.length := by
      rw [hp, ha]
      simp only [rootAt, tokens_length_comp]
      omega
    obtain ⟨hin, hpw⟩ := coreVisitSites_props inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2
    set V := coreVisitSites inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2 with hV
    set K : ℕ × H × H → Option (ℕ × ℕ × Ξ) := fun ts =>
      if (decide (kindAt ts.1 = 0) || decide (kindAt ts.1 = 1)) = true then some (x.1, ts.1, shapeAt ts.1 ts.2.1)
      else none with hK
    have hKin : ∀ d ∈ V.filterMap K, d.1 = x.1 ∧ x.2.2.1 ≤ d.2.1 ∧ d.2.1 < x.1 := by
      intro d hd
      obtain ⟨ts, hts, he⟩ := List.mem_filterMap.mp hd
      simp only [hK] at he
      split_ifs at he
      cases he
      have := hin ts hts
      exact ⟨rfl, this.1, show ts.1 < x.1 by omega⟩
    have hKpw : (V.filterMap K).Pairwise fun d d' => d.2.1 < d'.2.1 := by
      rw [List.pairwise_filterMap]
      refine hpw.imp ?_
      intro ts ts' h y hy y' hy'
      simp only [hK] at hy hy'
      split_ifs at hy hy'
      cases hy
      cases hy'
      exact h
    have hrest : ((V.filterMap K).map fun d => (d.1, d.2.1)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      refine hKpw.imp fun {d d'} h e => ?_
      have := congrArg Prod.snd e
      simp only at this
      omega
    simp only [coreReadDescs, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, Prod.mk.injEq, not_or,
      not_exists, not_and]
    refine ⟨⟨by omega, fun d hd h1 h2 => ?_⟩, fun d hd h1 h2 => ?_, hrest⟩
    · have := hKin d hd
      omega
    · have := hKin d hd
      omega
  · refine (pairwise_visitedCores inProgram outP carries island c ρ₀ σ₀).imp_of_mem ?_
    intro x y _ _ hxy
    simp only [Function.onFun]
    intro k hkx hky
    simp only [List.mem_map] at hkx hky
    obtain ⟨d, hd, rfl⟩ := hkx
    obtain ⟨d', hd', hdd⟩ := hky
    have h1 : d.1 = x.1 := by
      simp only [coreReadDescs, List.mem_cons] at hd
      rcases hd with rfl | rfl | hd
      · rfl
      · rfl
      · obtain ⟨ts, -, he⟩ := List.mem_filterMap.mp hd
        split_ifs at he
        cases he
        rfl
    have h2 : d'.1 = y.1 := by
      simp only [coreReadDescs, List.mem_cons] at hd'
      rcases hd' with rfl | rfl | hd'
      · rfl
      · rfl
      · obtain ⟨ts, -, he⟩ := List.mem_filterMap.mp hd'
        split_ifs at he
        cases he
        rfl
    have := congrArg Prod.fst hdd
    simp only at this
    omega

/-- **The read descriptors of a visited core lie among the read descriptors**: its input letter, the codes of its
closure, and every visit of its walk with the kind code `0` or `1`. -/
theorem mem_readDescs {c : CExpr S} {ρ₀ σ₀ : H} {y : ℕ × CExpr S × ℕ × H}
    (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) {d : ℕ × ℕ × Ξ}
    (hd : d ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y) :
    d ∈ (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
      (coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn) :=
  List.mem_flatMap.mpr ⟨y, hy, hd⟩

/-- The read descriptor of a visit of the walk of a core with the kind code `0` or `1`. -/
theorem visit_mem_coreReadDescs (y : ℕ × CExpr S × ℕ × H) {ts : ℕ × H × H}
    (hts : ts ∈ coreVisitSites inProgram outP carries islC y.2.1 y.2.2.1 y.2.2.2) (hk : kindAt ts.1 = 0 ∨ kindAt ts.1 = 1) :
    (y.1, ts.1, shapeAt ts.1 ts.2.1) ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y := by
  unfold coreReadDescs
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨ts, hts, ?_⟩))
  rcases hk with hk | hk <;> simp [hk]

/-- The direction descriptors of a visit of the walk of a core with the kind code `2`, one at every column. -/
theorem visit_mem_coreDirDescs (nb : ℕ) (y : ℕ × CExpr S × ℕ × H) {ts : ℕ × H × H}
    (hts : ts ∈ coreVisitSites inProgram outP carries islC y.2.1 y.2.2.1 y.2.2.2) (hk : kindAt ts.1 = 2) (col : Fin nb) :
    (y.1, ts.1, col) ∈ coreDirDescs inProgram outP carries islC kindAt nb y := by
  unfold coreDirDescs
  exact List.mem_flatMap.mpr ⟨ts, hts, by simp [hk]⟩

/-- **The direction descriptors of a visited core lie among the direction descriptors.** -/
theorem mem_dirDescs (nb : ℕ) {c : CExpr S} {ρ₀ σ₀ : H} {y : ℕ × CExpr S × ℕ × H}
    (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) {d : ℕ × ℕ × Fin nb}
    (hd : d ∈ coreDirDescs inProgram outP carries islC kindAt nb y) :
    d ∈ (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap (coreDirDescs inProgram outP carries islC kindAt nb) :=
  List.mem_flatMap.mpr ⟨y, hy, hd⟩

end DescKeys

/-- **The position of a direction descriptor** by the root token of its core, the token of its word subdivision and
its column: the first position holding it. -/
def dirDescPos {nb : ℕ} (l : List (ℕ × ℕ × Fin nb)) (tc t : ℕ) (col : Fin nb) : ℕ :=
  l.findIdx fun d => decide (d = (tc, t, col))

/-- **At the position of a direction descriptor lies the descriptor.** -/
theorem dirDescPos_spec {nb : ℕ} {l : List (ℕ × ℕ × Fin nb)} {tc t : ℕ} {col : Fin nb} (hd : (tc, t, col) ∈ l) :
    ∃ h : dirDescPos l tc t col < l.length, l[dirDescPos l tc t col] = (tc, t, col) := by
  have hex : ∃ x ∈ l, decide (x = (tc, t, col)) = true := ⟨_, hd, by simp⟩
  have hlt : dirDescPos l tc t col < l.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have hp : decide (l[dirDescPos l tc t col] = (tc, t, col)) = true := List.findIdx_getElem (w := hlt)
  simpa using hp

/-! ## The positions of the read descriptors of the labels of the cores -/

section KPositions

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) {Ξ : Type} (eΞ : BitEncoding Ξ)
  (shapeP : Program (E × (ℕ × H)) Ξ (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) eΞ) (ξIn : Ξ)

end KPositions

end SymPlGH.Evaluation.Odd.Record
