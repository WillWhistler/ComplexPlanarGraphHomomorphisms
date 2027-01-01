module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreCover
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripOffsets
public import SymPlGH.Even.Direct.Route.RouteFIPrograms
public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegTokens
public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces

/-!
# The readings of the word subdivisions of the route at the word offsets

See Lemma 14.36 (at a word subdivision: the readings of the far and the dual letters of a word subdivision),
Lemma 14.37 (the turn slots of a word node), with Lemma 12.4, read at the lifts of the letters (Lemma 13.25).

A word node of the route has at most `KT` turn slots, and a reading of a far or a dual letter of a word subdivision at
the token `t` has the place `B * o + k`, `B = KT + 1`: `o` the word offset of the table of the subdivision, the first
token of the subterm at `t` (`wordOffProgram`, `yoffSP`), and `k` the far letter `k < m` or the dual letter `2 m - 1 - k`,
`m` half the turn slots of the table (`stripMP`, `stripKsProgram`, `stripFarProgram`, `stripDualProgram`; the readings `fiStripOffProgram`,
`fiStripOffProgram_run`). The turns at a word offset are computed from the codes on the environment of the walk at the lifts
at the codes, off the oracle values of its base (`turnOffEP`, `turnOffEP_run`, `turnOffEP_htup`).

At the turns of the root of the walk of the text, the label of every reading with a place is the code of the turn at
its place, an entry of the turn tuple of the oracle at the root (`routeStripOff_hstrip`, from
`oracleTurns_entry_of_offset`): the field `hstrip` of the facts of the read descriptors of the island cores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB WInfo wIsB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Hstrip

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x

/-- **The readings of the word subdivisions at the word offsets have the form of the core labels at the turns of the
root** (Lemma 14.36; the field `hstrip` of `RouteCoreHData`): with the labels of the readings at the word offsets
(`stripOffLab`, `stripOffQ`) and the descriptors read at the codes of the tuples, every reading with a place `p` reads
on the domain the code of the turn `p % B` at the word offset `p / B` of the root, an entry of the turn tuple of the
oracle at the root (`oracleTurns_entry_of_offset`), when the turns computed from the codes of a tuple of the domain at
every word offset of the root are the first `B` slots of the oracle value there, and none past the word nodes. -/
theorem routeStripOff_hstrip (x : Context) {Θ₀ : Type} {eΘ₀ : BitEncoding Θ₀} {arity₀ : Context → ℕ} {r : ℕ}
    {Kmax Omax : ℕ} {eΞ : BitEncoding (CoreShape Kmax Omax)} {bits : BitEncoding Context}
    (turnOffP : Program ((Context × List (Fin d)) × ℕ) (List (Fin d))
      (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) CompileProg.NB)
      (listBitEncoding (finBitEncoding d))) (B : ℕ) (hB : 0 < B) (enc : Option (Fin d) → Fin r)
    (henc : Function.Injective enc) (Lb : DescLabels bits d r arity₀ (readDescBits eΞ) eΘ₀)
    (sP : Program Context (List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))) bits
      (listBitEncoding (stripDescBits eΞ))) (valsS : List (Fin r))
    (codesP : Program (Context × List (Fin q)) (List (Fin d))
      (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding d)))
    (htup : ∀ a, (𝔻 x) a → ∀ o, turnOffP.run ((x, codesP.run (x, List.ofFn a)), o) =
      if o < nWord (RW x).c then (selTurns hrd (Asel.den (((𝕆 x) a) ((RW x).off₀ + o)))).take B else [])
    (hsome : ∀ dsc ∈ sP.run x, ∃ p, dsc.2.2.2 = some p) :
    ∀ dsc ∈ sP.run x, ∃ (j : ℕ) (φ : Option (Fin d) → Fin r), Function.Injective φ ∧
      ((∀ a, (𝔻 x) a → ((withStrips Lb sP valsS (stripOffLab turnOffP B enc arity₀) (stripOffQ turnOffP B enc)
          (strip_off_read turnOffP B enc arity₀)).comap arity codesP).labR x dsc a =
            φ ((List.ofFn ((RW x).cz ((𝕔 x) a)))[j]?)) ∨
        ∀ a, (𝔻 x) a → ((withStrips Lb sP valsS (stripOffLab turnOffP B enc arity₀) (stripOffQ turnOffP B enc)
          (strip_off_read turnOffP B enc arity₀)).comap arity codesP).labR x dsc a =
            φ ((oracleTurns hrd Asel ((𝕆 x) a) (RW x).c (RW x).off₀)[j]?)) := by
  intro dsc hdsc
  obtain ⟨p, hp⟩ := hsome dsc hdsc
  obtain ⟨j, hj⟩ := oracleTurns_entry_of_offset (𝔻 x) (𝕆 x) (RW x).c (RW x).off₀
    (fun a ha => (RW x).hfit₀ _ ha) B (fun a => turnOffP.run ((x, codesP.run (x, List.ofFn a)), p / B)) (p / B)
    (p % B) (Nat.mod_lt _ hB) (fun a ha => htup a ha (p / B))
  refine ⟨j, enc, henc, Or.inr fun a ha => ?_⟩
  rw [withStrips_comap_labR_stripOff turnOffP B enc Lb sP valsS arity codesP x dsc p hp a, hj a ha]

end Hstrip

/-! ## The programs of the readings at the word offsets -/

section Programs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ)

set_option hygiene false in
/-- The environment of the walk at the lifts at codes. -/
local notation "𝔈" => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP

/-- The input of a block reading the base of an environment at the lifts, at the frame of turn offset `0`. -/
def linOfEnvProgram : Program (WEnvL Tb Gl R₀ H d) (EvenProg.LIn Tb Gl d) (wenvLBits Tb LB Gl R₀ H d)
    (EvenProg.linBits Tb LB Gl d) :=
  ((((constant _ (listBitEncoding ctokenBits) []).fanout
      (constant _ (listBitEncoding (EvenProg.arecBits RT)) [])).fanout
      ((projectSecond _ _).comp (projectFirst _ _))).fanout ((projectSecond _ _).comp (projectSecond _ _))).fanout
    ((constant _ NB 0).fanout ((constant _ NB 0).fanout ((constant _ NB 0).fanout ((constant _ NB 0).fanout
      ((constant _ EvenProg.permsBits (1 : RT.Perms)).fanout (constant _ (EvenProg.termBits RT) []))))))

/-- **The turns at a word offset computed from the codes** (Lemmas 14.36 and 14.37): on the environment of the walk at
the lifts at the codes, the first `KT + 1` slots of the oracle value of its base at the offset, at the offsets below
the word nodes of the expression, and none past them. -/
def turnOffEP : Program ((I × List (Fin d)) × ℕ) (List (Fin d))
    (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB)
    (listBitEncoding (finBitEncoding d)) :=
  let e : Program ((I × List (Fin d)) × ℕ) (WEnvL Tb Gl R₀ H d)
      (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB) (wenvLBits Tb LB Gl R₀ H d) :=
    (𝔈).comp (projectFirst _ _)
  let o : Program ((I × List (Fin d)) × ℕ) ℕ
      (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB) NB := projectSecond _ _
  CompileProg.ifProgram (CompileProg.ltP o (naturalListSum.comp ((mapFramedList EvenProg.wordIndProgram).comp
      ((EvenProg.elToks Tb LB Gl R₀ H d).comp e))))
    ((EvenProg.turnAtProgram Tb LB Gl hr KT).comp (o.fanout ((linOfEnvProgram Tb LB Gl R₀ H d).comp e)))
    (constant _ (listBitEncoding (finBitEncoding d)) [])

/-- Running the turn offset program returns the turn offset of the subdivision. -/
theorem turnOffEP_run (x : I) (zl : List (Fin d)) (o : ℕ) {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl} (hin : envInP.run (x, zl) = (((c, P₀), y), b)) :
    (turnOffEP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ hr KT).run ((x, zl), o) =
      if o < nWord c then
        selTurns hr (EvenProg.denPrefix b.1.1.1 b.1.1.2.1 (EvenProg.otAt b.2.2.1 o) (List.range (KT + 1)))
      else [] := by
  simp only [turnOffEP, CompileProg.ifProgram_run, CompileProg.ltP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, naturalListSum_run, mapFramedList_run, EvenProg.elToks_run, hin,
    EvenProg.envLP_run, constant_run, EvenProg.turnAtProgram_run]
  have hw : EvenProg.wordIndProgram.run = EvenProg.wordInd := funext EvenProg.wordIndProgram_run
  rw [hw, ← EvenProg.nWord_tokens]
  by_cases ho : o < nWord c
  · simp only [ho, decide_true, ↓reduceIte]
    simp [linOfEnvProgram]
  · simp [ho]

/-- **The turns at the word offsets computed from the codes are the first `KT + 1` slots of the oracle values** where
the base of the environment at the codes reads the oracle values (Lemma 14.37; the hypothesis `htup` of
`routeStripOff_hstrip`, at the oracle of the walk of the text through the agreement of the oracle values). -/
theorem turnOffEP_htup {ι : Type} (Dm : ι → Prop) (x : I) (zs : ι → List (Fin d)) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (ys : ι → List (Fin d)) (bs : ι → EvenProg.TDBase Tb Gl)
    (hin : ∀ a, Dm a → envInP.run (x, zs a) = (((c, P₀), ys a), bs a)) (A : SelAlg RT) (Oa : ι → ℕ → A.Sel)
    (hden : ∀ a, Dm a → ∀ o < nWord c, EvenProg.denPrefix (bs a).1.1.1 (bs a).1.1.2.1 (EvenProg.otAt (bs a).2.2.1 o)
      (List.range (KT + 1)) = (A.den (Oa a o)).take (KT + 1)) :
    ∀ a, Dm a → ∀ o, (turnOffEP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ hr KT).run
      ((x, zs a), o) = if o < nWord c then (selTurns hr (A.den (Oa a o))).take (KT + 1) else [] := by
  intro a ha o
  rw [turnOffEP_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ hr KT x (zs a) o (hin a ha)]
  by_cases ho : o < nWord c
  · simp only [ho, ↓reduceIte, hden a ha o ho, selTurns, List.map_take]
  · simp [ho]

end Programs

section Places

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ) (B : ℕ)
  (turnLP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)

/-- **The word offset of the subterm rooted at a token**: the number of the word tokens before its first token. -/
def wordOffProgram : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  naturalListSum.comp ((mapFramedList EvenProg.wordIndProgram).comp ((takeFramedList ctokenBits).comp
    ((EvenProg.startELP Tb LB Gl R₀ H d).fanout ((EvenProg.elToks Tb LB Gl R₀ H d).comp (projectFirst _ _)))))

/-- **The place offset of the readings of a word subdivision**: `B` times the word offset of its table, the first token
of the subterm. -/
def yoffSP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  CoreProg.natMulProgram (constant _ NB B) (wordOffProgram Tb LB Gl R₀ H d)

/-- **Half the turn slots of the table of a word subdivision**, at the first token of the subterm. -/
def stripMP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  (projectFirst natBitEncoding natBitEncoding).comp (naturalDivMod.comp ((turnLP.comp ((projectFirst _ _).fanout
    (EvenProg.startELP Tb LB Gl R₀ H d))).fanout (constant _ NB 2)))

/-- **The far letters of a word subdivision**: the numbers below half the turn slots of its table (at most `B`). -/
def stripKsProgram : Program (WEnvL Tb Gl R₀ H d × ℕ) (List ℕ) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding NB) :=
  (framedPrefixRange NB).comp ((stripMP Tb LB Gl R₀ H d turnLP).fanout (constant _ (listBitEncoding NB) (List.range B)))

/-- **The place of the far letter `k`**: `k`. -/
def stripFarProgram : Program (WEnvL Tb Gl R₀ H d × (ℕ × ℕ)) ℕ
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB NB)) NB :=
  (projectSecond _ _).comp (projectSecond _ _)

/-- Running the program `stripFarProgram Tb LB Gl R₀ H d` on `(e, (t, k))` returns `k`. -/
@[simp] theorem stripFarProgram_run (e : WEnvL Tb Gl R₀ H d) (t k : ℕ) :
    (stripFarProgram Tb LB Gl R₀ H d).run (e, (t, k)) = k := rfl

/-- **The place of the dual letter of the far letter `k`**: `2 m - 1 - k`, `m` half the turn slots of the table. -/
def stripDualProgram : Program (WEnvL Tb Gl R₀ H d × (ℕ × ℕ)) ℕ
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB NB)) NB :=
  EvenProg.subP (EvenProg.subP (CoreProg.natMulProgram (constant _ NB 2) ((stripMP Tb LB Gl R₀ H d turnLP).comp
      ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))))) (constant _ NB 1))
    ((projectSecond _ _).comp (projectSecond _ _))

end Places

/-! ## The readings of the word subdivisions at the word offsets -/

section Strips

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (locLP stripLP leafLP : Program ℕ Bool NB BB) (ρ₀ σ₀ : H)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)
  {Ξ : Type} (eΞ : BitEncoding Ξ) (ξS : Ξ) (B : ℕ)
  (turnLP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)

/-- **The readings of the word subdivisions of the visited cores at the word offsets, as a program of the context**:
the readings `fiDescsProgram` on the environment of the walk at the lifts of the context, at the place offsets `yoffSP`, the
far letters `stripKsProgram` and the places `stripFarProgram`, `stripDualProgram`. -/
def fiStripOffProgram : Program I (List (ℕ × ℕ × (Ξ × Option ℕ))) eI (listBitEncoding (stripDescBits eΞ)) :=
  (fiDescsProgram Tb LB Gl R₀ H d islandTokProgram carriesC code₀ locLP stripLP leafLP ρ₀ σ₀ islCP
    (stripKsProgram Tb LB Gl R₀ H d B turnLP) eΞ ξS (yoffSP Tb LB Gl R₀ H d B) (stripFarProgram Tb LB Gl R₀ H d)
    (stripDualProgram Tb LB Gl R₀ H d turnLP)).comp
    (routeWalkEnvP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀)

set_option hygiene false in
/-- The environment of the walk at the lifts of the expression of the context. -/
local notation "𝔢" => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), []), b₀)

/-- **The program of the readings of the word subdivisions at the word offsets gives those of the visited cores of the
expression of the context**, at the walks of the cores at the leaf test `islC`, when the data at the tokens of the
cores are those of their subterms (`SegTokens`). -/
theorem fiStripOffProgram_run (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b₀ : EvenProg.TDBase Tb Gl)
    (hin : envInP.run (x, []) = (((c, P₀), []), b₀)) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s) (islC : CExpr R₀.signature → Bool)
    (htok : ∀ cl U q v, EvenProg.SubAt c 0 0 (.comp cl U) q v → isIslandC (.comp cl U) = true →
      SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d)
        (EvenProg.envOffProgram Tb LB Gl R₀ H d) islCP (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) carriesC islC 𝔢 U (q + cl.tokens.length) (v + nVars cl)) :
    (fiStripOffProgram Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ islandTokProgram carriesC locLP stripLP
        leafLP ρ₀ σ₀ islCP eΞ ξS B turnLP).run x =
      (visitedCores (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC
          isIslandC c ρ₀ σ₀).flatMap
        (coreStripDescs (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC islC
          (fun t => (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (𝔢, t)) ξS
          (fun t => (stripKsProgram Tb LB Gl R₀ H d B turnLP).run (𝔢, t))
          (fun t => (yoffSP Tb LB Gl R₀ H d B).run (𝔢, t))
          (fun t k => (stripFarProgram Tb LB Gl R₀ H d).run (𝔢, (t, k)))
          (fun t k => (stripDualProgram Tb LB Gl R₀ H d turnLP).run (𝔢, (t, k)))) := by
  have he : 𝔢 = 𝔢 := rfl
  rw [fiStripOffProgram, Program.comp_run, routeWalkEnvProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code
    code₀ x c P₀ b₀ hin, fiDescsProgram]
  refine stripDescsProgram_run (H := H) _ ctokenBits _ _ _ (EvenProg.envOffProgram Tb LB Gl R₀ H d) _ _ _ _ ρ₀ σ₀ _ _ eΞ ξS _
    _ _ _ (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC
    islC _ c (routeTok_len he) (routeSegTokens he islandTokProgram isIslandC hisl carriesC EvenProg.SubAt.refl) ?_ ?_
  · intro f g q v hs
    rw [EvenProg.islELP_run, EvenProg.envLP_run, EvenProg.sliceAt_root code₀ (eraseDecorated P₀) [] c hs, hisl]
  · exact htok

/-- **Every reading of the program of the word subdivisions at the word offsets has a place** (the hypothesis `hsome`
of `routeStripOff_hstrip`). -/
theorem fiStripOffProgram_some (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b₀ : EvenProg.TDBase Tb Gl)
    (hin : envInP.run (x, []) = (((c, P₀), []), b₀)) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s) (islC : CExpr R₀.signature → Bool)
    (htok : ∀ cl U q v, EvenProg.SubAt c 0 0 (.comp cl U) q v → isIslandC (.comp cl U) = true →
      SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d)
        (EvenProg.envOffProgram Tb LB Gl R₀ H d) islCP (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) carriesC islC 𝔢 U (q + cl.tokens.length) (v + nVars cl)) :
    ∀ dsc ∈ (fiStripOffProgram Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ islandTokProgram carriesC locLP
        stripLP leafLP ρ₀ σ₀ islCP eΞ ξS B turnLP).run x, ∃ p, dsc.2.2.2 = some p := by
  intro dsc hdsc
  rw [fiStripOffProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ islandTokProgram carriesC locLP
    stripLP leafLP ρ₀ σ₀ islCP eΞ ξS B turnLP x c P₀ b₀ hin isIslandC hisl islC htok] at hdsc
  exact coreStripDescs_some _ _ _ _ _ _ _ _ _ _ _ hdsc

end Strips

end SymPlGH.Record.Direct
