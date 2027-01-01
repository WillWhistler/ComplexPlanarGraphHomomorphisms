module

public import SymPlGH.Even.Direct.TD.TDWalkLeaves
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLiftedP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryRun

/-!
# The program of an entry at the typed datum

Lemmas 14.36 and 14.37 (membership in `Z_*` is checked first, and outside it the entry is zero. Inside it the
exact invariant is used), at the lifts of the letters (Lemmas 14.24 and 14.34). The entry of the record of a text at
the typed datum at an input and a tuple of labels of its variables is computed by one program (`tdEntryP`): off a
domain it returns no entry; on it the environment of the walk at the lifts is read off the input (an expression, its
decorated program and a base at the typed datum, `envLP`), the walk at the lifts at the typed datum runs as a bounded
fold from the root token of the expression with the annotated empty word (`tdStartProgram`), four steps per token
(`tdFuelProgram`), at the cap of the walk fold at the lifts (`walkFoldCL`, `walkFoldEL`), and the column of its result is
read at the root column (`tdRootProgram`).

Where the leaf programs compute the leaf functions of the walk at the lifts (`WalkLeavesL`), the term operations of the
annotated tokens are those of the typed terms (`WalkOpsL`) and the traces stay small (`TraceOpsL`, small tokens counted
by their numbers of tokens: an annotated small token has at most `tokBL LW JB` bits, `aToksBits_size_le`), the program
returns the root entry of the evaluator at the lifts (`tdEntryP_run_walk`), and the root entry read at the root column
is the root reading of the entry (`elim_bind_rootE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  NoDupRef SmallToks ntok WgSt wgStBits WRes wgRsBits SubAt yseg)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

/-! ## The sizes of the annotated terms -/

section Sizes

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n)

variable (RT H) in
/-- **A bound of the size of an annotated small token**: the token, with an explicit word of at most `LW` letters and
a node at most `JB`, and the permutation and the start lift of its annotation. -/
def tokBL (LW JB : ℕ) : ℕ :=
  2 * EvenProg.tokB RT LW JB + 1 + (2 * liftBitBound H + 1 + liftBitBound H)

/-- **An annotated small token is encoded in at most `tokBL LW JB` bits.** -/
theorem aTokBits_size_le {LW JB : ℕ} (tab : List (H × H)) {t : Tok RT} (h1 : t.1 ≤ 3) (h2 : t.2.1.length ≤ LW)
    (h3 : t.2.2.1 ≤ JB) : (aTokBits RT H).size (annTok T un tab t) ≤ tokBL RT H LW JB := by
  have ht := EvenProg.tokBits_size_le (R := RT) h1 h2 h3
  have ha := liftBits_size_le (tokPermA T un tab t)
  have hb := liftBits_size_le (tokLiftA T un tab t)
  simp only [aTokBits, annTok, liftPairBits, prodBitEncoding_size, tokBL]
  omega

/-- **The annotated tokens of a term with small tokens** are encoded in at most `2 (n (tokBL LW JB + 1) + 1)` bits for
`n` tokens. -/
theorem aToksBits_size_le {LW JB : ℕ} (tab : List (H × H)) (σ : DecoSel RT RT.Perms) (h : SmallToks LW JB σ) :
    (aToksBits RT H).size (encTyped T un tab σ) ≤ 2 * (ntok σ * (tokBL RT H LW JB + 1) + 1) := by
  have key := listBitEncoding_size_le (aTokBits RT H) (encTyped T un tab σ) (tokBL RT H LW JB) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact aTokBits_size_le T un tab (EvenProg.tag_le_of_mem σ t ht) (h t ht).1 (h t ht).2)
  rwa [encTyped, List.length_map] at key

end Sizes

/-! ## The cap of the walk fold at the lifts -/

section Cap

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (H : Type) [Fintype H] (K0 CL eL CI eI : ℕ)

variable (RT) in
/-- **The bound of the size of an annotated small token** at a bound `N` of the sizes: the bound of a small token
with explicit words of at most `3 N + K0` letters and nodes of at most `N` bits, and its annotation. -/
def wcTokL (N : ℕ) : ℕ := 2 * EvenProg.wcTok RT K0 N + 1 + (2 * liftBitBound H + 1 + liftBitBound H)

variable (RT) in
/-- The bound of the size of an annotated small token is a fixed polynomial. -/
theorem wcTokL_poly : PolynomiallyBoundedBy (wcTokL RT H K0) (fun N => N) :=
  PolynomiallyBoundedBy.add (PolynomiallyBoundedBy.add (PolynomiallyBoundedBy.mul (PolynomiallyBoundedBy.const 2)
    (EvenProg.wcTok_poly RT K0)) (PolynomiallyBoundedBy.const 1)) (PolynomiallyBoundedBy.const _)

variable (RT) in
/-- The constant of the cap of the walk fold at the lifts. -/
def walkFoldCL : ℕ :=
  Classical.choose (EvenProg.walkCap_poly (T := Tb) (LB := LB) (gB := EvenProg.liftStSize RT H) (CL := CL) (eL := eL)
    (CI := CI) (eI := eI) (wcTokL_poly RT H K0))

variable (RT) in
/-- The exponent of the cap of the walk fold at the lifts. -/
def walkFoldEL : ℕ :=
  Classical.choose (Classical.choose_spec (EvenProg.walkCap_poly (T := Tb) (LB := LB)
    (gB := EvenProg.liftStSize RT H) (CL := CL) (eL := eL) (CI := CI) (eI := eI) (wcTokL_poly RT H K0)))

/-- **The bound of the states of the walk at the lifts is within the cap of the walk fold at the lifts.** -/
theorem walkCap_le_foldL (N : ℕ) :
    EvenProg.walkCap Tb LB (EvenProg.liftStSize RT H) (wcTokL RT H K0) CL eL CI eI N ≤
      walkFoldCL RT Tb LB H K0 CL eL CI eI * (N + 1) ^ walkFoldEL RT Tb LB H K0 CL eL CI eI :=
  Classical.choose_spec (Classical.choose_spec (EvenProg.walkCap_poly (T := Tb) (LB := LB)
    (gB := EvenProg.liftStSize RT H) (CL := CL) (eL := eL) (CI := CI) (eI := eI) (wcTokL_poly RT H K0))) N

variable {H K0} in
/-- An annotated small token at explicit words of at most `3 N + K0` letters and nodes of at most `N` bits is within
the bound at `N`. -/
theorem tokBL_le_cap {LW JB N : ℕ} (h1 : LW ≤ 3 * N + K0) (h2 : Nat.size JB ≤ N) :
    tokBL RT H LW JB ≤ wcTokL RT H K0 N := by
  have := EvenProg.tokB_le_cap (R := RT) (K0 := K0) h1 h2
  unfold tokBL wcTokL
  omega

end Cap

/-! ## The program of an entry -/

section Entry

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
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
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d
local notation "ST" => WgSt (LiftSt H RT.Perms) (List (Tok RT × (H × H))) Tb
local notation "STB" => wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB

/-- **The initial state of the walk at the lifts at an environment**: the visit of the root token of the expression at
the right lift, the label and the twist `1`, with the annotated empty word, and no results. -/
def tdStartProgram : Program EL ST ELB STB :=
  let root : Program EL ℕ ELB NB :=
    EvenProg.subP ((lengthFramedList _).comp (EvenProg.elToks Tb LB Gl R₀ H d)) (constant _ NB 1)
  let x₀ : Program EL (Tok RT × (H × H)) ELB (aTokBits RT H) :=
    (annTokProgram T un).comp ((constant _ (EvenProg.tokBits RT) (EvenProg.litTok [])).fanout
      (EvenProg.elTabProgram Tb LB Gl R₀ H d))
  let fr : Program EL (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) ELB
      (wgFrBits (liftStBits RT H) (aToksBits RT H)) :=
    (constant _ NB 0).fanout (root.fanout ((constant _ NB 0).fanout ((constant _ NB 0).fanout
      ((constant _ (liftStBits RT H) ((1, 1, 1) : LiftSt H RT.Perms)).fanout (EvenProg.singleProgram x₀)))))
  (EvenProg.singleProgram fr).fanout (constant _ (listBitEncoding (wgRsBits (aToksBits RT H) Tb LB)) [])

/-- Running the start program returns the initial state of the entry. -/
theorem tdStartProgram_run (e : EL) :
    (tdStartProgram Tb LB Gl R₀ H d T un).run e =
      ([(0, e.1.1.1.length - 1, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
        [annTok T un e.2.1.2 (EvenProg.litTok [])])], []) := by
  simp only [tdStartProgram, Program.fanout_run, Program.comp_run, EvenProg.singleProgram_run, EvenProg.subP_run,
    lengthFramedList_run, EvenProg.elToks_run, constant_run, annTokProgram_run, EvenProg.elTabProgram_run]

/-- **The fuel of the walk at the lifts**: four units per token of the expression. -/
def tdFuelProgram : Program EL (List Unit) ELB (listBitEncoding unitBitEncoding) :=
  (mapFramedList (constant ctokenBits unitBitEncoding ())).comp
    (EvenProg.appP (EvenProg.appP (EvenProg.elToks Tb LB Gl R₀ H d) (EvenProg.elToks Tb LB Gl R₀ H d))
      (EvenProg.appP (EvenProg.elToks Tb LB Gl R₀ H d) (EvenProg.elToks Tb LB Gl R₀ H d)))

omit [Group H] in
/-- The fuel of the entry has four units per node. -/
theorem tdFuelProgram_length (e : EL) : ((tdFuelProgram Tb LB Gl R₀ H d).run e).length = 4 * e.1.1.1.length := by
  simp only [tdFuelProgram, Program.comp_run, mapFramedList_run, List.length_map, EvenProg.appP_run, List.length_append,
    EvenProg.elToks_run]
  omega

/-- **The walk fold at the lifts at the typed datum**: the step of the walk at the lifts with the programs of the
environment, the leaf programs `leafRP`, `leafOP`, the island program `islandColP`, the cuts, moves and concatenations
of annotated tokens, at the cap `Cw (n + 1)^ew` at inputs of size `n`. -/
def tdFoldProgram (Cw ew : ℕ) :
    Program ((EL × ST) × List Unit) (EL × ST) (prodBitEncoding (prodBitEncoding ELB STB)
      (listBitEncoding unitBitEncoding)) (prodBitEncoding ELB STB) :=
  EvenProg.walkFoldPL (aToksBits RT H) Tb LB ELB act (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram leafRP leafOP
    islandColP (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (catAP (RT := RT) (H := H)) ((default : EL), ([], [])) Cw ew

/-- **The walk at the lifts at an environment**: the walk fold from the initial state with the fuel of the
expression. -/
def tdWalkProgram (Cw ew : ℕ) : Program EL (EL × ST) ELB (prodBitEncoding ELB STB) :=
  (tdFoldProgram Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC mvProgram Cw ew).comp
    (((Program.identity ELB).fanout (tdStartProgram Tb LB Gl R₀ H d T un)).fanout (tdFuelProgram Tb LB Gl R₀ H d))

/-- **The entry at the root column from the state of the walk at the lifts**: the column of the first result at
`c₀`, read at the root of the record. -/
def tdRootProgram (c₀ : Fin M.blocks) : Program (EL × ST) (Option Λ) (prodBitEncoding ELB STB) (optionBitEncoding LB.bits) :=
  let col : Program (EL × ST) (Fin M.blocks → Tb.Entry) (prodBitEncoding ELB STB) (colBits Tb LB) :=
    (projectFirst _ _).comp (EvenProg.getDP (constant _ NB 0) ((projectSecond _ _).comp (projectSecond _ _))
      (EvenProg.noneCol Tb, [], 0))
  EvenProg.optCaseE ((EvenProg.rootEP Tb LB c₀).comp ((EvenProg.colGetProgram Tb LB).comp
    ((constant _ (finBitEncoding M.blocks) c₀).fanout col))) (projectFirst _ _)
    (constant _ (optionBitEncoding LB.bits) none)

omit [Group H] in
/-- Running the program `tdRootProgram Tb LB Gl R₀ H d c₀` on `(e, (K, r :: Rs))` returns `(Tb.rootE c₀
(r.1 c₀)).bind id`. -/
theorem tdRootProgram_run (c₀ : Fin M.blocks) (e : EL) (K : List (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))))
    (r : WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (Rs : List (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))) :
    (tdRootProgram Tb LB Gl R₀ H d c₀).run (e, (K, r :: Rs)) = (Tb.rootE c₀ (r.1 c₀)).bind id := by
  unfold tdRootProgram
  rw [EvenProg.optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, constant_run, EvenProg.rootEP_run, EvenProg.colGetProgram_run,
    projectFirst_run, projectSecond_run, EvenProg.getDP_run]
  simp only [List.getD_cons_zero]
  cases Tb.rootE c₀ (r.1 c₀) <;> rfl

variable {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (domP : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)

/-- **The program of an entry at the typed datum** (Lemmas 14.36 and 14.37): off the domain tested by `domP` no
entry; on it the root entry at the column `c₀` of the walk at the lifts on the environment of the expression, its
decorated program, the tuple and the base read off the input. -/
def tdEntryP (Cw ew : ℕ) (c₀ : Fin M.blocks) :
    Program (I × List (Fin d)) (Option Λ) (prodBitEncoding eI (listBitEncoding (finBitEncoding d)))
      (optionBitEncoding LB.bits) :=
  ifProgram domP ((tdRootProgram Tb LB Gl R₀ H d c₀).comp ((tdWalkProgram Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
      islandColP islandTokProgram carriesC mvProgram Cw ew).comp
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP)))
    (constant _ _ none)

omit [Group H] in
/-- The tokens of the environment at the lifts are at most its size. -/
theorem toksL_length_le_env (e : EL) : e.1.1.1.length ≤ (wenvLBits Tb LB Gl R₀ H d).size e := by
  have h1 := length_le_listBitEncodingSize ctokenBits e.1.1.1
  have h2 := EvenProg.size_fst_le (listBitEncoding ctokenBits) (listBitEncoding (EvenProg.arecBits R₀)) e.1.1
  have h3 := EvenProg.size_fst_le (prodBitEncoding (listBitEncoding ctokenBits)
    (listBitEncoding (EvenProg.arecBits R₀))) (listBitEncoding (finBitEncoding d)) e.1
  have h4 := EvenProg.size_fst_le (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits)
    (listBitEncoding (EvenProg.arecBits R₀))) (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding (prodBitEncoding (listBitEncoding (EvenProg.lrecBits RT H)) (liftTableBits H))
      (EvenProg.tdBaseBits Tb LB Gl)) e
  exact h1.trans (h2.trans (h3.trans h4))

section Alg

variable (A : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : A.Sel → DecoSel RT RT.Perms)

/-- **The program of an entry returns the root entry of the evaluator at the lifts** (Lemma 14.37): on an
input in the domain whose expression `c`, decorated program `P₀` and base are read off by `envInP`, at a tuple of at
most the number of variables of `c`, where on the environment `e` of the walk at the lifts the leaf programs compute
the leaf functions of the walk (`lv`), the term operations of the annotated tokens are those of the typed terms
(`ops`), the traces stay small with explicit words of at most `LW` letters and nodes at most `JB` (`so`), the condition
of the walk holds at the root, the cap of the program is the cap of the walk fold at the lifts at the output bounds of
the leaf and island programs, and the bounds of the small tokens and of the sizes along the walk are within the size
of the environment. -/
theorem tdEntryP_run_walk_alg (hlit : tm (A.lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (K0 K1 Cw ew : ℕ) (c₀ : Fin M.blocks) (x : I) (y : List (Fin d))
    (hdom : domP.run (x, y) = true) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl)
    (henv : envInP.run (x, y) = (((c, P₀), y), b)) (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → A.Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → A.Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → A.Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) A HoutL Tb HL carriesC isIslandC (fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ))
      (fun _ => True) C C' y (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act A HoutL (fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ)) (fun _ => True) T.σ
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) A HoutL carriesC isIslandC (fun _ => True) (fun σ : A.Sel => SmallToks LW JB (tm σ))
      (fun σ : A.Sel => ntok (tm σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) A HoutL carriesC isIslandC C C' T.σ c y 0 1 1 1 (A.lit []))
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X
      (eraseDecorated P₀)) (eraseDecorated P₀) A HoutL carriesC isIslandC (fun _ => True) C C' T.σ)
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) :
    (tdEntryP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC mvProgram eI envInP
      domP X letterP letter_run code code₀ Cw ew c₀).run (x, y) =
      (Tb.rootE c₀ (evalOL code act (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) A HoutL Tb HL carriesC isIslandC c y 0 1 1 1
        (A.lit []) c₀)).bind id := by
  have hc : e.1.1.1 = c.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hroot : e.1.1.1.length - 1 = EvenProg.rootAt 0 c := by
    rw [hc]
    simp only [EvenProg.rootAt, Nat.zero_add]
  have hσ₀ : [annTok T un e.2.1.2 (EvenProg.litTok [])] = encTyped T un e.2.1.2 (tm (A.lit [])) := by
    rw [hlit]
    rfl
  have hrun : (tdEntryP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC mvProgram
    eI
      envInP domP X letterP letter_run code code₀ Cw ew c₀).run (x, y) =
      (tdRootProgram Tb LB Gl R₀ H d c₀).run ((tdFoldProgram Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
        islandColP islandTokProgram carriesC mvProgram Cw ew).run ((e, ([(0, EvenProg.rootAt 0 c, 0, 0, ((1, 1, 1) : LiftSt H
          RT.Perms),
          encTyped T un e.2.1.2 (tm (A.lit [])))], [])), (tdFuelProgram Tb LB Gl R₀ H d).run e)) := by
    simp only [tdEntryP, ifProgram_run, hdom, ↓reduceIte, Program.comp_run, henv, he, tdWalkProgram, Program.fanout_run,
      Program.identity_run, tdStartProgram_run, hroot, hσ₀]
  rw [hrun]
  have hus : EvenProg.stepsF isIslandC carriesC c ≤ ((tdFuelProgram Tb LB Gl R₀ H d).run e).length := by
    rw [tdFuelProgram_length, hc]
    exact EvenProg.stepsF_le isIslandC carriesC c
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b carriesC isIslandC islandTokProgram hisl
  rw [he] at hlay
  have hfl' : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) A HoutL carriesC isIslandC C C' T.σ c (yseg y 0 c) 0
      ((1, 1, 1) : LiftSt H RT.Perms).1 ((1, 1, 1) : LiftSt H RT.Perms).2.1 ((1, 1, 1) : LiftSt H RT.Perms).2.2
      (A.lit []) := by
    rw [EvenProg.yseg_all y c hy]
    exact hfl
  have hq₀ : SmallToks LW JB (tm (A.lit [])) := by
    rw [hlit]
    rw [EvenProg.smallToks_lit]
    exact Nat.zero_le _
  have hSt : ∀ σ : A.Sel, SmallToks LW JB (tm σ) →
      (aToksBits RT H).size (encTyped T un e.2.1.2 (tm σ)) ≤ 2 * (ntok (tm σ) * (tokBL RT H LW JB + 1) + 1) :=
    fun σ hq => aToksBits_size_le T un e.2.1.2 (tm σ) hq
  generalize hfu : (tdFuelProgram Tb LB Gl R₀ H d).run e = us at hus ⊢
  have hEn : (wenvLBits Tb LB Gl R₀ H d).size e ≤ (prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
      (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)) (listBitEncoding unitBitEncoding)).size
        ((e, ([(0, EvenProg.rootAt 0 c, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm (A.lit [])))], [])), us) := by
    have e1 := EvenProg.size_fst_le (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
      (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)) (listBitEncoding unitBitEncoding)
        ((e, ([(0, EvenProg.rootAt 0 c, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm (A.lit [])))], [])), us)
    have e2 := EvenProg.size_fst_le (wenvLBits Tb LB Gl R₀ H d) (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)
      (e, ([(0, EvenProg.rootAt 0 c, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm (A.lit [])))], []))
    exact e2.trans e1
  obtain ⟨m, hm⟩ : ∃ m, (prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
      (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)) (listBitEncoding unitBitEncoding)).size
        ((e, ([(0, EvenProg.rootAt 0 c, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm (A.lit [])))], [])), us) = m := ⟨_, rfl⟩
  rw [hm] at hEn
  have hcE : c.tokens.length ≤ (wenvLBits Tb LB Gl R₀ H d).size e := by
    rw [← hc]
    exact toksL_length_le_env Tb LB Gl R₀ H d e
  have hv : nVars c ≤ c.tokens.length := EvenProg.nVars_le_tokens c
  have hNm : m + K1 + 1 ≤ (K1 + 1) * (m + 1) := by
    have : (K1 + 1) * (m + 1) = K1 * m + K1 + m + 1 := by ring
    omega
  generalize hNdef : (K1 + 1) * (m + 1) = N at hNm
  have hN : N ≤ (K1 + 1) * ((prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
      (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)) (listBitEncoding unitBitEncoding)).size
        ((e, ([(0, EvenProg.rootAt 0 c, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm (A.lit [])))], [])), us) + 1) := by
    rw [hm, hNdef]
  have hE' : (wenvLBits Tb LB Gl R₀ H d).size e ≤ N := by omega
  have hc' : c.tokens.length ≤ N := by omega
  have hv' : nVars c ≤ N := by omega
  have hB : ntok (tm (A.lit [])) + Kn * c.tokens.length ≤ EvenProg.wcB N := by
    have h1 : ntok (tm (A.lit [])) = 1 := by rw [hlit]; rfl
    have h2 : Kn * c.tokens.length ≤ (20 * N + 6) * N := Nat.mul_le_mul (by omega) (by omega)
    unfold EvenProg.wcB
    omega
  have htB : tokBL RT H LW JB ≤ wcTokL RT H K0 N := tokBL_le_cap (by omega) (by omega)
  subst hCw hew
  unfold tdFoldProgram
  rw [EvenProg.walkFoldPL_run_eq (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act
    (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d)
    (EvenProg.iLELP Tb LB Gl R₀ H d) (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)
    (EvenProg.occELP Tb LB Gl R₀ H d carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
    mvProgram leafRP leafOP islandColP
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
    (catAP (RT := RT) (H := H)) e hlay lv ops
    hone so hSt
    (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
    (EvenProg.prog_out_le leafRP) (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP)
    (EvenProg.prog_out_le islandColP) (A.lit []) ((1, 1, 1) : LiftSt H RT.Perms) trivial hq₀ hfl' us hus
    ((default : EL), ([], [])) (wcTokL RT H K0) _ _ (walkCap_le_foldL Tb LB H K0 _ _ _ _) (K1 + 1) N hN hE' hc' hv'
    hB htB, tdRootProgram_run]
  unfold EvenProg.resFL
  dsimp only
  rw [EvenProg.yseg_all y c hy]

end Alg

variable (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

end Entry

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

/-! ## The root reading of an entry -/

section Marginal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (T : EvenTables M hsize Λ val) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  {X : CompressedExpansion S} {wp : CExpr S → List ℕ} {A : SelAlg R} {Q : CExpr S → A.Sel → Prop}
  {lift : Fin n → H}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop} {Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}

/-- The value of the root entry read at the root column is the root reading of the entry. -/
theorem elim_bind_rootE (c₀ : Fin M.blocks) (x : T.Entry) :
    ((T.rootE c₀ x).bind id).elim 0 (fun g => ((val g : L.Kˣ) : L.K)) = EvenTables.rootVal val (T.rootE c₀ x) := by
  cases T.rootE c₀ x with
  | none => rfl
  | some o => cases o <;> rfl

end Marginal

end SymPlGH.Evaluation.Odd.Record
