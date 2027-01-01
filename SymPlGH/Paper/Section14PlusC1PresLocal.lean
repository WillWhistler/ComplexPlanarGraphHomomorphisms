module

public import SymPlGH.Paper.Section14PlusC1PresRoot
public import SymPlGH.Paper.Section14PlusExpCoordsP
public import SymPlGH.Paper.Section14PlusDiscFamilyOffLeaf

/-!
# The prescription program from the written-out local tensor (proof of Lemma 14.36)

The local variables and the readers of the local tensor of an entry of Rule 1 are read off the annotated tokens of its
written-out compressed expression (`ecAnn`, printed by the pass `ecPassP`): the variables are `ecVars` of the annotated
tokens (`vars_eq_ecVars`), the readers `ecReaders` at the reader slots `plusLR` of the tables, the cups and the caps
(`readSlots_eq_ecReaders`). A reader is tested token by token with arithmetic on its coordinate (`c1RdTest`,
`c1RdMemP`), so no list of readers is printed. The prescription program `c1PresLP` reads the local tensor and the
lengths of the words only (`c1PresLP_hpres_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (idxOfProgram idxOfProgram_run lengthProgram lengthProgram_run entProgram
  entProgram_run natProgram natProgram_run natMulProgram natMulProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run addP addP_run subP subP_run
  isNatProgram isNatProgram_run notP notP_run andBP andBP_run)

/-! ## The readers of annotated tokens, tested arithmetically -/

/-- The first reader slot of a cup (tag `5`) or a cap (tag `4`) annotated at its coordinate. -/
def c1RdBase (lens : List ℕ) (e : CToken × ℕ) : ℕ :=
  if e.1.1 = 4 then e.2 + 6 * lens.getD e.1.2.2.1.1 0 + 4 else e.2 + 3

/-- **Whether a coordinate is a reader slot of an annotated token**, arithmetically. -/
def c1RdTest (lens : List ℕ) (e : CToken × ℕ) (k : ℕ) : Bool :=
  if e.1.1 = 1 then decide (k = e.2 + 1)
  else if e.1.1 = 7 then decide (k = e.2)
  else if e.1.1 = 2 then decide (k = 6 * (lens.getD e.1.2.2.1.1 0 - 1) + 6 + e.2)
  else if e.1.1 = 4 ∨ e.1.1 = 5 then
    decide (c1RdBase lens e ≤ k ∧ k < c1RdBase lens e + 6 * lens.getD e.1.2.2.1.1 0 ∧ (k - c1RdBase lens e) % 3 = 0)
  else false

theorem c1RdTest_eq (lens : List ℕ) (e : CToken × ℕ) (k : ℕ) :
    c1RdTest lens e k = decide (k ∈ ecReaderOf (plusLR lens) e) := by
  rcases e with ⟨⟨tg, a, ⟨s, sb⟩, ⟨t', tb⟩⟩, c⟩
  unfold c1RdTest ecReaderOf plusLR c1RdBase
  simp only
  by_cases h1 : tg = 1
  · subst h1; simp
  by_cases h7 : tg = 7
  · subst h7; simp
  by_cases h2 : tg = 2
  · subst h2; simp
  by_cases h4 : tg = 4
  · subst h4
    simp
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hk
      exact ⟨(k - (c + 6 * lens[s]?.getD 0 + 4)) / 3, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  by_cases h5 : tg = 5
  · subst h5
    simp
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hk
      exact ⟨(k - (c + 3)) / 3, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  · simp [h1, h7, h2, h4, h5]

theorem c1RdAny_eq (lens : List ℕ) (ann : List (CToken × ℕ)) (k : ℕ) :
    decide (0 < (ann.filter fun e => c1RdTest lens e k).length) = decide (k ∈ ecReaders (plusLR lens) ann) := by
  rw [decide_eq_decide, List.length_pos_iff_exists_mem]
  simp only [ecReaders, List.mem_flatMap, List.mem_filter, c1RdTest_eq, decide_eq_true_eq]

section Program

variable {I : Type} {eI : BitEncoding I}

/-- The equality of two numbers, as a program. -/
def c1EqP {J : Type} {eJ : BitEncoding J} (x y : Program J ℕ eJ NB) : Program J Bool eJ BB := equal.comp (x.fanout y)

theorem c1EqP_run {J : Type} {eJ : BitEncoding J} (x y : Program J ℕ eJ NB) (j : J) :
    (c1EqP x y).run j = decide (x.run j = y.run j) := by
  simp [c1EqP]

variable (annP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB))
  (lensP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The test of an annotated token at a local coordinate, as a program. -/
def c1RdTestP : Program ((CToken × ℕ) × (ℕ × (ℕ × I))) Bool
    (prodBitEncoding ecEntB (prodBitEncoding NB (prodBitEncoding NB eI))) BB :=
  let e := entProgram (eI := prodBitEncoding NB (prodBitEncoding NB eI)) ecEntB
  let tok := (projectFirst ctokenBits NB).comp e
  let tag := (projectFirst NB _).comp tok
  let idx := (projectFirst NB _).comp ((projectFirst cportBits cportBits).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp tok)))
  let c := (projectSecond ctokenBits NB).comp e
  let k := (c1PresK (eI := eI)).comp (projectSecond ecEntB _)
  let n := getDP idx (lensP.comp ((c1PresY (eI := eI)).comp (projectSecond ecEntB _))) 0
  let base := ifProgram (isNatProgram tag 4) (addP (addP c (natMulProgram (natProgram 6) n)) (natProgram 4))
    (addP c (natProgram 3))
  ifProgram (isNatProgram tag 1) (c1EqP k (addP c (natProgram 1)))
    (ifProgram (isNatProgram tag 7) (c1EqP k c)
      (ifProgram (isNatProgram tag 2)
        (c1EqP k (addP (addP (natMulProgram (natProgram 6) (subP n (natProgram 1))) (natProgram 6)) c))
        (ifProgram (isNatProgram tag 4 |> fun t => (ofFiniteDomain (prodBitEncoding BB BB) BB
            fun q => q.1 || q.2).comp (t.fanout (isNatProgram tag 5)))
          (andBP (leP base k) (andBP (ltP k (addP base (natMulProgram (natProgram 6) n)))
            (isNatProgram ((projectSecond NB NB).comp (naturalDivMod.comp ((subP k base).fanout
              (natProgram 3)))) 0)))
          (constant _ BB false))))

theorem c1RdTestP_run (e : CToken × ℕ) (k l : ℕ) (y : I) :
    (c1RdTestP lensP).run (e, (k, (l, y))) = c1RdTest (lensP.run y) e k := by
  rcases e with ⟨⟨tg, a, ⟨s, sb⟩, ⟨t', tb⟩⟩, c⟩
  simp only [c1RdTestP, ifProgram_run, isNatProgram_run, c1EqP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, entProgram_run, addP_run, subP_run, natMulProgram_run, natProgram_run,
    getDP_run, andBP_run, leP_run, ltP_run, naturalDivMod_run, constant_run, ofFiniteDomain_run, c1PresK, c1PresY]
  unfold c1RdTest c1RdBase
  by_cases h1 : tg = 1
  · subst h1; simp
  by_cases h7 : tg = 7
  · subst h7; simp; try rfl
  by_cases h2 : tg = 2
  · subst h2; simp; try omega
  by_cases h4 : tg = 4
  · subst h4; simp
  by_cases h5 : tg = 5
  · subst h5; simp
  · simp [h1, h7, h2, h4, h5]

/-- **Whether a local coordinate is a reader slot of the annotated tokens**, as a program. -/
def c1RdMemP : Program (ℕ × (ℕ × I)) Bool (prodBitEncoding NB (prodBitEncoding NB eI)) BB :=
  ltP (natProgram 0) (lengthProgram (filterWithProgram (annP.comp c1PresY) (c1RdTestP lensP)))

theorem c1RdMemP_run (k l : ℕ) (y : I) :
    (c1RdMemP annP lensP).run (k, (l, y)) = decide (k ∈ ecReaders (plusLR (lensP.run y)) (annP.run y)) := by
  rw [← c1RdAny_eq]
  simp only [c1RdMemP, ltP_run, natProgram_run, lengthProgram_run, filterWithProgram_run, Program.comp_run,
    c1PresY, projectSecond_run, c1RdTestP_run]

end Program

/-! ## The prescription program with a reader test -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐊₀" => plusKinds 𝐂 r.program
local notation "𝐖" => 𝐂.plusProgram r.program

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open SymPlGH.Record.Direct.CompileProg (NB BB)

section General

variable {I : Type} {eI : BitEncoding I} (vLP hLP : Program I (List ℕ) eI (listBitEncoding NB))
  (rMemP : Program (ℕ × (ℕ × I)) Bool (prodBitEncoding NB (prodBitEncoding NB eI)) BB)
  (sLP : Program I (List (𝐓𝐃).sorts) eI (listBitEncoding (finTypeBits (𝐓𝐃).sorts)))
  (nAP nNP P0P P1P : Program I ℕ eI NB)

/-- **The prescription read off a local label, as a program, with a reader test**: as `c1PresP`, where whether the
local coordinate is a reader is decided by the program `rMemP`. -/
def c1PresGP (r₁ r₂ r B : ℕ) (hr : 0 < r) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) :
    Program (ℕ × (ℕ × I)) (Option (Fin 𝐭𝐥)) (prodBitEncoding NB (prodBitEncoding NB eI))
      (optionBitEncoding (finBitEncoding 𝐭𝐥)) :=
  let fB := fun (p : Program (ℕ × (ℕ × I)) ℕ (prodBitEncoding NB (prodBitEncoding NB eI)) NB) =>
    (TreePrint.toFinProgram B hB).comp p
  let on := fun (p : Program I ℕ eI NB) => p.comp c1PresY
  let ih := idxOfProgram c1PresK (hLP.comp c1PresY)
  (ofFiniteDomain _ (optionBitEncoding (finBitEncoding 𝐭𝐥)) (c1PresFin X r₁ r₂ r B)).comp
    (((TreePrint.toFinProgram r hr).comp ((projectFirst NB eI).comp (projectSecond NB _))).fanout
      ((c1PresMem vLP).fanout (rMemP.fanout ((c1PresMem hLP).fanout
        ((fB (on nAP)).fanout ((fB (on nNP)).fanout
          ((fB (addP (on P0P) (idxOfProgram c1PresK (vLP.comp c1PresY)))).fanout
            ((fB ih).fanout ((fB (addP (on P1P) ih)).fanout (getDP ih (sLP.comp c1PresY) s₀))))))))))

/-- **The prescription program with a reader test prints the prescription on the local coordinates**, where the
reader test decides membership in `rL`. -/
theorem c1PresGP_run (r₁ r₂ r B : ℕ) (hr : 0 < r) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) (y : I)
    (hA : nAP.run y < B) (hN : nNP.run y < B) (hv : ∀ a < (vLP.run y).length, P0P.run y + a < B)
    (hh : ∀ t < (hLP.run y).length, P1P.run y + t < B) (rL : List ℕ)
    (hR : ∀ (k l : ℕ), rMemP.run (k, (l, y)) = decide (k ∈ rL)) (l : Fin r) (k : ℕ) :
    (c1PresGP X vLP hLP rMemP sLP nAP nNP P0P P1P r₁ r₂ r B hr hB s₀).run (k, ((l : ℕ), y)) =
      c1PresW X r₁ r₂ (nAP.run y) (nNP.run y) (P0P.run y) (P1P.run y) (vLP.run y) rL (hLP.run y)
        (sLP.run y) s₀ l k := by
  have fv : ∀ (n : ℕ) (h : n < B), TreePrint.toFinVal B hB n = ⟨n, h⟩ := fun n h => by
    unfold TreePrint.toFinVal; rw [dite_eq_left_of_eq_true (eq_true h)]
  have fl : TreePrint.toFinVal r hr (l : ℕ) = l := by
    unfold TreePrint.toFinVal; rw [dite_eq_left_of_eq_true (eq_true l.isLt)]
  simp only [c1PresGP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, TreePrint.toFinProgram_run,
    projectFirst_run, projectSecond_run, c1PresMem_run, hR, addP_run, idxOfProgram_run, getDP_run, fl]
  rw [fv _ hA, fv _ hN]
  by_cases hvk : k ∈ vLP.run y
  · have hlt := List.idxOf_lt_length_iff.mpr hvk
    rw [fv _ (hv _ hlt)]
    unfold c1PresFin c1PresW
    simp only [hvk, decide_true, ite_true]
  · by_cases hrk : k ∈ rL
    · by_cases hhk : k ∈ hLP.run y
      · have hlt := List.idxOf_lt_length_iff.mpr hhk
        have h1 := hh _ hlt
        rw [fv _ h1, fv (List.idxOf k (hLP.run y)) (by omega)]
        unfold c1PresFin c1PresW c1NameDecW
        simp only [hvk, hrk, hhk, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
      · unfold c1PresFin c1PresW c1NameDecW
        simp only [hvk, hrk, hhk, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    · unfold c1PresFin c1PresW
      simp only [hvk, hrk, decide_false, Bool.false_eq_true, ite_false]

end General

section Local

variable {I : Type} {eI : BitEncoding I} (lamP : Program I (CExpr (𝐔).signature) eI compressBits)
  (lensP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The annotated tokens of the written-out local tensor, as a program. -/
def c1AnnP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB) :=
  (projectSecond NB (listBitEncoding ecEntB)).comp
    (ecPassP (coLWProgram lensP) ((SymPlGH.Evaluation.Odd.Record.EvenProg.tokensP (R := 𝐔)).comp lamP))

theorem c1AnnP_run (y : I) :
    (c1AnnP X lamP lensP).run y = ecAnn (coLW (lensP.run y)) (lamP.run y) := by
  unfold c1AnnP
  rw [Program.comp_run, ecPassP_run _ _ y (lamP.run y) (by simp)]
  simp only [projectSecond_run, coLWProgram_run]

variable (hLP : Program I (List ℕ) eI (listBitEncoding NB))
  (sLP : Program I (List (𝐓𝐃).sorts) eI (listBitEncoding (finTypeBits (𝐓𝐃).sorts)))
  (nAP nNP P0P P1P : Program I ℕ eI NB)

/-- **The prescription read off a local label, from the written-out local tensor**, as a program: the local variables
and the reader test are read off the annotated tokens of the local tensor printed by `lamP`, at the lengths of the
words printed by `lensP`. -/
def c1PresLP (r₁ r₂ rr B : ℕ) (hr : 0 < rr) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) :
    Program (ℕ × (ℕ × I)) (Option (Fin 𝐭𝐥)) (prodBitEncoding NB (prodBitEncoding NB eI))
      (optionBitEncoding (finBitEncoding 𝐭𝐥)) :=
  c1PresGP X (ecVarsP (c1AnnP X lamP lensP)) hLP (c1RdMemP (c1AnnP X lamP lensP) lensP) sLP nAP nNP P0P P1P
    r₁ r₂ rr B hr hB s₀

/-- **The prescription program from the written-out local tensor at an entry of the disc with seams of the root
prints the prescription read off the local label** (the hypothesis `hpres` of `c1BankVecP_keyLam_win`), when `lamP`
prints the local tensor written out and `lensP` the lengths of the words of the program. -/
theorem c1PresLP_hpres_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (𝐔).letters)} {el : Expr (𝐔).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs))
    (r₁ r₂ rr B : ℕ) (hr : 0 < rr) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) (y : I)
    (hlam : lamP.run y = 𝐟𝐥 l) (hlens : lensP.run y = wordLens 𝐖)
    (hA : nAP.run y < B) (hN : nNP.run y < B) (hv : ∀ a < qs.length, P0P.run y + a < B)
    (hh : ∀ t < (hLP.run y).length, P1P.run y + t < B) :
    ∀ (l' : Fin rr) (k : ℕ), k < Expr.arity el →
      (c1PresLP X lamP lensP hLP sLP nAP nNP P0P P1P r₁ r₂ rr B hr hB s₀).run (k, ((l' : ℕ), y)) =
        c1PresOf tD.E tD.ps (c1CodeF X r₁ r₂ (nNP.run y) (P0P.run y) (entryVarIds (entryVarCounts tD.Δ.family) p))
          (c1NameF X r₁ r₂ (nAP.run y) (nNP.run y) (P1P.run y) (hLP.run y) (sLP.run y) s₀ (offAt tD.E p)) l'
          (k + 1 + offAt tD.E p) := by
  intro l' k hk
  have hann : (c1AnnP X lamP lensP).run y = ecAnn (coLW (wordLens 𝐖)) (𝐟𝐥 l) := by
    rw [c1AnnP_run, hlam, hlens]
  have hq : qs = ecVars (ecAnn (coLW (wordLens 𝐖)) (𝐟𝐥 l)) :=
    vars_eq_ecVars (coLW_valid X (routeTyping X) (concExtra X) 𝐖) (𝐟𝐥 l) hl
  have hrs : readSlots el = ecReaders (plusLR (wordLens 𝐖)) (ecAnn (coLW (wordLens 𝐖)) (𝐟𝐥 l)) :=
    readSlots_eq_ecReaders (coLW_valid X (routeTyping X) (concExtra X) 𝐖)
      (plusLR_valid X (routeTyping X) (concExtra X) 𝐖) (𝐟𝐥 l) hl
  have hvL : (ecVarsP (c1AnnP X lamP lensP)).run y = qs := by rw [ecVarsP_run, hann, hq]
  obtain ⟨hwv, hwj, hwr⟩ := c1Win_root X H h tD hΔ hfam hl
  unfold c1PresLP
  rw [c1PresGP_run X _ hLP _ sLP nAP nNP P0P P1P r₁ r₂ rr B hr hB s₀ y hA hN (by rw [hvL]; exact hv) hh
    (readSlots el) (fun k' l'' => by rw [c1RdMemP_run, hann, hlens, hrs]) l' k, hvL]
  exact c1PresW_eq X r₁ r₂ _ _ _ _ qs (readSlots el) _ _ _ s₀ l' (offAt tD.E p) (Expr.arity el) hwv hwj hwr hk

end Local

end SymPlGH.Paper.Section14Record
