module

public import SymPlGH.Paper.Section14PlusC1CapFold
public import SymPlGH.Paper.Section14PlusC1CupTl

/-!
# The rows of the parts of the pairings of the root, as a program (Lemma 14.36)

The program `capRootKP` folds the rows of the nodes at the leaf zero (`capFoldP`, capped) and takes the keys of the disc
of the root; where the data programs are right and the states fit the cap, it prints the rows of the disc of the root as
keys (`capRootKP_run`). The row at a path is read off the keys (`capKeyAt`, `capKeyAt_enc`): its leaf in `D⁺`, whether
it is of nested caps, and the ports of those (`capKeyLeafP`, `capKeyGroupP`, `capKeyPortsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run RB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rmItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (CP : Cat.Programs)

/-- **The keys of the rows of the disc of the root**, from the capped fold of the rows. -/
def capRootKP (C e : ℕ) : Program I KeyList eI geomKeysBits :=
  (projectFirst geomKeysBits geomKeysBits).comp
    (getDP (rRoot.comp recP)
      ((capFoldP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP C e).comp
        (keyElemsP recP)) ([], []))

/-- **Where the data programs are right and the states fit the cap, the program prints the rows of the disc of the
root as keys.** -/
theorem capRootKP_run (x : I) (C e : ℕ) (hinv : RunInv K (recP.run x))
    (hshape : ExprsTgtShape (recP.run x).exprs)
    (hcloseW : ∀ (i a n p : ℕ), (recP.run x).exprs[i]? = some (ENode.close a n p) → p < (recP.run x).program.length)
    (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear)
    (hdata : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP j x
        ((recP.run x).exprs.getD j (.cup 0)))
    (hdata' : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      CapData Cat K recP offP rmItemsP j x ((recP.run x).exprs.getD j (.cup 0)))
    (hroot : (recP.run x).rootNode < (recP.run x).exprs.length)
    (hw : WrapNodeAt Cat K (recP.run x) (recP.run x).rootNode 0)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP
        x (keyMark (recP.run x)) k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)) + 1) ^ e) :
    (capRootKP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP C e).run x =
      (Record.capRows Cat K (recP.run x) leg cands (recP.run x).rootNode 0).1.map capEncR := by
  simp only [capRootKP, Program.comp_run, getDP_run, projectFirst_run, rRoot_run, keyElemsP_run]
  rw [capFoldP_run Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x _ C e hbound,
    capState_get Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x _ _ le_rfl _ hroot,
    capState_used Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP rmItemsP CP x hinv hshape hcloseW hwt hlin hdata hdata' _ hroot (keyMark_root _) ⟨0, hw⟩]
  rfl

/-! ## The row at a path -/

/-- The default key. -/
def capKDflt : List Step × OccKey := ([], (0, [], 0))

/-- **The row at the path `Q`**, read off the keys: the first key at `Q`, decoded. -/
def capKeyAt (ks : KeyList) (Q : List Step) : CapRow :=
  capDecK ((ks.filter fun k => decide (k.1 = Q)).getD 0 capKDflt)

theorem capKeyAt_enc (rows : List CapRow) (Q : List Step) (h : ∃ c ∈ rows, c.1 = Q) :
    ∃ c ∈ rows, c.1 = Q ∧ capKeyAt (rows.map capEncR) Q = c := by
  induction rows with
  | nil => obtain ⟨c, hc, -⟩ := h; simp at hc
  | cons c rows ih =>
      by_cases hq : c.1 = Q
      · refine ⟨c, List.mem_cons_self .., hq, ?_⟩
        have e := capDecK_enc c
        simp only [capEncR] at e
        simp only [capKeyAt, List.map_cons, List.filter_cons, capEncR, hq, decide_true, ite_true, List.getD_cons_zero]
        rw [← hq]; exact e
      · obtain ⟨c', hc', hq'⟩ := h
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact absurd hq' hq
        obtain ⟨c'', h1, h2, h3⟩ := ih ⟨c', hc', hq'⟩
        refine ⟨c'', List.mem_cons_of_mem _ h1, h2, ?_⟩
        have hne : (capEncR c).1 ≠ Q := by simpa [capEncR] using hq
        simpa [capKeyAt, List.filter_cons, hne] using h3

section Prog

variable {J : Type} {eJ : BitEncoding J}

/-- The key at a path, as a program. -/
def capKeyAtKP (ks : Program J KeyList eJ geomKeysBits) (Q : Program J (List Step) eJ stepsBits) :
    Program J (List Step × OccKey) eJ keyB :=
  getDP (natProgram 0) (CoreProg.filterWithProgram ks
    (coPathEqP ((projectFirst stepsBits wrapKeyBits).comp (entProgram (eI := eJ) keyB)) (inProgram Q))) capKDflt

theorem capKeyAtKP_run (ks : Program J KeyList eJ geomKeysBits) (Q : Program J (List Step) eJ stepsBits) (z : J) :
    capDecK ((capKeyAtKP ks Q).run z) = capKeyAt (ks.run z) (Q.run z) := by
  simp only [capKeyAtKP, getDP_run, natProgram_run, CoreProg.filterWithProgram_run, coPathEqP_run,
    Program.comp_run, projectFirst_run, entProgram_run, inProgram_run, capKeyAt]
  congr 2


/-- The leaf in `D⁺` of a key, as a program. -/
def capKeyLeafP (k : Program J (List Step × OccKey) eJ keyB) : Program J ℕ eJ NB :=
  (projectFirst NB NB).comp (unpairProgram.comp ((projectSecond _ NB).comp ((projectSecond NB _).comp
    ((projectSecond stepsBits wrapKeyBits).comp k))))

/-- Whether a key is of nested caps, as a program. -/
def capKeyGroupP (k : Program J (List Step × OccKey) eJ keyB) : Program J Bool eJ BB :=
  isNatProgram ((projectFirst NB _).comp ((projectSecond stepsBits wrapKeyBits).comp k)) 2

/-- The ports of the nested caps of a key, as a program. -/
def capKeyPortsP (k : Program J (List Step × OccKey) eJ keyB) : Program J (List (ℕ × Bool)) eJ RB :=
  mapWithProgram ((projectFirst _ NB).comp ((projectSecond NB _).comp ((projectSecond stepsBits wrapKeyBits).comp k)))
    (((projectFirst NB NB).comp (entProgram (eI := eJ) (prodBitEncoding NB NB))).fanout
      (isNatProgram ((projectSecond NB NB).comp (entProgram (eI := eJ) (prodBitEncoding NB NB))) 1))

theorem capKeyFields_run (k : Program J (List Step × OccKey) eJ keyB) (z : J) :
    (capKeyLeafP k).run z = (capDecK (k.run z)).2.1 ∧
      ((capKeyGroupP k).run z = true → (capDecK (k.run z)).2.2 = some ((capKeyPortsP k).run z)) ∧
      ((capKeyGroupP k).run z = false → (capDecK (k.run z)).2.2 = none) := by
  refine ⟨by simp [capKeyLeafP, capDecK, unpairProgram_run], fun h => ?_, fun h => ?_⟩
  · by_cases h' : (k.run z).2.1 = 2
    · simp only [capDecK, h', ite_true, capKeyPortsP, capPortsDec, mapWithProgram_run, entProgram_run,
        isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        Option.some.injEq]
      exact List.map_congr_left (fun a _ => by congr 1)
    · simp [capKeyGroupP, isNatProgram_run, h'] at h
  · by_cases h' : (k.run z).2.1 = 2
    · simp [capKeyGroupP, isNatProgram_run, h'] at h
    · simp [capDecK, h']

end Prog

end SymPlGH.Paper.Section14Composite
