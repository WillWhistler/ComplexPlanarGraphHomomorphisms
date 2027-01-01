module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupMove
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTreeProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg
public import SymPlGH.Paper.Section14PlusDiscFamilySplitProgram

/-! Programs for cup insertion at the rim of a disc and in a symbolic body. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run getDP getDP_run singleProgram singleProgram_run
  appP appP_run addP addP_run subP subP_run ltP ltP_run leP leP_run andBP andBP_run
  orBP orBP_run notP notP_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (X : Program I (List SItem) eI swBits) (n : Program I ℕ eI NB)
    (t : Program I (DTok P) eI (dtokBits P)) (r : Program I (List (DTok P)) eI (dtoksBits P))

namespace CupBodyCode

def frontLen : Program I ℕ eI NB :=
  let tail := (projectSecond NB _).comp t
  let pieces := (projectSecond (listBitEncoding swBits) _).comp tail
  let locals := (projectSecond (optionBitEncoding (spieceBits P)) _).comp pieces
  (projectSecond _ NB).comp locals

theorem frontLen_run (x : I) : (frontLen t).run x = (t.run x).2.2.2.2 := rfl

def firstWord : Program I (List SItem) eI swBits :=
  let words := (projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp t)
  getDP (constant eI NB 0) words []

theorem firstWord_run (x : I) : (firstWord t).run x = (t.run x).2.1.getD 0 [] := by
  simp only [firstWord, getDP_run, constant_run, Program.comp_run, projectFirst_run, projectSecond_run]

def bend : Program I (DTok P) eI (dtokBits P) :=
  let m := sWLenP lens X
  sdtokP (constant eI NB 3) (consP (constant eI swBits []) (singleProgram X))
    (constant eI _ none) (constant eI _ []) (addP m m)

theorem bend_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (bend (P := P) lens X).run x = cupBendTok Cat ws (X.run x) := by
  simp only [bend, cupBendTok, sdtokP_run, constant_run, consP_run, singleProgram_run, addP_run,
    sWLenP_run ws lens X x hl, two_mul]

def finish (out : Program I (List (DTok P)) eI (dtoksBits P)) : Program I (CupScan P) eI (cupScanB P) :=
  out.fanout (constant eI _ ([], 0))

theorem finish_run (out : Program I (List (DTok P)) eI (dtoksBits P)) (x : I) :
    (finish out).run x = (out.run x, [], 0) := rfl

def leg (w : Program I (List SItem) eI swBits) : Program I (DTok P) eI (dtokBits P) :=
  sdtokP (constant eI NB 8) (singleProgram w) (constant eI _ none) (constant eI _ []) (constant eI NB 0)

theorem leg_run (w : Program I (List SItem) eI swBits) (x : I) :
    (leg (P := P) w).run x = (8, [w.run x], none, [], 0) := by
  simp only [leg, sdtokP_run, constant_run, singleProgram_run]

end CupBodyCode

open CupBodyCode

/-- Wrap the original first disc and the new bend in a two-slot body. -/
def cupRimP : Program I (CupScan P) eI (cupScanB P) :=
  let z := takeDTreesP (consP t r)
  let d := (projectFirst (dtoksBits P) (dtoksBits P)).comp z
  let rest := (projectSecond (dtoksBits P) (dtoksBits P)).comp z
  let m := sWLenP lens X
  let h := sdtokP (P := P) (constant eI NB 0) (singleProgram (firstWord t))
    (constant eI _ none) (constant eI _ []) (addP (frontLen t) (addP m m))
  let b := tagTokP (P := P) (eX := eI) 7
  let x := bend (P := P) lens X
  let u := ifProgram (isNatProgram n 0) (consP x (consP b d)) (appP d (consP b (singleProgram x)))
  finish (consP h (consP b (appP u (consP (constant _ _ cupBlank) rest))))

theorem cupRimP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupRimP lens X n t r).run x = cupRim Cat ws (X.run x) (n.run x) (t.run x) (r.run x) := by
  simp only [cupRimP, cupRim, finish_run, consP_run, appP_run, singleProgram_run, constant_run,
    frontLen_run, firstWord_run, tagTokP_run, sdtokP_run, addP_run, bend_run Cat ws lens X x hl,
    sWLenP_run ws lens X x hl, two_mul, ifProgram_run, isNatProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, takeDTreesP_run, decide_eq_true_eq]

/-- Inspect the following disc at a body step, or split the leg at the cut. -/
def cupBodyEditP : Program I (CupScan P) eI (cupScanB P) :=
  let y := getDP (constant eI NB 0) r cupBlank
  let tag := (projectFirst NB _).comp t
  let ytag := (projectFirst NB _).comp y
  let b := tagTokP (P := P) (eX := eI) 7
  let x := bend (P := P) lens X
  let w := firstWord t
  let a := sWLenP lens w
  let z := takeDTreesP r
  let d := (projectFirst (dtoksBits P) (dtoksBits P)).comp z
  let rest := (projectSecond (dtoksBits P) (dtoksBits P)).comp z
  let v := sSplitP W lens w n
  let l := leg (P := P) ((projectFirst swBits swBits).comp v)
  let u := leg (P := P) ((projectSecond swBits swBits).comp v)
  let cut := orBP (ltP n a) (andBP (equal.comp (n.fanout a)) (notP (isNatProgram ytag 7)))
  ifProgram (isNatProgram tag 6)
    (finish (consP b (consP x (consP (constant _ _ cupBlank) r))))
    (ifProgram (isNatProgram tag 7)
      (ifProgram (leP n (frontLen y))
        ((singleProgram b).fanout (r.fanout n))
        ((consP b d).fanout (rest.fanout (subP n (frontLen y)))))
      (ifProgram cut
        (finish (consP l (consP b (consP x (consP u r)))))
        ((singleProgram t).fanout (r.fanout (subP n a)))))

theorem cupBodyEditP_run (x : I) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupBodyEditP W lens X n t r).run x = cupBodyEdit Cat ws (X.run x) (n.run x) (t.run x) (r.run x) := by
  have hl' : lens.run x = wordLens (W.run x) := hw.symm ▸ hl
  simp only [cupBodyEditP, cupBodyEdit, ifProgram_run, finish_run, consP_run, singleProgram_run,
    tagTokP_run, leg_run, bend_run Cat ws lens X x hl, frontLen_run, getDP_run, isNatProgram_run,
    ltP_run, leP_run, orBP_run, andBP_run, notP_run, subP_run, sWLenP_run ws lens (firstWord t) x hl,
    Program.fanout_run, Program.comp_run, equal_run, projectFirst_run, projectSecond_run,
    takeDTreesP_run, sSplitP_run W lens (firstWord t) n x hl', firstWord_run, constant_run, hw,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    sTakeW, sDropW]
  by_cases h₆ : (t.run x).1 = 6
  · simp [h₆]
  · by_cases h₇ : (t.run x).1 = 7 <;> simp [h₆, h₇]


end SymPlGH.Paper.Section14Record
