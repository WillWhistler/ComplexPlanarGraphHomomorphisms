module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupMove
public import SymPlGH.Paper.Section14PlusDiscFamilyPortCode
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTreeProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg

/-!
# Insertion inside a symbolic disc

The interior step updates the stored width and descends past a local tensor
or a crossing, wraps a bend, or updates one side of a pairing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run orBP orBP_run leP leP_run addP addP_run subP subP_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (Cat : PlusCatalogue P) (ws : WordProgram)
  (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (X : Program I (List SItem) eI swBits) (n : Program I ℕ eI NB)
  (t : Program I (DTok P) eI (dtokBits P)) (r : Program I (List (DTok P)) eI (dtoksBits P))

/-- Replace the cut on the selected side of a pairing by the cup string. -/
def cupInteriorReplaceP (w : Program I (List SItem) eI swBits) :
    Program I (List SItem) eI swBits :=
  let s := sSplitP W lens w n
  appP (appP ((projectFirst swBits swBits).comp s) (sCupStrP X))
    ((projectSecond swBits swBits).comp s)

theorem cupInteriorReplaceP_run (w : Program I (List SItem) eI swBits) (x : I)
    (hw : W.run x = Cat.plusProgram ws) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupInteriorReplaceP W lens X n w).run x = cupReplace Cat ws (w.run x) (X.run x) (n.run x) := by
  have hlen : lens.run x = wordLens (W.run x) := by rw [hw, hl]
  simp only [cupInteriorReplaceP, appP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    sSplitP_run W lens w n x hlen, hw, sCupStrP_run, cupReplace, sTakeW, sDropW]

/-- Compute one interior insertion step from a token and its unread suffix. -/
def cupInteriorP : Program I (CupScan P) eI (cupScanB P) :=
  let tag := (projectFirst NB _).comp t
  let rest := (projectSecond NB _).comp t
  let strs := (projectFirst (listBitEncoding swBits) _).comp rest
  let more := (projectSecond (listBitEncoding swBits) _).comp rest
  let piece := (projectFirst (optionBitEncoding (spieceBits P)) _).comp more
  let last := (projectSecond (optionBitEncoding (spieceBits P)) _).comp more
  let loc := (projectFirst _ NB).comp last
  let len := (projectSecond _ NB).comp last
  let num := fun i => constant eI NB i
  let str := fun i => getDP (num i) strs []
  let p := str 0
  let L := str 1
  let Y := str 2
  let R := str 3
  let width := sWLenP lens
  let twice := fun w => natMulProgram (num 2) (width w)
  let m := addP len (twice X)
  let h := sdtokP tag strs piece loc m
  let z := takeDTreesP r
  let sub := subP n (width L)
  let descend := (consP h ((projectFirst _ _).comp z)).fanout
    (((projectSecond _ _).comp z).fanout (ifProgram (isNatProgram tag 1) n sub))
  let empty := constant eI swBits []
  let bend := sdtokP (P := P) (num 3) (consP empty (singleProgram X))
    (constant _ _ none) (constant _ _ []) (twice X)
  let wrap := sdtokP (P := P) (num 2) (consP empty (singleProgram L))
    (constant _ _ none) (constant _ _ []) m
  let ident := sdtokP (P := P) (num 10) (singleProgram L)
    (constant _ _ none) (constant _ _ []) (num 0)
  let around := (consP wrap (consP ident (consP bend r))).fanout
    ((constant _ (dtoksBits P) []).fanout (num 0))
  let left := leP n (width L)
  let L' := ifProgram left (cupInteriorReplaceP W lens X n L) L
  let R' := ifProgram left R (cupInteriorReplaceP W lens X sub R)
  let pair := sdtokP (num 4) (consP p (consP L' (consP Y (singleProgram R')))) piece
    (constant _ _ []) (addP (width L') (width R'))
  let paired := (singleProgram pair).fanout (r.fanout (ifProgram left n (addP n (twice Y))))
  let next := (singleProgram h).fanout (r.fanout n)
  ifProgram (orBP (isNatProgram tag 1) (isNatProgram tag 2)) descend
    (ifProgram (isNatProgram tag 3) around (ifProgram (isNatProgram tag 4) paired next))

theorem cupInteriorP_run (x : I) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupInteriorP W lens X n t r).run x =
      cupInterior Cat ws (X.run x) (n.run x) (t.run x) (r.run x) := by
  simp only [cupInteriorP, ifProgram_run, orBP_run, isNatProgram_run, Bool.or_eq_true, decide_eq_true_eq,
    Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, takeDTreesP_run,
    consP_run, singleProgram_run, sdtokP_run, getDP_run, constant_run, natMulProgram_run, addP_run,
    subP_run, leP_run, sWLenP_run ws lens _ x hl, cupInteriorReplaceP_run Cat ws W lens X _ _ x hw hl,
    cupInterior, cupBendTok]
  split_ifs <;> first | rfl | simp_all

end SymPlGH.Paper.Section14Record
