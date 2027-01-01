module

public import SymPlGH.Paper.Section14RecordProgramOpsReroot

/-!
# The machines of the re-rooting fold (proof of Lemma 14.23)

The four rules of the re-rooting fold (`rrEqF`, `rrCrossF` and the leaves) as machines (`rrAlg`), with the base
`b` and the corner name `k` as the threaded state, which no rule changes. The fold is `rrTree` (`rrAlg_tree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  dropP dropP_run idxOfProgram idxOfProgram_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run notP notP_run
  addP addP_run ltP ltP_run)

theorem findIdx_eq_idxOf_ones {α : Type} (p : α → Bool) : ∀ l : List α,
    l.findIdx p = (l.map fun a => if p a then 1 else 0).idxOf 1
  | [] => rfl
  | a :: l => by
      rw [List.findIdx_cons, List.map_cons]
      by_cases h : p a
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false, cond_false]
        rw [List.idxOf_cons_ne _ (by decide), findIdx_eq_idxOf_ones p l]

/-- The encoding of a value of the re-rooting fold. -/
abbrev rrVBits : BitEncoding RrV := prodBitEncoding LNB (prodBitEncoding BB (prodBitEncoding LNB LNB))

/-- The encoding of the base and the corner name. -/
abbrev rrSBits : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB

section Parts

variable {I : Type} {eI : BitEncoding I}

/-- A value from programs of its parts. -/
def mkRrP (a : Program I (List ℕ) eI LNB) (h : Program I Bool eI BB) (P S : Program I (List ℕ) eI LNB) :
    Program I RrV eI rrVBits := a.fanout (h.fanout (P.fanout S))

@[simp] theorem mkRrP_run (a : Program I (List ℕ) eI LNB) (h : Program I Bool eI BB) (P S : Program I (List ℕ) eI LNB)
    (i : I) : (mkRrP a h P S).run i = (a.run i, h.run i, P.run i, S.run i) := rfl

/-- The tokens of a value. -/
def rrA (v : Program I RrV eI rrVBits) : Program I (List ℕ) eI LNB := (projectFirst LNB _).comp v
/-- The corner leaf test of a value. -/
def rrH (v : Program I RrV eI rrVBits) : Program I Bool eI BB := (projectFirst BB _).comp ((projectSecond LNB _).comp v)
/-- The tokens before `H` of a value. -/
def rrPre (v : Program I RrV eI rrVBits) : Program I (List ℕ) eI LNB :=
  (projectFirst LNB LNB).comp ((projectSecond BB _).comp ((projectSecond LNB _).comp v))
/-- The tokens after `H` of a value. -/
def rrSuf (v : Program I RrV eI rrVBits) : Program I (List ℕ) eI LNB :=
  (projectSecond LNB LNB).comp ((projectSecond BB _).comp ((projectSecond LNB _).comp v))

@[simp] theorem rrA_run (v : Program I RrV eI rrVBits) (i : I) : (rrA v).run i = (v.run i).1 := rfl
@[simp] theorem rrH_run (v : Program I RrV eI rrVBits) (i : I) : (rrH v).run i = (v.run i).2.1 := rfl
@[simp] theorem rrPre_run (v : Program I RrV eI rrVBits) (i : I) : (rrPre v).run i = (v.run i).2.2.1 := rfl
@[simp] theorem rrSuf_run (v : Program I RrV eI rrVBits) (i : I) : (rrSuf v).run i = (v.run i).2.2.2 := rfl

end Parts

/-- The list of numbers of a list of programs. -/
def numsP {I : Type} {eI : BitEncoding I} : List (Program I ℕ eI NB) → Program I (List ℕ) eI LNB
  | [] => constant _ LNB []
  | x :: xs => SymPlGH.Evaluation.Odd.Record.EvenProg.consP x (numsP xs)

@[simp] theorem numsP_run {I : Type} {eI : BitEncoding I} :
    ∀ (xs : List (Program I ℕ eI NB)) (i : I), (numsP xs).run i = xs.map fun x => x.run i
  | [], _ => rfl
  | x :: xs, i => by simp [numsP, numsP_run xs i]

/-- The number of a passage. -/
def boolNatP {I : Type} {eI : BitEncoding I} (b : Program I Bool eI BB) : Program I ℕ eI NB :=
  ifProgram b (natProgram 1) (natProgram 0)

@[simp] theorem boolNatP_run {I : Type} {eI : BitEncoding I} (b : Program I Bool eI BB) (i : I) :
    (boolNatP b).run i = (b.run i).toNat := by simp [boolNatP]; cases b.run i <;> rfl

/-! ## The rules -/

/-- The machine of the rule at an equality tensor. -/
def rrEqP : Program (List RrV × (ℕ × ℕ)) (RrV × (ℕ × ℕ)) (prodBitEncoding (listBitEncoding rrVBits) rrSBits)
    (prodBitEncoding rrVBits rrSBits) :=
  let e := prodBitEncoding (listBitEncoding rrVBits) rrSBits
  let vs : Program _ (List RrV) e (listBitEncoding rrVBits) := projectFirst _ rrSBits
  let n : Program _ ℕ e NB := lengthProgram vs
  let j : Program _ ℕ e NB := idxOfProgram (natProgram 1) (mapWithProgram vs (ifProgram (rrH (entProgram rrVBits)) (natProgram 1) (natProgram 0)))
  let raws : Program _ (List (List ℕ)) e (listBitEncoding LNB) := (mapFramedList (rrA (Program.identity rrVBits))).comp vs
  let E : Program _ (List ℕ) e LNB := numsP [natProgram 0, n]
  let raw : Program _ (List ℕ) e LNB := appP E (flattenProgram raws)
  let v : Program _ RrV e rrVBits := getDP j vs ([], false, [], [])
  (ifProgram (ltP j n)
    (mkRrP raw (constant _ BB true) (appP (appP (rrPre v) E) (flattenProgram (dropP (addP j (natProgram 1)) raws)))
      (appP (flattenProgram (takeP j raws)) (rrSuf v)))
    (mkRrP raw (constant _ BB false) (constant _ LNB []) (constant _ LNB []))).fanout (projectSecond _ rrSBits)

theorem rrEqP_run (vs : List RrV) (s : ℕ × ℕ) : rrEqP.run (vs, s) = (rrEqF vs s.1 s.2, s) := by
  have hj : (vs.map fun v => if v.2.1 then 1 else 0).idxOf 1 = vs.findIdx fun v => v.2.1 :=
    (findIdx_eq_idxOf_ones _ vs).symm
  simp only [rrEqP, rrEqF, Program.fanout_run, ifProgram_run, ltP_run, idxOfProgram_run, natProgram_run, mapWithProgram_run, rrH_run,
    entProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, mkRrP_run,
    appP_run, numsP_run, flattenProgram_run, mapFramedList_run, rrA_run, Program.identity_run, constant_run, rrPre_run,
    rrSuf_run, getDP_run, dropP_run, takeP_run, addP_run, List.map_cons, List.map_nil]
  have hm : (vs.map fun v : RrV => if v.2.1 = true then 1 else 0) = vs.map fun v => if v.2.1 then 1 else 0 := rfl
  have hA : (rrA (Program.identity rrVBits)).run = (Prod.fst : RrV → List ℕ) := rfl
  rw [hj, hA]
  simp only [decide_eq_true_eq]
  split_ifs <;> simp [List.map_drop, List.map_take]

/-- The machine of the rule at a crossing. -/
def rrCrossP : Program ((ℕ × ℕ × Bool) × RrV × (ℕ × ℕ)) (RrV × (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding rrVBits rrSBits))
    (prodBitEncoding rrVBits rrSBits) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding rrVBits rrSBits)
  let key : Program _ ℕ e NB := (projectFirst NB _).comp (projectFirst _ _)
  let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let v : Program _ RrV e rrVBits := (projectFirst rrVBits rrSBits).comp (projectSecond _ _)
  let s : Program _ (ℕ × ℕ) e rrSBits := (projectSecond rrVBits rrSBits).comp (projectSecond _ _)
  let b : Program _ ℕ e NB := (projectFirst NB NB).comp s
  (mkRrP (appP (numsP [natProgram 1, key, p, boolNatP inv]) (rrA v)) (rrH v)
    (appP (rrPre v) (numsP [natProgram 1, addP b key, p, boolNatP (notP inv)])) (rrSuf v)).fanout s

theorem rrCrossP_run (f : ℕ × ℕ × Bool) (v : RrV) (s : ℕ × ℕ) :
    rrCrossP.run (f, v, s) = (rrCrossF f.1 f.2.1 f.2.2 v s.1, s) := by
  simp [rrCrossP, rrCrossF]

/-- The machine of the rule at a readout leaf. -/
def rrReadoutP : Program ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) (RrV × (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) rrSBits)
    (prodBitEncoding rrVBits rrSBits) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) rrSBits
  let f := projectFirst (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) rrSBits
  let x1 : Program _ ℕ e NB := (projectFirst NB _).comp f
  let x2 : Program _ ℕ e NB := (projectFirst NB _).comp ((projectSecond NB _).comp f)
  let x3 : Program _ ℕ e NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  let x4 : Program _ ℕ e NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  (mkRrP (numsP [natProgram 2, x1, x2, x3, x4]) (constant _ BB false) (constant _ LNB []) (constant _ LNB [])).fanout
    (projectSecond _ rrSBits)

/-- The machine of the rule at a corner leaf. -/
def rrCornerP : Program (ℕ × (ℕ × ℕ)) (RrV × (ℕ × ℕ)) (prodBitEncoding NB rrSBits) (prodBitEncoding rrVBits rrSBits) :=
  let c : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB rrSBits) NB := projectFirst NB rrSBits
  let k : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB rrSBits) NB := (projectSecond NB NB).comp (projectSecond NB _)
  (mkRrP (numsP [natProgram 3, c]) (eqP c k) (constant _ LNB []) (constant _ LNB [])).fanout (projectSecond NB rrSBits)

/-- **The re-rooting fold**, with its machines. -/
def rrAlg : FoldAlg RrV (ℕ × ℕ) rrVBits rrSBits where
  v₀ := ([3, 0], false, [], [])
  eqP := rrEqP
  crossProgram := rrCrossP
  readoutP := rrReadoutP
  cornerP := rrCornerP

mutual
/-- **The fold of the machines is the re-rooting fold.** -/
theorem rrAlg_tree (b k : ℕ) : ∀ t : RTree, rrAlg.tree t (b, k) = (rrTree b k t, (b, k))
  | .equality cs => by
      rw [FoldAlg.tree, rrAlg_forest b k cs]
      show rrEqP.run _ = _
      rw [rrEqP_run]; rfl
  | .crossing key p inv c => by
      rw [FoldAlg.tree, rrAlg_tree b k c]
      show rrCrossP.run _ = _
      rw [rrCrossP_run]; rfl
  | .readout key m p d => by simp [FoldAlg.tree, rrAlg, rrReadoutP, rrTree]
  | .corner c => by simp [FoldAlg.tree, rrAlg, rrCornerP, rrTree]; congr

theorem rrAlg_forest (b k : ℕ) : ∀ cs : RForest, rrAlg.forest cs (b, k) = (rrForest b k cs, (b, k))
  | .nil => rfl
  | .cons t rest => by
      simp only [FoldAlg.forest, rrAlg_tree b k t, rrAlg_forest b k rest, rrForest]
end

end SymPlGH.Paper.Section14Record
