module

public import SymPlGH.Paper.Section14DecorationsCode
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.Core.CoreNesting

/-!
# The sequence of Lemma 14.47 is computed in polynomial time (Section 14.10)

`slpProgram` is a structured program (`SymPlGH.Complexity.Structured.Program`: a function with a polynomial bound on
its output and an explicit polynomial-time machine) from the code of a diagram to the code of the sequence of the
multiplications: `slpProgram.run D.code = D.slp.map Instr.code` (`slpProgram_run`). It reads the code by maps over
index ranges, look-ups and comparisons, as `slpC` does; it never reads the labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run revProgram revProgram_run flatMapWithProgram flatMapWithProgram_run idxOfProgram idxOfProgram_run natPairP natPairP_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run appP appP_run singleProgram singleProgram_run consP
  consP_run isNatProgram isNatProgram_run addP addP_run subP subP_run)

/-! ## Encodings -/

/-- The encoding of a register. -/
abbrev regB : BitEncoding Reg := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))
/-- The encoding of the code of an instruction. -/
abbrev InstrB : BitEncoding InstrC := prodBitEncoding regB (prodBitEncoding regB (prodBitEncoding BB
  (prodBitEncoding regB BB)))
/-- The encoding of the code of a node. -/
abbrev NodeB : BitEncoding NodeC := prodBitEncoding NB (prodBitEncoding NB NB)
/-- The encoding of the code of a piece. -/
abbrev SegB : BitEncoding SegC := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))
/-- The encoding of the code of a factor. -/
abbrev AtomB : BitEncoding AtomC := prodBitEncoding NB (prodBitEncoding NB BB)
/-- The encoding of the code of a diagram. -/
abbrev DB : BitEncoding DCode := prodBitEncoding (listBitEncoding NodeB) (prodBitEncoding
  (listBitEncoding (listBitEncoding SegB)) (prodBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding AtomB)))
    (prodBitEncoding (listBitEncoding (listBitEncoding AtomB)) (prodBitEncoding (listBitEncoding BB)
      (listBitEncoding (listBitEncoding AtomB))))))

/-! ## Pieces of programs -/

section Pieces

variable {Z : Type} {eZ : BitEncoding Z}

/-- A register from four numbers. -/
def regP (t a b j : Program Z ℕ eZ NB) : Program Z Reg eZ regB := t.fanout (a.fanout (b.fanout j))

@[simp] theorem regP_run (t a b j : Program Z ℕ eZ NB) (z : Z) :
    (regP t a b j).run z = (t.run z, a.run z, b.run z, j.run z) := rfl

/-- An instruction from its parts. -/
def instrP (dst a : Program Z Reg eZ regB) (ia : Program Z Bool eZ BB) (b : Program Z Reg eZ regB)
    (ib : Program Z Bool eZ BB) : Program Z InstrC eZ InstrB := dst.fanout (a.fanout (ia.fanout (b.fanout ib)))

@[simp] theorem instrP_run (dst a : Program Z Reg eZ regB) (ia : Program Z Bool eZ BB) (b : Program Z Reg eZ regB)
    (ib : Program Z Bool eZ BB) (z : Z) :
    (instrP dst a ia b ib).run z = (dst.run z, a.run z, ia.run z, b.run z, ib.run z) := rfl

/-- A fixed register. -/
def cregP (x : Reg) : Program Z Reg eZ regB := constant eZ regB x

@[simp] theorem cregP_run (x : Reg) (z : Z) : (cregP (eZ := eZ) x).run z = x := by simp [cregP]

/-- A fixed truth value. -/
def cboolP (x : Bool) : Program Z Bool eZ BB := constant eZ BB x

@[simp] theorem cboolP_run (x : Bool) (z : Z) : (cboolP (eZ := eZ) x).run z = x := by simp [cboolP]

/-- The first, second, third parts of a code of a factor. -/
def a1P (x : Program Z AtomC eZ AtomB) : Program Z ℕ eZ NB := (projectFirst _ _).comp x
def a2P (x : Program Z AtomC eZ AtomB) : Program Z ℕ eZ NB := (projectFirst _ _).comp ((projectSecond _ _).comp x)
def a3P (x : Program Z AtomC eZ AtomB) : Program Z Bool eZ BB := (projectSecond _ _).comp ((projectSecond _ _).comp x)

@[simp] theorem a1P_run (x : Program Z AtomC eZ AtomB) (z : Z) : (a1P x).run z = (x.run z).1 := rfl
@[simp] theorem a2P_run (x : Program Z AtomC eZ AtomB) (z : Z) : (a2P x).run z = (x.run z).2.1 := rfl
@[simp] theorem a3P_run (x : Program Z AtomC eZ AtomB) (z : Z) : (a3P x).run z = (x.run z).2.2 := rfl

/-- **A product of factors as a program.** -/
def prodCP (t a b : Program Z ℕ eZ NB) (ar : Program (AtomC × Z) Reg (prodBitEncoding AtomB eZ) regB)
    (l : Program Z (List AtomC) eZ (listBitEncoding AtomB)) : Program Z (List InstrC) eZ (listBitEncoding InstrB) :=
  consP (instrP (regP t a b (natProgram 0)) (cregP oneR) (cboolP false) (cregP oneR) (cboolP false))
    (mapWithProgram ((idxsProgram AtomB).comp l)
      (let j : Program (ℕ × Z) ℕ (prodBitEncoding NB eZ) NB := entProgram NB
       let x : Program (ℕ × Z) AtomC (prodBitEncoding NB eZ) AtomB := getDP j (inProgram l) (0, 0, false)
       instrP (regP (inProgram t) (inProgram a) (inProgram b) (addP j (natProgram 1))) (regP (inProgram t) (inProgram a) (inProgram b) j) (cboolP false)
         (ar.comp (x.fanout (projectSecond NB eZ))) (a3P x)))

@[simp] theorem prodCP_run (t a b : Program Z ℕ eZ NB) (ar : Program (AtomC × Z) Reg (prodBitEncoding AtomB eZ) regB)
    (l : Program Z (List AtomC) eZ (listBitEncoding AtomB)) (z : Z) :
    (prodCP t a b ar l).run z = prodInstrC (t.run z) (a.run z) (b.run z) (fun x => ar.run (x, z)) (l.run z) := by
  simp [prodCP, prodInstrC, oneR]

end Pieces

/-! ## The program -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z} (cP : Program Z DCode eZ DB)

/-- The lists of a code. -/
def nodesLP : Program Z (List NodeC) eZ (listBitEncoding NodeB) := (projectFirst _ _).comp cP
def descLP : Program Z (List (List SegC)) eZ (listBitEncoding (listBitEncoding SegB)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp cP)
def transLP : Program Z (List (List (List AtomC))) eZ (listBitEncoding (listBitEncoding (listBitEncoding AtomB))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cP))
def discsLP : Program Z (List (List AtomC)) eZ (listBitEncoding (listBitEncoding AtomB)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cP)))
def seLP : Program Z (List Bool) eZ (listBitEncoding BB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp cP))))
def stLP : Program Z (List (List AtomC)) eZ (listBitEncoding (listBitEncoding AtomB)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp cP))))

@[simp] theorem nodesLP_run (z : Z) : (nodesLP cP).run z = nodesL (cP.run z) := rfl
@[simp] theorem descLP_run (z : Z) : (descLP cP).run z = descL (cP.run z) := rfl
@[simp] theorem transLP_run (z : Z) : (transLP cP).run z = transL (cP.run z) := rfl
@[simp] theorem discsLP_run (z : Z) : (discsLP cP).run z = discsL (cP.run z) := rfl
@[simp] theorem seLP_run (z : Z) : (seLP cP).run z = seL (cP.run z) := rfl
@[simp] theorem stLP_run (z : Z) : (stLP cP).run z = stL (cP.run z) := rfl

/-- The pieces of a node. -/
def descCP (Y : Program Z ℕ eZ NB) : Program Z (List SegC) eZ (listBitEncoding SegB) := getDP Y (descLP cP) []

@[simp] theorem descCP_run (Y : Program Z ℕ eZ NB) (z : Z) : (descCP cP Y).run z = descC (cP.run z) (Y.run z) := rfl

/-- The factors of a transition. -/
def transCP (Y k : Program Z ℕ eZ NB) : Program Z (List AtomC) eZ (listBitEncoding AtomB) :=
  getDP k (getDP Y (transLP cP) []) []

@[simp] theorem transCP_run (Y k : Program Z ℕ eZ NB) (z : Z) :
    (transCP cP Y k).run z = transC (cP.run z) (Y.run z) (k.run z) := rfl

/-- The register of a factor of a transition, in a body. -/
def arCP : Program (AtomC × Z) Reg (prodBitEncoding AtomB eZ) regB :=
  let x : Program (AtomC × Z) AtomC (prodBitEncoding AtomB eZ) AtomB := entProgram AtomB
  ifProgram (isNatProgram (a1P x) 0) (regP (natProgram 0) (a2P x) (natProgram 0) (natProgram 0))
    (regP (natProgram 1) (a2P x) (natProgram 0) (lengthProgram (getDP (a2P x) (inProgram (discsLP cP)) [])))

@[simp] theorem arCP_run (x : AtomC) (z : Z) : (arCP cP).run (x, z) = arC (cP.run z) x := by
  by_cases h : x.1 = 0 <;> simp [arCP, arC, h, List.getD_eq_getElem?_getD]

/-- The register of a factor of the disc `d`, in a body. -/
def discArCP (d : Program Z ℕ eZ NB) : Program (AtomC × Z) Reg (prodBitEncoding AtomB eZ) regB :=
  let x : Program (AtomC × Z) AtomC (prodBitEncoding AtomB eZ) AtomB := entProgram AtomB
  ifProgram (isNatProgram (a1P x) 0) (regP (natProgram 0) (a2P x) (natProgram 0) (natProgram 0))
    (ifProgram (ltP (a2P x) (inProgram d)) (regP (natProgram 1) (a2P x) (natProgram 0) (lengthProgram (getDP (a2P x) (inProgram (discsLP cP)) [])))
      (cregP oneR))

@[simp] theorem discArCP_run (d : Program Z ℕ eZ NB) (x : AtomC) (z : Z) :
    (discArCP cP d).run (x, z) = discArC (cP.run z) (d.run z) x := by
  by_cases h : x.1 = 0 <;> by_cases h' : x.2.1 < d.run z <;>
    simp [discArCP, discArC, h, h', List.getD_eq_getElem?_getD]

end Prog

section Main

/-- The code itself, in a body. -/
abbrev ctxCode {A : Type} (eA : BitEncoding A) {Z : Type} {eZ : BitEncoding Z} (cP : Program Z DCode eZ DB) :
    Program (A × Z) DCode (prodBitEncoding eA eZ) DB := inProgram cP

/-- **The lists of the discs.** -/
def discCodeP : Program DCode (List InstrC) DB (listBitEncoding InstrB) :=
  let cP : Program DCode DCode DB DB := Program.identity DB
  flatMapWithProgram ((idxsProgram _).comp (discsLP cP))
    (prodCP (natProgram 1) (entProgram NB) (natProgram 0) (discArCP (ctxCode NB cP) (entProgram NB))
      (getDP (entProgram NB) (inProgram (discsLP cP)) []))

theorem discCodeP_run (c : DCode) : discCodeP.run c = discCodeC c := by
  simp [discCodeP, discCodeC]

/-- **The transitions.** -/
def transCodeP : Program DCode (List InstrC) DB (listBitEncoding InstrB) :=
  let cP : Program DCode DCode DB DB := Program.identity DB
  flatMapWithProgram ((idxsProgram _).comp (nodesLP cP))
    (let cY : Program (ℕ × DCode) DCode (prodBitEncoding NB DB) DB := ctxCode NB cP
     let Y : Program (ℕ × DCode) ℕ (prodBitEncoding NB DB) NB := entProgram NB
     appP (flatMapWithProgram ((idxsProgram _).comp (descCP cY Y))
        (let cK : Program (ℕ × (ℕ × DCode)) DCode (prodBitEncoding NB (prodBitEncoding NB DB)) DB := inProgram cY
         let Y' : Program (ℕ × (ℕ × DCode)) ℕ (prodBitEncoding NB (prodBitEncoding NB DB)) NB := inProgram Y
         let k : Program (ℕ × (ℕ × DCode)) ℕ (prodBitEncoding NB (prodBitEncoding NB DB)) NB := entProgram NB
         prodCP (natProgram 2) Y' k (arCP cK) (transCP cK Y' k)))
      (prodCP (natProgram 3) Y (natProgram 0) (arCP cY) (getDP Y (stLP cY) [])))

theorem transCodeP_run (c : DCode) : transCodeP.run c = transCodeC c := by
  simp [transCodeP, transCodeC]

section Seg

variable {Z : Type} {eZ : BitEncoding Z} (cP : Program Z DCode eZ DB)

/-- One piece, as a program. -/
def segCP (Y k : Program Z ℕ eZ NB) : Program Z (List InstrC) eZ (listBitEncoding InstrB) :=
  let s : Program Z SegC eZ SegB := getDP k (descCP cP Y) (0, 0, 0, false)
  let tag : Program Z ℕ eZ NB := (projectFirst _ _).comp s
  let Pp : Program Z ℕ eZ NB := (projectFirst _ _).comp ((projectSecond _ _).comp s)
  let rvb : Program Z Bool eZ BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp s))
  let g : Program Z Reg eZ regB := ifProgram (isNatProgram tag 1)
    (ifProgram (ltP Y Pp) (ifProgram (ltP Pp (lengthProgram (nodesLP cP))) (regP (natProgram 6) Pp (natProgram 0) (natProgram 0)) (cregP oneR))
      (cregP oneR)) (cregP oneR)
  let rv : Program Z Bool eZ BB := ifProgram (isNatProgram tag 1) rvb (cboolP false)
  let A : Program Z Reg eZ regB := regP (natProgram 4) Y k (natProgram 0)
  let E : Program Z Reg eZ regB := regP (natProgram 5) Y k (natProgram 0)
  consP (instrP E g rv A (cboolP false))
    (consP (instrP (regP (natProgram 4) Y (addP k (natProgram 1)) (natProgram 0)) (regP (natProgram 2) Y k (lengthProgram (transCP cP Y k)))
        (cboolP false) E (cboolP false))
      (singleProgram (instrP (regP (natProgram 7) Y k (natProgram 0)) (ifProgram rv g (cregP oneR)) rv A (cboolP false))))

theorem segCP_run (Y k : Program Z ℕ eZ NB) (z : Z) :
    (segCP cP Y k).run z = segC (cP.run z) (Y.run z) (k.run z) := by
  simp only [segCP, segC, consP_run, singleProgram_run, instrP_run, regP_run, ifProgram_run, isNatProgram_run, ltP_run, natProgram_run,
    cregP_run, cboolP_run, getDP_run, descCP_run, lengthProgram_run, nodesLP_run, transCP_run, addP_run,
    Program.comp_run]
  set sg := (descC (cP.run z) (Y.run z)).getD (k.run z) (0, 0, 0, false)
  by_cases h1 : sg.1 = 1 <;> by_cases h2 : Y.run z < sg.2.1 <;>
    by_cases h3 : sg.2.1 < (nodesL (cP.run z)).length <;> simp [h1, h2, h3] <;> rfl

/-- One node, as a program. -/
def nodeCP (Y : Program Z ℕ eZ NB) : Program Z (List InstrC) eZ (listBitEncoding InstrB) :=
  consP (instrP (regP (natProgram 4) Y (natProgram 0) (natProgram 0)) (cregP oneR) (cboolP false) (cregP oneR) (cboolP false))
    (appP (flatMapWithProgram ((idxsProgram _).comp (descCP cP Y)) (segCP (inProgram cP) (inProgram Y) (entProgram NB)))
      (singleProgram (instrP (regP (natProgram 6) Y (natProgram 0) (natProgram 0))
        (ifProgram (isNatProgram (lengthProgram (descCP cP Y)) 0) (cregP oneR)
          (regP (natProgram 5) Y (subP (lengthProgram (descCP cP Y)) (natProgram 1)) (natProgram 0)))
        (cboolP false) (cregP oneR) (cboolP false))))

theorem nodeCP_run (Y : Program Z ℕ eZ NB) (z : Z) : (nodeCP cP Y).run z = nodeC (cP.run z) (Y.run z) := by
  simp only [nodeCP, nodeC, consP_run, appP_run, flatMapWithProgram_run, Program.comp_run, idxsProgram_run, descCP_run,
    singleProgram_run, instrP_run, regP_run, natProgram_run, cregP_run, cboolP_run, ifProgram_run, isNatProgram_run, lengthProgram_run, subP_run]
  congr 2
  · apply List.flatMap_congr; intro k _; rw [segCP_run]; rfl
  · by_cases h : (descC (cP.run z) (Y.run z)).length = 0 <;> simp [h]

/-- The key of a piece, in a body. -/
def segKeyCP : Program (SegC × Z) ℕ (prodBitEncoding SegB eZ) NB :=
  let s : Program (SegC × Z) SegC (prodBitEncoding SegB eZ) SegB := entProgram SegB
  ifProgram (isNatProgram ((projectFirst _ _).comp s) 1)
    (natPairP (natProgram 1) (natPairP ((projectFirst _ _).comp ((projectSecond _ _).comp s))
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp s)))))
    (natPairP (natProgram 0) ((projectFirst _ _).comp ((projectSecond _ _).comp s)))

theorem segKeyCP_run (x : SegC) (z : Z) : (segKeyCP (eZ := eZ)).run (x, z) = segKeyC x := by
  by_cases h : x.1 = 1 <;> simp [segKeyCP, segKeyC, h] <;> rfl

/-- The bijection of a slot to the child `ch`, as a program. -/
def mkBP (Y : Program Z ℕ eZ NB) (cc : ℕ) (ch : Program Z ℕ eZ NB) :
    Program Z (List InstrC) eZ (listBitEncoding InstrB) :=
  let ix : Program Z ℕ eZ NB := idxOfProgram (natPairP (natProgram 1) (natPairP Y (natProgram cc))) (mapWithProgram (descCP cP ch) segKeyCP)
  singleProgram (instrP (regP (natProgram 8) Y (natProgram cc) (natProgram 0))
    (ifProgram (isNatProgram (lengthProgram (descCP cP Y)) 0) (cregP oneR)
      (ifProgram (ltP ix (lengthProgram (descCP cP ch))) (regP (natProgram 7) ch ix (natProgram 0)) (cregP oneR)))
    (cboolP false) (cregP oneR) (cboolP false))

/-- The bijection of a slot, as a program. -/
def bCP (Y : Program Z ℕ eZ NB) (cc : ℕ) : Program Z (List InstrC) eZ (listBitEncoding InstrB) :=
  let t : Program Z NodeC eZ NodeB := getDP Y (nodesLP cP) (0, 0, 0)
  let t1 : Program Z ℕ eZ NB := (projectFirst _ _).comp t
  let ta : Program Z ℕ eZ NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  let tb : Program Z ℕ eZ NB := (projectSecond _ _).comp ((projectSecond _ _).comp t)
  let none' : Program Z (List InstrC) eZ (listBitEncoding InstrB) := constant _ _ []
  let r3 := ifProgram (isNatProgram t1 3) (ifProgram (isNatProgram (natProgram cc) 0) (ifProgram (ltP ta Y) (mkBP cP Y cc ta) none') none') none'
  let r2 := ifProgram (isNatProgram t1 2) (ifProgram (isNatProgram (natProgram cc) 1) (ifProgram (ltP tb Y) (mkBP cP Y cc tb) r3) r3) r3
  ifProgram (isNatProgram t1 2) (ifProgram (isNatProgram (natProgram cc) 0) (ifProgram (ltP ta Y) (mkBP cP Y cc ta) r2) r2) r2

theorem ite3 {α : Type*} (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (x y : α) :
    (if a then (if b then (if c then x else y) else y) else y) = if a ∧ b ∧ c then x else y := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

theorem bC_eq (c : DCode) (Y cc : ℕ) : bC c Y cc =
    let t := (nodesL c).getD Y (0, 0, 0)
    let M : ℕ → List InstrC := fun ch => [((8, Y, cc, 0), (if (descC c Y).length = 0 then oneR else
      if ((descC c ch).map segKeyC).idxOf (Nat.pair 1 (Nat.pair Y cc)) < (descC c ch).length then
        (7, ch, ((descC c ch).map segKeyC).idxOf (Nat.pair 1 (Nat.pair Y cc)), 0) else oneR), false, oneR, false)]
    if t.1 = 2 ∧ cc = 0 ∧ t.2.1 < Y then M t.2.1 else
    if t.1 = 2 ∧ cc = 1 ∧ t.2.2 < Y then M t.2.2 else
    if t.1 = 3 ∧ cc = 0 ∧ t.2.1 < Y then M t.2.1 else [] := by
  unfold bC slotC
  dsimp only
  by_cases h1 : ((nodesL c).getD Y (0, 0, 0)).1 = 2 ∧ cc = 0 ∧ ((nodesL c).getD Y (0, 0, 0)).2.1 < Y
  · simp only [h1, and_self, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ((nodesL c).getD Y (0, 0, 0)).1 = 2 ∧ cc = 1 ∧ ((nodesL c).getD Y (0, 0, 0)).2.2 < Y
    · simp only [h2, and_self, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : ((nodesL c).getD Y (0, 0, 0)).1 = 3 ∧ cc = 0 ∧ ((nodesL c).getD Y (0, 0, 0)).2.1 < Y
      · simp only [h3, and_self, ↓reduceIte]
      · simp only [h3, ↓reduceIte]

theorem bCP_run (Y : Program Z ℕ eZ NB) (cc : ℕ) (z : Z) : (bCP cP Y cc).run z = bC (cP.run z) (Y.run z) cc := by
  have hk : ∀ l : List SegC, (l.map fun x => (segKeyCP (eZ := eZ)).run (x, z)) = l.map segKeyC := fun l =>
    List.map_congr_left fun x _ => segKeyCP_run x z
  rw [bC_eq]
  simp only [bCP, mkBP, ifProgram_run, isNatProgram_run, natProgram_run, ltP_run, getDP_run, nodesLP_run, Program.comp_run,
    singleProgram_run, instrP_run, regP_run, cregP_run, cboolP_run, lengthProgram_run, descCP_run, idxOfProgram_run, natPairP_run,
    mapWithProgram_run, hk, constant_run, decide_eq_true_eq, ite3]
  rfl

/-- The bijection of a leaf of the program, as a program. -/
def leafCP (Y : Program Z ℕ eZ NB) : Program Z (List InstrC) eZ (listBitEncoding InstrB) :=
  let st : Program Z ℕ eZ NB := lengthProgram (getDP Y (stLP cP) [])
  ifProgram (isNatProgram ((projectFirst _ _).comp (getDP Y (nodesLP cP) (0, 0, 0))) 1)
    (singleProgram (ifProgram (isNatProgram (lengthProgram (descCP cP Y)) 0)
      (instrP (regP (natProgram 9) Y (natProgram 0) (natProgram 0)) (cregP oneR) (cboolP false) (cregP oneR) (cboolP false))
      (ifProgram (getDP Y (seLP cP) false)
        (instrP (regP (natProgram 9) Y (natProgram 0) (natProgram 0)) (regP (natProgram 6) Y (natProgram 0) (natProgram 0)) (cboolP true)
          (regP (natProgram 3) Y (natProgram 0) st) (cboolP false))
        (instrP (regP (natProgram 9) Y (natProgram 0) (natProgram 0)) (cregP oneR) (cboolP false) (regP (natProgram 3) Y (natProgram 0) st)
          (cboolP false)))))
    (constant _ _ [])

theorem leafCP_run (Y : Program Z ℕ eZ NB) (z : Z) : (leafCP cP Y).run z = leafC (cP.run z) (Y.run z) := by
  unfold leafC
  simp only [leafCP, ifProgram_run, isNatProgram_run, natProgram_run, getDP_run, nodesLP_run, Program.comp_run, singleProgram_run,
    instrP_run, regP_run, cregP_run, cboolP_run, lengthProgram_run, descCP_run, seLP_run, stLP_run, constant_run]
  split_ifs <;> simp_all

end Seg

/-- **The nodes.** -/
def nodesCodeP : Program DCode (List InstrC) DB (listBitEncoding InstrB) :=
  let cP : Program DCode DCode DB DB := Program.identity DB
  flatMapWithProgram (revProgram ((idxsProgram _).comp (nodesLP cP))) (nodeCP (ctxCode NB cP) (entProgram NB))

theorem nodesCodeP_run (c : DCode) : nodesCodeP.run c = nodesCodeC c := by
  simp only [nodesCodeP, nodesCodeC, flatMapWithProgram_run, revProgram_run, Program.comp_run, idxsProgram_run, nodesLP_run,
    Program.identity_run]
  apply List.flatMap_congr; intro Y _; rw [nodeCP_run]; rfl

/-- **The bijections of the slots and of the leaves.** -/
def finalCodeP : Program DCode (List InstrC) DB (listBitEncoding InstrB) :=
  let cP : Program DCode DCode DB DB := Program.identity DB
  flatMapWithProgram ((idxsProgram _).comp (nodesLP cP))
    (appP (appP (bCP (ctxCode NB cP) (entProgram NB) 0) (bCP (ctxCode NB cP) (entProgram NB) 1)) (leafCP (ctxCode NB cP) (entProgram NB)))

theorem finalCodeP_run (c : DCode) : finalCodeP.run c = finalCodeC c := by
  simp only [finalCodeP, finalCodeC, flatMapWithProgram_run, Program.comp_run, idxsProgram_run, nodesLP_run,
    Program.identity_run, appP_run]
  apply List.flatMap_congr; intro Y _; rw [bCP_run, bCP_run, leafCP_run]; rfl

/-- **The sequence of the multiplications of Lemma 14.47, as a program on the code of the diagram.** -/
def slpProgram : Program DCode (List InstrC) DB (listBitEncoding InstrB) :=
  appP (appP (appP discCodeP transCodeP) nodesCodeP) finalCodeP

theorem slpProgram_run_code (c : DCode) : slpProgram.run c = slpC c := by
  simp only [slpProgram, appP_run, discCodeP_run, transCodeP_run, nodesCodeP_run, finalCodeP_run, slpC]

/-- **The sequence of Lemma 14.47 is computed by the program from the code of the diagram.** -/
theorem slpProgram_run (D : RibbonDiagram) : slpProgram.run D.code = D.slp.map Instr.code := by
  rw [slpProgram_run_code, RibbonDiagram.slpC_code]

/-- **The sequence of Lemma 14.47 is computed in polynomial time** from the code of the diagram. -/
theorem slp_polytime : PolytimeComputable DB (listBitEncoding InstrB) slpProgram.run :=
  slpProgram.toPolytimeComputable

end Main

end SymPlGH.Paper.Decorations
