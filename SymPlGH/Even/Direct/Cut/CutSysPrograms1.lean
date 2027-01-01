module

public import SymPlGH.Even.Direct.Cut.CutSystemC
public import SymPlGH.Even.Direct.Cut.CutFactorProgram
public import SymPlGH.Even.Direct.Cut.CutBuildNF
public import SymPlGH.Even.Direct.JoinLeafProgram
public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Even.Direct.PieceFoldPrograms

/-!
# The small programs of the band system of the cut graph

Lemma 14.23 (the interval calculation from numbers). The codes of the transitions are printed by their
codes (`actCodeProgram`, `constCodeProgram`); the image of the first number of a piece and the image of a coordinate under the
first piece containing it (`firstImgProgram`, `mapAtC`, `mapAtProgram`); the prefix of a port at the cap of its ribbon by the first
key naming the port (`capPrefixF`, `capPrefixCP`); the end at a number of the context of a recipe (`endAtCP`); and the
code of a piece of the joins of an owner from its numbers (`ownerCodeProgram`, `ownerCodeProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run andP andP_run eqP eqP_run optCase optCase_run CPB cPsB
  cpD cpI cpL cpR cpC cpD_run cpI_run cpL_run cpR_run cpC_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run subP subP_run ltP ltP_run
  leP leP_run notP notP_run)
open SymPlGH.Record.Direct.JoinProg (PieceB jCtxB cNret cNret_run retainedAtCProgram retainedAtCProgram_run
  retainedAtC)

section Small

variable {I : Type} {eI : BitEncoding I}

/-- **A transition multiplying by a group term, toggled or not**, printed by its code. -/
def actCodeProgram (b : Program I Bool eI BB) (g : Program I AccTerm eI accTermBits) : Program I CutCode eI cutCodeBits :=
  Program.ofEncodedWord cutCodeBits ((encodeAsBits CCB).comp ((natProgram 0).fanout (b.fanout (g.fanout
    ((constant eI (prodBitEncoding NB BB) (0, false)).fanout (constant eI (prodBitEncoding NB NB) (0, 0)))))))
    (fun i => .act (b.run i) (g.run i)) fun _ => rfl

/-- Running the program `actCodeProgram b g` on `i` returns `.act (b.run i) (g.run i)`. -/
@[simp] theorem actCodeProgram_run (b : Program I Bool eI BB) (g : Program I AccTerm eI accTermBits) (i : I) :
    (actCodeProgram b g).run i = .act (b.run i) (g.run i) := rfl

/-- **A constant transition**, printed by its code. -/
def constCodeProgram (a : Program I Letter eI (prodBitEncoding NB BB)) (st : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) :
    Program I CutCode eI cutCodeBits :=
  Program.ofEncodedWord cutCodeBits ((encodeAsBits CCB).comp ((natProgram 1).fanout ((constant eI BB false).fanout
    ((constant eI accTermBits .one).fanout (a.fanout st))))) (fun i => .const (a.run i) (st.run i)) fun _ => rfl

/-- Running the program `constCodeProgram a st` on `i` returns `.const (a.run i) (st.run i)`. -/
@[simp] theorem constCodeProgram_run (a : Program I Letter eI (prodBitEncoding NB BB))
    (st : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I) :
    (constCodeProgram a st).run i = .const (a.run i) (st.run i) := rfl

/-- The equality of two tests. -/
def beqBP (x y : Program I Bool eI BB) : Program I Bool eI BB := ifProgram x y (notP y)

/-- Running the program `beqBP x y` on `i` returns `(x.run i == y.run i)`. -/
@[simp] theorem beqBP_run (x y : Program I Bool eI BB) (i : I) : (beqBP x y).run i = (x.run i == y.run i) := by
  unfold beqBP
  rw [ifProgram_run, notP_run]
  cases x.run i <;> cases y.run i <;> rfl

/-- The equality of two oriented ports. -/
def portEqProgram (q q' : Program I (ℕ × Bool) eI PB) : Program I Bool eI BB :=
  andP (eqP ((projectFirst NB BB).comp q) ((projectFirst NB BB).comp q'))
    (beqBP ((projectSecond NB BB).comp q) ((projectSecond NB BB).comp q'))

/-- Comparing both components of two pairs decides their equality. -/
theorem beq_pair (a b : ℕ × Bool) : (decide (a.1 = b.1) && (a.2 == b.2)) = decide (a = b) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases a2 <;> cases b2 <;> simp

/-- Running the program `portEqProgram q q'` on `i` returns `decide (q.run i = q'.run i)`. -/
@[simp] theorem portEqProgram_run (q q' : Program I (ℕ × Bool) eI PB) (i : I) :
    (portEqProgram q q').run i = decide (q.run i = q'.run i) := by
  unfold portEqProgram
  rw [andP_run, eqP_run, beqBP_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run]
  exact beq_pair _ _

/-- **The image of the first number of a piece.** -/
def firstImgProgram (q : Program I Piece eI PieceB) : Program I ℕ eI NB :=
  addP (JoinProg.pSnd q) (ifProgram (JoinProg.pRev q) (subP (JoinProg.pLen q) (natProgram 1)) (natProgram 0))

/-- Running the program `firstImgProgram q` on `i` returns `firstImg (q.run i)`. -/
@[simp] theorem firstImgProgram_run (q : Program I Piece eI PieceB) (i : I) : (firstImgProgram q).run i = firstImg (q.run i) := by
  simp only [firstImgProgram, addP_run, ifProgram_run, subP_run, natProgram_run, JoinProg.pSnd_run, JoinProg.pRev_run,
    JoinProg.pLen_run, firstImg]

end Small

/-! ## The image of a coordinate under the first piece containing it -/

section MapAt

variable {B : Type}

/-- The image of a coordinate under the first coded piece containing it, in closed form. -/
def mapAtC (ps : List (CPiece B)) (x : ℕ) : ℕ :=
  match (ps.filter fun q => decide (q.1.1 ≤ x ∧ x < q.1.1 + q.1.2.2.1)).head? with
  | some q => q.1.2.1 + if q.1.2.2.2 then q.1.2.2.1 - 1 - (x - q.1.1) else x - q.1.1
  | none => 0

/-- The head of a filtered list is the first member satisfying the predicate. -/
theorem head?_filter {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).head? = l.find? p
  | [] => rfl
  | a :: l => by
      by_cases h : p a = true
      · simp [h]
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
        exact head?_filter p l

/-- The map at a position is its numeric form. -/
theorem mapAt_eqC (ps : List (CPiece B)) (x : ℕ) : mapAt ps x = mapAtC ps x := by
  unfold mapAt mapAtC
  have hp : (fun q : CPiece B => decide (InIv x (cdom q))) = fun q => decide (q.1.1 ≤ x ∧ x < q.1.1 + q.1.2.2.1) :=
    rfl
  rw [hp, ← head?_filter]
  cases h : (ps.filter fun q => decide (q.1.1 ≤ x ∧ x < q.1.1 + q.1.2.2.1)).head? with
  | none => rfl
  | some q =>
      have hm := List.mem_of_mem_head? h
      have hq := (List.mem_filter.mp hm).2
      simp only [decide_eq_true_eq] at hq
      simp only [Option.bind_some, pieceAt, ite_eq_left hq, Option.getD_some]

end MapAt

section MapAtP

variable {I : Type} {eI : BitEncoding I}

/-- Whether a coordinate lies in the domain of a coded piece, input `(piece, input)`. -/
def inDomProgram (x : Program I ℕ eI NB) :
    Program (CPiece CutCode × I) Bool (prodBitEncoding (CPB cutCodeBits) eI) BB :=
  let q : Program (CPiece CutCode × I) (CPiece CutCode) _ (CPB cutCodeBits) := entProgram _
  andP (leP (cpD q) (inProgram x)) (ltP (inProgram x) (addP (cpD q) (cpL q)))

/-- Running the program `inDomProgram x` on `(q, i)` returns `decide (q.1.1 ≤ x.run i ∧ x.run i < q.1.1 +
q.1.2.2.1)`. -/
@[simp] theorem inDomProgram_run (x : Program I ℕ eI NB) (q : CPiece CutCode) (i : I) :
    (inDomProgram x).run (q, i) = decide (q.1.1 ≤ x.run i ∧ x.run i < q.1.1 + q.1.2.2.1) := by
  simp [inDomProgram]
  rfl

/-- The image of a coordinate under a coded piece containing it, input `(piece, input)`. -/
def imgAtProgram (x : Program I ℕ eI NB) :
    Program (CPiece CutCode × I) ℕ (prodBitEncoding (CPB cutCodeBits) eI) NB :=
  let q : Program (CPiece CutCode × I) (CPiece CutCode) _ (CPB cutCodeBits) := entProgram _
  addP (cpI q) (ifProgram (cpR q) (subP (subP (cpL q) (natProgram 1)) (subP (inProgram x) (cpD q))) (subP (inProgram x) (cpD q)))

/-- Running the program `imgAtProgram x` on `(q, i)` returns the value of `q.1.2.1` given in the
statement. -/
@[simp] theorem imgAtProgram_run (x : Program I ℕ eI NB) (q : CPiece CutCode) (i : I) :
    (imgAtProgram x).run (q, i) =
      q.1.2.1 + if q.1.2.2.2 then q.1.2.2.1 - 1 - (x.run i - q.1.1) else x.run i - q.1.1 := by
  simp only [imgAtProgram, addP_run, ifProgram_run, subP_run, natProgram_run, cpI_run, cpR_run, cpL_run, cpD_run, entProgram_run, inProgram_run]

/-- **The image of a coordinate under the first coded piece containing it as a program.** -/
def mapAtProgram (ps : Program I (List (CPiece CutCode)) eI (cPsB cutCodeBits)) (x : Program I ℕ eI NB) :
    Program I ℕ eI NB :=
  optCase ((selectOptionalFramedList (CPB cutCodeBits)).comp ((natProgram 0).fanout (filterWithProgram ps (inDomProgram x))))
    ((0, 0, 0, false), idCode) (imgAtProgram x) (natProgram 0)

/-- Running the program `mapAtProgram ps x` on `i` returns `mapAt (ps.run i) (x.run i)`. -/
@[simp] theorem mapAtProgram_run (ps : Program I (List (CPiece CutCode)) eI (cPsB cutCodeBits)) (x : Program I ℕ eI NB)
    (i : I) : (mapAtProgram ps x).run i = mapAt (ps.run i) (x.run i) := by
  rw [mapAt_eqC]
  unfold mapAtProgram mapAtC
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, natProgram_run, selectOptionalFramedList_run, filterWithProgram_run,
    inDomProgram_run, ← List.head?_eq_getElem?]
  cases (List.filter (fun q : CPiece CutCode => decide (q.1.1 ≤ x.run i ∧ x.run i < q.1.1 + q.1.2.2.1))
    (ps.run i)).head? with
  | none => rfl
  | some q => exact imgAtProgram_run x q i

end MapAtP

/-! ## The prefixes at the caps of the ribbons -/

section Caps

/-- **The prefix of a port at the cap of its ribbon by the first key naming the port**, on the codes of the keys. -/
def capPrefixF (keys : List (ℕ × KeyOrigin)) (q : ℕ × Bool) : AccTerm :=
  match (keys.filter fun t => decide (t.2.code.1 = 3 ∧ (t.2.code.2.1 = q ∨ t.2.code.2.2.2.1 = q))).head? with
  | some t => if t.2.code.2.1 = q then t.2.code.2.2.1 else t.2.code.2.2.2.2
  | none => .one

/-- The cap prefix from numbers equals its fold form. -/
theorem capPrefixC_eqF (q : ℕ × Bool) : ∀ keys : List (ℕ × KeyOrigin), capPrefixC keys q = capPrefixF keys q
  | [] => rfl
  | t :: ks => by
      have ih := capPrefixC_eqF q ks
      unfold capPrefixC capPrefixF at ih ⊢
      obtain ⟨n, o⟩ := t
      cases o with
      | ribCap q₀ P₀ q₁ P₁ =>
          by_cases h0 : q₀ = q
          · simp [KeyOrigin.code, h0]
          · by_cases h1 : q₁ = q
            · simp [KeyOrigin.code, h0, h1]
            · simpa [KeyOrigin.code, h0, h1] using ih
      | word v k => simpa [KeyOrigin.code] using ih
      | rotCup q' P => simpa [KeyOrigin.code] using ih
      | rotCap q' P => simpa [KeyOrigin.code] using ih

variable {I : Type} {eI : BitEncoding I}

/-- The code of the origin of a key, input `(key, input)`. -/
def keyCodeEP : Program ((ℕ × KeyOrigin) × I) (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm)
    (prodBitEncoding keyBits eI) keyCodeBits :=
  keyCodeP ((projectSecond NB keyOriginBits).comp (entProgram keyBits))

/-- Running the program `keyCodeEP` on `(t, i)` returns `t.2.code`. -/
@[simp] theorem keyCodeEP_run (t : ℕ × KeyOrigin) (i : I) : (keyCodeEP (eI := eI)).run (t, i) = t.2.code := rfl

/-- Whether a key is the cap of a ribbon at a port, input `(key, input)`. -/
def keyAtProgram (q : Program I (ℕ × Bool) eI PB) : Program ((ℕ × KeyOrigin) × I) Bool (prodBitEncoding keyBits eI) BB :=
  andP (isNatProgram (fstK keyCodeEP) 3)
    (orFP (portEqProgram (fstK (sndK keyCodeEP)) (inProgram q)) (portEqProgram (fstK (sndK (sndK (sndK keyCodeEP)))) (inProgram q)))

/-- Running the program `keyAtProgram q` on `(t, i)` returns `decide (t.2.code.1 = 3 ∧ (t.2.code.2.1 =
q.run i ∨ t.2.code.2.2.2.1 = q.run i))`. -/
@[simp] theorem keyAtProgram_run (q : Program I (ℕ × Bool) eI PB) (t : ℕ × KeyOrigin) (i : I) :
    (keyAtProgram q).run (t, i) = decide (t.2.code.1 = 3 ∧ (t.2.code.2.1 = q.run i ∨ t.2.code.2.2.2.1 = q.run i)) := by
  simp [keyAtProgram]
  rfl

/-- The prefix at a key of the cap of a ribbon at a port, input `(key, input)`. -/
def keyValProgram (q : Program I (ℕ × Bool) eI PB) :
    Program ((ℕ × KeyOrigin) × I) AccTerm (prodBitEncoding keyBits eI) accTermBits :=
  ifProgram (portEqProgram (fstK (sndK keyCodeEP)) (inProgram q)) (fstK (sndK (sndK keyCodeEP))) (sndK (sndK (sndK (sndK keyCodeEP))))

/-- Running the key value program returns the matching value of a key token. -/
@[simp] theorem keyValProgram_run (q : Program I (ℕ × Bool) eI PB) (t : ℕ × KeyOrigin) (i : I) :
    (keyValProgram q).run (t, i) = if t.2.code.2.1 = q.run i then t.2.code.2.2.1 else t.2.code.2.2.2.2 := by
  simp only [keyValProgram, ifProgram_run, portEqProgram_run, fstK_run, sndK_run, keyCodeEP_run, inProgram_run]
  by_cases h : t.2.code.2.1 = q.run i <;> simp [h]

/-- **The prefix of a port at the cap of its ribbon as a program**, from the keys (`capPrefixC`). -/
def capPrefixCP (keys : Program I (List (ℕ × KeyOrigin)) eI (listBitEncoding keyBits))
    (q : Program I (ℕ × Bool) eI PB) : Program I AccTerm eI accTermBits :=
  optCase ((selectOptionalFramedList keyBits).comp ((natProgram 0).fanout (filterWithProgram keys (keyAtProgram q)))) (0, .word 0 0)
    (keyValProgram q) oneAccProgram

/-- Running the program `capPrefixCP keys q` on `i` returns `capPrefixC (keys.run i) (q.run i)`. -/
@[simp] theorem capPrefixCP_run (keys : Program I (List (ℕ × KeyOrigin)) eI (listBitEncoding keyBits))
    (q : Program I (ℕ × Bool) eI PB) (i : I) :
    (capPrefixCP keys q).run i = capPrefixC (keys.run i) (q.run i) := by
  rw [capPrefixC_eqF]
  unfold capPrefixCP capPrefixF
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, natProgram_run, selectOptionalFramedList_run, filterWithProgram_run,
    keyAtProgram_run, ← List.head?_eq_getElem?]
  cases (List.filter (fun t : ℕ × KeyOrigin =>
    decide (t.2.code.1 = 3 ∧ (t.2.code.2.1 = q.run i ∨ t.2.code.2.2.2.1 = q.run i))) (keys.run i)).head? with
  | none => rfl
  | some t => exact keyValProgram_run q t i

end Caps

/-! ## The end at a number and the code of a piece of the joins of an owner -/

section Owner

variable {I : Type} {eI : BitEncoding I}

/-- **The end at a number of the context of a recipe as a program** (`endAtC`). -/
def endAtCP (y : Program I ℕ eI NB) (c : Program I JCtx eI jCtxB) :
    Program I ((ℕ × ℕ) × Bool) eI (prodBitEncoding (prodBitEncoding NB NB) BB) :=
  (retainedAtCProgram.comp ((ifProgram (ltP y (cNret c)) y (subP y (cNret c))).fanout c)).fanout (notP (ltP y (cNret c)))

/-- Running the program `endAtCP y c` on `i` returns `endAtC (c.run i) (y.run i)`. -/
@[simp] theorem endAtCP_run (y : Program I ℕ eI NB) (c : Program I JCtx eI jCtxB) (i : I) :
    (endAtCP y c).run i = endAtC (c.run i) (y.run i) := by
  simp only [endAtCP, Program.fanout_run, Program.comp_run, retainedAtCProgram_run, ifProgram_run, ltP_run, cNret_run,
    subP_run, notP_run, endAtC]
  by_cases h : y.run i < (c.run i).2.2.2.2 <;> simp [h, JCtx.nret]

/-- The context of the code of a piece of the joins of an owner: the context of the recipe, its tokens, the table of
the leaves and the variable offset of the owner. -/
abbrev OCtx := JCtx × ((List Token × List (ℕ × (ℕ × AccTerm))) × ℕ)

/-- The encoding of the context of the code of a piece of the joins of an owner. -/
abbrev oCtxB : BitEncoding OCtx :=
  prodBitEncoding jCtxB (prodBitEncoding (prodBitEncoding (listBitEncoding tokenBits)
    (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB accTermBits)))) NB)

/-- **The code of a piece of the joins of an owner from its numbers as a program**, input `(piece, context)`. -/
def ownerCodeProgram : Program (Piece × OCtx) CutCode (prodBitEncoding PieceB oCtxB) cutCodeBits :=
  let I0 := prodBitEncoding PieceB oCtxB
  let q : Program _ Piece I0 PieceB := projectFirst _ _
  let x : Program _ OCtx I0 oCtxB := projectSecond _ _
  let jc : Program _ JCtx I0 jCtxB := fstK x
  let toks : Program _ (List Token) I0 (listBitEncoding tokenBits) := fstK (fstK (sndK x))
  let lt : Program _ (List (ℕ × (ℕ × AccTerm))) I0 _ := sndK (fstK (sndK x))
  let vo : Program _ ℕ I0 NB := sndK (sndK x)
  let e1 := endAtCP (JoinProg.pFst q) jc
  let e2 := endAtCP (firstImgProgram q) jc
  let fac : Program _ AccTerm I0 accTermBits :=
    factorWProgram.comp ((((fstK (fstK e1)).fanout (fstK (fstK e2))).fanout lt).fanout toks)
  actCodeProgram (beqBP (sndK e1) (sndK e2)) (shiftAccProgram vo fac)

/-- **The run of the program of the code**: on the tokens of the recipe, the code of the piece from its numbers. -/
theorem ownerCodeProgram_run (q : Piece) (jc : JCtx) (r : SymPlGH.Record.Direct.Expr) (lt : List (ℕ × (ℕ × AccTerm)))
    (vo : ℕ) : ownerCodeProgram.run (q, (jc, ((r.serialize, lt), vo))) = ownerCodeC lt vo jc r q := by
  simp only [ownerCodeProgram, actCodeProgram_run, beqBP_run, sndK_run, fstK_run, endAtCP_run, JoinProg.pFst_run,
    firstImgProgram_run, shiftAccProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    factorWProgram_run]
  rfl

end Owner

end SymPlGH.Record.Direct.CutGraph
