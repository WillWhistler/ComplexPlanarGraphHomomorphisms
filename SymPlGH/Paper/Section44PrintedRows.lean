module

public import SymPlGH.Paper.PlainLengths.PaperTheorem
public import SymPlGH.Paper.LoopGenerators.GradeWordLengths
public import SymPlGH.Paper.Section44MembershipRows

/-!
# The printed rows 13 to 26 of Table 45.bounds on a certificate of Theorem 44.4

The last sentence of Theorem 44.4 (shapes) says that its list consists of the valid shapes within
the bounds of rows 13 to 26 of Table 45.bounds, in the sense of Section 41.4, *Within the bounds*.
This file states that bound on a certificate `(s, g, w)` of the sorted odd branch (`gSpec`): the
plain calculus `s` with its row layout, the grading part `g` and the certificate `w` of the
candidate data.

* `PrintedInts`: the printed integers of the case (4) of Table 45.bounds at `n` and `ℓ`:
  `n′ = n⁴`, `ν_num = n′^{2n′}`, `n_P = (ν_num n′)³`, `n_mat = ν_num n_P²`, `n_Z = 4 n′ n_P²`,
  `n_cmp = 2n′ + 2`, `n_rep`, `ℓ_pre = 9ℓ 2^{n_rep}`, `ℓ_cut = max 4 ((ℓ_pre + 2)(2ν_num − 1))`, and
  the lengths of rows 20 to 26 (the printed formulas of `PaperLengths`).
* `PrintedRows13to26`: the numbers of the shape that have a row are within the row, together with
  the rules (VB2) to (VB4) that bound numbers through the rows.
* `Theorem44ShapesPrinted`: the statement of Theorem 44.4 for the list of the valid certificates
  within the printed rows: soundness and completeness.

Rows 14, 18, 19, 21a, 23a and 25 bound quantities of the proof of Theorem 44.4 that are not
numbers of a shape; they enter through the other rows.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Run
open SymPlGH.Decision.Loops

/-! ### The printed integers -/

/-- `n′ = n⁴`. -/
def nPrime (n : ℕ) : ℕ := n ^ 4

/-- `ν_num = n′^{2n′}`: the dimension of the numbering algebra and the number of components. -/
def nuNum (n : ℕ) : ℕ := nPrime n ^ (2 * nPrime n)

/-- `n_P = (ν_num n′)³`. -/
def nP (n : ℕ) : ℕ := (nuNum n * nPrime n) ^ 3

/-- `n_mat = ν_num n_P²`. -/
def nMat (n : ℕ) : ℕ := nuNum n * nP n ^ 2

/-- `n_Z = 4 n′ n_P²`. -/
def nZ (n : ℕ) : ℕ := 4 * nPrime n * nP n ^ 2

/-- `n_cmp = 2n′ + 2`: the exchangeable wires of a comparison. -/
def nCmp (n : ℕ) : ℕ := 2 * nPrime n + 2

/-- `n_rep = (n′!)² 2^{ν_num} 3^{4 n′ φ(2ℓ) n_mat²}`: the representatives. -/
def nRep (n ℓ : ℕ) : ℕ :=
  (nPrime n).factorial ^ 2 * 2 ^ nuNum n * 3 ^ (4 * nPrime n * Nat.totient (2 * ℓ) * nMat n ^ 2)

/-- `ℓ_pre = 9ℓ 2^{n_rep}`: the wires of a prescribed map. -/
def lPre (n ℓ : ℕ) : ℕ := 9 * ℓ * 2 ^ nRep n ℓ

/-- The cutoff `ℓ_cut = max {4, (ℓ_pre + 2)(2ν_num − 1)}` (row 19). -/
def lCut (n ℓ : ℕ) : ℕ := max 4 ((lPre n ℓ + 2) * (2 * nuNum n - 1))

/-- The remainders (row 15a): `2^{2n′+1}`. -/
def nRem (n : ℕ) : ℕ := 2 ^ (2 * nPrime n + 1)

/-- The dimension of a remainder (row 15b): `n_P^{2n′} n_Z`. -/
def dRem (n : ℕ) : ℕ := nP n ^ (2 * nPrime n) * nZ n

/-- The dimension of the exchangeable wire (row 16a): `ν_num + n_Z + n_Z²`. -/
def dEx (n : ℕ) : ℕ := nuNum n + nZ n + nZ n ^ 2

/-- The plain wires of a conjugate (row 22): `l_cj = 2 l_grw + 2n′ + 3`. -/
def lCj (n ℓ : ℕ) : ℕ := Cut.conjLen (nuNum n) (lCut n ℓ) (nPrime n)

/-- The reduced grade word of a carried wire (row 23b): `l_gw` of (44.lgw-nder). -/
def lGw (n ℓ : ℕ) : ℕ := lgw (nuNum n) (lCut n ℓ)

/-- The plain wires of a relation or a carried wire (row 24a): `l_rel` of (44.lrel). -/
def lRel (n ℓ : ℕ) : ℕ := Cut.relLenClosed (nuNum n) (lCut n ℓ)

/-- The plain wires of a membership without further tensors (row 24b): `l_fix` of (44.lfix). -/
def lFix (n ℓ : ℕ) : ℕ := Cut.fixLenClosed (nuNum n) (lCut n ℓ) (nPrime n) (lPre n ℓ)

/-- The function `G` of row 25:
`G(λ) = 4(λ + n_cmp + 1) + n_cmp max {l_fix, l_cj (λ + 2 n_cmp + 6)} + 2λ`. -/
def gFun (n ℓ : ℕ) (lam : ℕ) : ℕ :=
  4 * (lam + nCmp n + 1) + nCmp n * max (lFix n ℓ) (lCj n ℓ * (lam + 2 * nCmp n + 6)) + 2 * lam

/-- The bound `n′_rk = (2^{2n′+1} n_P^{2n′} n_Z)²` of (44.rk-var) (row 26a). -/
def nRk (n : ℕ) : ℕ := (nRem n * dRem n) ^ 2

/-- The bound `n′_var = 2 ν_num (ν_num + n_Z + n_Z²)²` of (44.rk-var). -/
def nVar (n : ℕ) : ℕ := 2 * nuNum n * dEx n ^ 2

/-- The lengths of Lemma 43.8 for `G`: `len₀ = 6`, `len_{j+1} = 2 (G(len_j) + len_j)`. -/
def lenSeq (n ℓ : ℕ) : ℕ → ℕ := SymPlGH.Decision.Bounded.sharpSeq (gFun n ℓ)

/-- The height `β` of the tree of Lemma 43.8, formed with `n′_rk` and `n′_var`: the largest number of
members of a sequence of vectors of `ℕ^{n′_var}` of which none is coordinatewise at most a later one and the `a`th
of which has coordinate sum at most `len_{n′_rk + a}`, one less than the first empty level `treeHeight` of the
tree. -/
def treeBeta (n ℓ : ℕ) : ℕ :=
  SymPlGH.Decision.Bounds.treeHeight (nVar n) (fun j => lenSeq n ℓ (nRk n + (j + 1))) - 1

/-- The tree of Lemma 43.8 has a sequence of one member (the zero vector): `1 ≤ β`. -/
theorem one_le_treeBeta (n ℓ : ℕ) : 1 ≤ treeBeta n ℓ := by
  have h := SymPlGH.Decision.Bounds.length_lt_treeHeight (nVar n) (fun j => lenSeq n ℓ (nRk n + (j + 1)))
    (ℓ := 1) ⟨fun _ _ => 0, fun i j hij => absurd hij (by have := i.2; have := j.2; rw [Fin.lt_def]; omega),
      fun _ => by simp⟩
  unfold treeBeta
  omega

/-- The length of the strings of the listed maps and of the further tensors (row 26b):
`len_{n_rk + β}`. -/
def lenListed (n ℓ : ℕ) : ℕ := lenSeq n ℓ (nRk n + treeBeta n ℓ)

/-! ### The numbers of a certificate -/

/-- The words of the summands of a presentation. -/
def presWords (p : PresC) : List (List ℕ) := p.2.map Prod.fst

/-- The length of the reduced grade word of a carried wire: the sum of the absolute values of its
label exponents. -/
def gradeLen (a : AnsC) : ℕ := (a.2.1.map Int.natAbs).sum

/-- The size of a letter code of a certificate: `k` for the unit `0`, the dimension of a letter of
the shape, and the size of an outer letter (the codes of the outer letters follow those of the
letters of the shape). -/
def letterSize (s : Shape) (g : GPart) (c : ℕ) : ℕ :=
  if c ≤ s.dims.length then s.cdim c else (g.outer.getD (c - s.dims.length - 1) (0, [], [])).1

/-- The size of a presented object: the product of the sizes of its letters. -/
def presSize (s : Shape) (g : GPart) (p : PresC) : ℕ := (p.1.map (letterSize s g)).prod

/-- The size of the conjugate `F_s(A) = s A s̄` presented by a wrap. -/
def wrapSize (s : Shape) (g : GPart) (wr : WrapC) : ℕ :=
  letterSize s g (g.lets.getD wr.1 ((0, false), (0, 0), (0, 0, 0), 0)).2.1.1 * s.cdim wr.2.1 *
    letterSize s g (g.lets.getD wr.1 ((0, false), (0, 0), (0, 0, 0), 0)).2.1.2

/-- The number of wires of the word encoded by a token list of a shape. -/
def wires (l : List ℕ) : ℕ := SymPlGH.Decision.Spaces.Fibres.wlen (decW l)

/-- The largest dimension of the exchangeable wires of a shape. -/
def exDimOf (s : Shape) : ℕ := ((List.range s.nsym).map s.dim).foldr max 0

/-- The number of terms of a listed presentation with `count` entries of an object of listed size `size`: none at
size zero, where the list holds the zero placeholder of a presentation with no terms (`wrap_terms_zero`,
`rule_terms_zero`, `ans_terms_zero`), and `count` otherwise. -/
def vb2Terms (size count : ℕ) : ℕ := if size = 0 then 0 else count

/-- **(VB2)**: the terms (`vb2Terms`) of a presentation number at most the square of the size of its object; the
list of a zero object holds at most the one zero placeholder. -/
def vb2Slots (size count : ℕ) : Prop :=
  (if size = 0 then 0 else count) ≤ size ^ 2 ∧ (size = 0 → count ≤ 1)

/-- The terms of a presentation within (VB2) are at most the square of the size of its object. -/
theorem vb2Terms_le {size count : ℕ} (h : vb2Slots size count) : vb2Terms size count ≤ size ^ 2 := h.1

theorem vb2Slots_of_le {M size count : ℕ} (h : count ≤ max 1 (M ^ 2)) (hm : M ≤ size) : vb2Slots size count := by
  have hc := h.trans (max_le_max (le_refl 1) (Nat.pow_le_pow_left hm 2))
  by_cases hs : size = 0
  · subst size
    simpa [vb2Slots] using hc
  · have hp : 1 ≤ size ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hs)
    rw [max_eq_right hp] at hc
    simpa [vb2Slots, hs] using hc

/-! ### The recorded dimensions of the presented conjugates -/

/-- The slot that records the dimension of the wrap number `i`: the slots of the dimensions of the wraps are the last
`g.wraps.length` slots of the shape, in the order of the wraps. -/
def wrapDimSlot (s : Shape) (g : GPart) (i : ℕ) : ℕ := s.mats.length - g.wraps.length + i

/-- **The recorded dimension of the wrap number `i`** (Section 41.4, (SH2) and (VB2)): the number of columns of its
slot. -/
def wrapDim (s : Shape) (g : GPart) (i : ℕ) : ℕ := s.cols (wrapDimSlot s g i)

/-- The letter list of the conjugate `F_s(A) = s A s̄` presented by a wrap. -/
def wrapLets (g : GPart) (wr : WrapC) : List ℕ :=
  wrapL (g.lets.getD wr.1 ((0, false), (0, 0), (0, 0, 0), 0)) [wr.2.1]

/-- **The identities of the recorded dimension** of the wrap number `i`, with `V` its slot and `M` its recorded
dimension: `V^† V = 1_M` and `V V^† = P_X`, the projection of the letter list `X` of the conjugate. Together they make
`M` the dimension of the realized conjugate. -/
def wrapDimIds (s : Shape) (g : GPart) (i : ℕ) : List (List MTok × List MTok) :=
  [([(0, wrapDimSlot s g i, 0), (4, 0, 0), (0, wrapDimSlot s g i, 0), (2, 0, 0)], [(1, wrapDim s g i, 0)]),
    ([(0, wrapDimSlot s g i, 0), (0, wrapDimSlot s g i, 0), (4, 0, 0), (2, 0, 0)],
      ((ltabOf s g).tid (wrapLets g (g.wraps.getD i default))).2.2)]

/-- **(VB2) at the recorded dimensions of the conjugates**: the slots of the dimensions are slots of the shape, their
identities are further identities of the shape, the presentation of the wrap number `i` has at most the square of
its recorded dimension terms (`vb2Slots`), and the recorded dimension is at most the product of the dimensions of the
wires of the conjugate. -/
def WrapDimsVB2 (s : Shape) (g : GPart) : Prop :=
  g.wraps.length ≤ s.mats.length ∧
    ∀ i < g.wraps.length, (∀ e ∈ wrapDimIds s g i, e ∈ s.extra) ∧
      vb2Slots (wrapDim s g i) (g.wraps.getD i default).2.2.length ∧
      wrapDim s g i ≤ wrapSize s g (g.wraps.getD i default)

/-- **The printed rows 13 to 26** of Table 45.bounds, with (VB2) to (VB4), on the plain calculus
`s` with its row layout `lay` and the grading part `g`, at the printed integers of `n` and `ℓ`. -/
structure PrintedRows13to26 (n ℓ : ℕ) (s : Shape) (lay : Cols.ColsLayout) (g : GPart) : Prop where
  /-- Row 13: the dimension of the numbering algebra. -/
  kdim_le : s.kdim ≤ nuNum n
  /-- Row 13: the components. -/
  components_le : g.brg.length ≤ nuNum n
  /-- Row 15: the remainders. -/
  nrem_le : s.nrem ≤ nRem n
  /-- Row 15: the dimension of each remainder. -/
  remDim_le : ∀ l < s.nrem, s.dim (s.nsym + l) ≤ dRem n
  /-- Row 16: the exchangeable wire and its dual. -/
  nsym_le : s.nsym ≤ 2
  /-- Row 16: the dimension of the exchangeable wire. -/
  exDim_le : ∀ i < s.nsym, s.dim i ≤ dEx n
  /-- Row 16: the exchangeable wires of a comparison. -/
  cmp_le : ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ t ∈ blk, wires t.2.1 ≤ nCmp n
  /-- (VB3): the standard strings of the target of a comparison. -/
  cmpTerms_le : ∀ row ∈ s.eblocks, ∀ blk ∈ row, blk.length ≤ 2 ^ (2 * nPrime n)
  /-- Row 17: the representatives (the columns after the zero column). -/
  reps_le : lay.2.1.tail.length ≤ nRep n ℓ
  /-- Row 20: the cyclic factors. -/
  factors_le : g.fac.length ≤ nuNum n ^ 2
  /-- Row 20: the order of a finite factor. -/
  order_le : ∀ o ∈ g.fac, o ≤ lCut n ℓ ^ (nuNum n ^ 2)
  /-- Row 22: the plain wires of a conjugate. -/
  conj_le : ∀ wr ∈ g.wraps, ∀ sm ∈ wr.2.2, sm.1.length ≤ lCj n ℓ
  /-- Row 23: the reduced grade word of a carried wire. -/
  gradeWord_le : ∀ a ∈ g.ans, gradeLen a ≤ lGw n ℓ
  /-- Row 24: the plain wires of a relation. -/
  rel_le : ∀ r ∈ g.rules, ∀ w ∈ presWords r.2.1, w.length ≤ lRel n ℓ
  /-- Row 24: the plain wires of a carried wire. -/
  carried_le : ∀ a ∈ g.ans, ∀ w ∈ presWords a.2.2.1, w.length ≤ lRel n ℓ
  /-- Row 24: the plain wires of a membership without further tensors, `l_fix`; the conjugate of a generator of
  the plain calculus by a grade wire, `l_cj (λ + 2n_cmp + 6)` at `λ = len_{n_rk + β}` (Table 44.lengths). -/
  mem_le : MemRows (lFix n ℓ) (lCj n ℓ * (lenListed n ℓ + 2 * nCmp n + 6)) s g lay
  /-- Row 26: the listed maps besides the identities. -/
  listed_le : s.bmaps.length ≤ nRk n
  /-- Row 26: the strings of the listed maps. -/
  listedLen_le : ∀ b ∈ s.bmaps, wires b.2.2.1 ≤ lenListed n ℓ
  /-- Row 26: the strings of the further tensors. -/
  furtherLen_le : ∀ t ∈ s.symGens, wires t.1 + wires t.2.1 ≤ lenListed n ℓ
  /-- (VB4): the number of the further tensors (the symmetric generators after the two cups), at the
  dimension of the exchangeable wire of the shape. -/
  further_le : (s.symGens.drop 2).length ≤
    s.kdim * ∑ j ∈ Finset.range (lenListed n ℓ + 1), (2 * exDimOf s) ^ j
  /-- (PC6), (SH2) and (VB2): the shape records the dimension of each presented conjugate, and its presentation has
  at most the square of that dimension terms (`WrapDimsVB2`). -/
  wrapDims : WrapDimsVB2 s g
  /-- (VB2): a presentation of the wire of a relation. -/
  ruleTerms_le : ∀ r ∈ g.rules, vb2Slots (presSize s g r.2.1) r.2.1.2.length
  /-- (VB2): a presentation of the wire of a carried wire. -/
  ansTerms_le : ∀ a ∈ g.ans, vb2Slots (presSize s g a.2.2.1) a.2.2.1.2.length

/-- The period of Section 44.1: the period `2^t` of the weighted Hadamard matrix of the candidate,
doubled if it is two. -/
def printedPeriod (w : SymPlGH.Decision.Branch.PrimCert) : ℕ :=
  if 2 ^ w.t = 2 then 4 else 2 ^ w.t

/-- The printed rows at a certificate `(s, g, w)` of the sorted odd branch: at the candidate's
order `n = w.n` and period, with the row layout of `s`. -/
def PrintedRowsCert (x : Shape × GPart × SymPlGH.Decision.Branch.PrimCert) : Prop :=
  ∃ lay : Cols.ColsLayout, x.1.layout Cols.ColsLayout = some lay ∧
    PrintedRows13to26 x.2.2.n (printedPeriod x.2.2) x.1 lay x.2.1

/-! ### The target -/

section Target

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.RealTest

/-- The bounded specification of the sorted odd branch of the library, at the lengths
`paperLengthsP` (Theorem 44.4 in the library's list, `PlainLengths.sortedOdd_soundComplete`). -/
def oddSpecP : BoundedSpec :=
  oddGSpec oddMoreW oddMoreW_computable
    (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
    (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid (oddIntsP_computable paperLengthsP_valid
        paperLengthsP_memValid)
      (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
      (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid))

/-- **Theorem 44.4 with the printed list** (the target): at every code of the sorted odd branch
denoting a sheet, at the order and the period of the candidate of the certificate,
* (soundness) a valid certificate within the printed rows 13 to 26 whose completed sentence holds
  at the described numbers gives finite type;
* (completeness) at finite type some certificate within the printed rows is valid and its
  completed sentence holds. -/
def Theorem44ShapesPrinted : Prop :=
  (∀ (c : SheetCode) (S : EdgeProblem) (x : Shape × GPart × PrimCert) (L : List ℝ),
      branchOf c = .sortedOdd → Denotes c S → S.IsSheet → PrimaryDataOf S → Described c S L →
      oddSpecP.valid c x = true → PrintedRowsCert x →
      (oddSpecP.sent c x).Holds (envOf L) → S.FRT) ∧
  (∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x : Shape × GPart × PrimCert, PrintedRowsCert (oddSpecP.fill x) ∧
        oddSpecP.valid c (oddSpecP.fill x) = true ∧ (oddSpecP.sent c (oddSpecP.fill x)).Holds (envOf L))

end Target

end SymPlGH.Paper.PrintedRows
