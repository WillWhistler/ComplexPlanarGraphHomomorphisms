module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowReached
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The kernel test of the cap order from the window states

See Lemmas 15.23 and 15.17.

With the window states at every atom of a set of atoms summing to the root, the kernel of the two passed states before
a cap at the root does not vanish exactly when, for two atoms of the set at which the two prefixes do not vanish, the
two left words reach one atom, the window pieces agree and the two window densities pair to a nonzero value
(`VerShared.sum_spineK0_ne_zero_iff_statesLeft`). Each condition is decided by a program on the token word of
the expression and the codes of the labels:

* the prefix at an atom, by a program testing the prefix at a numbered atom;
* the atom reached along the left word: the reached atoms along a word of pieces are computed by a finite automaton
  whose state is the atom reached so far or the failure (`WindowAtoms.exists_trmCodeProgram`), run on the printed left
  word;
* the agreement of the window pieces, by comparing the two printed window words;
* the pairing of the two window densities at the reached atom, by a program for each triple of atoms.

A disjunction over the finitely many triples of atoms decides the kernel at the root
(`VerShared.exists_kpProgram_of_states`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-! ### A disjunction of finitely many programs -/

/-- **The disjunction of finitely many programs on one input.** -/
def anyOfPrograms {α : Type} {enc : BitEncoding α} : List (Program α Bool enc BB) → Program α Bool enc BB
  | [] => constant enc BB false
  | p :: ps => orBoolProgram.comp (p.fanout (anyOfPrograms ps))

/-- A disjunction of programs succeeds iff one of them does. -/
theorem anyOfPrograms_run {α : Type} {enc : BitEncoding α} :
    ∀ (ps : List (Program α Bool enc BB)) (x : α), (anyOfPrograms ps).run x = true ↔ ∃ p ∈ ps, p.run x = true
  | [], x => by simp [anyOfPrograms, constant_run]
  | p :: ps, x => by
    rw [anyOfPrograms, Program.comp_run, Program.fanout_run, orBoolProgram_run, Bool.or_eq_true,
      anyOfPrograms_run ps x]
    simp only [List.mem_cons, exists_eq_or_imp]

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-! ### The reached atoms as a finite automaton -/

namespace WindowAtoms

variable (H : V.WindowAtoms) [Fintype H.Atom]

/-- **The states of the automaton of the reached atoms**: the atom reached so far, or the failure, numbered. -/
def optCode : Option H.Atom ≃ Fin (Fintype.card H.Atom + 1) :=
  (Equiv.optionCongr (Fintype.equivFin H.Atom)).trans (finSuccEquiv _).symm

/-- **One step of the automaton**: the atom reached through the next piece from the atom reached so far. -/
def trmStepW (s : Fin (Fintype.card H.Atom + 1) × Fin V.pieces) : Fin (Fintype.card H.Atom + 1) :=
  H.optCode ((H.optCode.symm s.1).bind fun k => H.trm k [s.2])

/-- The automaton run on a word from the atom reached along the empty word is the atom reached along the word. -/
theorem optCode_foldl (e : H.Atom) (U : List (Fin V.pieces)) :
    H.optCode.symm (U.foldl (fun s a => H.trmStepW (s, a)) (H.optCode (H.trm e []))) = H.trm e U := by
  induction U using List.reverseRecOn with
  | nil => exact Equiv.symm_apply_apply _ _
  | append_singleton U b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, trmStepW, Equiv.symm_apply_apply, ih,
      ← H.trm_append e U [b]]

/-- **The atom reached along a word of pieces as a program** (Lemma 15.17): a finite automaton reading the word from the
atom `e`, its state the atom reached so far or the failure. -/
theorem exists_trmCodeProgram (e : H.Atom) :
    ∃ prog : Program (List (Fin V.pieces)) (Fin (Fintype.card H.Atom + 1))
        (listBitEncoding (finBitEncoding V.pieces)) (finBitEncoding (Fintype.card H.Atom + 1)),
      ∀ U, prog.run U = H.optCode (H.trm e U) := by
  let n := Fintype.card H.Atom
  let client : Program (Fin (n + 1) × Fin V.pieces) (Fin (n + 1))
      (stepInputEncoding (finBitEncoding (n + 1)) (finBitEncoding V.pieces)) (finBitEncoding (n + 1)) :=
    ofFiniteDomain _ _ H.trmStepW
  have hstate : IntermediateStateSizeBound (finBitEncoding (n + 1)) (finBitEncoding V.pieces) client.run
      (monomialMajorant (finBitEncodingUniformBound (n + 1)) 0) := by
    intro _ _ _ _ _
    rw [monomialMajorant_eval, pow_zero, mul_one]
    exact finBitEncoding_size_le_uniformBound _ _
  let fold := threadedListFold (finBitEncoding (n + 1)) (finBitEncoding V.pieces) client
    (finBitEncodingUniformBound (n + 1)) 0 hstate
  let start := (constant (listBitEncoding (finBitEncoding V.pieces)) (finBitEncoding (n + 1))
    (H.optCode (H.trm e []))).fanout (Program.identity (listBitEncoding (finBitEncoding V.pieces)))
  refine ⟨fold.comp start, fun U => ?_⟩
  change U.foldl (fun s a => H.trmStepW (s, a)) (H.optCode (H.trm e [])) = _
  rw [← H.optCode_foldl e U, Equiv.apply_symm_apply]

end WindowAtoms

/-! ### The kernel test at the root -/

section Programs

variable {d : ℕ}

local notation "IE" => prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
local notation "LE" => listBitEncoding (finBitEncoding d)

/-- The input of the second labelling: the cap index, the token word and the codes of the second labels. -/
def secondInput : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d))
    (ℕ × (List ExprToken × List (Fin d))) (prodBitEncoding IE LE) IE :=
  ((projectFirst NB (prodBitEncoding TKL LE)).comp (projectFirst IE LE)).fanout
    (((projectFirst TKL LE).comp ((projectSecond NB (prodBitEncoding TKL LE)).comp (projectFirst IE LE))).fanout
      (projectSecond IE LE))

/-- The program `secondInput` replaces the word of the first input by the second input. -/
theorem secondInput_run (x : (ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) :
    (secondInput (d := d)).run x = (x.1.1, (x.1.2.1, x.2)) := by
  simp only [secondInput, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- The equality of two codes of the automaton of the reached atoms. -/
def eqCodeProgram (n : ℕ) : Program (Fin n × Fin n) Bool
    (prodBitEncoding (finBitEncoding n) (finBitEncoding n)) BB :=
  ofFiniteDomain _ _ fun p => decide (p.1 = p.2)

/-- The code equality program decides equality. -/
theorem eqCodeProgram_run (n : ℕ) (p : Fin n × Fin n) : (eqCodeProgram n).run p = decide (p.1 = p.2) :=
  ofFiniteDomain_run _ _ _ _

variable (H : V.WindowReading) [Fintype H.Atom]

/-- **The test of one triple of atoms**: the prefixes at the two atoms do not vanish, the two left words reach the third
atom, the window pieces agree, and the pairing test of the triple holds. -/
def kpTriple (pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool (prodBitEncoding IE NB) BB)
    (eA : H.Atom → ℕ)
    (rp : H.Atom → Program (ℕ × (List ExprToken × List (Fin d))) (Fin (Fintype.card H.Atom + 1)) IE
      (finBitEncoding (Fintype.card H.Atom + 1)))
    (wp : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin V.pieces)) IE
      (listBitEncoding (finBitEncoding V.pieces)))
    (qp : H.Atom → H.Atom → H.Atom →
      Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB)
    (a a' k : H.Atom) :
    Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB :=
  let first : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) (ℕ × (List ExprToken × List (Fin d)))
      (prodBitEncoding IE LE) IE := projectFirst IE LE
  let second := secondInput (d := d)
  let live (x : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) (ℕ × (List ExprToken × List (Fin d)))
      (prodBitEncoding IE LE) IE) (b : H.Atom) := pt.comp (x.fanout (constant (prodBitEncoding IE LE) NB (eA b)))
  let reach (x : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) (ℕ × (List ExprToken × List (Fin d)))
      (prodBitEncoding IE LE) IE) (b : H.Atom) :=
    (eqCodeProgram (Fintype.card H.Atom + 1)).comp (((rp b).comp x).fanout
      (constant (prodBitEncoding IE LE) (finBitEncoding (Fintype.card H.Atom + 1))
        (H.toWindowAtoms.optCode (some k))))
  let win := (equalFramedLists (finBitEncoding V.pieces)).comp ((wp.comp first).fanout (wp.comp second))
  andBoolProgram.comp ((live first a).fanout (andBoolProgram.comp ((live second a').fanout
    (andBoolProgram.comp ((reach first a).fanout (andBoolProgram.comp ((reach second a').fanout
      (andBoolProgram.comp (win.fanout (qp a a' k))))))))))

/-- The triple kernel program computes the kernel test. -/
theorem kpTriple_run (pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool (prodBitEncoding IE NB) BB)
    (eA : H.Atom → ℕ)
    (rp : H.Atom → Program (ℕ × (List ExprToken × List (Fin d))) (Fin (Fintype.card H.Atom + 1)) IE
      (finBitEncoding (Fintype.card H.Atom + 1)))
    (wp : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin V.pieces)) IE
      (listBitEncoding (finBitEncoding V.pieces)))
    (qp : H.Atom → H.Atom → H.Atom →
      Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB)
    (a a' k : H.Atom) (x : (ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) :
    (kpTriple H pt eA rp wp qp a a' k).run x = true ↔
      pt.run (x.1, eA a) = true ∧ pt.run ((x.1.1, (x.1.2.1, x.2)), eA a') = true ∧
        (rp a).run x.1 = H.toWindowAtoms.optCode (some k) ∧
        (rp a').run (x.1.1, (x.1.2.1, x.2)) = H.toWindowAtoms.optCode (some k) ∧
        wp.run x.1 = wp.run (x.1.1, (x.1.2.1, x.2)) ∧ (qp a a' k).run x = true := by
  simp only [kpTriple, Program.comp_run, Program.fanout_run, andBoolProgram_run, Bool.and_eq_true,
    projectFirst_run, constant_run, secondInput_run, eqCodeProgram_run, decide_eq_true_eq,
    equalFramedLists_run, beq_iff_eq]

/-- **The kernel test at the root from the window states** (Lemma 15.23): with the window states at
every atom of a set `S` of atoms summing to a self-adjoint idempotent `c₀` at which the traces of the window operators
are, up to two fixed nonzero factors, those at the root (`h16`), a program `pt` testing the prefix at a numbered atom,
programs `lp` and `wp` printing the left word and the window pieces, and for each triple of atoms a program testing the
pairing of the two window densities when the prefixes do not vanish at the first two, both left words reach the third
and the window pieces agree, the kernel of the two passed states before a cap at the root is decided by a program on
the token word and the codes of the two labellings: the disjunction over the triples of atoms, the reached atoms
computed by the automaton of the reached atoms on the printed left word. -/
theorem exists_kpProgram_of_states (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    (S : Finset H.Atom) (c₀ : R.Reg → L.K) (hc₀s : R.star c₀ = c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀ : c₀ = ∑ a ∈ S, H.cut a)
    (left : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces))
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : H.Atom → H.Atom → List (Fin V.pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → RawProductPair V.pieceAlphabet V.blockCount)
    (Q : Fin R.signature.coupons → Prop) (hst : ∀ a ∈ S, V.CapWindowStatesAt H left sel dom pairAt Q a)
    (ρ₀ ρ₁ : L.K) (hρ₀ : ρ₀ ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (h16 : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
          ρ₀ * Matrix.trace (R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
              R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) =
            ρ₁ * Matrix.trace (R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
              R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)))
    (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    (pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool (prodBitEncoding IE NB) BB) (eA : H.Atom → ℕ)
    (hpt : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ a ∈ S,
          (pt.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)), eA a) = true ↔
            ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (H.cut a) s) (j + 1)))
    (lp : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin V.pieces)) IE
      (listBitEncoding (finBitEncoding V.pieces)))
    (hlp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          lp.run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) = left _ ℓ j)
    (wp : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin V.pieces)) IE
      (listBitEncoding (finBitEncoding V.pieces)))
    (hwp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          wp.run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j)
    (qp : H.Atom → H.Atom → H.Atom →
      Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB)
    (hqp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 → ∀ a ∈ S, ∀ a' ∈ S, ∀ k : H.Atom,
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (H.cut a) s) (j + 1)) →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart (H.cut a') s) (j + 1)) →
        H.trm a (left _ ℓ j) = some k → H.trm a' (left _ ℓ' j) = some k →
        V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
          V.capWindowPiecesOf (sel (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j →
        ((qp a a' k).run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
            Expr.encode code hr _ ℓ') = true ↔
          ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
              (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j) (capWindowPos _ ℓ j)
              (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s') *
            windowDensityC (S := V.pieceAlphabet) V.blockCoeff
              (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j) (capWindowPos _ ℓ' j)
              (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s' ≠ 0)) :
    ∃ kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
        Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
        ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
          R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
            (kp.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
                Expr.encode code hr _ ℓ') = true ↔
              (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s')
                (j + 1)) ≠ 0) := by
  classical
  choose aut haut using fun a : H.Atom => H.toWindowAtoms.exists_trmCodeProgram a
  let rp : H.Atom → Program (ℕ × (List ExprToken × List (Fin d))) (Fin (Fintype.card H.Atom + 1)) IE
      (finBitEncoding (Fintype.card H.Atom + 1)) := fun a => (aut a).comp lp
  let Ts : List ((H.Atom × H.Atom) × H.Atom) := ((S ×ˢ S) ×ˢ (Finset.univ : Finset H.Atom)).toList
  refine ⟨anyOfPrograms (Ts.map fun t => kpTriple H pt eA rp wp qp t.1.1 t.1.2 t.2), ?_⟩
  intro w t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl'
  have hrp : ∀ (m : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (b k : H.Atom),
      R.topLabel _ m = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) m (j + 1) = 1 →
      ((rp b).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ m)) =
        H.toWindowAtoms.optCode (some k) ↔ H.trm b (left _ m j) = some k) := by
    intro m b k htm hlm
    simp only [rp, Program.comp_run]
    rw [hlp t c hdom ht hc hnat hQc m j hj htm hlm, haut b]
    exact H.toWindowAtoms.optCode.injective.eq_iff
  rw [V.sum_spineK0_ne_zero_iff_statesLeft H hs hb hself S c₀ hc₀s hc₀i hc₀ left sel dom pairAt Q hst t c hdom ht hc
    hnat hQc ℓ ℓ' j hj htop htop' hl hl' ρ₀ ρ₁ hρ₀ hρ₁ (h16 t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl'),
    anyOfPrograms_run]
  constructor
  · rintro ⟨_, hp, hrun⟩
    obtain ⟨⟨⟨a, a'⟩, k⟩, hmem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hpair, -⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hmem)
    obtain ⟨ha, ha'⟩ := Finset.mem_product.mp hpair
    rw [kpTriple_run] at hrun
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrun
    have hl1 := (hpt t c hdom ht hc hnat hQc ℓ j hj htop hl a ha).mp h1
    have hl2 := (hpt t c hdom ht hc hnat hQc ℓ' j hj htop' hl' a' ha').mp h2
    have hk1 := (hrp ℓ a k htop hl).mp h3
    have hk2 := (hrp ℓ' a' k htop' hl').mp h4
    have hM : V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
        V.capWindowPiecesOf (sel (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j := by
      rw [← hwp t c hdom ht hc hnat hQc ℓ j hj htop hl, ← hwp t c hdom ht hc hnat hQc ℓ' j hj htop' hl']
      exact h5
    exact ⟨a, ha, a', ha', k, hl1, hl2, hk1, hk2, hM,
      (hqp t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl' a ha a' ha' k hl1 hl2 hk1 hk2 hM).mp h6⟩
  · rintro ⟨a, ha, a', ha', k, hl1, hl2, hk1, hk2, hM, hpair⟩
    refine ⟨_, List.mem_map.mpr ⟨((a, a'), k), Finset.mem_toList.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, ha'⟩, Finset.mem_univ k⟩), rfl⟩, ?_⟩
    rw [kpTriple_run]
    refine ⟨(hpt t c hdom ht hc hnat hQc ℓ j hj htop hl a ha).mpr hl1,
      (hpt t c hdom ht hc hnat hQc ℓ' j hj htop' hl' a' ha').mpr hl2, (hrp ℓ a k htop hl).mpr hk1,
      (hrp ℓ' a' k htop' hl').mpr hk2, ?_,
      (hqp t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl' a ha a' ha' k hl1 hl2 hk1 hk2 hM).mpr hpair⟩
    rw [hwp t c hdom ht hc hnat hQc ℓ j hj htop hl, hwp t c hdom ht hc hnat hQc ℓ' j hj htop' hl']
    exact hM

end Programs

end VerShared

end SymPlGH.Evaluation.Odd.Record
