module

public import SymPlGH.Decision.Compile.Bal.CompileWords
public import SymPlGH.Decision.Compile.Bal.Graded.RequestCode

/-!
# The memberships of a certificate as formulas, and the generators of the plain calculus

Section 44.2 ("The certificate") with Table 41.format: each membership of the tests is one formula, with
quantified coefficients, over the lists of Lemma 43.spanning that the completion adds. A membership `m : X → Y`
between two letter lists is *certified* (Section 44.2: a map between plain strings is certified if its encoding
lies in the spaces of the context lemma): for every block `q` of the encoding of `X` and every block `q'` of the
encoding of `Y`, from the unit, the map `q' m q^*` is a combination of the listed terms of its space
(`Shape.lmemF`, the same test as for the generators in `Shape.ctxOne`).

* `Shape.memBlk`, `Shape.memOneF`: the formulas of one membership, `.ff` when its tokens do not read;
* `Shape.tableF`: the formulas of all requests of a grading part;
* `Shape.sharpItems`, `Shape.covered`, `Shape.plainGensListed`: the generators of the plain calculus
  (Section 43.2: the swaps, the passages, the blocks of the comparisons, the maps `b` and the symmetric
  generators) are listed among the generators of the whole category, at the flat codes of their words, with
  their slot or a listed identity between the two slots.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Spaces CategoryTheory

namespace Shape

variable (s : Shape)

/-! ### The generators of the plain calculus -/

/-- **A map is listed among the generators of the whole category**: some generator has the flat codes `src` and
`tgt` and the slot `k`, or a slot whose identity with `k` is a further identity. -/
def covered (src tgt : List ℕ) (k : ℕ) : Bool :=
  s.catGens.any fun e => decide (e.1 = src) && decide (e.2.1 = tgt) &&
    (decide (e.2.2 = k) || memE ([(0, e.2.2, 0)], [(0, k, 0)]) s.extra)

/-- **The generators of the plain calculus** with the flat codes of their words and their slots: the swaps, the
passages of the symmetric letters through the remainders, the blocks of the comparisons `e_{il}`, the maps `b`
and the listed symmetric generators (the swaps among the symmetric generators are the first group). -/
def sharpItems : List (List ℕ × List ℕ × ℕ) :=
  ((List.range s.nsym).flatMap fun a => (List.range s.nsym).map fun b =>
      ([a + 1, b + 1], [b + 1, a + 1], s.swapIdx a b)) ++
  ((List.range s.nsym).flatMap fun a => (List.range s.nrem).map fun l =>
      ([a + 1, s.nsym + l + 1], [s.nsym + l + 1, a + 1], s.passIdx a l)) ++
  ((List.range (s.nrem + 1)).flatMap fun c => (List.range s.nrem).flatMap fun l => (s.eblk c l).map fun x =>
      ([s.rcode (s.odec c), s.nsym + l + 1], s.rcode (s.odec x.1) :: s.sl (s.canonS x.2.1), x.2.2)) ++
  (s.bmaps.flatMap fun b => if s.bok b then
      [(s.rcode (s.odec b.1) :: s.sl (s.canonS b.2.2.1), [s.rcode (s.odec b.2.1)], b.2.2.2)] else []) ++
  (s.symGens.map fun e => (s.sl (s.canonS e.1), s.sl (s.canonS e.2.1), e.2.2))

/-- **Every generator of the plain calculus is listed** among the generators of the whole category. -/
def plainGensListed : Bool := s.sharpItems.all fun x => s.covered x.1 x.2.1 x.2.2

/-! ### The formulas of the memberships -/

variable (Ms : ℕ → SM)

/-- **The test of a membership at two encoding blocks**: `q' (1_{R₀ 1} ⊗ m) q^*` is a listed member, for the symbolic
reading `S` of the membership `m` between the letter lists `lX`, `lY`. -/
def memBlk (lX lY : List ℕ) (S : SM) (q q' : Option s.Rem × Word s.Sym × SM) : RFormula :=
  let lN := s.rl none ++ [0]
  s.lmemF Ms q.1 q.2.1 q'.1 q'.2.1
    (s.scomp (s.rl q.1 ++ s.sl q.2.1) (lN ++ lX) (s.rl q'.1 ++ s.sl q'.2.1)
      (s.scomp (lN ++ lX) (lN ++ lY) (s.rl q'.1 ++ s.sl q'.2.1) q'.2.2 (s.swl Ms lN lX lY S))
      (s.sadj (lN ++ lX) (s.rl q.1 ++ s.sl q.2.1) q.2.2))

/-- **The formulas of one membership** `m`: its test at every pair of blocks of the encodings of the right-nested
words of its two letter lists, from the unit; `.ff` when its tokens do not read. -/
def memOneF (m : TM) : List RFormula :=
  match mres (sOps Ms) s.rows s.cols m.2.2 with
  | some S =>
    (s.senc Ms (s.canonG m.1) none .empty).flatMap fun q =>
      (s.senc Ms (s.canonG m.2.1) none .empty).map fun q' =>
        s.memBlk Ms (s.gl' (s.canonG m.1)) (s.gl' (s.canonG m.2.1)) S.2.2 q q'
  | none => [.ff]

/-- **The formulas of the requests of a grading part.** -/
def tableF (g : GPart) : List RFormula := g.mems.flatMap fun p => s.memOneF Ms (unpackRequest p)

end Shape

end SymPlGH.Decision.Compile.Bal
