module

public import SymPlGH.Decision.Compile.Bal.RepSemLeaf
public import SymPlGH.Decision.Compile.Bal.OrdPal.Native

/-!
# The linear tests of the ordinary branch at the readings of a realized category

Section 43 (at finite type each original diagram there is flat, since both exposed phases are one, so its
synchronized replica passes the linear test of Theorem 41.3, and so does the native span), Section 17, and
Theorem 43.9 (every vector returned at the tested `A` boundaries belongs to the native span, which passes the
linear test), with Section 43 and Lemma 41.2.

At an ordinary sheet with FRT and a certificate in row form, suppose that for every leaf `(u_a, r_a, T_a)` the
decoded value `M_ℓ · M · M_{r_a}` of the reading of every map from the word of the leaf to the tested word `A A`
of a realized category lies in the span of the mixed replica readings, at the positions `posRep` of the replica
tuples of `ordDeg c` digits, of the field representatives of the native class tables at `A A` (`ordNative`,
`mixedReads`). Then the linear tests of the ordinary branch (`testsAtFn` at the coordinate pairs
`mixedPairs (nCls c) (mixedPrefix (ordL c))` of the mixed tests) hold at the readings (`ordinary_repSem`): the native
class tables are `l`-flat at FRT (`ordNative_flat`), so they have torsion ratios, the mixed tests pass on the span of
the mixed replica readings (`pass_of_mixedSpan`), the coordinate pairs of the code are the positions of the head and
tail tuples (`mixedPairs_posRep`), and the tests at the readings reduce to the decoded values of the maps from the
words of the leaves to the tested word (`repSem_of_leafDec`). For identical copies the coordinate pairs
`replicaPairs` are the positions of the tuples `(x^{N+1}, y)` and `(x, y^{N+1})` (`replicaPairs_posRep`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

universe u v

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Assembly
open SymPlGH.Decision.Replica
open SymPlGH.GHStatement

/-! ### The coordinate pairs are the positions of the replica tuples -/

/-! ### The tests at the readings -/

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **The native decoding at the tested word** (Theorem 43.9: every vector returned at the tested `A`
boundaries belongs to the native span): for every leaf `(u_a, r_a, T_a)`, the decoded value `M_ℓ · M · M_{r_a}`
of the reading of every map from the word of the leaf to the tested word lies in the span of the mixed replica
readings of the field representatives of the native class tables at `A A`. -/
def OrdNativeDecAt {q : ℕ} (P : Presentation q) (c : SheetCode) [NeZero (nCls c)] (s : Shape) (A : ℕ → FM)
    (lay : RowsLayout) : Prop :=
  ∀ y ∈ lay.2.1, ∀ M, CornerRd G R D hz (s.gl' (s.canonG y.2.2)) (s.gl' (s.canonG lay.2.2.1)) M →
    leafDec s A lay y M ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
      (posRep (ordDegAt pf c) (nCls c)) (ordNative P c))

/-- `OrdNativeDecAt` at the period of the procedure. -/
abbrev OrdNativeDec := @OrdNativeDecAt codePeriod

/-- **The linear tests of the ordinary branch hold at the readings** (Theorems 41.3 and 43.9): at an
ordinary sheet with FRT, for a certificate in row form with block identities holding
at the matrices, the letters and reference of the realization and encoding blocks reading maps of the realized
category, the native decoding at the tested word gives the linear tests at the readings. -/
theorem ordinary_repSemAt {q : ℕ} (P : Presentation q) {c : SheetCode} [NeZero (nCls c)]
    (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    {s : Shape} {A : ℕ → FM} {lay : RowsLayout}
    (hblk : ∀ e ∈ blkReq s lay, e ∈ s.extra) (hExtra : s.Extra A)
    (hdims : s.dims = bimDims G R D z) (hk : s.kdim = F.k)
    (henc : ∀ cs ∈ lay.2.2.1 :: lay.2.1.map (·.2.2), ∀ p ∈ encBlocks s lay.1.2.2.2.1 cs,
      TokRd G R D hz s A p.2.2 (s.gl' (s.canonG cs)) (blkNl s p.1 p.2.1))
    (hnat : OrdNativeDecAt pf G R D hz P c s A lay) :
    RepSem G R D hz s A (testsAtFn s lay (mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt pf c)))) := by
  have hl : 0 < ordLAt pf c := by have := (ordLAt_even_one_lt pf c).2; omega
  have hev : Even (ordLAt pf c) := even_iff_two_dvd.mpr ⟨_, ordL_eqAt pf c⟩
  refine repSem_of_leafDec G R D hz hblk hExtra hdims hk henc fun y hy M hM w hw => ?_
  obtain ⟨x, x', rfl⟩ := mixedPairs_posRep hw
  exact pass_of_mixedSpan (SymPlGH.Decision.Arithmetic.detectsTorsion_mixedExp hl hev) (posRep (ordDegAt pf c) (nCls c))
    (FlatFamily.hasTorsionRatios (Nat.lt_trans Nat.zero_lt_one (ordLAt_even_one_lt codePeriod c).2)
      (ordNative_flat P hS hF hd)) (hnat y hy M hM) x x'

end Corner

end SymPlGH.Decision.Compile.Bal.OrdPal
