module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapClassStates

/-!
# The second test of Lemma 15.23 at all pairs of cuts

In the proof of Lemma 15.23 (Support), the kernel of one arc is the trace of the product of the
reduced matrices of two labellings. The cuts below the root `h` are orthogonal central
projections with the sum `h`, so each reduced matrix is the sum of its parts at the cuts, and

  `K_j(z, z') = Σ_{e, e'} Tr(M_{z,e} M_{z',e'})`,

a sum of nonnegative numbers over all pairs of cuts `e, e' ≤ h` (`sum_spineK0_eq_sum_cutPairs`).
So `K_j(z, z') ≠ 0` exactly when one of these traces is not zero
(`sum_spineK0_ne_zero_iff_cutPairs`). No cut is singled out and no comparison of the traces at
different cuts is used.

With the cuts below `h` split into classes, each read in its own system of coordinates (the
classes of linked cuts), the traces at two cuts of different classes vanish and those inside one
class are tested by the readings of the class: `K_j(z, z') ≠ 0` exactly when, in one class, two
cuts at which the two prefixes live reach one cut along their strings, with the same pieces on the
window and window densities pairing to a nonzero number
(`sum_spineK0_ne_zero_iff_classStates_allCuts`); and the disjunction over the triples of cuts of
every class decides it (`exists_kpProgram_of_classStates_allCuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The kernel of one arc is the sum over all pairs of cuts**: before the `j`-th cap of `m ; c`
at two labellings with the comp label before the cap `1`, if the root is the sum of the
self-adjoint idempotents `f a` over `S`, the kernel summed over the columns of `L_h` is the sum,
over all pairs `a, a'` in `S`, of the traces of the products of the window operators of the two
labellings at `f a` and `f a'`. -/
theorem sum_spineK0_eq_sum_cutPairs (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    {ι : Type} (S : Finset ι) (f : ι → R.Reg → L.K) (hfs : ∀ a ∈ S, R.star (f a) = f a)
    (hff : ∀ a ∈ S, R.prod (f a) (f a) = f a) (hroot : R.root = ∑ a ∈ S, f a)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) (hj : j < R.capCount c)
    (hl : R.lastLab (Expr.comp m c) ℓ (j + 1) = 1) (hl' : R.lastLab (Expr.comp m c) ℓ' (j + 1) = 1) :
    (∑ s, ∑ s', R.spineK0 laws (Expr.comp m c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) =
      L.complexEmbedding (∑ a ∈ S, ∑ a' ∈ S, Matrix.trace (R.spineWin laws (f a) (Expr.comp m c) ℓ (j + 1) *
        R.spineWin laws (f a') (Expr.comp m c) ℓ' (j + 1))) := by
  have hj1 : j + 1 < R.capCount (Expr.comp m c) := by simp only [RecordDatum.capCount]; omega
  rw [R.sum_spineK0_eq_trace_spineWin laws hs hb hself _ ℓ ℓ' hj1 hl hl',
    R.spineWin_sum_cut laws S f hfs hff hself laws.root_idem hroot m hc ℓ j hj,
    R.spineWin_sum_cut laws S f hfs hff hself laws.root_idem hroot m hc ℓ' j hj, Matrix.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]

/-- **The kernel of one arc does not vanish exactly when the trace at one pair of cuts does not**:
the sum over all pairs of cuts `a, a' ≤ h` of `sum_spineK0_eq_sum_cutPairs` is a sum of
nonnegative numbers. -/
theorem sum_spineK0_ne_zero_iff_cutPairs (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    {ι : Type} (S : Finset ι) (f : ι → R.Reg → L.K) (hfs : ∀ a ∈ S, R.star (f a) = f a)
    (hff : ∀ a ∈ S, R.prod (f a) (f a) = f a) (hroot : R.root = ∑ a ∈ S, f a)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) (hj : j < R.capCount c)
    (hl : R.lastLab (Expr.comp m c) ℓ (j + 1) = 1) (hl' : R.lastLab (Expr.comp m c) ℓ' (j + 1) = 1) :
    (∑ s, ∑ s', R.spineK0 laws (Expr.comp m c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠ 0 ↔
      ∃ a ∈ S, ∃ a' ∈ S, Matrix.trace (R.spineWin laws (f a) (Expr.comp m c) ℓ (j + 1) *
        R.spineWin laws (f a') (Expr.comp m c) ℓ' (j + 1)) ≠ 0 :=
  R.sum_spineK0_ne_zero_iff_atoms laws hs hb hself S f hfs hff hroot m hc ℓ ℓ' j hj hl hl'

section Classes

variable {laws}
variable {κ : Type} [Fintype κ] (V : κ → VerShared R laws) (H : ∀ K, (V K).WindowReading)

/-- **The second test at all pairs of cuts, by classes**: when the cuts of finitely many classes,
each with its own readings, sum to the root `h`, the kernel of the two passed states before the
`j`-th cap does not vanish exactly when, in one class, two of its cuts at which the two prefixes do
not vanish reach one cut along their strings, with the same pieces on the window and window
densities pairing to a nonzero value. The actions at cuts of different classes are orthogonal. -/
theorem sum_spineK0_ne_zero_iff_classStates_allCuts (hs : R.Snake) (hb : R.StandardBends)
    (hself : R.star R.root = R.root) (S : ∀ K, Finset (H K).Atom)
    (hroot : R.root = ∑ K, ∑ a ∈ S K, (H K).cut a)
    (hact : ∀ (K K' : κ), K ≠ K' → ∀ (k : (H K).Atom) (k' : (H K').Atom) (M : List (Fin (V K).pieces))
      (M' : List (Fin (V K').pieces)) {v : List (Fin R.letters)} (hY : M.map (V K).base = v)
      (hY' : M'.map (V K').base = v) (B : (H K).NS M) (B' : (H K').NS M'), (H K).Neutral k M B →
      (H K').Neutral k' M' B' →
        Matrix.trace (castM hY hY ((H K).actM k M B) * castM hY' hY' ((H K').actM k' M' B')) = 0)
    (left : ∀ K, (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin (V K).pieces))
    (sel : ∀ K, ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin (V K).pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : ∀ K, (H K).Atom → (H K).Atom → List (Fin (V K).pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → RawProductPair (V K).pieceAlphabet (V K).blockCount)
    (Q : Fin R.signature.coupons → Prop)
    (hst : ∀ K, ∀ a ∈ S K, (V K).CapWindowStatesAt (H K) (left K) (sel K) dom (pairAt K) Q a)
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []) (hdom : dom t c)
    (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) (hnat : R.CapsNatural laws c) (hQc : R.CapsUse Q c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ) (hj : j < R.capCount c)
    (htop : R.topLabel _ ℓ = 1) (htop' : R.topLabel _ ℓ' = 1)
    (hl : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    (hl' : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1) :
    (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠ 0 ↔
      ∃ K, ∃ a ∈ S K, ∃ a' ∈ S K, ∃ k : (H K).Atom,
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart ((H K).cut a) s) (j + 1)) ∧
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart ((H K).cut a') s) (j + 1)) ∧
        (H K).trm a (left K _ ℓ j) = some k ∧ (H K).trm a' (left K _ ℓ' j) = some k ∧
        (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
          (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j ∧
        ∑ s, ∑ s', star (windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
            (pairAt K a k (left K _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j) (capWindowPos _ ℓ j)
            ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s') *
          windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
            (pairAt K a' k (left K _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j) (capWindowPos _ ℓ' j)
            ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s' ≠ 0 :=
  VerShared.sum_spineK0_ne_zero_iff_classStates V H hs hb hself S R.root hself laws.root_idem hroot hact left sel
    dom pairAt Q hst t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl' 1 1 one_ne_zero one_ne_zero rfl

variable [hfin : ∀ K, Fintype (H K).Atom] {d : ℕ}

local notation "IE" => prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
local notation "LE" => listBitEncoding (finBitEncoding d)

/-- **The program of the second test at all pairs of cuts**: from the window states of every
class at its cuts, the cuts of the classes summing to the root, the prefix tests at the cuts, the
printers of the left word and the window of every class, and the tests of the pairings of every
class, the disjunction over the triples of cuts of every class decides whether the kernel of one
arc vanishes (`sum_spineK0_ne_zero_iff_classStates_allCuts`). -/
theorem exists_kpProgram_of_classStates_allCuts (hs : R.Snake) (hb : R.StandardBends)
    (hself : R.star R.root = R.root) (S : ∀ K, Finset (H K).Atom)
    (hroot : R.root = ∑ K, ∑ a ∈ S K, (H K).cut a)
    (hact : ∀ (K K' : κ), K ≠ K' → ∀ (k : (H K).Atom) (k' : (H K').Atom) (M : List (Fin (V K).pieces))
      (M' : List (Fin (V K').pieces)) {v : List (Fin R.letters)} (hY : M.map (V K).base = v)
      (hY' : M'.map (V K').base = v) (B : (H K).NS M) (B' : (H K').NS M'), (H K).Neutral k M B →
      (H K').Neutral k' M' B' →
        Matrix.trace (castM hY hY ((H K).actM k M B) * castM hY' hY' ((H K').actM k' M' B')) = 0)
    (left : ∀ K, (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin (V K).pieces))
    (sel : ∀ K, ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin (V K).pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : ∀ K, (H K).Atom → (H K).Atom → List (Fin (V K).pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → RawProductPair (V K).pieceAlphabet (V K).blockCount)
    (Q : Fin R.signature.coupons → Prop)
    (hst : ∀ K, ∀ a ∈ S K, (V K).CapWindowStatesAt (H K) (left K) (sel K) dom (pairAt K) Q a)
    (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    (pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool (prodBitEncoding IE NB) BB)
    (eA : ∀ K, (H K).Atom → ℕ)
    (hpt : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ K, ∀ a ∈ S K,
          (pt.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)), eA K a) = true ↔
            ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart ((H K).cut a) s) (j + 1)))
    (lp : ∀ K, Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin (V K).pieces)) IE
      (listBitEncoding (finBitEncoding (V K).pieces)))
    (hlp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ K,
          (lp K).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) = left K _ ℓ j)
    (wp : ∀ K, Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin (V K).pieces)) IE
      (listBitEncoding (finBitEncoding (V K).pieces)))
    (hwp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ K,
          (wp K).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j)
    (qp : ∀ K, (H K).Atom → (H K).Atom → (H K).Atom →
      Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB)
    (hqp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 → ∀ K, ∀ a ∈ S K, ∀ a' ∈ S K, ∀ k : (H K).Atom,
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart ((H K).cut a) s) (j + 1)) →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart ((H K).cut a') s) (j + 1)) →
        (H K).trm a (left K _ ℓ j) = some k → (H K).trm a' (left K _ ℓ' j) = some k →
        (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
          (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j →
        ((qp K a a' k).run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
            Expr.encode code hr _ ℓ') = true ↔
          ∑ s, ∑ s', star (windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
              (pairAt K a k (left K _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j) (capWindowPos _ ℓ j)
              ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s') *
            windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
              (pairAt K a' k (left K _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j) (capWindowPos _ ℓ' j)
              ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s'
                ≠ 0)) :
    ∃ kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
        Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
        ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
          R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
            (kp.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
                Expr.encode code hr _ ℓ') = true ↔
              (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s')
                (j + 1)) ≠ 0) :=
  VerShared.exists_kpProgram_of_classStates V H hs hb hself S R.root hself laws.root_idem hroot hact left sel dom
    pairAt Q hst 1 1 one_ne_zero one_ne_zero (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) code hr pt eA hpt lp hlp wp
    hwp qp hqp

end Classes

end SymPlGH.Paper.SupportTest
