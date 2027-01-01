module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestsAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapClassStates
public import SymPlGH.Evaluation.Odd.Record.ReaderCountBound

/-!
# The inputs of the cap tests at the class corners below the corner atom

See Section 15.

The cap tests at `R⁺ = R.adjoinWire W` start at the cut `e = h c₀` of the root by the corner atom `c₀`, read as `1`,
where the windows compare with those at the root. The charts, readings, window states and pairing programs live at
the class corners `c_K` below `c₀`: pairwise orthogonal central idempotents covering the atoms below `e`, each with
its own shared data (`RNatCapClassPart`, `RNatCapClassFrameInputs`).

* The atoms below `e` sum to it (`exists_sum_atomsBelow`); each lies below exactly one class corner, and below the cut
  `h c_K` of the root by it. The prefix test at an atom is that of its class (`exists_atomTestProgram`), dispatched on
  the number of the atom (`RNatCapClassFrameInputs.exists_atomsPrefixProgram`).
* The kernel test at the root is the disjunction over the triples of atoms of every class
  (`VerShared.exists_kpProgram_of_classStates`): the actions at atoms of different classes lie under orthogonal cuts
  (`trace_atUnit_ocut_orth`), so their windows pair to zero (`RNatCapClassFrameInputs.nonempty_kernelInputs`).
* Hence the cap tests at every record frame (`rnatCapTests_of_classFrames`); the inputs at one corner are the case of
  one class (`RNatCapFrameInputs.toClass`, `rnatCapClassFramesAt_of_frameInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open Bend (IsFlatTreeState readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

/-! ## Actions under orthogonal cuts -/

section Orth

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Two maps under orthogonal central cuts compose to zero in trace**: for bimodule maps `X`, `Y` over the same
letters, `Tr((k X)(k' Y)) = 0` when `k k' = 0`. -/
theorem trace_atUnit_ocut_orth {u u' v : List (Fin R.letters)} (hY : u = v) (hY' : u' = v)
    {X : R.OMap u u} {Y : R.OMap u' u'} (hX : R.OBimod laws X) {k k' : R.Reg → L.K} (hk : R.IsCentral k)
    (hk' : R.IsCentral k') (h0 : R.prod k k' = 0) :
    Matrix.trace (castM hY hY (atUnit (R.regAlgebra laws) (ocut R k X)) *
      castM hY' hY' (atUnit (R.regAlgebra laws) (ocut R k' Y))) = 0 := by
  subst hY
  have h0' : R.prod k' k = 0 := by rw [prod_comm_of_central hk']; exact h0
  have hg := obimod_ocut hk hX
  have e0 : ocomp laws (ocut R k X) (ocast R hY' hY' (ocut R k' Y)) = 0 := by
    rw [← ocut_ocast, ocomp_ocut_right laws hk' _ _ hg.1 hg.2.1, ← ocut_ocomp, ocut_ocut laws]
    first
      | rw [h0, ocut_zero_left]
      | rw [h0', ocut_zero_left]
  have hz : atUnit (R.regAlgebra laws) (0 : R.OMap u u) = 0 := by
    ext p q
    simp [atUnit]
  change Matrix.trace (atUnit (R.regAlgebra laws) (ocut R k X) *
    castM hY' hY' (atUnit (R.regAlgebra laws) (ocut R k' Y))) = 0
  rw [castM_atUnit, ← atUnit_ocomp laws, e0, hz, Matrix.trace_zero]

end Orth

/-! ## The data at the class corners -/

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **A class part of the data of the cap tests at `R⁺`** (for Lemma 15.23): over given
whole lifts and letter caps `Q`, the shared data of the class, its corner `c`, an idempotent scalar, the charts of the
readers cut by `c` with their laws, a reading at every atom below `c`, the data of the prefix test at the atoms below `h
c`, the laws of the window at the atoms below `c` with their readings, the window states there and the programs of the
kernel test on the windows. -/
structure RNatCapClassPart (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws)
    (Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)) (hW : Wh.Laws)
    (Q : Fin (I.datum.adjoinWire W).signature.coupons → Prop) : Type 1 where
  V : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl)
  ha : V.BlockCoeffAlgebraic
  hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d
  pieceAt : (b : Fin I.datum.letters) → Option (Fin (I.datum.readerCount b)) → Fin V.pieces
  pa : (b : Fin (I.datum.letters + 2)) → Option (Fin ((I.datum.adjoinWire W).readerCount b)) → Fin V.pieces
  hpa : ∀ b o, pa (wemb b) o = pieceAt b o
  c : I.datum.Reg → I.L.K
  hcS : Wh.Scalar c
  hcc : I.datum.prod c c = c
  Ch : Wh.LocalCharts (cutReaders (I.datum.adjoinWire W) c V.reader)
  hC : Ch.Laws
  hRd : Wh.ReaderLaws (cutReaders (I.datum.adjoinWire W) c V.reader)
  hlsupp : ∀ (a : Fin V.pieces) (e : Wh.Atom), Wh.reach (cutReaders (I.datum.adjoinWire W) c V.reader) a e ≠ none →
    (I.datum.adjoinWire W).prod e.1 (Ch.leftSupp a) = e.1
  hread : ∀ e : Wh.Atom, I.datum.prod e.1 c = e.1 → ∃ ρ : Wh.AtomReading Ch.ty V.spin V.parity e, ρ.Laws
  data : ∀ i : AtomsBelow Wh (rootCut I c),
    WholeLifts.AtomPrefixData W I.laws hWl I.datum.IsLetterCap Ch I.code hr pa i.1 c
  hL : WindowLawsFused Wh V Ch c
  ρ : ∀ i : AtomsBelow Wh c, Wh.AtomReading Ch.ty V.spin V.parity i.1
  hρ : ∀ i, (ρ i).Laws
  pairAt : AtomsBelow Wh c → AtomsBelow Wh c → List (Fin V.pieces) →
    (e : Expr (I.datum.adjoinWire W).signature [] []) →
    Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount e → ℕ →
    Overlap.RawProductPair V.pieceAlphabet V.blockCount
  hst : ∀ a, V.CapWindowStatesAt (windowReadingFused Wh V Ch c hL ρ hρ)
    (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt)))
    (wembSel W (I.datum.pieceOfTable pieceAt)) (WembDom W I.laws I.datum.IsLetterCap) pairAt Q a
  qp : AtomsBelow Wh c → AtomsBelow Wh c → AtomsBelow Wh c →
    Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
        (listBitEncoding (finBitEncoding I.d))) BB
  hqp : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
    ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (j : ℕ), j < (I.datum.adjoinWire W).capCount c' →
      (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (j + 1) = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ' (j + 1) = 1 → ∀ a a' k : AtomsBelow Wh c,
      (I.datum.adjoinWire W).prod a.1.1 (rootCut I c) = a.1.1 →
      (I.datum.adjoinWire W).prod a'.1.1 (rootCut I c) = a'.1.1 →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
        ((I.datum.adjoinWire W).cutStart a.1.1 s) (j + 1)) →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ'
        ((I.datum.adjoinWire W).cutStart a'.1.1 s) (j + 1)) →
      trmBelow hL.hclose a (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
        (Expr.comp (readAll t) c') ℓ j) = some k →
      trmBelow hL.hclose a' (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
        (Expr.comp (readAll t) c') ℓ' j) = some k →
      V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ.2.1)
          (Expr.comp (readAll t) c') ℓ j =
        V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ'.2.1)
          (Expr.comp (readAll t) c') ℓ' j →
      (((qp a a' k).run ((j, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code hr _ ℓ)),
          Expr.encode I.code hr _ ℓ') = true) ↔
        ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt a k (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
              (Expr.comp (readAll t) c') ℓ j) (Expr.comp (readAll t) c') ℓ j) (capWindowPos _ ℓ j)
            (V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s') *
          windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt a' k (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
              (Expr.comp (readAll t) c') ℓ' j) (Expr.comp (readAll t) c') ℓ' j) (capWindowPos _ ℓ' j)
            (V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s' ≠ 0)

/-- **The data of the cap tests at `R⁺` at the class corners below a corner atom** (Lemma 15.23):
the whole lifts; the corner `c₀`, an idempotent scalar with `e = h c₀` a scalar read as `1`, where the
window traces compare with those at the root; the letter caps `Q`; and finitely many class parts at pairwise orthogonal
class corners below `c₀` covering the atoms below `e`. -/
structure RNatCapClassFrameInputs (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws) :
    Type 1 where
  Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)
  hW : Wh.Laws
  c₀ : I.datum.Reg → I.L.K
  hc₀S : Wh.Scalar c₀
  hc₀c : I.datum.prod c₀ c₀ = c₀
  heS : Wh.Scalar (I.datum.prod I.datum.root c₀)
  hζ : ∑ i, I.datum.reading i * rootCut I c₀ i = 1
  hwin : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
    ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (n : ℕ),
      (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
      (I.datum.adjoinWire W).rootMat.trace *
          Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I c₀)
              (Expr.comp (readAll t) c') ℓ n *
            (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I c₀)
              (Expr.comp (readAll t) c') ℓ' n) =
        ((I.datum.adjoinWire W).cutMat (rootCut I c₀)).trace *
          Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
              (Expr.comp (readAll t) c') ℓ n *
            (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
              (Expr.comp (readAll t) c') ℓ' n)
  Q : Fin (I.datum.adjoinWire W).signature.coupons → Prop
  hPQ : ∀ k, I.datum.IsLetterCap k → Q (wembCoupon W k)
  κ : Type
  [finκ : Fintype κ]
  part : κ → RNatCapClassPart I W hWl Wh hW Q
  below : ∀ K, I.datum.prod (part K).c c₀ = (part K).c
  orth : ∀ K K', K ≠ K' → I.datum.prod (part K).c (part K').c = 0
  cover : ∀ e : Wh.Atom, I.datum.prod e.1 (rootCut I c₀) = e.1 → ∃ K, I.datum.prod e.1 (part K).c = e.1

attribute [instance] RNatCapClassFrameInputs.finκ

namespace RNatCapClassFrameInputs

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws} (A : RNatCapClassFrameInputs I W hWl)

/-- **The cut `e = h c₀` is a nonzero self-adjoint central idempotent below the root, a scalar of the whole lifts.** -/
theorem rootCut_laws :
    I.datum.IsCentral (rootCut I A.c₀) ∧ I.datum.prod (rootCut I A.c₀) (rootCut I A.c₀) = rootCut I A.c₀ ∧
      I.datum.prod I.datum.root (rootCut I A.c₀) = rootCut I A.c₀ ∧
      I.datum.star (rootCut I A.c₀) = rootCut I A.c₀ ∧ rootCut I A.c₀ ≠ 0 ∧ A.Wh.Scalar (rootCut I A.c₀) := by
  obtain ⟨heC, hee, heh⟩ := prod_root_cut I.laws A.hc₀S.1 A.hc₀c
  refine ⟨heC, hee, heh, star_eq_of_centralIdem I.laws heC hee, fun h0 => ?_, A.heS⟩
  have h := A.hζ
  rw [h0] at h
  simp at h

/-- **The atoms below the cut**, summing to it (`exists_sum_atomsBelow`). -/
def atoms : Finset (AtomsBelow A.Wh (rootCut I A.c₀)) :=
  Classical.choose (exists_sum_atomsBelow A.rootCut_laws.2.2.2.2.2 A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1)

/-- The root cut is the sum of the atoms. -/
theorem sum_atoms : rootCut I A.c₀ = ∑ a ∈ A.atoms, a.1.1 :=
  Classical.choose_spec
    (exists_sum_atomsBelow A.rootCut_laws.2.2.2.2.2 A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1)

/-- The atoms sum to the root cut. -/
theorem sum_atoms_coe : ∑ i : A.atoms, i.1.1.1 = rootCut I A.c₀ :=
  (Finset.sum_coe_sort A.atoms fun a => a.1.1).trans A.sum_atoms.symm

/-- The root cut fixes every atom. -/
theorem prod_rootCut_atom (i : A.atoms) : I.datum.prod (rootCut I A.c₀) i.1.1.1 = i.1.1.1 := by
  rw [prod_comm_of_central A.rootCut_laws.1]
  exact i.1.2

/-- **The class of an atom below the cut** (`cover`). -/
def classOf (a : AtomsBelow A.Wh (rootCut I A.c₀)) : A.κ := (A.cover a.1 a.2).choose

/-- The class of an atom below the root cut contains it: the atom is fixed by its class idempotent.
-/
theorem classOf_spec (a : AtomsBelow A.Wh (rootCut I A.c₀)) : I.datum.prod a.1.1 (A.part (A.classOf a)).c = a.1.1 :=
  (A.cover a.1 a.2).choose_spec

/-- **An atom lies below at most one class corner** (`orth`). -/
theorem class_unique (e : A.Wh.Atom) {K K' : A.κ} (hK : I.datum.prod e.1 (A.part K).c = e.1)
    (hK' : I.datum.prod e.1 (A.part K').c = e.1) : K = K' := by
  by_contra hne
  apply e.2.2.2.2.1
  calc e.1 = I.datum.prod (I.datum.prod e.1 (A.part K').c) (A.part K).c := by rw [hK', hK]
    _ = I.datum.prod e.1 (I.datum.prod (A.part K').c (A.part K).c) := I.datum.prod_assoc I.laws _ _ _
    _ = 0 := by rw [A.orth K' K (Ne.symm hne), I.datum.prod_zero_right']

/-- **An atom below the cut and below a class corner lies below the cut of the root by the class corner.** -/
theorem prod_rootCut_part (e : A.Wh.Atom) (he : I.datum.prod e.1 (rootCut I A.c₀) = e.1) (K : A.κ)
    (hK : I.datum.prod e.1 (A.part K).c = e.1) : I.datum.prod e.1 (rootCut I (A.part K).c) = e.1 := by
  have hroot : I.datum.prod e.1 I.datum.root = e.1 := by
    calc I.datum.prod e.1 I.datum.root = I.datum.prod (I.datum.prod e.1 (rootCut I A.c₀)) I.datum.root := by rw [he]
      _ = I.datum.prod e.1 (I.datum.prod (rootCut I A.c₀) I.datum.root) := I.datum.prod_assoc I.laws _ _ _
      _ = I.datum.prod e.1 (rootCut I A.c₀) := by
          rw [prod_comm_of_central A.rootCut_laws.1, A.rootCut_laws.2.2.1]
      _ = e.1 := he
  show I.datum.prod e.1 (I.datum.prod I.datum.root (A.part K).c) = e.1
  rw [← I.datum.prod_assoc I.laws, hroot, hK]

/-- **The prefix test at the atoms below the cut as a program** (for Lemma 15.23): at each atom
the test of its class (`exists_atomTestProgram`, at the readers cut by the class corner), dispatched on the number of
the atom. -/
theorem exists_atomsPrefixProgram (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') :
    ∃ pt : Program ((ℕ × (List ExprToken × List (Fin I.d))) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) NB) BB,
      ∀ (hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d) {w : List (Fin (I.datum.letters + 2))}
        (t : Expr (I.datum.adjoinWire W).signature [] w)
        (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
        ∀ (ℓ : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
          (Expr.comp (readAll t) c')) (n : ℕ),
          n ≤ (I.datum.adjoinWire W).capCount c' → (I.datum.adjoinWire W).topLabel _ ℓ = 1 →
          (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (n + 1) = 1 → ∀ i : A.atoms,
            (pt.run ((n, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code hr _ ℓ)),
                (Fintype.equivFin A.atoms i).val) = true ↔
              ∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
                ((I.datum.adjoinWire W).cutStart i.1.1.1 s) (n + 1)) := by
  classical
  haveI : Finite A.Wh.Atom := A.Wh.finite_atom
  letI : Fintype A.Wh.Atom := Fintype.ofFinite _
  have hs' := adjoinWire_snake hs hWl
  have hb' := adjoinWire_standardBends hb hWl
  have key : ∀ i : A.atoms, ∃ test : Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB,
      ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
        (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
        ∀ (ℓ : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
          (Expr.comp (readAll t) c')) (n : ℕ),
          n ≤ (I.datum.adjoinWire W).capCount c' → (I.datum.adjoinWire W).topLabel _ ℓ = 1 →
          (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (n + 1) = 1 →
            (test.run (n, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code (A.part (A.classOf i.1)).hr _ ℓ)) =
                true ↔
              ∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
                ((I.datum.adjoinWire W).cutStart i.1.1.1 s) (n + 1)) := by
    intro i
    set B := A.part (A.classOf i.1) with hB
    have hcC : (I.datum.adjoinWire W).IsCentral B.c := B.hcS.1
    have hcs : (I.datum.adjoinWire W).star B.c = B.c := star_eq_of_centralIdem (adjoinWire_laws I.laws hWl) hcC B.hcc
    have hrb := obimod_cutReaders hcC B.V.obimod_reader
    have hri := cutReaders_idem hcC B.hcc B.V.obimod_reader B.V.reader_idem
    have hra := cutReaders_adj hcC B.V.obimod_reader hcs B.V.oadj_reader
    have hle : I.datum.prod i.1.1.1 (rootCut I B.c) = i.1.1.1 :=
      A.prod_rootCut_part i.1.1 i.1.2 _ (A.classOf_spec i.1)
    exact WholeLifts.exists_atomTestProgram W I.laws hWl I.datum.IsLetterCap A.hW B.hC B.hRd hrb hri hra hs' hb' hp
      B.hlsupp (transportFacts_of A.hW B.hC B.hRd hrb hri hra hs') (w3Facts_of A.hW B.hC B.hRd hrb hri hra hs')
      (readingFacts_of A.hW B.hC B.hRd hrb hri hra hs' B.c B.hread) (fun _ hk => hk) B.ha I.code B.hr B.pieceAt
      B.pa B.hpa i.1.1 (B.data ⟨i.1.1, hle⟩)
  choose test htest using key
  let M := Fintype.card A.atoms
  let progs : ℕ → Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB :=
    fun j => if h : j < M then test ((Fintype.equivFin A.atoms).symm ⟨j, h⟩) else constant _ BB false
  refine ⟨dispatchProgram progs (List.range M), ?_⟩
  intro hr w t c' hdom ℓ n hn htop hlast i
  rw [dispatchProgram_run progs _ _ (List.range M) (List.mem_range.mpr (Fintype.equivFin A.atoms i).isLt)]
  have hp' : progs (Fintype.equivFin A.atoms i).val = test i := by
    show (if h : (Fintype.equivFin A.atoms i).val < M then test ((Fintype.equivFin A.atoms).symm
      ⟨(Fintype.equivFin A.atoms i).val, h⟩) else constant _ BB false) = test i
    rw [dite_eq_left (Fintype.equivFin A.atoms i).isLt, Fin.eta, Equiv.symm_apply_apply]
  rw [hp']
  exact htest i t c' hdom ℓ n hn htop hlast

/-- **The window reading of a class part.** -/
abbrev reading (K : A.κ) : (A.part K).V.WindowReading :=
  windowReadingFused A.Wh (A.part K).V (A.part K).Ch (A.part K).c (A.part K).hL (A.part K).ρ (A.part K).hρ

open Classical in
/-- **The atoms of the cut in a class**, as atoms below its class corner. -/
def classAtoms (K : A.κ) : Finset (A.reading K).Atom :=
  (A.atoms.subtype fun a : AtomsBelow A.Wh (rootCut I A.c₀) => I.datum.prod a.1.1 (A.part K).c = a.1.1).map
    ⟨fun x => (⟨x.1.1, x.2⟩ : AtomsBelow A.Wh (A.part K).c), fun x y h => by
      have h1 := congrArg (fun z : AtomsBelow A.Wh (A.part K).c => z.1) h
      exact Subtype.ext (Subtype.ext h1)⟩

open Classical in
/-- **The atoms of the classes together sum to the cut.** -/
theorem rootCut_eq_sum_classAtoms :
    rootCut I A.c₀ = ∑ K, ∑ a ∈ A.classAtoms K, (A.reading K).cut a := by
  have h1 : ∀ K, ∑ a ∈ A.classAtoms K, (A.reading K).cut a =
      A.atoms.sum (fun a : AtomsBelow A.Wh (rootCut I A.c₀) =>
        if I.datum.prod a.1.1 (A.part K).c = a.1.1 then a.1.1 else 0) := by
    intro K
    rw [classAtoms, Finset.sum_map, ← Finset.sum_filter]
    exact Finset.sum_subtype_eq_sum_filter (fun a : AtomsBelow A.Wh (rootCut I A.c₀) => a.1.1)
  refine A.sum_atoms.trans ?_
  rw [Finset.sum_congr rfl fun K _ => h1 K, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (A.classOf a)]
  · rw [ite_eq_left (A.classOf_spec a)]
  · intro K _ hK
    rw [ite_eq_right]
    intro h
    exact hK (A.class_unique a.1 h (A.classOf_spec a))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The actions at atoms of different classes are orthogonal**: the atoms lie under orthogonal class corners. -/
theorem trace_actM_classes (K K' : A.κ) (hKK : K ≠ K') (k : (A.reading K).Atom) (k' : (A.reading K').Atom)
    (M : List (Fin (A.part K).V.pieces)) (M' : List (Fin (A.part K').V.pieces)) {v : List (Fin (I.datum.letters + 2))}
    (hY : M.map (A.part K).V.base = v) (hY' : M'.map (A.part K').V.base = v) (B : (A.reading K).NS M)
    (B' : (A.reading K').NS M') (hB : (A.reading K).Neutral k M B) (_hB' : (A.reading K').Neutral k' M' B') :
    Matrix.trace (castM hY hY ((A.reading K).actM k M B) * castM hY' hY' ((A.reading K').actM k' M' B')) = 0 := by
  have h0 : (I.datum.adjoinWire W).prod k.1.1 k'.1.1 = 0 := by
    have hk : (I.datum.adjoinWire W).prod k.1.1 (A.part K).c = k.1.1 := k.2
    have hk' : (I.datum.adjoinWire W).prod k'.1.1 (A.part K').c = k'.1.1 := k'.2
    have ho : (I.datum.adjoinWire W).prod (A.part K).c (A.part K').c = 0 := A.orth K K' hKK
    have hlaws := adjoinWire_laws I.laws hWl
    calc (I.datum.adjoinWire W).prod k.1.1 k'.1.1
        = (I.datum.adjoinWire W).prod ((I.datum.adjoinWire W).prod k.1.1 (A.part K).c)
            ((I.datum.adjoinWire W).prod (A.part K').c k'.1.1) := by
          rw [hk, prod_comm_of_central (A.part K').hcS.1 k'.1.1, hk']
      _ = (I.datum.adjoinWire W).prod k.1.1 ((I.datum.adjoinWire W).prod
            ((I.datum.adjoinWire W).prod (A.part K).c (A.part K').c) k'.1.1) := by
          rw [(I.datum.adjoinWire W).prod_assoc hlaws, (I.datum.adjoinWire W).prod_assoc hlaws (A.part K).c]
      _ = 0 := by rw [ho, (I.datum.adjoinWire W).prod_zero_left', (I.datum.adjoinWire W).prod_zero_right']
  exact trace_atUnit_ocut_orth (adjoinWire_laws I.laws hWl) hY hY'
    (obimod_act (A.part K).hL.hW (A.part K).hL.hC M hB.1.1) k.1.2.1.1 k'.1.2.1.1 h0

include A in
/-- **The kernel test at the root from the classes** (for Lemma 15.23): from the window states of
every class at its atoms of the cut, the trace ratio of the cut, the prefix tests at the atoms, the printers of the left
word and the window of every class, and the tests of the pairings of every class
(`VerShared.exists_kpProgram_of_classStates`). -/
theorem nonempty_kernelInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') (hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d) :
    Nonempty (RootKernelWembInputs I) := by
  classical
  have : Finite A.Wh.Atom := A.Wh.finite_atom
  letI hfin : ∀ K, Fintype (A.reading K).Atom := fun K =>
    @Fintype.ofFinite (AtomsBelow A.Wh (A.part K).c) inferInstance
  have hs' := adjoinWire_snake hs hWl
  have hb' := adjoinWire_standardBends hb hWl
  have hself := star_root_of_laws (adjoinWire_laws I.laws hWl)
  have hroot0 : I.datum.root ≠ 0 := fun h0 => A.rootCut_laws.2.2.2.2.1 (by
    show I.datum.prod I.datum.root A.c₀ = 0
    rw [h0]
    ext i
    simp [RecordDatum.prod])
  have hρ₀ : (I.datum.adjoinWire W).rootMat.trace ≠ 0 :=
    trace_cutMat_ne_zero (adjoinWire_laws I.laws hWl) hself (adjoinWire_laws I.laws hWl).root_idem hroot0
  have hρ₁ : ((I.datum.adjoinWire W).cutMat (rootCut I A.c₀)).trace ≠ 0 :=
    trace_cutMat_ne_zero (adjoinWire_laws I.laws hWl) A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1
      A.rootCut_laws.2.2.2.2.1
  obtain ⟨pt, hpt⟩ := A.exists_atomsPrefixProgram hs hb hp
  choose lp hlp using fun K => exists_leftPrinter_wemb W I.laws I.datum.IsLetterCap I.code hr (A.part K).pieceAt
  choose wp hwp using fun K => exists_windowPrinter_wemb W I.laws I.datum.IsLetterCap I.code hr (A.part K).pieceAt
  let eA : ∀ K, (A.reading K).Atom → ℕ := fun _ a =>
    if h : ∃ b ∈ A.atoms, b.1 = a.1 then (Fintype.equivFin A.atoms ⟨h.choose, h.choose_spec.1⟩).val else 0
  have hmemS : ∀ K (a : (A.reading K).Atom), a ∈ A.classAtoms K → ∃ b ∈ A.atoms, b.1 = a.1 := by
    intro K a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    exact ⟨x.1, (Finset.mem_subtype.mp hx), rfl⟩
  obtain ⟨kp, hkp⟩ := VerShared.exists_kpProgram_of_classStates (fun K => (A.part K).V) A.reading hs' hb' hself
    A.classAtoms (rootCut I A.c₀) A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1 A.rootCut_eq_sum_classAtoms
    A.trace_actM_classes
    (fun K => leftOfSel (wembSel W (I.datum.pieceOfTable (A.part K).pieceAt)))
    (fun K => wembSel W (I.datum.pieceOfTable (A.part K).pieceAt))
    (WembDom W I.laws I.datum.IsLetterCap) (fun K => (A.part K).pairAt) A.Q (fun K a _ => (A.part K).hst a)
    (I.datum.adjoinWire W).rootMat.trace ((I.datum.adjoinWire W).cutMat (rootCut I A.c₀)).trace hρ₀ hρ₁
    (fun t c' hdom _ _ _ _ ℓ ℓ' j _ h1 h2 _ _ => A.hwin t c' hdom ℓ ℓ' (j + 1) h1 h2)
    I.code hr pt eA
    (fun t c' hdom _ _ _ _ ℓ j hj htop hlast K a ha => by
      have hex := hmemS K a ha
      have e1 : eA K a = (Fintype.equivFin A.atoms ⟨hex.choose, hex.choose_spec.1⟩).val := by
        show (if h : ∃ b ∈ A.atoms, b.1 = a.1 then
          (Fintype.equivFin A.atoms ⟨h.choose, h.choose_spec.1⟩).val else 0) = _
        rw [dite_eq_left_of_eq_true (eq_true hex)]
      have h := hpt hr t c' hdom ℓ j hj.le htop hlast ⟨hex.choose, hex.choose_spec.1⟩
      rw [← e1] at h
      rw [h]
      have hc : hex.choose.1.1 = (A.reading K).cut a := by
        show hex.choose.1.1 = a.1.1
        rw [hex.choose_spec.2]
      rw [hc])
    lp (fun t c' hdom _ _ _ _ ℓ j _ _ _ K => hlp K t c' hdom ℓ j)
    wp (fun t c' hdom _ _ _ _ ℓ j _ _ _ K => (hwp K t c' hdom ℓ j).trans rfl)
    (fun K => (A.part K).qp) (fun t c' hdom _ _ _ _ ℓ ℓ' j hj h1 h2 h3 h4 K a ha a' ha' k hs₁ hs₂ hk hk' hwin =>
      (A.part K).hqp t c' hdom ℓ ℓ' j hj h1 h2 h3 h4 a a' k
        (by obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
            exact A.prod_rootCut_part x.1.1 x.1.2 K x.2)
        (by obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha'
            exact A.prod_rootCut_part x.1.1 x.1.2 K x.2) hs₁ hs₂ hk hk' hwin)
  exact ⟨{
    W := W
    hWl := hWl
    hr := hr
    kp := kp
    hkp := fun t c' hdom ℓ ℓ' j hj h1 h2 h3 h4 _ _ => by
      obtain ⟨ht, hc, hn, hu⟩ := shapes_of_wembDom W I.laws hWl A.hPQ hdom
      exact hkp t c' hdom ht hc hn hu ℓ ℓ' j hj h1 h2 h3 h4 }⟩

include A in
/-- **The programs of the cap tests on the record legs from the data at the class corners**
(Lemma 15.23): the prefix test at the root is the disjunction over the atoms of the cut of the tests of their
classes (`exists_atomsPrefixProgram`, `exists_prefixProgram_of_wemb`, `exists_rootPrefixProgram`), and the kernel test
is that of the classes (`nonempty_kernelInputs`, `exists_kernelProgram_of_wemb`). -/
theorem capTestPhysPrograms (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hQ : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse I.datum.IsLetterCap c)
    (hRS : I.datum.RootScalarAt I.laws) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') : CapTestPhysPrograms I C CL := by
  have hself := star_root_of_laws I.laws
  have hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d :=
    readerCount_le_of_code (R := I.datum.adjoinWire W) I.code
  obtain ⟨pt₀, hpt₀⟩ := A.exists_atomsPrefixProgram hs hb hp
  obtain ⟨pt, hpt⟩ := exists_prefixProgram_of_wemb W I.laws hWl I.datum.IsLetterCap I.code hr
    (Fintype.equivFin A.atoms) (fun i => i.1.1.1) pt₀ (hpt₀ hr)
  obtain ⟨rp, hrp⟩ := exists_rootPrefixProgram I hRS hself A.rootCut_laws.1 A.rootCut_laws.2.1
    A.rootCut_laws.2.2.1 A.rootCut_laws.2.2.2.2.1 (Fintype.equivFin A.atoms) (fun i => i.1.1.1) A.sum_atoms_coe
    A.prod_rootCut_atom pt hpt
  obtain ⟨K⟩ := A.nonempty_kernelInputs hs hb hp hr
  obtain ⟨kp, hkp⟩ := exists_kernelProgram_of_wemb K.W I.laws K.hWl I.datum.IsLetterCap I.code K.hr K.kp K.hkp
  exact capTestPhysPrograms_of I C CL hcaps hQ hRS hself rp hrp kp hkp

end RNatCapClassFrameInputs

end Inputs


/-! ## The inputs at one corner as one class -/

section OneClass

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

end OneClass

/-! ## The cap tests at every record frame -/

/-- **The data of the cap tests at `R⁺` at the class corners at every record frame** (Lemma 15.23):
as `RNatCapFrameInputsAt`, with the data at the class corners below the corner atom. -/
def RNatCapClassFramesAt : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
        ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
            (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
          (E : X.ExtendedReaders) {q' : ℕ}
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
          RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
              (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF →
            ∃ sh : Bool, Nonempty (RNatCapClassFrameInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)
              (X.fusedBendWireSys E.srt E.rs E.readerL sh) (X.fusedBendWire_lawsSys E.srt E.rs E.readerL sh))


/-- **The cap tests at every record frame from the data at the class corners** (Lemma 15.23): the
prefix test at the root is the disjunction over the atoms of the cut of the tests of their classes
(`RNatCapClassFrameInputs.exists_atomsPrefixProgram`, `exists_prefixProgram_of_wemb`, `exists_rootPrefixProgram`),
and the kernel test is that of the classes (`RNatCapClassFrameInputs.nonempty_kernelInputs`,
`exists_kernelProgram_of_wemb`). -/
theorem rnatCapTests_of_classFrames (h : RNatCapClassFramesAt) : RNatCapTests := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨sh, ⟨A⟩⟩ := h C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact A.capTestPhysPrograms _ CL (X.rnatCompilation_naturalSys E.srt E.rs E.readerL E.readerLaws)
    (X.rnatCompilation_letterCapsSys E.srt E.rs E.readerL E.readerLaws) hF.rootScalar
    (X.fusedBend_snakeSys E.srt E.rs E.readerL) hF.bends
    (adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys E.srt E.rs E.readerL)
      (X.fusedBendWire_capsSys E.srt E.rs E.readerL sh).1 (X.fusedBendWire_capsSys E.srt E.rs E.readerL sh).2)

end SymPlGH.Evaluation.Odd.Record
