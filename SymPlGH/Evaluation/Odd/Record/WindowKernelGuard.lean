module

public import SymPlGH.Evaluation.Odd.Record.WindowKernelProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestSameBridge

/-!
# The kernel test on the window at the atoms of a guard

Theorem 15.22 and Lemmas 15.23 and 15.24.

`exists_qpProgram` with the hypotheses of the kernel test and the basis tuples of the window needed only where a guard
holds (`exists_qpProgramOn`); the hypotheses of the kernel test for two pairs before a cap from the validity of the
two pairs at their inputs (`kernelHyp_prefixRawAt_of_valid`); the basis tuples of the pieces of a window
(`exists_wordIdx_window`); and lists of the blocks of the caps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap KernelLists
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-! ### Lists -/

section Lists

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The blocks of the caps at indices are the caps at their positions with the indices.** -/
theorem capBlockListTwP_eq_mapIdx [Monoid G] {m : ℕ} (J : ℕ → Fin m) {w : List (Fin n)} {c : Expr S w []}
    (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) :
    capBlockListTwP (fun i _ => J i) c ℓ =
      (capVertices c ℓ (List.range w.length)).mapIdx fun i x => (J i, x.positions) := by
  unfold capBlockListTwP
  rw [← capVerticesTw_fst hc ℓ (List.range w.length) (List.replicate w.length 1)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- The first entries of an indexed map are the indexed map of the first entries. -/
theorem mapIdx_take_comm {α β : Type} (f : ℕ → α → β) (l : List α) (j : ℕ) :
    (l.mapIdx f).take j = (l.take j).mapIdx f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

end Lists

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
open VerificationData (capWindowPos_labels mapIdx_map_snd)

/-! ### The kernel test on the window at the atoms where a guard holds -/

/-- **The pairing of two window densities is decided by one program at the atoms of a guard**
(Theorem 15.22 and Lemmas 15.23 and 15.24): `exists_qpProgram`, with the hypotheses of the kernel
test and the basis tuples of the
window needed only at atoms where the guard `g` holds for the labelling before the cap, the kernel test at the atom `k`
being read at a member `mem k` with a diagram system (Lemma 15.16: the fibre at the component reached). -/
theorem exists_qpProgramOn (ha : V.BlockCoeffAlgebraic) {Atom : Type} (trm : Atom → List (Fin V.pieces) → Option Atom)
    {act : Atom → PhaseAction V} (mem : ∀ k, PhaseComp (act k)) (dsys : ∀ k, (mem k).DiagramSystem)
    (A : Atom → Fin V.blockCount → Prop) (hA : ∀ k b, A k b → (mem k).DiagramBlock (dsys k) b) {d : ℕ}
    (code : R.Perms ↪ Fin d)
    (hr : ∀ a, R.readerCount a ≤ d)
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (Q : Fin R.signature.coupons → Prop)
    (left win : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces))
    (pairAt : Atom → Atom → List (Fin V.pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → RawProductPair V.pieceAlphabet V.blockCount)
    (g : Atom → (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → Prop)
    (pp : Atom → Atom → Program (ℕ × (List ExprToken × List (Fin d))) (RawProductPair V.pieceAlphabet V.blockCount)
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
      (rawProductPairBits V.pieceAlphabet V.blockCount))
    (yp : Program (ℕ × (List ExprToken × List (Fin d))) (List ℕ)
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NL)
    (hpp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        ∀ a k, trm a (left _ ℓ j) = some k →
          (pp a k).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j)
    (hyp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          yp.run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j)
    (hker : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
        ∀ a a' k, g a _ ℓ j → g a' _ ℓ' j → trm a (left _ ℓ j) = some k → trm a' (left _ ℓ' j) = some k →
          win _ ℓ j = win _ ℓ' j →
          (∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
            KernelHyp (V.blockSpinors coeff) (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j)
              (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j)
              (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j)) ∧
          (mem k).LiveWord (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1 ∧
          (mem k).LiveWord (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j).1 ∧
          ∀ β ∈ (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.1 ++
              (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.2 ++
              (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j).2.1 ++
              (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j).2.2, A k β.1)
    (hv : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        ∀ a k, g a _ ℓ j → trm a (left _ ℓ j) = some k →
          ∀ x : Overlap.Assignment (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1,
            ∃ s : WordIdx V.spin (win _ ℓ j),
              wordIdxNats s = (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j).map (Overlap.letterAt x)) :
    ∃ qp : Atom → Atom → Atom → Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
        (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
          (listBitEncoding (finBitEncoding d))) BB,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
        Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
        ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
          R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
          ∀ a a' k, g a _ ℓ j → g a' _ ℓ' j → trm a (left _ ℓ j) = some k → trm a' (left _ ℓ' j) = some k →
            win _ ℓ j = win _ ℓ' j →
            ((qp a a' k).run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
                Expr.encode code hr _ ℓ') = true ↔
              ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
                  (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j)
                  (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j) (win _ ℓ j) s s') *
                windowDensityC (S := V.pieceAlphabet) V.blockCoeff
                  (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j)
                  (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ' j) (win _ ℓ j) s s' ≠ 0) := by
  classical
  choose kt hkt using fun k => (mem k).exists_kernelTestProgram (dsys k) ha (A k) (hA k)
  let IE := prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
  let RowD := listBitEncoding (finBitEncoding d)
  let first : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) (ℕ × (List ExprToken × List (Fin d)))
      (prodBitEncoding IE RowD) IE := projectFirst IE RowD
  let jProgram := (projectFirst NB (prodBitEncoding TKL RowD)).comp first
  let toksP := (projectFirst TKL RowD).comp ((projectSecond NB (prodBitEncoding TKL RowD)).comp first)
  let second : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) (ℕ × (List ExprToken × List (Fin d)))
      (prodBitEncoding IE RowD) IE := jProgram.fanout (toksP.fanout (projectSecond IE RowD))
  refine ⟨fun a a' k => (kt k).comp ((((pp a k).comp first).fanout ((pp a' k).comp second)).fanout (yp.comp first)),
    ?_⟩
  intro w t c hdom ht hc hnat hQ ℓ ℓ' j hj htop htop' hl hl' a a' k hg hg' hk hk' hwin
  have hP := hpp t c hdom ht hc hnat hQ ℓ j hj htop hl a k hk
  have hP' := hpp t c hdom ht hc hnat hQ ℓ' j hj htop' hl' a' k hk'
  have hY := hyp t c hdom ht hc hnat hQ ℓ j hj htop hl
  obtain ⟨hKH, hLive, hLive', hAk⟩ :=
    hker t c hdom ht hc hnat hQ ℓ ℓ' j hj htop htop' hl hl' a a' k hg hg' hk hk' hwin
  have hrun : ((kt k).comp ((((pp a k).comp first).fanout ((pp a' k).comp second)).fanout (yp.comp first))).run
      ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)), Expr.encode code hr _ ℓ') =
      (kt k).run ((pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j,
        pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j),
          capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j) := by
    simp only [Program.comp_run, Program.fanout_run, first, second, jProgram, toksP, projectFirst_run, projectSecond_run]
    rw [hP, hP', hY]
  rw [hrun, hkt k _ _ _ hKH hLive hLive' hAk,
    fibreKernelC_ne_zero_iff V.blockCoeff _ _ _ (win _ ℓ j) (hv t c hdom ht hc hnat hQ ℓ j hj htop hl a k hg hk),
    capWindowPos_labels (Bend.readAll t) hc ℓ' ℓ j]

/-! ### The pair of a labelling before a cap read through a table of pieces -/

/-- **The pair of a labelling before its `j`-th cap at block indices, its word read by a table of pieces**
(Lemma 15.24): the word of pieces of the table, the blocks of the vertices at the indices `Jx`, and the blocks
of the first `j` caps at the indices `Jcx`; the empty pair off the expressions of a flat tree state and a cap system. -/
def prefixRawAtP (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces) (Jx Jcx : V.InputIdxFn) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ →
      RawProductPair V.pieceAlphabet V.blockCount
  | .comp (v := w) m c, ℓ, j => by
    classical
    exact if h : Bend.IsFlatTreeState m ∧ IsCapSystem c then
      truncPair (V.pairOfIdxAt pa Jx Jcx ⟨w, m, c, h.1, h.2, ℓ.1, ℓ.2.1, ℓ.2.2⟩) j
    else ([], ([], []))
  | _, _, _ => ([], ([], []))

/-! ### The hypotheses of the kernel test from valid pairs -/

/-- **The pairs of two labellings before the `j`-th cap satisfy the hypotheses of the kernel test on the window of the
`j`-th cap** (Theorem 15.22 and Lemma 15.24), when the pairs of the two inputs at the indices are valid and the words
of pieces
agree on the window. -/
theorem kernelHyp_prefixRawAt_of_valid (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    {Jx Jcx Jx' Jcx' : V.InputIdxFn} {L' : ExactFieldPresentation}
    (coeff : Fin V.blockCount → List ℕ → L'.K) {w : List (Fin R.letters)} {m : Expr R.signature [] w}
    {c : Expr R.signature w []} (hm : Bend.IsFlatTreeState m) (hc : IsCapSystem c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) {j : ℕ}
    (hv : OverlapValid (V.blockSpinors coeff) (V.pairOfIdxAt pa Jx Jcx ⟨w, m, c, hm, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩))
    (hv' : OverlapValid (V.blockSpinors coeff) (V.pairOfIdxAt pa Jx' Jcx' ⟨w, m, c, hm, hc, ℓ'.1, ℓ'.2.1, ℓ'.2.2⟩))
    (hwin : ∀ p ∈ capWindowPos (Expr.comp m c) ℓ j,
      (V.prefixRawAtP pa Jx Jcx (Expr.comp m c) ℓ j).1[p]? = (V.prefixRawAtP pa Jx' Jcx' (Expr.comp m c) ℓ' j).1[p]?) :
    KernelHyp (V.blockSpinors coeff) (V.prefixRawAtP pa Jx Jcx (Expr.comp m c) ℓ j)
      (V.prefixRawAtP pa Jx' Jcx' (Expr.comp m c) ℓ' j) (capWindowPos (Expr.comp m c) ℓ j) := by
  classical
  let x : ShapedInput R := ⟨w, m, c, hm, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩
  let x' : ShapedInput R := ⟨w, m, c, hm, hc, ℓ'.1, ℓ'.2.1, ℓ'.2.2⟩
  have e : V.prefixRawAtP pa Jx Jcx (Expr.comp m c) ℓ j = truncPair (V.pairOfIdxAt pa Jx Jcx x) j := by
    rw [prefixRawAtP, dite_eq_left (show Bend.IsFlatTreeState m ∧ IsCapSystem c from ⟨hm, hc⟩)]
  have e' : V.prefixRawAtP pa Jx' Jcx' (Expr.comp m c) ℓ' j = truncPair (V.pairOfIdxAt pa Jx' Jcx' x') j := by
    rw [prefixRawAtP, dite_eq_left (show Bend.IsFlatTreeState m ∧ IsCapSystem c from ⟨hm, hc⟩)]
  rw [e, e'] at hwin ⊢
  have hlen : (V.pieceWordAt pa x).length = w.length := V.pieceWordAt_length pa x
  have hlen' : (V.pieceWordAt pa x').length = w.length := V.pieceWordAt_length pa x'
  -- the positions of the first `j` caps do not depend on the labels
  have hpos : ∀ (g : ℕ → CapVertex R.signature R.Perms × List R.Perms → Fin V.blockCount)
      (ℓc : Expr.Labels R.Perms R.readerCount c),
      Overlap.positions ((capBlockListTwP g c ℓc).take j) =
        ((capVertices c ℓ.2.2 (List.range w.length)).take j).flatMap CapVertex.positions := by
    intro g ℓc
    have hsnd : (capBlockListTwP g c ℓc).map Prod.snd =
        (capVertices c ℓ.2.2 (List.range w.length)).map CapVertex.positions := by
      unfold capBlockListTwP
      rw [mapIdx_map_snd, ← capVertices_positions_labels hc ℓc ℓ.2.2,
        ← capVerticesTw_fst hc ℓc (List.range w.length) (List.replicate w.length 1), List.map_map]
      rfl
    unfold Overlap.positions
    rw [List.flatMap_def, List.flatMap_def, List.map_take, hsnd, ← List.map_take]
  have hsort : (List.range w.length).Pairwise (· < ·) := List.pairwise_lt_range
  change KernelHyp (V.blockSpinors coeff) (truncPair (V.pairOfIdxAt pa Jx Jcx x) j)
    (truncPair (V.pairOfIdxAt pa Jx' Jcx' x') j)
    (((capVertices c ℓ.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions)
  have hwin' : ∀ p ∈ ((capVertices c ℓ.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions,
      (V.pieceWordAt pa x')[p]? = (V.pieceWordAt pa x)[p]? := fun p hp => (hwin p hp).symm
  refine ⟨?_, hv.1, hv'.1, blocksFit_take _ hv.2.1 j, blocksFit_take _ hv'.2.1 j, fun p => ?_, fun p hp => ?_,
    fun p hp => ?_, hwin', fun q hq hqc hqY y hy y' hy' => ?_⟩
  · show (V.pieceWordAt pa x').length = (V.pieceWordAt pa x).length
    rw [hlen, hlen']
  · show p ∈ Overlap.positions ((capBlockListTwP (fun n _ => Jcx' x' n) c ℓ'.2.2).take j) ↔
      p ∈ Overlap.positions ((capBlockListTwP (fun n _ => Jcx x n) c ℓ.2.2).take j)
    rw [hpos, hpos]
  · show p < (V.pieceWordAt pa x).length
    rw [hlen]
    cases hx : (capVertices c ℓ.2.2 (List.range w.length))[j]? with
    | none => rw [hx] at hp; exact absurd hp List.not_mem_nil
    | some v =>
      rw [hx] at hp
      exact List.mem_range.mp ((capVertices_window hc ℓ.2.2 _ hsort (by simp) j v hx).1 p hp)
  · show p ∉ Overlap.positions ((capBlockListTwP (fun n _ => Jcx x n) c ℓ.2.2).take j)
    rw [hpos]
    cases hx : (capVertices c ℓ.2.2 (List.range w.length))[j]? with
    | none => rw [hx] at hp; exact absurd hp List.not_mem_nil
    | some v =>
      rw [hx] at hp
      exact (capVertices_window hc ℓ.2.2 _ hsort (by simp) j v hx).2.1 p hp
  · change q < (V.pieceWordAt pa x).length at hq
    change q ∉ Overlap.positions ((capBlockListTwP (fun n _ => Jcx x n) c ℓ.2.2).take j) at hqc
    rw [hlen] at hq
    rw [hpos] at hqc
    cases hx : (capVertices c ℓ.2.2 (List.range w.length))[j]? with
    | none => rw [hx] at hy; exact absurd hy List.not_mem_nil
    | some v =>
      rw [hx] at hy hy' hqY
      exact (capVertices_window hc ℓ.2.2 _ hsort (by simp) j v hx).2.2 q (List.mem_range.mpr hq) hqc hqY y hy y' hy'

end VerShared

end SymPlGH.Evaluation.Odd.Record
