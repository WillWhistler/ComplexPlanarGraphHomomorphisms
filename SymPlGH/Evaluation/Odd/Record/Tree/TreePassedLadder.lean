module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeLadder
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelReduced

/-!
# The passed state of a partial tree as a ladder bond value

Lemma 15.23 (the passed state `(c_l ⊗ I) u` of a step, read on the window),
Lemmas 12.7 and 12.8 (tree rule).

For a partial tree represented in codes by its complete parts (`CodeRepL`), the state passed through the letters `l`
left of the window of a step (`passedState`), at the letter coordinates `x_l` after the passage, the line `ρ` and
the window letter, and the coordinates `x_r` right of the window, is the sum over the left line `r` (where the chain
and the passage start together) and the right line `τ` (read against the column `s` of `L_h`) of the bond value of
the juxtaposition of the parts with the ladder leaf matrices (`ladMats`), the window letter carried to the right end
(`passedState_ladder`).

* `castState_codes`, `wordCodes_layer`, `mulVec_rootStart_codes`.
* `ladMats`, `semB_ladMats`, `passedState_ladder`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (sumCodes sumCodes_mul sumCodes_sum sumCodes_congr)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A state cast along an equality of words reads the same codes.** -/
theorem castState_codes {w w' : List (Fin R.letters)} (h : w = w') (v : R.Reg × WordIdx R.letterDim w → L.K)
    (F : R.Reg → List ℕ → L.K) (hv : ∀ r x, v (r, x) = F r (R.wordCodes w x)) (r : R.Reg)
    (y : WordIdx R.letterDim w') : R.castState h v (r, y) = F r (R.wordCodes w' y) := by
  subst h
  exact hv r y

/-- The letter codes of the coordinates of a layer word. -/
theorem wordCodes_layer (l u r : List (Fin R.letters)) (x : WordIdx R.letterDim l) (y : WordIdx R.letterDim u)
    (c : WordIdx R.letterDim r) :
    R.wordCodes ((l ++ u) ++ r) ((R.layerWordEquiv l u r).symm ((x, y), c)) =
      R.wordCodes l x ++ (R.wordCodes u y ++ R.wordCodes r c) := by
  rw [R.wordCodes_append, R.wordCodes_append]
  simp only [layerWordEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.apply_symm_apply, List.append_assoc]

/-- **A map represented in codes, applied to a column of `L_h`.** -/
theorem mulVec_rootStart_codes {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (h : R.CodeRepL laws M As) (s r : R.Reg)
    (x : WordIdx R.letterDim w) :
    (M *ᵥ R.rootStart s) (r, x) =
      ∑ τ : R.Reg, R.leftMul R.root τ s * R.partsChain laws As r.val τ.val (R.wordCodes w x) := by
  obtain ⟨-, -, he⟩ := h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, rootStart, he]
  exact Finset.sum_congr rfl fun τ _ => mul_comm _ _

/-- **The ladder leaf matrices of a list of position types**: `k` letters in the passage, the window letter after
them when `win`, the letter codes `ys` of the letters of the passage and of the letters right of the window. -/
def ladMats (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool) (ys : List ℕ) :
    ℕ → ℕ → Matrix R.LadBond R.LadBond L.K := fun q c =>
  R.ladLeaf laws (ts.getD q none) (roleOf k win (R.nLetters (ts.take q)))
    (ys.getD (ycodeIdx k win (R.nLetters (ts.take q))) 0) c

/-- **The bond value with the ladder leaf matrices** is the sum over the leaf codes of the value of the tree times the
ladder. -/
theorem semB_ladMats (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (k : ℕ) (win : Bool)
    (ys : List ℕ) (hd : DTree.leafDims (R.distAlphabet laws) 1 T = ts.map R.posDim)
    (hy : ys.length + (if win then 1 else 0) + k = R.nLetters ts + k) (hk : k + (if win then 1 else 0) ≤ R.nLetters ts)
    (b b' : R.LadBond) :
    DTree.semB (R.distAlphabet laws) (R.ladMats laws ts k win ys) 1 T 0 0 b b' =
      sumCodes (ts.map R.posDim) fun cs => DTree.sem (R.distAlphabet laws) T 0 cs *
        R.ladSeg laws ts cs k win b.1.val b.2.1.val (R.wCode b.2.2) b'.1.val b'.2.1.val (R.wCode b'.2.2) ys := by
  rw [sumCodes_eq_codeSet, DTree.semB, hd, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun cs hcs => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hlen : cs.length = ts.length := by rw [DTree.length_of_mem_codeSet _ hcs, List.length_map]
  exact (R.ladSeg_eq_prodL laws ts cs k win ys _ 0 b b' hlen hy hk fun i _ c => by rw [Nat.zero_add]; rfl).symm

omit R laws in
/-- Sums over two code sets can be exchanged. -/
theorem sumCodes_comm {M : Type} [AddCommMonoid M] (A B : List ℕ) (f : List ℕ → List ℕ → M) :
    (sumCodes A fun zs => sumCodes B fun cs => f zs cs) = sumCodes B fun cs => sumCodes A fun zs => f zs cs := by
  simp only [sumCodes_eq_codeSet]
  exact Finset.sum_comm

/-- **The passed state of a partial tree represented in codes is the ladder bond value of its parts**
(Lemma 15.23): at the letter coordinates `x_l` after the passage, the line `ρ` and the window letter, and the
coordinates `x_r`, it is the sum over the left line `r` and the right line `τ` of the column `s` of `L_h` at `τ` times
the bond value of the juxtaposition of the parts with the ladder leaf matrices, from `(r, r)` with no window letter to
`(τ, ρ)` with the window letter. -/
theorem passedState_ladder {wP : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim wP) (R.Reg × WordIdx R.letterDim []) L.K)
    (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (h : R.CodeRepL laws M As)
    (l x r : List (Fin R.letters)) (hw : wP = (l ++ x) ++ r) (win : Bool) (s ρ : R.Reg)
    (xl : WordIdx R.letterDim l) (xu : WordIdx R.letterDim x) (xr : WordIdx R.letterDim r) (u : ℕ)
    (wv : Option (Fin R.choiceBound)) (hxu : R.wordCodes x xu = if win then [u] else [])
    (hwv : R.wCode wv = if win then some u else none) :
    R.passedState laws l x r (R.castState hw (M *ᵥ R.rootStart s)) (xl, (ρ, xu), xr) =
      L.complexEmbedding (∑ r' : R.Reg, ∑ τ : R.Reg, R.leftMul R.root τ s *
        DTree.semB (R.distAlphabet laws)
          (R.ladMats laws (R.joinT laws As).2 l.length win (R.wordCodes l xl ++ R.wordCodes r xr)) 1
          (R.joinT laws As).1 0 0 (r', r', none) (τ, ρ, wv)) := by
  obtain ⟨hf, hwd, -⟩ := id h
  obtain ⟨hwf, -, hdims, -, -⟩ := R.treeFacts_joinT laws As hf
  have hletters : (R.joinT laws As).2.filterMap id = (l ++ x) ++ r := by rw [R.joinT_letters, hwd, hw]
  have hnts : R.nLetters (R.joinT laws As).2 = l.length + x.length + r.length := by
    rw [nLetters, hletters]
    simp only [List.length_append]
  have hn' : R.nLetters (R.joinT laws As).2 = R.lettersL As := by
    rw [nLetters, R.joinT_letters, R.length_wordL]
  have hxlen : x.length = if win then 1 else 0 := by
    have := congrArg List.length hxu
    rw [R.length_wordCodes] at this
    cases win <;> simpa using this
  rw [R.passedState_apply laws l x r _ xl ρ xu xr]
  congr 1
  have hcast := R.castState_codes hw (M *ᵥ R.rootStart s)
    (fun r cs => ∑ τ : R.Reg, R.leftMul R.root τ s * R.partsChain laws As r.val τ.val cs)
    (fun r y => R.mulVec_rootStart_codes laws M As h s r y)
  simp only [hcast, R.wordCodes_layer, wordPassage_c, R.wordC_eq_wordCC laws]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [R.sum_wordIdx_codes l (fun zs => R.wordCC l (R.wordCodes l xl) ρ.val r'.val zs *
    ∑ τ : R.Reg, R.leftMul R.root τ s * R.partsChain laws As r'.val τ.val (zs ++ (R.wordCodes x xu ++
      R.wordCodes r xr)))]
  simp only [Finset.mul_sum]
  rw [sumCodes_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [R.semB_ladMats laws _ _ _ _ _ hdims
    (by rw [List.length_append, R.length_wordCodes, R.length_wordCodes, hnts, hxlen]; omega)
    (by rw [hnts, hxlen]; omega)]
  simp only [hwv]
  have hnone : R.wCode (none : Option (Fin R.choiceBound)) = none := rfl
  simp only [hnone]
  have hmove : ∀ zs, R.wordCC l (R.wordCodes l xl) ρ.val r'.val zs *
      (R.leftMul R.root τ s * R.partsChain laws As r'.val τ.val (zs ++ (R.wordCodes x xu ++ R.wordCodes r xr))) =
      R.leftMul R.root τ s * (R.wordCC l (R.wordCodes l xl) ρ.val r'.val zs *
        R.partsChain laws As r'.val τ.val (zs ++ (R.wordCodes x xu ++ R.wordCodes r xr))) := fun zs => by ring
  simp only [hmove, ← sumCodes_mul]
  congr 1
  rw [sumCodes_congr _ _ (fun zs => sumCodes ((R.joinT laws As).2.map R.posDim) fun cs =>
      DTree.sem (R.distAlphabet laws) (R.joinT laws As).1 0 cs *
        (R.wordCC l (R.wordCodes l xl) ρ.val r'.val zs *
          R.chainSeg laws (R.joinT laws As).2 cs r'.val τ.val (zs ++ (R.wordCodes x xu ++ R.wordCodes r xr))))
      fun zs hzs _ => ?_]
  · rw [sumCodes_comm]
    refine sumCodes_congr _ _ _ fun cs hcs _ => ?_
    rw [← sumCodes_mul, hxu]
    rw [R.ladder_eq laws (R.joinT laws As).2 cs l win r'.val r'.val τ.val ρ.val (R.wordCodes l xl) (R.wordCodes r xr) u
      (by simpa using hcs) (by rw [hletters, List.append_assoc, List.take_left' rfl])
      (R.length_wordCodes l xl) (by rw [R.length_wordCodes, hnts, hxlen]; omega)]
  · have hlen : (zs ++ (R.wordCodes x xu ++ R.wordCodes r xr)).length = R.lettersL As := by
      rw [List.length_append, List.length_append, R.length_wordCodes, R.length_wordCodes, hzs, List.length_map,
        ← R.length_wordL, hwd, hw]
      simp only [List.length_append]
      omega
    rw [← R.semA_joinT laws As r'.val τ.val _ hf r'.isLt hlen,
      R.semA_eq laws _ 1 _ 0 r'.val τ.val _ hwf hdims (by rw [hlen, ← hn'] ) r'.isLt, sumCodes_mul]
    exact sumCodes_congr _ _ _ fun cs _ _ => by ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
