module

public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Phase.TreeEval

/-!
# The physical tree of a distributed tree

See Section 15.

The chain map `K_s` of a slot word is a path of the line of `R` through its positions, from the
output line (left) to the input line (right). Contracted with a distributed tree it becomes a
tree again when every edge of the distributed tree carries, besides its own index, the line of
`R` entering its interval of positions from the left and the line leaving it on the right.

* `chainSeg ts cs σL σR xs`: the chain through positions of types `ts` at codes `cs`, from the
  line `σL` to the line `σR`, at the letter codes `xs`; `chain_eq_chainSeg`.
* `semA`: the value of a distributed tree with the lines at the two ends of its interval;
  `semA_eq`: it is the contraction of the tree with the chain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (sumCodes sumCodes_append sumCodes_mul sumCodes_mul_right sumCodes_sum
  sumCodes_congr)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The chain in codes -/

/-- The product of `R` at codes, zero off range. -/
def mulCode (i c j : ℕ) : L.K :=
  if h : i < R.rdim ∧ c < R.rdim ∧ j < R.rdim then R.mul ⟨i, h.1⟩ (⟨c, h.2.1⟩, ⟨j, h.2.2⟩) else 0

/-- The right action of `e_j` through the passage of a letter at codes, zero off range. -/
def passCode (a : Fin R.letters) (i y c j : ℕ) : L.K :=
  if h : i < R.rdim ∧ y < R.letterDim a ∧ c < R.posDim (some a) ∧ j < R.rdim then
    passRightAct (R.regAlgebra laws) (R.refPassage laws a) (Pi.single ⟨j, h.2.2.2⟩ 1)
      (⟨i, h.1⟩, ⟨y, h.2.1⟩) (R.letterDecode a c h.2.2.1)
  else 0

/-- **The chain through positions**, from the line `σL` to the line `σR`, at the codes of the
positions and the letter codes. -/
def chainSeg : List (Option (Fin R.letters)) → List ℕ → ℕ → ℕ → List ℕ → L.K
  | [], [], σL, σR, [] => if σL = σR then 1 else 0
  | none :: ts, c :: cs, σL, σR, xs =>
      ∑ σ ∈ Finset.range R.rdim, R.mulCode σL c σ * chainSeg ts cs σ σR xs
  | some a :: ts, c :: cs, σL, σR, y :: xs =>
      ∑ σ ∈ Finset.range R.rdim, R.passCode laws a σL y c σ * chainSeg ts cs σ σR xs
  | _, _, _, _, _ => 0

/-- **The chain map in codes.** -/
theorem chain_eq_chainSeg : ∀ {w : List (Fin R.letters)} (s : SlotWord w) (r : R.Reg)
    (x : WordIdx R.letterDim w) (d : R.SIdx s) (τ : R.Reg),
    R.chain laws s (r, x) (d, τ) =
      R.chainSeg laws (R.slotTypes s) (R.encS s d) r.val τ.val (R.wordCodes w x)
  | _, .nil, r, x, d, τ => by
    simp only [chain, Matrix.of_apply, slotTypes, encS, wordCodes, chainSeg, Fin.val_inj]
  | _, .mult s, r, x, d, τ => by
    simp only [chain, Matrix.of_apply, slotTypes, encS, chainSeg]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [chain_eq_chainSeg s σ x d.2 τ]
    simp [mulCode, d.1.isLt, r.isLt, σ.isLt]
  | _, .letter a s, r, x, d, τ => by
    simp only [chain, Matrix.of_apply, slotTypes, encS, wordCodes, chainSeg]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [chain_eq_chainSeg s σ x.2 d.2 τ]
    simp [passCode, r.isLt, x.1.isLt, σ.isLt, R.letterCode_lt d.1, R.letterDecode_code d.1]

/-- The number of letter positions. -/
def nLetters (ts : List (Option (Fin R.letters))) : ℕ := (ts.filterMap id).length

/-- The number of letters of a concatenation is the sum. -/
theorem nLetters_append (ts ts' : List (Option (Fin R.letters))) :
    R.nLetters (ts ++ ts') = R.nLetters ts + R.nLetters ts' := by
  simp [nLetters, List.filterMap_append]

/-- **The chain through a concatenation** passes one line between the two parts. -/
theorem chainSeg_append : ∀ (ts ts' : List (Option (Fin R.letters))) (cs cs' xs xs' : List ℕ)
    (σL σR : ℕ), σL < R.rdim → cs.length = ts.length → xs.length = R.nLetters ts →
    R.chainSeg laws (ts ++ ts') (cs ++ cs') σL σR (xs ++ xs') =
      ∑ μ ∈ Finset.range R.rdim, R.chainSeg laws ts cs σL μ xs * R.chainSeg laws ts' cs' μ σR xs'
  | [], ts', [], cs', [], xs', σL, σR, hL, _, _ => by
    simp only [List.nil_append, chainSeg, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_range, hL, ite_true]
  | [], _, _ :: _, _, _, _, _, _, _, hc, _ => by simp at hc
  | [], _, [], _, _ :: _, _, _, _, _, _, hx => by simp [nLetters] at hx
  | _ :: _, _, [], _, _, _, _, _, _, hc, _ => by simp at hc
  | none :: ts, ts', c :: cs, cs', xs, xs', σL, σR, _, hc, hx => by
    simp only [List.cons_append, chainSeg]
    have hx' : xs.length = R.nLetters ts := by simpa [nLetters] using hx
    rw [Finset.sum_congr rfl fun σ hσ => by
      rw [chainSeg_append ts ts' cs cs' xs xs' σ σR (Finset.mem_range.mp hσ) (by simpa using hc) hx']]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | some a :: ts, _, c :: cs, _, [], _, _, _, _, _, hx => by simp [nLetters] at hx
  | some a :: ts, ts', c :: cs, cs', y :: xs, xs', σL, σR, _, hc, hx => by
    simp only [List.cons_append, chainSeg]
    have hx' : xs.length = R.nLetters ts := by simpa [nLetters] using hx
    rw [Finset.sum_congr rfl fun σ hσ => by
      rw [chainSeg_append ts ts' cs cs' xs xs' σ σR (Finset.mem_range.mp hσ) (by simpa using hc) hx']]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Sums over the distributed indices of a slot word** are nested sums over the codes of its
positions. -/
theorem sum_SIdx_codes {M : Type} [AddCommMonoid M] : ∀ {w : List (Fin R.letters)} (s : SlotWord w)
    (F : List ℕ → M), ∑ d, F (R.encS s d) = sumCodes ((R.slotTypes s).map R.posDim) F
  | _, .nil, F => by
    erw [R.sum_SIdx_nil]
    rfl
  | _, .mult s, F => by
    erw [R.sum_SIdx_mult]
    simp only [slotTypes, List.map_cons, sumCodes]
    rw [R.sum_range_mult]
    exact Finset.sum_congr rfl fun ρ _ => sum_SIdx_codes s fun cs => F (ρ.val :: cs)
  | _, .letter a s, F => by
    erw [R.sum_SIdx_letter]
    simp only [slotTypes, List.map_cons, sumCodes]
    rw [R.sum_range_letter]
    exact Finset.sum_congr rfl fun p _ => sum_SIdx_codes s fun cs => F (R.letterCode p :: cs)


/-! ## Distributed trees with the lines at the ends of their intervals -/

mutual
/-- **The value of a distributed tree with the lines of `R` at the two ends of its interval**:
its input index `e`, the line `σL` leaving on the left and the line `σR` entering on the right,
at the letter codes `xs` of its interval, for leaf positions of types `ts`. -/
def semA : DTree (DNode R) → List (Option (Fin R.letters)) → ℕ → ℕ → ℕ → List ℕ → L.K
  | .leaf, ts, e, σL, σR, xs =>
      if e < R.posDim (ts.headD none) then R.chainSeg laws ts [e] σL σR xs else 0
  | .node ν cs, ts, e, σL, σR, xs => semAL ν e [] σL σR (R.dOutputs ν) cs ts xs
/-- The value of a node from its first children: the indices `pre` of the children read so far,
the line `σL` left of the remaining children. -/
def semAL (ν : DNode R) (e : ℕ) : List ℕ → ℕ → ℕ → List (Option (Option (Fin R.letters))) →
    List (DTree (DNode R)) → List (Option (Fin R.letters)) → List ℕ → L.K
  | pre, σL, σR, [], [], _, _ => if σL = σR then R.dCoeff laws ν e pre else 0
  | pre, σL, σR, t :: tts, c :: cs, ts, xs =>
      ∑ j ∈ Finset.range (R.dEdgeDim t), ∑ μ ∈ Finset.range R.rdim,
        semA c (ts.take c.leaves) j σL μ (xs.take (R.nLetters (ts.take c.leaves))) *
          semAL ν e (pre ++ [j]) μ σR tts cs (ts.drop c.leaves)
            (xs.drop (R.nLetters (ts.take c.leaves)))
  | _, _, _, [], _ :: _, _, _ => 0
  | _, _, _, _ :: _, [], _, _ => 0
end

mutual
/-- **The lines at the ends of the interval give the contraction with the chain.** -/
theorem semA_eq : ∀ (T : DTree (DNode R)) (d : ℕ) (ts : List (Option (Fin R.letters)))
    (e σL σR : ℕ) (xs : List ℕ), DTree.WF (R.distAlphabet laws) T →
    DTree.leafDims (R.distAlphabet laws) d T = ts.map R.posDim → xs.length = R.nLetters ts →
    σL < R.rdim →
    R.semA laws T ts e σL σR xs =
      sumCodes (ts.map R.posDim) fun cs =>
        DTree.sem (R.distAlphabet laws) T e cs * R.chainSeg laws ts cs σL σR xs
  | .leaf, d, ts, e, σL, σR, xs, _, hd, _, _ => by
    match ts, hd with
    | [o], hd =>
      simp only [DTree.leafDims, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
      subst hd
      simp only [semA, List.headD_cons, List.map_cons, List.map_nil, sumCodes, DTree.sem,
        List.cons.injEq, and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_range]
      rfl
  | .node ν cs, d, ts, e, σL, σR, xs, hw, hd, hx, hL => by
    simp only [semA, DTree.sem]
    exact semAL_eq ν e [] σL σR (R.dOutputs ν) cs ts xs hw.1 hw.2 hd hx hL
/-- The semantics at a node is the chain segment of the semantics of its children. -/
theorem semAL_eq (ν : DNode R) (e : ℕ) : ∀ (pre : List ℕ) (σL σR : ℕ)
    (tts : List (Option (Option (Fin R.letters)))) (cs : List (DTree (DNode R)))
    (ts : List (Option (Fin R.letters))) (xs : List ℕ), tts.length = cs.length →
    DTree.WFL (R.distAlphabet laws) cs →
    DTree.leafDimsL (R.distAlphabet laws) tts cs = ts.map R.posDim →
    xs.length = R.nLetters ts → σL < R.rdim →
    R.semAL laws ν e pre σL σR tts cs ts xs =
      sumCodes (ts.map R.posDim) fun codes =>
        DTree.semL (R.distAlphabet laws) ν e pre tts cs codes * R.chainSeg laws ts codes σL σR xs
  | pre, σL, σR, [], [], ts, xs, _, _, hd, hx, _ => by
    have hts : ts = [] := by
      simpa [DTree.leafDimsL] using hd.symm
    subst hts
    have hxs : xs = [] := by simpa [nLetters] using hx
    subst hxs
    simp only [semAL, List.map_nil, sumCodes, DTree.semL, ite_true, chainSeg, mul_ite, mul_one,
      mul_zero]
  | pre, σL, σR, t :: tts, c :: cs, ts, xs, hl, hw, hd, hx, hL => by
    have hlc : (DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim t) c).length = c.leaves :=
      DTree.length_leafDims (R.distAlphabet laws) _ c hw.1
    have hd' : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim t) c ++
        DTree.leafDimsL (R.distAlphabet laws) tts cs = ts.map R.posDim := hd
    have h1 : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim t) c =
        (ts.take c.leaves).map R.posDim := by
      rw [List.map_take, ← hd', ← hlc, List.take_left' rfl]
    have h2 : DTree.leafDimsL (R.distAlphabet laws) tts cs = (ts.drop c.leaves).map R.posDim := by
      rw [List.map_drop, ← hd', ← hlc, List.drop_left' rfl]
    have hlen1 : (ts.take c.leaves).length = c.leaves := by
      rw [← List.length_map (f := R.posDim), ← h1, hlc]
    have hn : R.nLetters ts = R.nLetters (ts.take c.leaves) + R.nLetters (ts.drop c.leaves) := by
      rw [← R.nLetters_append, List.take_append_drop]
    have hx1 : (xs.take (R.nLetters (ts.take c.leaves))).length = R.nLetters (ts.take c.leaves) := by
      rw [List.length_take]
      omega
    have hx2 : (xs.drop (R.nLetters (ts.take c.leaves))).length = R.nLetters (ts.drop c.leaves) := by
      rw [List.length_drop]
      omega
    rw [semAL]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ hμ => by
      rw [semA_eq c (R.dEdgeDim t) (ts.take c.leaves) j σL μ _ hw.1 h1 hx1 hL,
        semAL_eq ν e (pre ++ [j]) μ σR tts cs (ts.drop c.leaves) _ (by simpa using hl) hw.2 h2 hx2
          (Finset.mem_range.mp hμ)]]
    have hts := List.take_append_drop c.leaves ts
    have hxs := List.take_append_drop (R.nLetters (ts.take c.leaves)) xs
    conv_rhs => rw [← hts, List.map_append, sumCodes_append]
    rw [sumCodes_congr _ _ (fun c1 => ∑ j ∈ Finset.range (R.dEdgeDim t), ∑ μ ∈ Finset.range R.rdim,
      (DTree.sem (R.distAlphabet laws) c j c1 *
        R.chainSeg laws (ts.take c.leaves) c1 σL μ (xs.take (R.nLetters (ts.take c.leaves)))) *
      sumCodes ((ts.drop c.leaves).map R.posDim) fun c2 =>
        DTree.semL (R.distAlphabet laws) ν e (pre ++ [j]) tts cs c2 *
          R.chainSeg laws (ts.drop c.leaves) c2 μ σR (xs.drop (R.nLetters (ts.take c.leaves))))
      fun c1 hc1 _ => ?_]
    · rw [sumCodes_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sumCodes_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [sumCodes_mul_right]
    · rw [sumCodes_congr _ _ (fun c2 => ∑ j ∈ Finset.range (R.dEdgeDim t), ∑ μ ∈ Finset.range R.rdim,
        (DTree.sem (R.distAlphabet laws) c j c1 *
          R.chainSeg laws (ts.take c.leaves) c1 σL μ (xs.take (R.nLetters (ts.take c.leaves)))) *
        (DTree.semL (R.distAlphabet laws) ν e (pre ++ [j]) tts cs c2 *
          R.chainSeg laws (ts.drop c.leaves) c2 μ σR (xs.drop (R.nLetters (ts.take c.leaves)))))
        fun c2 _ _ => ?_]
      · rw [sumCodes_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sumCodes_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [sumCodes_mul]
      · have hc1' : c1.length = c.leaves := by rw [hc1]; simpa using hlen1
        rw [DTree.semL, List.take_left' hc1', List.drop_left' hc1']
        conv_lhs => rw [← hxs]
        rw [R.chainSeg_append laws _ _ _ _ _ _ σL σR hL (by rw [hc1]; simp) hx1, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
        ring
  | _, _, _, [], _ :: _, _, _, hl, _, _, _, _ => by simp at hl
  | _, _, _, _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
end

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
