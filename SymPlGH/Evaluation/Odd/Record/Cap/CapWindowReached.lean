module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowAtoms
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCount
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpineDepth
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKernFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window witness at the reached atom

Lemma 15.23, in the reading of the whole neutral
letters with transport along the selected word: the window operator before a cap at a starting atom `e` is a positive
multiple of the action at the atom `k` reached at the gap of the cap of a neutral state `B_k`, and the reading of `B_k`
at `k` is the reduced density on the window of the raw product pair whose blocks, the tree blocks and the consumed cap
blocks, are all transported to `k`.

The count of the closed positions rescales the outer closure of the density of the partial overlap to the reduced
density on the window (`windowDensityC_eq_closure`). `WindowReading` adds to `WindowAtoms` the reading of neutral
states at an atom: linear, even, closing the outside by the partial traces, preserving the pairing, commuting with the
closure through the inverse transport; and the orthogonality of the actions at different atoms or on different
pieces over the same letters. The witness (`window_witness_reached`): if the window operator at `e` is `c_j` times the
closure of the action of `x_j` on a word live at `e`, then it is `c_j dim(eR)/(N_j dim(kR))` times the action at `k` of
`B_k = N_j τ_L⁻¹((x_j)_M)`, and when the reading of `τ_L⁻¹ x_j` at `k` is the density of the partial overlap of the
transported raw products, the reading of `B_k` is their reduced density on the window. Two such witnesses on windows
live at their atoms pair to a nonzero trace exactly when they are at the same atom on the same pieces and their window
densities pair to a nonzero value (`trace_witness_ne_zero_iff`).

The window states at an atom (`CapWindowStatesAt`) are taken over the tree states and cap systems of a domain `dom`,
along the words `left` of the pieces before the windows, the pieces of a window being those of a selection `sel` of
the tree state at the positions of the window (`capWindowPiecesOf`): the witness of the window before a cap sits at
the atom reached along `left`, on the pair transported there. They follow from the prefix densities
(`capWindowStatesAt_of`), and with the window states at every atom below the root the kernel at the root is the
disjunction over the matching branches (`sum_spineK0_ne_zero_iff_statesLeft`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The window operator of a cap layer vanishes when the prefix vanishes at the cut. -/
theorem kernYAt_mul_adj_eq_zero (z : R.Reg → L.K) (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K)
    (hA : A * R.cutMat z = 0) : R.kernYAt laws z l u r A * R.adj (R.kernYAt laws z l u r A) = 0 := by
  unfold kernYAt
  rw [hA, R.sandwich_zero laws, Matrix.mul_zero, Matrix.zero_mul]

/-- **The window operator at a node of a cap system vanishes with the prefix at the cut.** -/
theorem layerWin_eq_zero_of_mul_cut {z : R.Reg → L.K} :
    ∀ {w : List (Fin R.letters)} {c : Expr R.signature w []}, IsCapSystem c → ∀ (j : ℕ), j < R.capCount c →
      ∀ A : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) (R.Reg × WordIdx R.letterDim []) L.K,
        A * R.cutMat z = 0 → R.layerWin laws z (R.spineNode c j).2 A = 0 := by
  intro w c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj A hA
    rcases j with _ | j
    · exact R.kernYAt_mul_adj_eq_zero laws z l (R.signature.input k) r A hA
    · exact ih j (by simpa [RecordDatum.capCount] using hj) A hA

/-- **The window operator before a cap vanishes at a cut where the prefix vanishes** (Lemma 15.23: `M_z = s_z s_z^*`
with `s_z` the bent prefix at the columns of `L_z`): if the state before the cap is zero at every column of `L_z`, the
window operator at `z` is zero. -/
theorem spineWin_eq_zero_of_dead {z : R.Reg → L.K} {w : List (Fin R.letters)} (m : Expr R.signature [] w)
    {c : Expr R.signature w []} (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (j : ℕ) (hj : j < R.capCount c) (hl : R.lastLab (Expr.comp m c) ℓ (j + 1) = 1)
    (hdead : ¬ ∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.cutStart z s) (j + 1)) :
    R.spineWin laws z (Expr.comp m c) ℓ (j + 1) = 0 := by
  have hj1 : j + 1 < R.capCount (Expr.comp m c) := by simp only [RecordDatum.capCount]; omega
  have hdl : R.depthLab (Expr.comp m c) ℓ (j + 1) = 1 := (R.depthLab_eq_lastLab _ ℓ (j + 1) hj1).trans hl
  have hA : R.termX laws (R.spinePrefix (Expr.comp m c) (j + 1)).2 (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)) *
      R.cutMat z = 0 := by
    ext p ⟨s, u⟩
    by_contra hne
    apply hdead
    refine ⟨s, (R.spineNZ_iff_termX laws _ ℓ _ (j + 1) hj1.le hdl).mpr fun h0 => hne ?_⟩
    have hp := congrFun h0 p
    have hu : u = (Fintype.equivFin (WordIdx R.letterDim [])).symm ⟨0, by simp⟩ := Subsingleton.elim _ _
    simp only [Matrix.mulVec, dotProduct, cutStart, Pi.zero_apply] at hp
    simp only [Matrix.mul_apply, cutMat, Matrix.of_apply, Matrix.zero_apply]
    rw [← hp]
  exact R.layerWin_eq_zero_of_mul_cut laws hc j hj _ hA

end RecordDatum

namespace VerShared
open VerificationData (castM_smul)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### The count of the closed positions rescales the closure -/

/-- **The reduced density on the window is the count times the outer closure of the density of the partial overlap**
(Lemma 15.23: with the window indices and the surviving outside indices fixed, one shared assignment on the closed
positions remains, `N_j` choices): for the remaining positions `orig` of a nest carrying `Lw M Rw` and the partial
overlap `G` of the tree blocks against the consumed blocks `bl`, read on `orig`, the reduced density on the window is
the number of assignments agreeing with `x₀` off the closed positions times the partial trace over `Lw` and `Rw` of
`G G^*`. -/
theorem windowDensityC_eq_closure (U₀ : List (Fin V.pieces)) (tree bl : List (Fin V.blockCount × List ℕ))
    (orig : List ℕ) (Lw M Rw : List (Fin V.pieces)) (hnest : CapNest U₀.length (bl.map Prod.snd) orig)
    (horig : orig.map (fun q => U₀[q]?) = (Lw ++ M ++ Rw).map some)
    (hG : ∀ r c, Matrix.vecMulVec (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))
      (star (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))) r c ≠ 0 →
        idxParity r = idxParity c)
    (x₀ : Overlap.Assignment (S := V.pieceAlphabet) U₀) :
    siteOpCoords V.parity M (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
        ((U₀, (tree, bl)) : Overlap.RawProductPair V.pieceAlphabet V.blockCount)
        ((orig.drop Lw.length).take M.length) M) =
      opCoords M (agreeCount (bl.map Prod.snd).flatten x₀ •
        V.lptr Lw M (V.rptr (Lw ++ M) Rw (Matrix.vecMulVec
          (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))
          (star (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw)))))) := by
  obtain ⟨hL, hE, hR⟩ := map_getElem?_split3 U₀ orig Lw M Rw horig
  have hsplit := take_append_take_drop orig Lw.length M.length
  have hnest' : CapNest U₀.length (bl.map Prod.snd)
      (orig.take Lw.length ++ (orig.drop Lw.length).take M.length ++ orig.drop (Lw.length + M.length)) := by
    rw [← hsplit]
    exact hnest
  have hmat : agreeCount (bl.map Prod.snd).flatten x₀ •
      V.lptr Lw M (V.rptr (Lw ++ M) Rw (Matrix.vecMulVec
        (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))
        (star (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))))) =
      windowDensityC (S := V.pieceAlphabet) V.blockCoeff
        ((U₀, (tree, bl)) : Overlap.RawProductPair V.pieceAlphabet V.blockCount)
        ((orig.drop Lw.length).take M.length) M := by
    ext s s'
    rw [Matrix.smul_apply, smul_eq_mul, V.lptr_rptr_vecMulVec Lw M Rw _ hG s s',
      windowDensityC_eq_count (S := V.pieceAlphabet) V.blockCoeff U₀ tree bl _ _ _ Lw M Rw hnest' hL hE hR x₀ s s']
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    unfold blockVec
    rw [wordIdxNats_append3 (S := V.pieceAlphabet), wordIdxNats_append3 (S := V.pieceAlphabet), ← hsplit]
  rw [← hmat]
  rfl

/-! ### The reading at an atom -/

/-- **The readings of the neutral states at the atoms** (Lemma 15.17: the super fibre at each simple component, the
letter algebras matrix superalgebras), with the laws the window uses: the reading is linear, reads every neutral state
as an even operator, closes the outside by the partial traces, and carries the pairing to the Hilbert–Schmidt pairing
of the coordinates; the inverse transport commutes with the closure of the outside of a neutral state (the transport
preserves the structural maps, Lemma 15.17); the action is linear; the actions at different atoms, or on different
pieces over the same letters, are orthogonal (their left cuts, and the reader resolution of Lemma 15.17). -/
structure WindowReading extends V.WindowAtoms where
  /-- The reading of a neutral state at an atom. -/
  om : Atom → ∀ U, NS U → SiteMatrix ℂ (pieceSites V.spin V.parity) [] U
  om_smul : ∀ e U (a : L.K) x, om e U (a • x) = L.complexEmbedding a • om e U x
  om_even : ∀ e U x (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ), Neutral e U x → om e U x = opCoords U X →
    ∀ r c, X r c ≠ 0 → idxParity r = idxParity c
  om_closeW : ∀ e Lw M Rw x (X : Matrix (WordIdx V.spin (Lw ++ M ++ Rw)) (WordIdx V.spin (Lw ++ M ++ Rw)) ℂ),
    Neutral e (Lw ++ M ++ Rw) x → om e (Lw ++ M ++ Rw) x = opCoords (Lw ++ M ++ Rw) X →
      om e M (closeW Lw M Rw x) = opCoords M (V.lptr Lw M (V.rptr (Lw ++ M) Rw X))
  om_pair : ∀ e U y x (Y X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ), Neutral e U y → Neutral e U x →
    om e U y = opCoords U Y → om e U x = opCoords U X →
      L.complexEmbedding (pair e U y x) = ∑ s, ∑ s', star (Y s s') * X s s'
  trInv_closeW : ∀ e Lw k M Rw x, trm e Lw = some k → Neutral e (Lw ++ M ++ Rw) x →
    trInv Lw (closeW Lw M Rw x) = closeW Lw M Rw (trInv Lw x)
  actM_smul : ∀ e U (a : L.K) x, actM e U (a • x) = a • actM e U x
  actM_orth : ∀ (k k' : Atom) (M M' : List (Fin V.pieces)) {v : List (Fin R.letters)} (hY : M.map V.base = v)
    (hY' : M'.map V.base = v) (B : NS M) (B' : NS M'), Neutral k M B → Neutral k' M' B' → (k ≠ k' ∨ M ≠ M') →
      Matrix.trace (castM hY hY (actM k M B) * castM hY' hY' (actM k' M' B')) = 0

omit V in
/-- The adjoint of a scalar multiple. -/
theorem adj_smul' {m n : Type} (a : L.K) (X : Matrix m n L.K) : R.adj (a • X) = R.conj a • R.adj X := by
  ext i j
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- **The window witness at the reached atom** (Lemma 15.23, with the transport of Lemma 15.17): for a neutral state
`x` at the atom `e` on a word `L M R'` live at `e`, `k` reached after `L`, if the window operator is `c` times the
closure of the outside of the action of `x`, `c` positive, then it is `c dim(eR)/(N dim(kR))` times the action at `k` of
`B = N τ_L⁻¹(x_M)`, `N` the number of assignments agreeing with a fixed one off the closed positions; and if the
reading of `τ_L⁻¹ x` at `k` is the density of the partial overlap of the raw product pair `(U₀, tree, bl)` on the
remaining positions `orig`, the reading of `B` at `k` is the reduced density on the window of that pair. -/
theorem window_witness_reached (H : V.WindowReading) (hs : R.Snake) (hb : R.StandardBends) (e k : H.Atom)
    (Lw M Rw : List (Fin V.pieces)) (htr : H.trm e Lw = some k) (hlive : H.trm e (Lw ++ M ++ Rw) ≠ none)
    (x : H.NS (Lw ++ M ++ Rw)) (hx : H.Neutral e (Lw ++ M ++ Rw) x) {v : List (Fin R.letters)}
    (hY : M.map V.base = v) (Win : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K)
    (c : L.K) (hc : ∃ r : ℝ, 0 < r ∧ L.complexEmbedding c = r)
    (hwin : Win = c • castM hY hY (R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base) *
        R.sandwich laws (R.revDual (Lw.map V.base)) (R.revDual (Rw.map V.base))
          (castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw) (H.actM e (Lw ++ M ++ Rw) x)) *
        R.adj (R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base))))
    (U₀ : List (Fin V.pieces)) (tree bl : List (Fin V.blockCount × List ℕ)) (orig : List ℕ)
    (hnest : CapNest U₀.length (bl.map Prod.snd) orig)
    (horig : orig.map (fun q => U₀[q]?) = (Lw ++ M ++ Rw).map some)
    (hread : H.om k (Lw ++ M ++ Rw) (H.trInv Lw x) = opCoords (Lw ++ M ++ Rw)
      (Matrix.vecMulVec (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))
        (star (V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig (Lw ++ M ++ Rw))))) :
    ∃ (B : H.NS M) (lam : L.K), H.Neutral k M B ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding lam = r) ∧
      Win = lam • castM hY hY (H.actM k M B) ∧
      H.om k M B = siteOpCoords V.parity M (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
        ((U₀, (tree, bl)) : Overlap.RawProductPair V.pieceAlphabet V.blockCount)
        ((orig.drop Lw.length).take M.length) M) := by
  classical
  obtain ⟨s₁⟩ := V.wordIdx_nonempty U₀
  set C : List ℕ := (bl.map Prod.snd).flatten with hCdef
  set N : ℕ := (Finset.univ.filter fun w' => Overlap.AgreeOff C (V.assignmentOf s₁) w').card with hNdef
  have hagree : agreeCount C (V.assignmentOf s₁) = (N : ℂ) := by
    unfold agreeCount
    rw [Finset.sum_boole]
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨V.assignmentOf s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ _ => rfl⟩⟩
  have hN0 : (N : L.K) ≠ 0 := fun h => by
    have e' := congrArg L.complexEmbedding h
    rw [map_natCast, map_zero] at e'
    exact hNpos.ne' (Nat.cast_eq_zero.mp e')
  set Z := H.trInv Lw (H.closeW Lw M Rw x) with hZ
  have hZn : H.Neutral k M Z := H.trInv_neutral e Lw k M _ htr (H.closeW_neutral e Lw M Rw x hx)
  have hBn : H.Neutral k M ((N : L.K) • Z) := by
    have h := H.neutral_sub_smul k M Z Z (1 - (N : L.K)) hZn hZn
    rwa [sub_smul, one_smul, sub_sub_cancel] at h
  refine ⟨(N : L.K) • Z,
    c * (Matrix.trace (R.leftMul (H.cut e)) / Matrix.trace (R.leftMul (H.cut k))) / N, hBn, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hc
    obtain ⟨r₁, hr₁, he₁⟩ := H.trace_pos e
    obtain ⟨r₂, hr₂, he₂⟩ := H.trace_pos k
    refine ⟨r * (r₁ / r₂) / N, div_pos (mul_pos hr (div_pos hr₁ hr₂)) (Nat.cast_pos.mpr hNpos), ?_⟩
    rw [map_div₀, map_mul, map_div₀, hr', he₁, he₂, map_natCast]
    push_cast
    ring
  · rw [hwin, V.window_closure_eq H.toWindowAtoms hs hb e k Lw M Rw htr hlive x hx, H.actM_smul, castM_smul,
      castM_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hN0]
  · have hxk : H.Neutral k (Lw ++ M ++ Rw) (H.trInv Lw x) := H.trInv_neutral e Lw k _ x htr hx
    have hG := H.om_even k _ _ _ hxk hread
    rw [H.om_smul, hZ, H.trInv_closeW e Lw k M Rw x htr hx, H.om_closeW k Lw M Rw _ _ hxk hread,
      V.windowDensityC_eq_closure U₀ tree bl orig Lw M Rw hnest horig hG (V.assignmentOf s₁), hagree,
      ← opCoords_smul, map_natCast]

/-- **Two window witnesses pair to a nonzero trace exactly when they match** (Lemma 15.23: the kernel at `α` is
`tr_Y(M_z M_{z'})/dim(hR)`; actions at different atoms or on different window pieces are orthogonal): for window
operators that are positive multiples of the actions at the atoms `k`, `k'` of neutral states `B`, `B'` on pieces `M`,
`M'` over one word of letters, the first self-adjoint and its window `M` live at `k`, whose readings are the reduced
densities on the windows at the positions `E`, `E'` of the raw product pairs `raw`, `raw'`, the trace of their
product does not vanish exactly when `k = k'`, `M = M'` and the two window densities pair to a nonzero value. -/
theorem trace_witness_ne_zero_iff (H : V.WindowReading) {k k' : H.Atom} {M M' : List (Fin V.pieces)}
    {v : List (Fin R.letters)} (hY : M.map V.base = v) (hY' : M'.map V.base = v) {B : H.NS M} {B' : H.NS M'}
    (hB : H.Neutral k M B) (hB' : H.Neutral k' M' B') (hlk : H.trm k M ≠ none) {lam lam' : L.K} (hl : lam ≠ 0)
    (hl' : lam' ≠ 0) {Win Win' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K}
    (hW : Win = lam • castM hY hY (H.actM k M B)) (hW' : Win' = lam' • castM hY' hY' (H.actM k' M' B'))
    (hsa : R.adj Win = Win) (raw raw' : Overlap.RawProductPair V.pieceAlphabet V.blockCount) (E E' : List ℕ)
    (hX : H.om k M B = siteOpCoords V.parity M (windowDensityC (S := V.pieceAlphabet) V.blockCoeff raw E M))
    (hX' : H.om k' M' B' = siteOpCoords V.parity M' (windowDensityC (S := V.pieceAlphabet) V.blockCoeff raw' E' M')) :
    Matrix.trace (Win * Win') ≠ 0 ↔
      k = k' ∧ M = M' ∧ ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff raw E M s s') *
        windowDensityC (S := V.pieceAlphabet) V.blockCoeff raw' E' M s s' ≠ 0 := by
  by_cases hmatch : k = k' ∧ M = M'
  · obtain ⟨rfl, rfl⟩ := hmatch
    have hcast : hY' = hY := rfl
    subst hcast
    have htr : Matrix.trace (Win * Win') =
        R.conj lam * lam' * (H.pair k M B B' * Matrix.trace (R.leftMul (H.cut k))) := by
      rw [← hsa, hW, hW', adj_smul', Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        adj_castM, trace_castM_mul, H.trace_actM k M B B' hlk hB hB', smul_eq_mul, smul_eq_mul, mul_assoc]
    have hc0 : R.conj lam ≠ 0 := (map_ne_zero R.conj).mpr hl
    have hk0 := H.trace_ne_zero k
    rw [htr]
    simp only [true_and]
    constructor
    · intro h
      have hp : H.pair k M B B' ≠ 0 := fun h0 => h (by rw [h0, zero_mul, mul_zero])
      rw [← H.om_pair k M B B' _ _ hB hB' hX hX']
      exact (map_ne_zero L.complexEmbedding).mpr hp
    · intro h
      have hp : H.pair k M B B' ≠ 0 := by
        intro h0
        apply h
        rw [← H.om_pair k M B B' _ _ hB hB' hX hX', h0, map_zero]
      exact mul_ne_zero (mul_ne_zero hc0 hl') (mul_ne_zero hp hk0)
  · have hor : k ≠ k' ∨ M ≠ M' := by
      by_contra h
      push Not at h
      exact hmatch h
    have h0 : Matrix.trace (Win * Win') = 0 := by
      rw [hW, hW', Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        H.actM_orth k k' M M' hY hY' B B' hB hB' hor, smul_zero, smul_zero]
    rw [h0]
    simp only [ne_eq, not_true_eq_false, false_iff, not_and]
    intro hk hM
    exact absurd ⟨hk, hM⟩ hmatch

/-! ### The window states at an atom -/

/-- **The window states of the cap order at an atom** (Lemma 15.23): before the `j`-th cap of a
natural cap system with caps in `Q` after a flat tree state read on every letter, the two in the domain `dom`, at
labels with the root `1` and the comp label before the cap `1`, when the state before the cap is nonzero at some
column of `L_e`, there are the atom `k` reached after the word `left` of the pieces before the window, at which the
pieces of the window (those of the selection `sel` of the tree state at the positions of the window) are live, a
neutral state `B` at `k` on the pieces of the window and a positive scalar `λ` such that the window operator at `e` is
`λ` times the action of `B` at `k`, and the reading of `B` at `k` is the reduced density on the window of the raw
product pair `pairAt e k left` of the instance: the pair printed at `e`, all its blocks transported to `k`. -/
def CapWindowStatesAt (H : V.WindowReading)
    (left : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces))
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : H.Atom → H.Atom → List (Fin V.pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → Overlap.RawProductPair V.pieceAlphabet V.blockCount)
    (Q : Fin R.signature.coupons → Prop) (e : H.Atom) : Prop :=
  ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
    Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
      R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
      (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (H.cut e) s) (j + 1)) →
      ∃ (k : H.Atom)
        (hY : (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).map V.base =
          layerWinW (R.spineNode (Expr.comp (Bend.readAll t) c) (j + 1)).2)
        (B : H.NS (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j))
        (lam : L.K),
        H.trm e (left _ ℓ j) = some k ∧
        H.trm k (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) ≠ none ∧
        H.Neutral k _ B ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding lam = r) ∧
        R.spineWin laws (H.cut e) (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = lam • castM hY hY (H.actM k _ B) ∧
        H.om k _ B = siteOpCoords V.parity
          (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j)
          (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j)
            (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j)
            (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j))

omit V in
/-- A scalar whose complex embedding is a positive real is nonzero. -/
theorem ne_zero_of_emb_pos {x : L.K} (hx : ∃ r : ℝ, 0 < r ∧ L.complexEmbedding x = r) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r, hr, h0⟩ := hx
  rw [map_zero] at h0
  have : r = 0 := Complex.ofReal_eq_zero.mp h0.symm
  exact (ne_of_gt hr) this

/-- **The kernel at the root over the window states at the atoms** (Section 15): let the
traces of the products of the window operators of the two labellings at a self-adjoint idempotent `c₀`, the sum of the
atoms `S`, and at the root be proportional by nonzero scalars, `ρ₀ Tr(c₀) = ρ₁ Tr(root)`. With the window states along
the left words at every
atom of `S`, the sum of the kernel of the passed states before the `j`-th cap at two labellings with root label `1`
and comp label `1` does not vanish exactly when, for some atoms `a, a'` of `S` at which the two prefixes do not
vanish, the two left words reach one atom `k`, the window pieces agree, and the window densities of the two
transported pairs at `k` pair to a nonzero value. -/
theorem sum_spineK0_ne_zero_iff_statesLeft (H : V.WindowReading) (hs : R.Snake) (hb : R.StandardBends)
    (hself : R.star R.root = R.root) (S : Finset H.Atom) (c₀ : R.Reg → L.K) (hc₀s : R.star c₀ = c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hc₀ : c₀ = ∑ a ∈ S, H.cut a)
    (left : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces))
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : H.Atom → H.Atom → List (Fin V.pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → Overlap.RawProductPair V.pieceAlphabet V.blockCount)
    (Q : Fin R.signature.coupons → Prop) (hst : ∀ a ∈ S, V.CapWindowStatesAt H left sel dom pairAt Q a)
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []) (hdom : dom t c)
    (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) (hnat : R.CapsNatural laws c) (hQc : R.CapsUse Q c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ) (hj : j < R.capCount c)
    (htop : R.topLabel _ ℓ = 1) (htop' : R.topLabel _ ℓ' = 1)
    (hl : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    (hl' : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1) (ρ₀ ρ₁ : L.K) (hρ₀ : ρ₀ ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (h16 : ρ₀ * Matrix.trace (R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
        R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) =
      ρ₁ * Matrix.trace (R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
        R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ' (j + 1))) :
    (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠ 0 ↔
      ∃ a ∈ S, ∃ a' ∈ S, ∃ k : H.Atom,
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (H.cut a) s) (j + 1)) ∧
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart (H.cut a') s) (j + 1)) ∧
        H.trm a (left _ ℓ j) = some k ∧ H.trm a' (left _ ℓ' j) = some k ∧
        V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
          V.capWindowPiecesOf (sel (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j ∧
        ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt a k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j) (capWindowPos _ ℓ j)
            (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s') *
          windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt a' k (left _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j) (capWindowPos _ ℓ' j)
            (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s' ≠ 0 := by
  have hj1 : j + 1 < R.capCount (Expr.comp (Bend.readAll t) c) := by simp only [RecordDatum.capCount]; omega
  have hiff : Matrix.trace (R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
      R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) ≠ 0 ↔
      Matrix.trace (R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
        R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) ≠ 0 := by
    constructor
    · intro h h0
      apply h
      have h' := h16
      rw [h0, mul_zero] at h'
      exact (mul_eq_zero.mp h'.symm).resolve_left hρ₁
    · intro h h0
      apply h
      have h' := h16
      rw [h0, mul_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left hρ₀
  rw [R.sum_spineK0_eq_trace_spineWin laws hs hb hself _ ℓ ℓ' hj1 hl hl', map_ne_zero L.complexEmbedding, hiff,
    R.trace_spineWin_sum_ne_zero_iff laws S H.cut (fun a _ => H.cut_star a) (fun a _ => H.cut_idem a) hc₀s hc₀i hc₀
      (Bend.readAll t) hc ℓ ℓ' j hj]
  constructor
  · rintro ⟨a, ha, a', ha', h⟩
    have hlive : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (H.cut a) s) (j + 1) := by
      by_contra hd
      apply h
      rw [R.spineWin_eq_zero_of_dead laws (Bend.readAll t) hc ℓ j hj hl hd, Matrix.zero_mul, Matrix.trace_zero]
    have hlive' : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart (H.cut a') s) (j + 1) := by
      by_contra hd
      apply h
      rw [R.spineWin_eq_zero_of_dead laws (Bend.readAll t) hc ℓ' j hj hl' hd, Matrix.mul_zero, Matrix.trace_zero]
    obtain ⟨k, hY, B, lam, htr, hlk, hB, hlam, hW, hX⟩ := hst a ha t c hdom ht hc hnat hQc ℓ j hj htop hl hlive
    obtain ⟨k', hY', B', lam', htr', -, hB', hlam', hW', hX'⟩ :=
      hst a' ha' t c hdom ht hc hnat hQc ℓ' j hj htop' hl' hlive'
    obtain ⟨rfl, hM, hpair⟩ := (V.trace_witness_ne_zero_iff H hY hY' hB hB' hlk (ne_zero_of_emb_pos hlam)
      (ne_zero_of_emb_pos hlam') hW hW' (R.adj_spineWin laws _ _ ℓ (j + 1)) _ _ _ _ hX hX').mp h
    exact ⟨a, ha, a', ha', k, hlive, hlive', htr, htr', hM, hpair⟩
  · rintro ⟨a, ha, a', ha', k, hlive, hlive', htr, htr', hM, hpair⟩
    obtain ⟨k₁, hY, B, lam, htr₁, hlk, hB, hlam, hW, hX⟩ := hst a ha t c hdom ht hc hnat hQc ℓ j hj htop hl hlive
    obtain ⟨k₂, hY', B', lam', htr₂, -, hB', hlam', hW', hX'⟩ :=
      hst a' ha' t c hdom ht hc hnat hQc ℓ' j hj htop' hl' hlive'
    obtain rfl : k₁ = k := Option.some.inj (htr₁.symm.trans htr)
    obtain rfl : k₂ = k₁ := Option.some.inj (htr₂.symm.trans htr')
    exact ⟨a, ha, a', ha', (V.trace_witness_ne_zero_iff H hY hY' hB hB' hlk (ne_zero_of_emb_pos hlam)
      (ne_zero_of_emb_pos hlam') hW hW' (R.adj_spineWin laws _ _ ℓ (j + 1)) _ _ _ _ hX hX').mpr ⟨rfl, hM, hpair⟩⟩

end VerShared

end SymPlGH.Evaluation.Odd.Record
