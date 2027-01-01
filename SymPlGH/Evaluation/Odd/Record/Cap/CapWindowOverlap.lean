module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCounit
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowSigns
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPhysical
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPushes
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectsRead
public import SymPlGH.Evaluation.Odd.Record.DoubledTests
public import SymPlGH.Evaluation.Odd.Record.GramZero

@[expose] public section

attribute [local simp] Function.swap

/-!
# The partial overlap of a window and the window form of a layer

Theorem 15.20 and Lemma 15.23 (the state after `j` caps; moving its block from last to first in the list
contributes the sign `(-1)^(p sum p_i)` for its homogeneous parity `p` and the parities passed. This sign cancels in a
density and is retained for vectors), Lemma 15.23 (the window operator `M_z = s_z s_z^*`), Theorem 15.22
(the partial overlap).

The partial overlap of a state against consumed blocks is read on the letters at the remaining positions (`gvecP`,
`blockPartialOverlapC_eq_gvecP`), as a vector of the pieces there (`blockVec`). A further block of homogeneous parity
`p` multiplies it by the sign `(-1)^(p |l|)` of carrying the block past the remaining prefix `l` (`gvecP_snoc`), while
the contraction of the vector with the spinor of the block in the gap carries the sign `(-1)^(p |r|)` past the
remaining suffix (`contractGap`); on a homogeneous vector of parity `d` the two differ by the constant
`(-1)^(p (d + p))`, so their densities agree (`vecMulVec_contractGap_eq`, `blockVec_snoc_density`). Before any block
the vector is the state itself (`blockVec_nil`). The statements hold for any list of blocks, in particular for blocks
read in any chart.

The window operator of a node of a cap system at a cut `z` is the window form of the conjugated density
(`layerWinY`, `layerWin_spineNode`). Traces of nonzero self-adjoint idempotents are positive under the embedding
(`exists_pos_trace`), and a map whose density vanishes is zero (`eq_zero_of_comp_oadj_self`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Evaluation.Odd.Overlap.Koszul (kz crossR kz_append kz_eq_zero_of_sorted)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

/-! ### The sign of a cap of any parity -/

section Signs

variable {S : SiteAlphabet}

/-- **A consecutive sublist of the remaining positions adds the product of its parity with that of the positions
before it** to the sign of the placed blocks, on abstract lists: for blocks at the positions `pos` and the other
positions `A E D` in increasing order, the Koszul exponent of `pos` followed by `E` plus its cross exponent is that of
`pos` plus the parity of `E` times the parity of `A`. -/
theorem signExp_append_of_sorted' {u : List (Fin S.types)} (x : Overlap.Assignment u) (pos A E D : List ℕ)
    (hperm : (pos ++ (A ++ E ++ D)).Perm (List.range u.length))
    (hperm' : (pos ++ E ++ (A ++ D)).Perm (List.range u.length)) (hs : (A ++ E ++ D).Pairwise (· < ·)) :
    Overlap.koszulExponent x (pos ++ E) + Overlap.crossExponent x (pos ++ E) =
      Overlap.koszulExponent x pos + Overlap.crossExponent x pos +
        (E.map (Overlap.parityAt x)).sum * (A.map (Overlap.parityAt x)).sum := by
  rw [List.append_assoc, List.pairwise_append, List.pairwise_append] at hs
  obtain ⟨-, ⟨hEs, -, hED⟩, hAED⟩ := hs
  have hAE : ∀ e ∈ E, ∀ a ∈ A, a < e := fun e he a ha => hAED a ha e (List.mem_append_left _ he)
  have hAD : (A ++ E ++ D).Perm (A ++ D ++ E) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [crossExponent_eq_crossR x hperm', crossExponent_eq_crossR x hperm, koszulExponent_eq_kz, koszulExponent_eq_kz,
    kz_append, kz_eq_zero_of_sorted _ hEs, Koszul.crossR_perm _ (List.Perm.refl pos) hAD]
  simp only [Tests.crossR_append_left, crossR_append_right]
  rw [crossR_eq_mul_of_lt _ E A hAE, crossR_eq_zero_of_lt _ E D hED]
  ring

/-- **A cap of any parity adds its parity times that of the remaining positions before it** (Theorem 15.20: moving its
block to the front of the list crosses the remaining prefix): removing the consecutive sublist `E` of the remaining
positions `P` after the first `L`, the Koszul exponent of the blocks followed by `E` plus their cross exponent is that
of the blocks plus the parity of `E` times that of the first `L` remaining positions. -/
theorem signExp_snoc' {u : List (Fin S.types)} (x : Overlap.Assignment u) {Es : List (List ℕ)} {P : List ℕ}
    (h : CapNest u.length Es P) (L M : ℕ) :
    Overlap.koszulExponent x (Es.flatten ++ (P.drop L).take M) +
        Overlap.crossExponent x (Es.flatten ++ (P.drop L).take M) =
      Overlap.koszulExponent x Es.flatten + Overlap.crossExponent x Es.flatten +
        (((P.drop L).take M).map (Overlap.parityAt x)).sum * ((P.take L).map (Overlap.parityAt x)).sum := by
  have hP : P = P.take L ++ (P.drop L).take M ++ P.drop (L + M) := take_append_take_drop P L M
  have h' := (CapNest.snoc L M h).perm
  rw [List.flatten_append, List.flatten_singleton] at h'
  have hperm : (Es.flatten ++ (P.take L ++ (P.drop L).take M ++ P.drop (L + M))).Perm (List.range u.length) := by
    rw [← hP]
    exact h.perm
  have hs : (P.take L ++ (P.drop L).take M ++ P.drop (L + M)).Pairwise (· < ·) := by
    rw [← hP]
    exact h.sorted
  exact signExp_append_of_sorted' x _ _ _ _ hperm h' hs

end Signs

/-! ### The partial overlap read on the remaining positions -/

section Vector

variable {S : SiteAlphabet} {m : ℕ}

/-- **The partial overlap after caps, read on the remaining positions** (for Lemma 15.23): at the letters
`l` of the remaining positions `P`, the sum over the assignments `x` of the word with these letters of the conjugate
of the placed product of the consumed blocks `bl` at `x`, with its cross sign, times the coordinate `ψ x` of the
state. -/
def gvecP (coeff : Fin m → List ℕ → ℂ) (u : List (Fin S.types)) (ψ : Overlap.Assignment u → ℂ)
    (bl : List (Fin m × List ℕ)) (P : List ℕ) (l : List ℕ) : ℂ :=
  ∑ x : Overlap.Assignment u, if P.map (Overlap.letterAt x) = l then
    star (sgn ℂ (Overlap.crossExponent x (Overlap.positions bl)) * productValueC coeff bl x) * ψ x else 0

/-- **The partial overlap is read on the remaining positions** (Lemma 15.23): when the consumed blocks are the caps of
a nest with remaining positions `P`, the partial overlap at `w` is `gvecP` at the letters of `w` at `P`. -/
theorem blockPartialOverlapC_eq_gvecP (coeff : Fin m → List ℕ → ℂ) (u : List (Fin S.types))
    (tree bl : List (Fin m × List ℕ)) (P : List ℕ) (h : CapNest u.length (bl.map Prod.snd) P)
    (w : Overlap.Assignment u) :
    blockPartialOverlapC coeff ((u, (tree, bl)) : Overlap.RawProductPair S m) w =
      gvecP coeff u (productValueC coeff tree) bl P (P.map (Overlap.letterAt w)) := by
  classical
  have hpos : Overlap.positions bl = (bl.map Prod.snd).flatten := by
    unfold Overlap.positions
    rw [List.flatMap_def]
  unfold blockPartialOverlapC gvecP
  refine Finset.sum_congr rfl fun x _ => ?_
  have hag : Overlap.AgreeOff (Overlap.positions bl) x w ↔ P.map (Overlap.letterAt x) = P.map (Overlap.letterAt w) := by
    rw [hpos]
    constructor
    · intro hxw
      refine List.map_congr_left fun q hq => ?_
      have hqn : q < u.length := h.lt q hq
      have := hxw ⟨q, hqn⟩ ((h.not_mem_flatten_iff hqn).mpr hq)
      simp only [Overlap.letterAt, hqn, ↓reduceDIte, this]
    · intro hxw i hi
      have hiP : i.val ∈ P := (h.not_mem_flatten_iff i.isLt).mp hi
      have := List.map_inj_left.mp hxw i.val hiP
      simp only [Overlap.letterAt, i.isLt, ↓reduceDIte] at this
      exact Fin.ext this
  by_cases hc : Overlap.AgreeOff (Overlap.positions bl) x w
  · rw [ite_eq_left hc, ite_eq_left (hag.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hag.mpr h'))]

/-- **A cap of homogeneous parity `p` contracts the partial overlap with the sign of the remaining prefix**
(Theorem 15.20): for the
remaining positions `PL E PR` of a nest, the pieces `Wl` at `PL` and `Um` at `E`, the partial overlap with the block
of `E` consumed, at the letters of a basis tuple `l` of `Wl` followed by `lR`, is `(-1)^(p |l|)` times the sum over the
basis tuples `a` of `Um` of the conjugate block coordinate at `a` times the partial overlap at `l a lR`. -/
theorem gvecP_snoc (coeff : Fin m → List ℕ → ℂ) (u : List (Fin S.types)) (ψ : Overlap.Assignment u → ℂ)
    (bl : List (Fin m × List ℕ)) (PL E PR : List ℕ) (k : Fin m) (Wl Um : List (Fin S.types))
    (hL : PL.map (fun q => u[q]?) = Wl.map some) (hE : E.map (fun q => u[q]?) = Um.map some)
    (h : CapNest u.length (bl.map Prod.snd) (PL ++ E ++ PR)) (p : ZMod 2)
    (hp : ∀ a : WordIdx S.spin Um, coeff k (wordIdxNats a) ≠ 0 → Spinor.Homogeneous.spinParity S.parity a = p)
    (l : WordIdx S.spin Wl) (lR : List ℕ) :
    gvecP coeff u ψ (bl ++ [(k, E)]) (PL ++ PR) (wordIdxNats l ++ lR) =
      sgn ℂ (p * Spinor.Homogeneous.spinParity S.parity l) * ∑ a : WordIdx S.spin Um,
        star (coeff k (wordIdxNats a)) * gvecP coeff u ψ bl (PL ++ E ++ PR) (wordIdxNats l ++ wordIdxNats a ++ lR) := by
  classical
  have hlenL : PL.length = Wl.length := by simpa using congrArg List.length hL
  have hlenE : E.length = Um.length := by simpa using congrArg List.length hE
  have hpos0 : Overlap.positions bl = (bl.map Prod.snd).flatten := by
    unfold Overlap.positions
    rw [List.flatMap_def]
  have hpos : Overlap.positions (bl ++ [(k, E)]) = (bl.map Prod.snd).flatten ++ E := by
    rw [← hpos0]
    simp [Overlap.positions, List.flatMap_append]
  have hdrop : ((PL ++ E ++ PR).drop PL.length).take E.length = E := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  have htake : (PL ++ E ++ PR).take PL.length = PL := by
    rw [List.append_assoc, List.take_left]
  have hsign : ∀ x : Overlap.Assignment u,
      Overlap.koszulExponent x (Overlap.positions (bl ++ [(k, E)])) +
          Overlap.crossExponent x (Overlap.positions (bl ++ [(k, E)])) =
        Overlap.koszulExponent x (Overlap.positions bl) + Overlap.crossExponent x (Overlap.positions bl) +
          (E.map (Overlap.parityAt x)).sum * (PL.map (Overlap.parityAt x)).sum := by
    intro x
    have e := signExp_snoc' x h PL.length E.length
    rw [hdrop, htake] at e
    rw [hpos, hpos0]
    exact e
  unfold gvecP
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨a₀, ha₀⟩ := exists_wordIdx_letters x hE
  have hsplit : ∀ a : WordIdx S.spin Um,
      (PL ++ E ++ PR).map (Overlap.letterAt x) = wordIdxNats l ++ wordIdxNats a ++ lR ↔
        PL.map (Overlap.letterAt x) = wordIdxNats l ∧ PR.map (Overlap.letterAt x) = lR ∧ a = a₀ := by
    intro a
    rw [List.map_append, List.map_append, List.append_assoc, List.append_assoc]
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := List.append_inj he (by rw [List.length_map, length_wordIdxNats, hlenL])
      obtain ⟨h3, h4⟩ := List.append_inj h2 (by rw [List.length_map, length_wordIdxNats, hlenE])
      exact ⟨h1, h4, wordIdxNats_injective (h3.symm.trans ha₀.symm)⟩
    · rintro ⟨h1, h2, rfl⟩
      rw [h1, h2, ha₀]
  have hsplit' : (PL ++ PR).map (Overlap.letterAt x) = wordIdxNats l ++ lR ↔
      PL.map (Overlap.letterAt x) = wordIdxNats l ∧ PR.map (Overlap.letterAt x) = lR := by
    rw [List.map_append]
    constructor
    · intro he
      exact List.append_inj he (by rw [List.length_map, length_wordIdxNats, hlenL])
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  simp only [hsplit, hsplit']
  by_cases hc : PL.map (Overlap.letterAt x) = wordIdxNats l ∧ PR.map (Overlap.letterAt x) = lR
  · rw [ite_eq_left hc]
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [ite_eq_right (fun h' => ha h'.2.2), mul_zero, mul_zero])
      (fun h' => absurd (Finset.mem_univ a₀) h')]
    rw [ite_eq_left ⟨hc.1, hc.2, rfl⟩]
    unfold productValueC
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← ha₀]
    by_cases hz : coeff k (wordIdxNats a₀) = 0
    · rw [hz]
      simp
    · have hpE : (E.map (Overlap.parityAt x)).sum = p := by
        rw [← spinParity_eq_sum_parityAt x E Um hE a₀ ha₀]
        exact hp a₀ hz
      have hpL : (PL.map (Overlap.parityAt x)).sum = Spinor.Homogeneous.spinParity S.parity l :=
        (spinParity_eq_sum_parityAt x PL Wl hL l hc.1.symm).symm
      have e1 : sgn ℂ (Overlap.crossExponent x (Overlap.positions (bl ++ [(k, E)]))) *
          sgn ℂ (Overlap.koszulExponent x (Overlap.positions (bl ++ [(k, E)]))) =
          sgn ℂ (p * Spinor.Homogeneous.spinParity S.parity l) *
            (sgn ℂ (Overlap.crossExponent x (Overlap.positions bl)) *
              sgn ℂ (Overlap.koszulExponent x (Overlap.positions bl))) := by
        rw [← sgnC_add, ← sgnC_add, ← sgnC_add, add_comm (Overlap.crossExponent x _), hsign, hpE, hpL]
        congr 1
        ring
      calc star (sgn ℂ (Overlap.crossExponent x (Overlap.positions (bl ++ [(k, E)]))) *
              (sgn ℂ (Overlap.koszulExponent x (Overlap.positions (bl ++ [(k, E)]))) *
                ((bl.map fun block => coeff block.1 (block.2.map (Overlap.letterAt x))).prod *
                  coeff k (wordIdxNats a₀)))) * ψ x
          = star (sgn ℂ (Overlap.crossExponent x (Overlap.positions (bl ++ [(k, E)]))) *
              sgn ℂ (Overlap.koszulExponent x (Overlap.positions (bl ++ [(k, E)])))) *
              star ((bl.map fun block => coeff block.1 (block.2.map (Overlap.letterAt x))).prod) *
              star (coeff k (wordIdxNats a₀)) * ψ x := by
            simp only [star_mul']
            ring
        _ = _ := by
            rw [e1]
            simp only [star_mul', KernelLists.sgnC_star]
            ring
  · rw [ite_eq_right hc]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.1⟩), mul_zero, mul_zero]

end Vector

/-! ### The window form of an operator at a node of the spine -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Placing between identities is linear in the scalars.** -/
theorem sandwich_smul (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (c : L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.sandwich laws l r (c • X) = c • R.sandwich laws l r X := by
  have hE : R.extendRight (c • X) (WordIdx R.letterDim r) = c • R.extendRight X (WordIdx R.letterDim r) := by
    ext p q
    simp only [RecordDatum.extendRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hO : ∀ Z : Matrix (R.Reg × WordIdx R.letterDim (v ++ r)) (R.Reg × WordIdx R.letterDim (u ++ r)) L.K,
      onSecond (WordIdx R.letterDim l) (c • Z) = c • onSecond (WordIdx R.letterDim l) Z := by
    intro Z
    ext p q
    simp only [onSecond, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ {a b a' b' : Type} (M : Matrix a b L.K) (e₁ : a' → a) (e₂ : b' → b),
      (c • M).submatrix e₁ e₂ = c • M.submatrix e₁ e₂ := fun _ _ _ => rfl
  unfold sandwich loopMap
  rw [hE, hS, hO, Matrix.mul_smul, Matrix.smul_mul, hS]

/-- **The window form of an operator at a node of the spine** (for Lemma 15.23): at a cap layer `(1_l ⊗ κ) ⊗ 1_r`, an
operator `Y` on its input word closed by the caps around the inputs of `κ`, `Ccap · sandwich_{l^v r^v}(Y) · Ccap^*`;
zero at any other node. -/
def layerWinY : ∀ {u v : List (Fin R.letters)} (m : Expr R.signature u v),
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K →
      Matrix (R.Reg × WordIdx R.letterDim (layerWinW m)) (R.Reg × WordIdx R.letterDim (layerWinW m)) L.K
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), Y =>
      R.capsAround l u₀ r * R.sandwich laws (R.revDual l) (R.revDual r) Y * R.adj (R.capsAround l u₀ r)
  | _, _, _, _ => 0

/-- **The window operator at a node of a cap system is the window form of the cut density** (for Lemma 15.23): for a
self-adjoint idempotent `z`, the window operator of `A` at the cut `z` before the `j`-th cap is the window form of
`A L_z A^*`. -/
theorem layerWin_spineNode {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) :
    ∀ {w : List (Fin R.letters)} {c : Expr R.signature w []}, IsCapSystem c → ∀ (j : ℕ), j < R.capCount c →
      ∀ A : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) (R.Reg × WordIdx R.letterDim []) L.K,
        R.layerWin laws z (R.spineNode c j).2 A = R.layerWinY laws (R.spineNode c j).2 (A * R.cutMat z * R.adj A) := by
  intro w c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj A
    rcases j with _ | j
    · exact kernYAt_mul_adj laws hzs hzz l (R.signature.input k) r A
    · exact ih j (by simpa [RecordDatum.capCount] using hj) A

/-- **The window form at a node of a cap system is linear in the scalars.** -/
theorem layerWinY_spineNode_smul :
    ∀ {w : List (Fin R.letters)} {c : Expr R.signature w []}, IsCapSystem c → ∀ (j : ℕ), j < R.capCount c →
      ∀ (a : L.K) (Y : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1)
        (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) L.K),
        R.layerWinY laws (R.spineNode c j).2 (a • Y) = a • R.layerWinY laws (R.spineNode c j).2 Y := by
  have hcap : ∀ (l u₀ r : List (Fin R.letters)) (a : L.K)
      (Y : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) L.K),
      R.capsAround l u₀ r * R.sandwich laws (R.revDual l) (R.revDual r) (a • Y) * R.adj (R.capsAround l u₀ r) =
        a • (R.capsAround l u₀ r * R.sandwich laws (R.revDual l) (R.revDual r) Y * R.adj (R.capsAround l u₀ r)) := by
    intro l u₀ r a Y
    rw [sandwich_smul, Matrix.mul_smul, Matrix.smul_mul]
  intro w c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj a Y
    rcases j with _ | j
    · exact hcap l (R.signature.input k) r a Y
    · exact ih j (by simpa [RecordDatum.capCount] using hj) a Y

end RecordDatum

/-! ### The caps of a cap system read at a member -/

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ### Positive scalars -/

omit V in
/-- A recast of a scalar multiple. -/
theorem castM_smul {u u' : List (Fin R.letters)} (h : u = u') (a : L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    castM h h (a • X) = a • castM h h X := by
  subst h
  rfl

omit V in
/-- **A map whose density vanishes is zero.** -/
theorem eq_zero_of_comp_oadj_self {u w : List (Fin R.letters)} {σ : R.OMap u w} (hσ : R.LeftLinear σ)
    (h : ocomp laws σ (oadj laws σ) = 0) : σ = 0 := by
  have hA : Matrix.trace (R.adj (R.adj (atUnit (R.regAlgebra laws) σ)) *
      R.adj (atUnit (R.regAlgebra laws) σ)) = 0 := by
    rw [R.adj_adj laws, ← atUnit_oadj, ← atUnit_ocomp laws, h]
    simp [atUnit, Matrix.trace]
  have h0 := eq_zero_of_trace_adj_mul_self laws _ hA
  rw [R.eq_leftExtend_atUnit laws hσ, ← R.adj_adj laws (atUnit (R.regAlgebra laws) σ), h0, R.adj_zero,
    leftExtend_zero laws]

end VerificationData

namespace VerShared
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### The partial overlap as a vector of the remaining pieces -/

/-- An assignment is determined by its letters. -/
theorem eq_of_lettersOf_eq {u : List (Fin V.pieces)} {x y : Overlap.Assignment (S := V.pieceAlphabet) u}
    (h : Overlap.lettersOf x = Overlap.lettersOf y) : x = y := by
  funext i
  have e := congrArg (fun l => l.getD i.val 0) h
  simp only [Overlap.getD_lettersOf, Overlap.letterAt, i.isLt, ↓reduceDIte] at e
  exact Fin.ext e

/-- The letters at all the positions of a word are the letters of the assignment. -/
theorem map_letterAt_range {u : List (Fin V.pieces)} (x : Overlap.Assignment (S := V.pieceAlphabet) u) :
    (List.range u.length).map (Overlap.letterAt x) = Overlap.lettersOf x := by
  apply List.ext_getElem (by simp [Overlap.lettersOf])
  intro r h1 h2
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2, Overlap.getD_lettersOf]


end VerShared

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (eq_of_lettersOf_eq map_letterAt_range)

end VerificationData

namespace VerShared

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The partial overlap against the blocks `bl`, read on the remaining positions `orig`**, as a vector of the word
`U` of the pieces at `orig`. -/
def blockVec (U₀ : List (Fin V.pieces)) (ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ)
    (bl : List (Fin V.blockCount × List ℕ)) (orig : List ℕ) (U : List (Fin V.pieces)) : WordIdx V.spin U → ℂ :=
  fun t => gvecP (S := V.pieceAlphabet) V.blockCoeff U₀ ψ bl orig (wordIdxNats t)

end VerShared

namespace VerificationData
open VerShared (blockVec idxParity)

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
end VerificationData

namespace VerShared
open RecordDatum
open VerificationData (spinParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)


/-- **Before any block the partial overlap is the state** (Theorem 15.20: the empty placed family is the identity, so
`G_0 = ψ`): on all the positions of the word, the vector of the tree blocks with no consumed block is the product of
the tree blocks. -/
theorem blockVec_nil (U₀ : List (Fin V.pieces)) (tree : List (Fin V.blockCount × List ℕ)) (s : WordIdx V.spin U₀) :
    V.blockVec U₀ (productValueC V.blockCoeff tree) [] (List.range U₀.length) U₀ s =
      blockProductC V.parity V.blockCoeff U₀ tree (wordIdxNats s) := by
  classical
  unfold blockVec gvecP
  have hnil : ∀ x : Overlap.Assignment (S := V.pieceAlphabet) U₀,
      star (sgn ℂ (Overlap.crossExponent x (Overlap.positions ([] : List (Fin V.blockCount × List ℕ)))) *
        productValueC V.blockCoeff ([] : List (Fin V.blockCount × List ℕ)) x) = 1 := by
    intro x
    unfold productValueC
    rw [koszulExponent_eq_kz]
    simp [kz, Overlap.crossExponent, Overlap.positions, sgn]
  simp only [hnil, one_mul, map_letterAt_range]
  rw [Finset.sum_eq_single (V.assignmentOf s) (fun x _ hx => ite_eq_right_iff.mpr fun h' =>
      absurd (V.eq_of_lettersOf_eq (h'.trans (V.lettersOf_assignmentOf s).symm)) hx) (by simp),
    ite_eq_left (V.lettersOf_assignmentOf s), ← V.blockProductC_lettersOf, V.lettersOf_assignmentOf]

/-- The contraction in the gap in closed form. -/
theorem contractGap_appendEquiv (Wl Um Wr : List (Fin V.pieces)) (β : WordIdx V.spin Um → ℂ) (p : ZMod 2)
    (G : WordIdx V.spin (Wl ++ Um ++ Wr) → ℂ) (l : WordIdx V.spin Wl) (r : WordIdx V.spin Wr) :
    V.contractGap Wl Um Wr β p G ((appendEquiv V.spin Wl Wr).symm (l, r)) =
      sgn ℂ (p * idxParity r) * ∑ a : WordIdx V.spin Um, star (β a) *
        G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, a), r)) := by
  simp only [contractGap, Equiv.apply_symm_apply]

/-- **The contraction with a homogeneous spinor carrying it past the suffix and past the prefix give one density**
(Theorem 15.20: the sign cancels in a density and is retained for vectors): for `β` of parity `p` and `G` homogeneous
of parity `d`, if `G'` is the contraction with the sign `(-1)^(p |l|)` of the prefix, it differs from the contraction
with the sign `(-1)^(p |r|)` of the suffix by the constant sign `(-1)^(p (d + p))`, so the two densities agree. -/
theorem vecMulVec_contractGap_eq (Wl Um Wr : List (Fin V.pieces)) (β : WordIdx V.spin Um → ℂ) (p : ZMod 2)
    (hβ : ∀ c, β c ≠ 0 → idxParity c = p) (G : WordIdx V.spin (Wl ++ Um ++ Wr) → ℂ) (d : ZMod 2)
    (hG : ∀ t, G t ≠ 0 → idxParity t = d) (G' : WordIdx V.spin (Wl ++ Wr) → ℂ)
    (hG' : ∀ l r, G' ((appendEquiv V.spin Wl Wr).symm (l, r)) = sgn ℂ (p * idxParity l) *
      ∑ a : WordIdx V.spin Um, star (β a) *
        G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, a), r))) :
    Matrix.vecMulVec (V.contractGap Wl Um Wr β p G) (star (V.contractGap Wl Um Wr β p G)) =
      Matrix.vecMulVec G' (star G') := by
  have hpar : ∀ l a r d p : ZMod 2, l + a + r = d → a = p → r = d + p + l := by decide
  have key : ∀ s, V.contractGap Wl Um Wr β p G s = sgn ℂ (p * (d + p)) * G' s := by
    intro s
    obtain ⟨⟨l, r⟩, rfl⟩ := (appendEquiv V.spin Wl Wr).symm.surjective s
    rw [V.contractGap_appendEquiv, hG']
    by_cases hz : ∑ a : WordIdx V.spin Um, star (β a) *
        G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, a), r)) = 0
    · rw [hz]
      simp
    · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have hβa : β a ≠ 0 := fun h0 => ha (by rw [h0, star_zero, zero_mul])
      have hGa : G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, a), r)) ≠ 0 :=
        fun h0 => ha (by rw [h0, mul_zero])
      have e2 := hG _ hGa
      rw [V.idxParity_append, V.idxParity_append] at e2
      rw [hpar _ _ _ _ _ e2 (hβ a hβa), ← mul_assoc, ← sgnC_add]
      congr 2
      ring
  ext s t
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.star_apply, key s, key t, star_mul',
    KernelLists.sgnC_star]
  calc sgn ℂ (p * (d + p)) * G' s * (sgn ℂ (p * (d + p)) * star (G' t))
      = (sgn ℂ (p * (d + p)) * sgn ℂ (p * (d + p))) * (G' s * star (G' t)) := by ring
    _ = G' s * star (G' t) := by rw [KernelLists.sgnC_mul_self, one_mul]


end VerShared

namespace VerificationData
open VerShared (blockVec idxParity)

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (blockVec_nil contractGap_appendEquiv vecMulVec_contractGap_eq)

end VerificationData

namespace VerShared
open RecordDatum
open VerificationData (spinParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The density after a block of homogeneous parity is that of the partial overlap with the
block** (Theorem 15.20: the
sign of passing the block is retained for the vector and cancels in the density): for the remaining positions `orig`
of a nest carrying `Wl Um Wr` and a block `b` on `Um` whose spinor has parity `p`, the density of the contraction of
the partial overlap with the spinor of `b` is the density of the partial overlap with `b` consumed at the middle
positions, on the remaining positions. -/
theorem blockVec_snoc_density (U₀ : List (Fin V.pieces)) (ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ)
    (bl : List (Fin V.blockCount × List ℕ)) (orig : List ℕ) (Wl Um Wr : List (Fin V.pieces)) (b : Fin V.blockCount)
    (hnest : CapNest U₀.length (bl.map Prod.snd) orig)
    (horig : orig.map (fun q => U₀[q]?) = (Wl ++ Um ++ Wr).map some) (p : ZMod 2)
    (hβp : ∀ c : WordIdx V.spin Um, V.blockCoeff b (wordIdxNats c) ≠ 0 →
      Spinor.Homogeneous.spinParity V.parity c = p)
    (d : ZMod 2) (hd : ∀ t, V.blockVec U₀ ψ bl orig (Wl ++ Um ++ Wr) t ≠ 0 → idxParity t = d) :
    Matrix.vecMulVec (V.contractGap Wl Um Wr (fun s => V.blockCoeff b (wordIdxNats s)) p
          (V.blockVec U₀ ψ bl orig (Wl ++ Um ++ Wr)))
      (star (V.contractGap Wl Um Wr (fun s => V.blockCoeff b (wordIdxNats s)) p
          (V.blockVec U₀ ψ bl orig (Wl ++ Um ++ Wr)))) =
    Matrix.vecMulVec
      (V.blockVec U₀ ψ (bl ++ [(b, (orig.drop Wl.length).take Um.length)])
        (orig.take Wl.length ++ orig.drop (Wl.length + Um.length)) (Wl ++ Wr))
      (star (V.blockVec U₀ ψ (bl ++ [(b, (orig.drop Wl.length).take Um.length)])
        (orig.take Wl.length ++ orig.drop (Wl.length + Um.length)) (Wl ++ Wr))) := by
  obtain ⟨hE, -⟩ := map_getElem?_split U₀ orig Wl Um Wr horig
  have hL : (orig.take Wl.length).map (fun q => U₀[q]?) = Wl.map some := by
    rw [List.map_take, horig, List.map_append, List.map_append, List.append_assoc, List.take_left' (by simp)]
  have hsplit := take_append_take_drop orig Wl.length Um.length
  have hnest' : CapNest U₀.length (bl.map Prod.snd)
      (orig.take Wl.length ++ (orig.drop Wl.length).take Um.length ++ orig.drop (Wl.length + Um.length)) := by
    rw [← hsplit]
    exact hnest
  refine V.vecMulVec_contractGap_eq Wl Um Wr _ p
    (fun c hc => (spinParity_eq_idxParity c).symm.trans (hβp c hc)) _ d hd _ fun l r => ?_
  unfold blockVec
  have hlr : wordIdxNats ((appendEquiv V.spin Wl Wr).symm (l, r)) = wordIdxNats l ++ wordIdxNats r := by
    rw [wordIdxNats_append Wl Wr, Equiv.apply_symm_apply]
  have hlar : ∀ a : WordIdx V.spin Um,
      wordIdxNats ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, a), r)) =
        wordIdxNats l ++ wordIdxNats a ++ wordIdxNats r := by
    intro a
    rw [wordIdxNats_append (Wl ++ Um) Wr, Equiv.apply_symm_apply]
    dsimp only
    rw [wordIdxNats_append Wl Um, Equiv.apply_symm_apply]
  rw [hlr, gvecP_snoc (S := V.pieceAlphabet) V.blockCoeff U₀ ψ bl (orig.take Wl.length)
      ((orig.drop Wl.length).take Um.length) (orig.drop (Wl.length + Um.length)) b Wl Um hL hE hnest' p hβp l
      (wordIdxNats r), spinParity_eq_idxParity l]
  refine congrArg (sgn ℂ (p * idxParity l) * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [hlar a, ← hsplit]


end VerShared

namespace VerificationData
open VerShared (blockVec idxParity)

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (blockVec_nil contractGap_appendEquiv vecMulVec_contractGap_eq blockVec_snoc_density)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
