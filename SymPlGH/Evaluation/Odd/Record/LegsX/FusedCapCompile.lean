module

public import SymPlGH.Evaluation.Odd.Record.LegsX.CapReplaceRecord
public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse

/-!
# The fused compilation capped by the genuine dualities

Lemma 15.17 (the genuine dual for `V^v`; on the pair words the coordinate pairings are used, with reversed order on
dual words), Lemma 15.16 (the reader bends: the coordinate copairing with the nested order for a word), Lemma 15.18
(the outside arcs capped by the genuine dualities).

The nested cap of a word of fused letters is the nested cap of its word of letters
(`RecordDatum.FuseData.capMat_fuse`, from the nested cap of a concatenation, `RecordDatum.capMat_append`). So the
fusion of a leg expansion whose dual letters expand to genuine duals is a leg map with genuine duals into the fused
datum with rotations (`RecordDatum.Grouping.genuineDual_legMapTo`).

For the charged data on a resolved frame the expansion by degrees followed by the fusion of the pairs has genuine duals
(`ResolvedChargedData.fusedLegMap_genuineDual`). A compilation over the charged datum with rotations whose caps are
letter caps, the table compilations among them (`readCompilationProgram_of_planeTree_letterCaps`), gives the
compilation over the fused datum with rotations capped by the nested caps of the fused words
(`ResolvedChargedData.fusedCapCompilation`):
its expressions are the expanded read tree states followed by cap systems of letter caps of the fused datum
(`fusedCapCompilation_expr`), its caps are natural (`fusedCapCompilation_natural`), and its values are those of the
compilation. On a slot resolution of a code family (`ChargedInputData`) these are the constructions at the data on its
resolved frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

section Words

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The coordinates of a concatenation along equal words, from heterogeneously equal coordinates of the parts. -/
theorem appendEquiv_symm_heq {A B A' B' : List (Fin n)} (hA : A = A') (hB : B = B') {a : WordIdx dim A}
    {a' : WordIdx dim A'} {b : WordIdx dim B} {b' : WordIdx dim B'} (ha : HEq a a') (hb : HEq b b') :
    HEq ((appendEquiv dim A B).symm (a, b)) ((appendEquiv dim A' B').symm (a', b')) := by
  subst hA hB
  cases ha
  cases hb
  rfl

/-- The coordinates of `A ++ []` are those of `A`. -/
theorem appendEquiv_symm_heq_nil (A : List (Fin n)) (a : WordIdx dim A) :
    HEq ((appendEquiv dim A []).symm (a, ())) a := by
  have h2 := appendEquiv_nil_right dim A ((appendEquiv dim A []).symm (a, ()))
  rw [Equiv.apply_symm_apply] at h2
  have h := cast_nil_eq dim A (List.append_nil A) ((appendEquiv dim A []).symm (a, ()))
  rw [← (Prod.mk.inj h2).1] at h
  exact (cast_heq _ _).symm.trans (heq_of_eq h)

end Words

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The coordinates of `(w w')^v = w'^v w^v` from those of `w'^v` and of `w^v`. -/
def revAppend (w w' : List (Fin R.letters)) :
    WordIdx R.letterDim (R.revDual w') × WordIdx R.letterDim (R.revDual w) ≃
      WordIdx R.letterDim (R.revDual (w ++ w')) :=
  (appendEquiv R.letterDim (R.revDual w') (R.revDual w)).symm.trans
    (Equiv.cast (congrArg (WordIdx R.letterDim) (revDual_append w w').symm))

variable {R}

theorem revAppend_apply (w w' : List (Fin R.letters)) (p : WordIdx R.letterDim (R.revDual w'))
    (q : WordIdx R.letterDim (R.revDual w)) :
    R.revAppend w w' (p, q) = cast (congrArg (WordIdx R.letterDim) (revDual_append w w').symm)
      ((appendEquiv R.letterDim (R.revDual w') (R.revDual w)).symm (p, q)) := rfl

/-- The coordinates of `(c w w')^v` with the dual of the first letter split off. -/
theorem revSplit_revAppend (c : Fin R.letters) (w w' : List (Fin R.letters)) (p : WordIdx R.letterDim (R.revDual w'))
    (qw : WordIdx R.letterDim (R.revDual w)) (qc : Fin (R.letterDim (R.dual c))) :
    R.revSplit c (w ++ w') (R.revAppend (c :: w) w' (p, (R.revSplit c w).symm (qw, qc))) =
      (R.revAppend w w' (p, qw), qc) := by
  apply (R.revSplit c (w ++ w')).symm.injective
  rw [Equiv.symm_apply_apply, revSplit_symm_apply, revSplit_symm_apply, revAppend_apply, revAppend_apply]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  refine HEq.trans ?_ (cast_heq _ _).symm
  refine (appendEquiv_symm_heq R.letterDim rfl (revDual_cons c w) HEq.rfl (cast_heq _ _)).trans ?_
  refine HEq.trans ?_ (appendEquiv_symm_heq R.letterDim (revDual_append w w').symm rfl (cast_heq _ _).symm HEq.rfl)
  have key := appendEquiv_cast_assoc R.letterDim (R.revDual w') (R.revDual w) [R.dual c] p
    ((appendEquiv R.letterDim (R.revDual w) [R.dual c]).symm (qw, (qc, ())))
  rw [Equiv.apply_symm_apply] at key
  have key2 := congrArg (appendEquiv R.letterDim (R.revDual w' ++ R.revDual w) [R.dual c]).symm key
  rw [Equiv.symm_apply_apply] at key2
  exact (cast_heq _ _).symm.trans (heq_of_eq key2)

/-- The nested cap along equal words, at heterogeneously equal coordinates. -/
theorem capMat_heq {w w' : List (Fin R.letters)} (h : w = w') {y : WordIdx R.letterDim (R.revDual w)}
    {y' : WordIdx R.letterDim (R.revDual w')} {x : WordIdx R.letterDim w} {x' : WordIdx R.letterDim w'}
    (hy : HEq y y') (hx : HEq x x') : R.capMat w y x = R.capMat w' y' x' := by
  subst h
  cases hy
  cases hx
  rfl

/-- **The nested cap of a concatenation** `w w'`: the nested cap of `w'` around the nested cap of `w`. -/
theorem capMat_append : ∀ (w w' : List (Fin R.letters)) (p : WordIdx R.letterDim (R.revDual w'))
    (q : WordIdx R.letterDim (R.revDual w)) (a : WordIdx R.letterDim w) (b : WordIdx R.letterDim w'),
    R.capMat (w ++ w') (R.revAppend w w' (p, q)) ((appendEquiv R.letterDim w w').symm (a, b)) =
      R.capMat w' p b * R.capMat w q a
  | [], w', p, (), (), b => by
    have e : ∀ q' : WordIdx R.letterDim (R.revDual []),
        (R.revAppend [] w' (p, q') : WordIdx R.letterDim (R.revDual w')) = p := by
      intro q'
      rw [revAppend_apply]
      exact eq_of_heq ((cast_heq _ _).trans (appendEquiv_symm_heq_nil R.letterDim (R.revDual w') p))
    show R.capMat w' (R.revAppend [] w' (p, ())) b = R.capMat w' p b * (1 : Matrix Unit Unit L.K) () ()
    rw [e (), Matrix.one_apply_eq, mul_one]
  | c :: w, w', p, q, (ac, aw), b => by
    obtain ⟨⟨qw, qc⟩, rfl⟩ := (R.revSplit c w).symm.surjective q
    show R.capMat (w ++ w') (R.revSplit c (w ++ w')
        (R.revAppend (c :: w) w' (p, (R.revSplit c w).symm (qw, qc)))).1
          ((appendEquiv R.letterDim w w').symm (aw, b)) *
        R.cap c () ((R.revSplit c (w ++ w') (R.revAppend (c :: w) w' (p, (R.revSplit c w).symm (qw, qc)))).2,
          (ac, ())) = _
    rw [revSplit_revAppend, capMat_append w w' p qw aw b]
    show _ = R.capMat w' p b * (R.capMat w ((R.revSplit c w) ((R.revSplit c w).symm (qw, qc))).1 aw *
      R.cap c () (((R.revSplit c w) ((R.revSplit c w).symm (qw, qc))).2, (ac, ())))
    rw [Equiv.apply_symm_apply]
    ring

/-- The nested caps of the datum with the rotations are those of the datum. -/
theorem capMat_bendDatum (hdual : ∀ a, R.dual (R.dual a) = a) : ∀ (w : List (Fin R.letters))
    (y : WordIdx R.letterDim (R.revDual w)) (x : WordIdx R.letterDim w),
    (R.bendDatum hdual).capMat w y x = R.capMat w y x
  | [], _, _ => rfl
  | a :: w, y, x => by
    show (R.bendDatum hdual).capMat w ((R.bendDatum hdual).revSplit a w y).1 x.2 *
        (R.bendDatum hdual).cap a () (((R.bendDatum hdual).revSplit a w y).2, (x.1, ())) =
      R.capMat w (R.revSplit a w y).1 x.2 * R.cap a () ((R.revSplit a w y).2, (x.1, ()))
    exact congrArg₂ (· * ·) (capMat_bendDatum hdual w _ _) rfl

/-- The nested caps of the leg-expanded datum closed under adjoints are those of the datum. -/
theorem capMat_expandAdj (X : R.LegExpansion) : ∀ (w : List (Fin R.letters))
    (y : WordIdx R.letterDim (R.revDual w)) (x : WordIdx R.letterDim w),
    (R.expandAdj X).capMat w y x = R.capMat w y x
  | [], _, _ => rfl
  | a :: w, y, x => by
    show (R.expandAdj X).capMat w ((R.expandAdj X).revSplit a w y).1 x.2 *
        (R.expandAdj X).cap a () (((R.expandAdj X).revSplit a w y).2, (x.1, ())) =
      R.capMat w (R.revSplit a w y).1 x.2 * R.cap a () ((R.revSplit a w y).2, (x.1, ()))
    exact congrArg₂ (· * ·) (capMat_expandAdj X w _ _) rfl

namespace FuseData

variable (F : R.FuseData)

/-- The coordinates of words of fused letters along equal words. -/
theorem idx_symm_heq {W W' : List (Fin F.n)} (h : W = W') {a : WordIdx F.dim W} {b : WordIdx F.dim W'}
    (hab : HEq a b) : HEq ((F.idx W).symm a) ((F.idx W').symm b) := by
  subst h
  cases hab
  rfl

theorem flat_dual_singleton (k : Fin F.n) : flatWords F.word [F.dual k] = R.revDual (F.word k) := by
  show F.word (F.dual k) ++ [] = _
  rw [List.append_nil, F.word_dual]

/-- **The word of letters of the reversed dual of a word of fused letters** is the reversed dual of its word. -/
theorem flat_revDual : ∀ U : List (Fin F.n),
    flatWords F.word ((R.fuse F).revDual U) = R.revDual (flatWords F.word U)
  | [] => rfl
  | k :: U => by
    rw [revDual_cons, flatWords_append, flat_revDual U]
    show R.revDual (flatWords F.word U) ++ flatWords F.word [F.dual k] = R.revDual (F.word k ++ flatWords F.word U)
    rw [F.flat_dual_singleton k, revDual_append]

/-- The coordinates of the reversed dual of a word of fused letters are those of the reversed dual of its word. -/
def revDualIdx (U : List (Fin F.n)) :
    WordIdx F.dim ((R.fuse F).revDual U) ≃ WordIdx R.letterDim (R.revDual (F.flat U)) :=
  (F.idx ((R.fuse F).revDual U)).symm.trans (Equiv.cast (congrArg (WordIdx R.letterDim) (F.flat_revDual U)))

theorem revDualIdx_apply (U : List (Fin F.n)) (y : WordIdx F.dim ((R.fuse F).revDual U)) :
    F.revDualIdx U y =
      cast (congrArg (WordIdx R.letterDim) (F.flat_revDual U)) ((F.idx ((R.fuse F).revDual U)).symm y) := rfl

/-- The coordinates of the reversed dual of `k U`: those of `U^v` and of the dual of `k`. -/
theorem revDualIdx_cons (k : Fin F.n) (U : List (Fin F.n)) (ys : WordIdx F.dim ((R.fuse F).revDual U))
    (yk : Fin (F.dim (F.dual k))) :
    F.revDualIdx (k :: U) (((R.fuse F).revSplit k U).symm (ys, yk)) =
      R.revAppend (F.word k) (F.flat U) (F.revDualIdx U ys, F.dualCoord k yk) := by
  rw [revDualIdx_apply, revSplit_symm_apply, revAppend_apply, revDualIdx_apply]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  refine HEq.trans ?_ (cast_heq _ _).symm
  refine (F.idx_symm_heq (revDual_cons (R := R.fuse F) k U) (cast_heq _ _)).trans ?_
  have key := F.idx_append ((R.fuse F).revDual U) [F.dual k]
    ((appendEquiv F.dim ((R.fuse F).revDual U) [F.dual k]).symm (ys, (yk, ())))
  rw [Equiv.apply_symm_apply] at key
  have key2 := congrArg (appendEquiv R.letterDim (F.flat ((R.fuse F).revDual U)) (F.flat [F.dual k])).symm key
  rw [Equiv.symm_apply_apply] at key2
  refine (cast_heq _ _).symm.trans ((heq_of_eq key2).trans ?_)
  refine appendEquiv_symm_heq R.letterDim (F.flat_revDual U) (F.flat_dual_singleton k) (cast_heq _ _).symm ?_
  exact (appendEquiv_symm_heq_nil R.letterDim (F.word (F.dual k)) (F.coord (F.dual k) yk)).trans (cast_heq _ _).symm

/-- **The nested cap of a word of fused letters** is the nested cap of its word of letters (Lemmas 15.16 and 15.17: the
coordinate pairings with reversed order on dual words). -/
theorem capMat_fuse : ∀ (U : List (Fin F.n)) (y : WordIdx F.dim ((R.fuse F).revDual U)) (x : WordIdx F.dim U),
    (R.fuse F).capMat U y x = R.capMat (F.flat U) (F.revDualIdx U y) ((F.idx U).symm x)
  | [], _, _ => rfl
  | k :: U, y, (xk, xU) => by
    obtain ⟨⟨ys, yk⟩, rfl⟩ := ((R.fuse F).revSplit k U).symm.surjective y
    rw [F.revDualIdx_cons k U ys yk]
    show (R.fuse F).capMat U (((R.fuse F).revSplit k U) (((R.fuse F).revSplit k U).symm (ys, yk))).1 xU *
        (R.fuse F).cap k () ((((R.fuse F).revSplit k U) (((R.fuse F).revSplit k U).symm (ys, yk))).2, (xk, ())) =
      R.capMat (F.word k ++ F.flat U) (R.revAppend (F.word k) (F.flat U) (F.revDualIdx U ys, F.dualCoord k yk))
        ((appendEquiv R.letterDim (F.word k) (F.flat U)).symm (F.coord k xk, (F.idx U).symm xU))
    rw [Equiv.apply_symm_apply, capMat_fuse U ys xU, capMat_append]

end FuseData

namespace Grouping

variable {X : R.LegExpansion} (G : Grouping X)

/-- **The genuine duals of a leg expansion pass to its fusion** (Lemmas 15.16 and 15.17): when the expansion of the
dual of every letter is the genuine dual of the expansion of the letter, so is the expansion into words of fused
letters, the nested caps of the fused words being those of their words of letters. -/
theorem genuineDual_legMapTo (hX : X.Isometric) (hne : ∀ a, G.g a ≠ [])
    (hXw : ∀ a, X.word (R.dual a) = R.revDual (X.word a))
    (hXgen : ∀ a (x' : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
      ∑ u, ∑ v, R.capMat (X.word a) u v *
          X.iso (R.dual a) (cast (congrArg (WordIdx R.letterDim) (hXw a).symm) u) x' * X.iso a v x =
        R.cap a () (x', (x, ())))
    (hword : ∀ a, (G.legMapTo hX hne).word (R.dual a) =
      ((G.fused).bendDatum G.fused_dual_dual).revDual ((G.legMapTo hX hne).word a)) :
    LegsX.GenuineDual (G.legMapTo hX hne) hword := by
  intro a x' x
  let eV : WordIdx ((G.fused).bendDatum G.fused_dual_dual).letterDim ((G.legMapTo hX hne).word a) ≃
      WordIdx R.letterDim (X.word a) :=
    (G.fuseData.idx (G.g a)).symm.trans (Equiv.cast (congrArg (WordIdx R.letterDim) (G.hg a)))
  let eU : WordIdx ((G.fused).bendDatum G.fused_dual_dual).letterDim
        (((G.fused).bendDatum G.fused_dual_dual).revDual ((G.legMapTo hX hne).word a)) ≃
      WordIdx R.letterDim (R.revDual (X.word a)) :=
    (G.fuseData.revDualIdx (G.g a)).trans
      (Equiv.cast (congrArg (fun w => WordIdx R.letterDim (R.revDual w)) (G.hg a)))
  have hv : ∀ v, (G.legMapTo hX hne).iso a v x = X.iso a (eV v) x := fun v => rfl
  have hu : ∀ u, (G.legMapTo hX hne).iso (R.dual a)
      (cast (congrArg (WordIdx ((G.fused).bendDatum G.fused_dual_dual).letterDim) (hword a).symm) u) x' =
      X.iso (R.dual a) (cast (congrArg (WordIdx R.letterDim) (hXw a).symm) (eU u)) x' := by
    intro u
    show X.iso (R.dual a) (cast (congrArg (WordIdx R.letterDim) (G.hg (R.dual a)))
      ((G.fuseData.idx (G.g (R.dual a))).symm (cast (congrArg (WordIdx G.fuseData.dim) (hword a).symm) u))) x' = _
    congr 1
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    refine HEq.trans ?_ (cast_heq _ _).symm
    refine (G.fuseData.idx_symm_heq (hword a) (cast_heq _ _)).trans ?_
    refine HEq.trans ?_ (cast_heq _ _).symm
    exact (cast_heq _ _).symm
  have hc : ∀ u v, ((G.fused).bendDatum G.fused_dual_dual).capMat ((G.legMapTo hX hne).word a) u v =
      R.capMat (X.word a) (eU u) (eV v) := by
    intro u v
    refine (capMat_bendDatum G.fused_dual_dual (G.g a) u v).trans ?_
    refine (G.fuseData.capMat_fuse (G.g a) u v).trans ?_
    refine (capMat_expandAdj X _ _ _).trans ?_
    exact capMat_heq (G.hg a) (cast_heq _ _).symm (cast_heq _ _).symm
  rw [← hXgen a x' x]
  refine Fintype.sum_equiv eU _ _ fun u => ?_
  refine Fintype.sum_equiv eV _ _ fun v => ?_
  rw [hc u v, hu u, hv v]

end Grouping

end RecordDatum

section TableCaps

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {L : ExactFieldPresentation}

/-- **The caps of the table compilations are letter caps** (for Lemma 15.23): the caps of the
letters of the datum with the
rotations and the embedded caps of the letters of the datum (`ExpansionTable.capsUse_bentReadCompiledExpr`). -/
theorem readCompilationProgram_of_planeTree_letterCaps [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (laws : R.Laws) (hS : R.Snake) (hdual : ∀ a, R.dual (R.dual a) = a) (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : Geometry.PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period)))
    (x : OddContext D period ι) :
    ∃ (w : List (Fin R.letters)) (t : Expr (R.bendDatum hdual).signature [] w)
      (c : Expr (R.bendDatum hdual).signature w []),
      (readCompilationProgram_of_planeTree ι R laws hS hdual root T TL C).expr x = Expr.comp (readAll t) c ∧
        (R.bendDatum hdual).CapsUse (R.bendDatum hdual).IsLetterCap c :=
  T.capsUse_bentReadCompiledExpr x.val.val.val.val hdual (C.program.run x)
    (fun a => RecordDatum.isLetterCap_datumCap (R := R.bendDatum hdual) (R.dual a))
    (fun b => by
      have h : ¬ (R.capSig b).val < R.coupons := by
        show ¬ R.coupons + R.letters + b.val < R.coupons
        omega
      show (R.bendDatum hdual).coupons + (R.bendDatum hdual).letters ≤ (R.bendEmb hdual (R.capSig b)).val
      rw [R.bendEmb_cupCap hdual h]
      show R.coupons + R.coupons + R.letters ≤ R.coupons + R.letters + b.val + R.coupons
      omega)

end TableCaps

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record.Legs

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)
  (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

/-- The cap systems of letter caps of the charged datum read with the one-point reference are those of the charged
datum (the same coupons, cups and caps). -/
theorem capsUse_scalar {w : List (Fin X.base.letters)}
    {c : Expr (X.scalarBase.bendDatum X.scalarBase_dual_dual).signature w []}
    (h : (X.scalarBase.bendDatum X.scalarBase_dual_dual).CapsUse
      (X.scalarBase.bendDatum X.scalarBase_dual_dual).IsLetterCap c) :
    (X.base.bendDatum X.base_dual_dual).CapsUse (X.base.bendDatum X.base_dual_dual).IsLetterCap c :=
  RecordDatum.CapsUse.rec (R := X.scalarBase.bendDatum X.scalarBase_dual_dual)
    (P := (X.scalarBase.bendDatum X.scalarBase_dual_dual).IsLetterCap)
    (motive := fun {_} c _ => (X.base.bendDatum X.base_dual_dual).CapsUse
      (X.base.bendDatum X.base_dual_dual).IsLetterCap c)
    (RecordDatum.CapsUse.done (R := X.base.bendDatum X.base_dual_dual))
    (fun k hk rest hP _ ih => RecordDatum.CapsUse.cap (R := X.base.bendDatum X.base_dual_dual) k hk rest hP ih) h

/-- **The caps of the table compilation of the charged datum are letter caps** (for Lemma 15.23). -/
theorem tableCompilation_letterCaps
    (C : Geometry.PlaneTreeProgram (oddContextBits D period X.ι) (oddGraph (D := D) (period := period)))
    (x : OddContext D period X.ι) :
    ∃ (w : List (Fin (X.base.bendDatum X.base_dual_dual).letters))
      (t : Expr (X.base.bendDatum X.base_dual_dual).signature [] w)
      (c : Expr (X.base.bendDatum X.base_dual_dual).signature w []),
      (X.tableCompilation C).expr x = Expr.comp (readAll t) c ∧
        (X.base.bendDatum X.base_dual_dual).CapsUse (X.base.bendDatum X.base_dual_dual).IsLetterCap c := by
  obtain ⟨w, t, c, he, hc⟩ := readCompilationProgram_of_planeTree_letterCaps X.ι X.scalarBase X.scalarBase_laws
    X.scalarBase_snake X.scalarBase_dual_dual X.root X.scalarTable X.scalarTable_laws C x
  exact ⟨w, t, c, he, X.capsUse_scalar hc⟩

end ResolvedChargedData

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)
  (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
