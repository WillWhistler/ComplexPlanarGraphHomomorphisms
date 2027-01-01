module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRead
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixNZ
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCapsPlanar
public import SymPlGH.Evaluation.Odd.Record.PrefixCupDensities
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpineDepth
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The prefix invariant of the record prefixes at an atom

Theorem 15.20 and Lemma 15.23 (the density after the caps of a prefix is the density of the partial overlap
of the tree state with the consumed cap blocks, on the remaining positions), Lemma 15.16
(`cap_(b^v) = cup_b^*`).

Along a natural cap system of letter caps after a tree state read on every letter, at labels `1`:
* the adjoint of the physical cap `J` of a genuine cap is the opened cap layer after the readers,
  `J^† = (1 ⊗ cup^† ⊗ 1) Θ` (`WholeLifts.oadj_capJ`); the adjoint of the cup of the dual letter is the cap of the letter
  (`oadj_capCup_heq`), and a natural letter cap at the label `1` is that cap (`termOf_letterCap_heq`); so on a state
  `T` fixed by its readers `J^† T = (1_l ⊗ κ ⊗ 1_r) T` (`WholeLifts.capJ_adj_link`) and `J^† (T T^†) J` is the
  density of the next state (`WholeLifts.capJ_adj_density_link`);
* hence the density of the prefix of depth `n + 1` of the record satisfies the prefix invariant at an atom
  (`WholeLifts.capPrefixInv_record`), by `capPrefixInv_nil` and `capPrefixInv_step` along the caps
  (`WholeLifts.capPrefixInv_chain`);
* a nonzero state of the spine at depth `n + 1` has the labels of the first `n` layers and the top label after them
  `1` (`layersOne_of_spineNZ`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (IsFlatTreeState readAll)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The labels of the first `n` layers of a chain are `1`, and so is the top label after them**: at every layer
`(1_l ⊗ X ⊗ 1_r) ; rest`, the comp label, the two tensor labels, the labels of the two identities and the label at
the root of `X`; after the `n` layers, the top label of the rest. -/
def LayersOne : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c →
    ℕ → Prop
  | _, _, .comp (.tensor (.tensor (.id _) X) (.id _)) rest, ℓ, n + 1 =>
      ℓ.1 = 1 ∧ ℓ.2.1.1 = 1 ∧ ℓ.2.1.2.1.1 = 1 ∧ ℓ.2.1.2.1.2.1 = 1 ∧ R.topLabel X ℓ.2.1.2.1.2.2 = 1 ∧
        ℓ.2.1.2.2 = 1 ∧ LayersOne rest ℓ.2.2 n
  | _, _, c, ℓ, _ => R.topLabel c ℓ = 1

/-- **The positions remaining after the first `n` caps** of a chain of layers, the letters of the current word being
at the original positions `orig` (the recursion of `capVertices`). -/
def capRemainPos : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c →
    List ℕ → ℕ → List ℕ
  | _, _, .comp (.tensor (.tensor (.id l) (u' := u₀) _) (.id _)) rest, ℓ, orig, n + 1 =>
      capRemainPos rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + u₀.length)) n
  | _, _, _, _, orig, _ => orig

/-- The top label of a cap system whose first layers carry the labels `1` is `1`. -/
theorem topLabel_of_layersOne {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (h : R.LayersOne c ℓ n) : R.topLabel c ℓ = 1 := by
  cases hc with
  | done => cases n <;> exact h
  | cap k hk rest _ =>
    cases n with
    | zero => exact h
    | succ n => exact h.1

variable {laws : R.Laws}

/-! ### The cap of a letter and the cup of its dual -/

/-- The middle operation respects transport along equalities of words. -/
theorem heq_midOp {l l' u u' v v' r r' : List (Fin R.letters)} (hl : l = l') (hu : u = u') (hv : v = v')
    (hr : r = r') {f : R.OMap u v} {f' : R.OMap u' v'} (h : HEq f f') :
    HEq (midOp laws l f r) (midOp laws l' f' r') := by
  subst hl hu hv hr
  cases h
  rfl

/-- Heterogeneously equal maps have equal casts to a common pair of words. -/
theorem ocast_eq_ocast_of_heq {u v u' v' u₂ v₂ : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (hu' : u' = u₂) (hv' : v' = v₂) {f : R.OMap u v} {g : R.OMap u' v'} (h : HEq f g) :
    ocast R hu hv f = ocast R hu' hv' g :=
  eq_of_heq ((heq_ocast hu hv f).trans (h.trans (heq_ocast hu' hv' g).symm))

/-- Left extension of a conjugation respects transport along equalities of words. -/
theorem heq_leftExtend_conjugate {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K}
    {M' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K} (h : HEq M M') :
    HEq (leftExtend (R.regAlgebra laws) (conjugate (wordPassage (R.refPassage laws) u)
        (wordPassage (R.refPassage laws) v) M))
      (leftExtend (R.regAlgebra laws) (conjugate (wordPassage (R.refPassage laws) u')
        (wordPassage (R.refPassage laws) v') M')) := by
  subst hu hv
  cases h
  rfl

/-- **The adjoint of the cup of a letter is the cap of its dual** (Lemma 15.16: `cap_(b^v) = cup_b^*`), through the
pivotal relation of the bends. -/
theorem oadj_ocup_heq_ocap (hp : R.PivotalBends') (y x : Fin R.letters) (hyx : x = R.dual y) :
    HEq (oadj laws (ocup laws y)) (ocap laws x) := by
  subst hyx
  have e : oadj laws (ocup laws y) = leftExtend (R.regAlgebra laws)
      (conjugate (wordPassage (R.refPassage laws) [y, R.dual y]) (wordPassage (R.refPassage laws) [])
        (R.adj (R.cup y))) := by
    rw [oadj, ocup, ocomplete, completion_eq_leftExtend, atUnit_leftExtend, adj_conjugate laws]
  rw [e, ocap, ocomplete, completion_eq_leftExtend]
  exact heq_leftExtend_conjugate (by rw [hp.1 y]) rfl (hp.2 y).symm

/-- **The adjoint of the genuine cup of a cap on two pieces is the cap of the second letter**, through the pivotal
relation of the bends. -/
theorem oadj_capCup_heq {p : ℕ} {base : Fin p → Fin R.letters} (hp : R.PivotalBends') (b a : Fin p)
    (hba : base a = R.dual (base b)) : HEq (oadj laws (capCup laws b a hba)) (ocap laws (base a)) := by
  unfold capCup
  rw [← ocast_oadj]
  exact (heq_ocast _ _ _).trans (oadj_ocup_heq_ocap hp (base b) (base a) hba)

/-- **A natural letter cap at the label `1` is the cap of its letter** (Lemma 15.23: the cap coupons carry the
completion of the cap at the label `1`). -/
theorem termOf_letterCap_heq (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) {v : List (Fin R.letters)}
    (hv : R.signature.output k = v)
    (hnat : ∀ lab, R.termX laws (hv ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) lab ≠ 0 →
      R.topLabel (hv ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) lab = 1)
    (g : Expr.Labels R.Perms R.readerCount (hv ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v))
    (hg : R.topLabel (hv ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) g = 1) :
    HEq (Record.termOf R laws (hv ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) g)
      (ocap laws (R.capLetterOf k hk)) := by
  subst hv
  have h1 := not_lt_coupons_of_isLetterCap hk
  have h2 := not_lt_cups_of_isLetterCap hk
  have key : ∀ g' : R.Perms, g' = 1 →
      HEq (Record.termOf R laws (Expr.coupon k) g') (ocap laws (R.capLetterOf k hk)) := by
    rintro g' rfl
    have hX : R.termX laws (Expr.coupon k) (1 : R.Perms) =
        conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
          (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k) := by
      have hs := sum_twistPart laws (conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
        (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k))
      rw [Finset.sum_eq_single (1 : R.Perms) (fun g'' _ hg'' => by
        by_contra hne
        exact hg'' (hnat g'' hne)) (fun h => absurd (Finset.mem_univ _) h)] at hs
      exact hs
    have hT : Record.termOf R laws (Expr.coupon k) (1 : R.Perms) = leftExtend (R.regAlgebra laws)
        (conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
          (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k)) := by
      rw [← hX]
      exact R.eq_leftExtend_atUnit laws (R.term_leftLinear laws _ _)
    rw [hT, ocap, ocomplete, completion_eq_leftExtend]
    exact heq_leftExtend_conjugate (signature_cap_input k h1 h2) (signature_cap_output k h1 h2)
      (R.signatureMat_heq_cap k h1 h2)
  exact key g hg

/-- **The term of a composite**: the term of a composite whose label is the product of the top labels is the
opened composite of the terms. -/
theorem termOf_comp_of_top {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (h : R.topLabel g ℓ.2.2 * R.topLabel f ℓ.2.1 = ℓ.1) :
    Record.termOf R laws (Expr.comp f g) ℓ =
      ocomp laws (Record.termOf R laws g ℓ.2.2) (Record.termOf R laws f ℓ.2.1) := by
  have hL : R.LeftLinear (Record.termOf R laws (Expr.comp f g) ℓ) := R.term_leftLinear laws _ _
  have hR : R.LeftLinear (ocomp laws (Record.termOf R laws g ℓ.2.2) (Record.termOf R laws f ℓ.2.1)) :=
    R.leftLinear_compNode laws (R.term_leftLinear laws _ _) _
  rw [R.eq_leftExtend_atUnit laws hL, R.eq_leftExtend_atUnit laws hR]
  congr 1
  change R.termX laws (Expr.comp f g) ℓ = _
  rw [R.atUnit_term_comp laws, ite_eq_left h, ocomp, atUnit_compNode]
  rfl

/-! ### Cuts of states twisted by `1` -/

/-- **The cut of a state twisted by `1` is the state cut on the unit**: `z A = A L_z`. -/
theorem atUnit_ocut_twisted {w : List (Fin R.letters)} {A : R.OMap [] w}
    (hA : R.Twisted laws 1 (atUnit (R.regAlgebra laws) A)) (z : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (ocut R z A) = atUnit (R.regAlgebra laws) A * R.cutMat z := by
  rw [atUnit_ocut, twisted_one_mul_cutMat laws hA z]

/-- **A cut below `z` sees the density of a state twisted by `1` and cut by `z` as the density of the state**:
`e ((z A)(z A)^*) = e (A A^*)` for a self-adjoint central idempotent `z` with `e z = e`. -/
theorem ocut_density_ocut_twisted {w : List (Fin R.letters)} {A : R.OMap [] w} (hAl : R.LeftLinear A)
    (hA : R.Twisted laws 1 (atUnit (R.regAlgebra laws) A)) {e z : R.Reg → L.K} (heC : R.IsCentral e)
    (hzC : R.IsCentral z) (hzs : R.star z = z) (hzz : R.prod z z = z) (hez : R.prod e z = e) :
    ocut R e (ocomp laws (ocut R z A) (oadj laws (ocut R z A))) = ocut R e (ocomp laws A (oadj laws A)) := by
  have hzl : R.LeftLinear (ocut R z A) := leftLinear_ocut_central laws hzC hAl
  have h1 : R.LeftLinear (ocut R e (ocomp laws (ocut R z A) (oadj laws (ocut R z A)))) :=
    leftLinear_ocut_central laws heC (R.leftLinear_compNode laws hzl _)
  have h2 : R.LeftLinear (ocut R e (ocomp laws A (oadj laws A))) :=
    leftLinear_ocut_central laws heC (R.leftLinear_compNode laws hAl _)
  rw [R.eq_leftExtend_atUnit laws h1, R.eq_leftExtend_atUnit laws h2]
  congr 1
  have hE : (R.leftMul e ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
      atUnit (R.regAlgebra laws) A = atUnit (R.regAlgebra laws) A * R.cutMat e :=
    (twisted_one_mul_cutMat laws hA e).symm
  have hCC : R.cutMat z * R.cutMat z = R.cutMat z := by rw [cutMat_mul laws, hzz]
  have hEC : R.cutMat e * R.cutMat z = R.cutMat e := by rw [cutMat_mul laws, hez]
  rw [atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_ocomp, atUnit_oadj, atUnit_oadj, atUnit_ocut_twisted hA z,
    R.adj_mul, adj_cutMat laws hzs]
  calc (R.leftMul e ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
        (atUnit (R.regAlgebra laws) A * R.cutMat z * (R.cutMat z * R.adj (atUnit (R.regAlgebra laws) A)))
      = (atUnit (R.regAlgebra laws) A * R.cutMat e) * ((R.cutMat z * R.cutMat z) *
          R.adj (atUnit (R.regAlgebra laws) A)) := by
        rw [← hE]; simp only [Matrix.mul_assoc]
    _ = atUnit (R.regAlgebra laws) A * R.cutMat e * R.adj (atUnit (R.regAlgebra laws) A) := by
        rw [hCC, Matrix.mul_assoc, ← Matrix.mul_assoc (R.cutMat e), hEC, ← Matrix.mul_assoc]
    _ = _ := by rw [← hE, Matrix.mul_assoc]

namespace WholeLifts

/-! ### The adjoint of the physical cap on a state fixed by its readers -/

section Link

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (hp : R.PivotalBends')

include hrb hra in
/-- **The adjoint of the physical cap is the opened adjoint of the cup after the readers**: `J^† = (1 ⊗ cup^† ⊗ 1) Θ`
on the word with the cap. -/
theorem oadj_capJ (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) :
    oadj laws (capJ laws rd b a hba Lw Rw) =
      ocomp laws (ocast R (by simp) (by simp)
          (midOp laws (Lw.map base) (oadj laws (capCup laws b a hba)) (Rw.map base)))
        (readerWord laws rd (Lw ++ [b, a] ++ Rw)) := by
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hΘM := obimod_readerWord_of laws hrb [b, a]
  have hκ := obimod_oadj laws (obimod_capCup (laws := laws) b a hba)
  have hσ := obimod_capState hrb b a hba
  have hR : readerWord laws rd (Lw ++ [b, a] ++ Rw) = ocast R (by simp) (by simp)
      (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd [b, a])) (readerWord laws rd Rw)) :=
    eq_of_heq (((readerWord_append (laws := laws) rd (Lw ++ [b, a]) Rw).trans
      (heq_otensor (by simp) (by simp) rfl rfl (readerWord_append (laws := laws) rd Lw [b, a]) HEq.rfl)).trans
      (heq_ocast _ _ _).symm)
  unfold capJ
  rw [← ocast_oadj, oadj_otensor laws _ _ (obimod_otensor hΘL hσ).2.2 hΘR.2.1,
    oadj_otensor laws _ _ hΘL.2.2 hσ.2.1, oadj_readerWord_of hrb hra, oadj_readerWord_of hrb hra, capState,
    oadj_ocomp, oadj_readerWord_of hrb hra, hR, ← ocast_ocomp, midOp,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL hΘM) (obimod_oid laws _),
    otensor_ocomp_obimod laws _ _ _ _ hΘL hκ, ocomp_oid_left laws _ hΘL.1, ocomp_oid_left laws _ hΘR.1]

include hrb hra hp in
/-- **The adjoint of the physical cap on a state fixed by its readers is the opened cap layer of the letter**:
`J^† T = (1_l ⊗ κ ⊗ 1_r) T`, `κ` the cap of the letter of the cap. -/
theorem capJ_adj_link (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p))
    {l r u₀ : List (Fin R.letters)} (κ : R.OMap u₀ []) (hκ : HEq κ (ocap laws (base a)))
    (hl : Lw.map base = l) (hr : Rw.map base = r) (hm : [b, a].map base = u₀)
    (hu : (Lw ++ [b, a] ++ Rw).map base = l ++ u₀ ++ r) (hv : (Lw ++ Rw).map base = l ++ [] ++ r)
    (T : R.OMap [] (l ++ u₀ ++ r))
    (hT : ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) (ocast R rfl hu.symm T) = ocast R rfl hu.symm T) :
    ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) (ocast R rfl hu.symm T) =
      ocast R rfl hv.symm (ocomp laws (midOp laws l κ r) T) := by
  rw [oadj_capJ hrb hra, ← ocomp_assoc, hT, ocast_ocomp laws rfl hu.symm hv.symm]
  congr 1
  exact ocast_eq_ocast_of_heq _ _ _ _ (heq_midOp hl hm rfl hr ((oadj_capCup_heq hp b a hba).trans hκ.symm))

include hrb hra hp in
/-- **The contracted density is the density of the next state**: `J^† (T T^†) J = T' T'^†` for
`T' = (1_l ⊗ κ ⊗ 1_r) T`. -/
theorem capJ_adj_density_link (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p))
    {l r u₀ : List (Fin R.letters)} (κ : R.OMap u₀ []) (hκ : HEq κ (ocap laws (base a)))
    (hl : Lw.map base = l) (hr : Rw.map base = r) (hm : [b, a].map base = u₀)
    (hu : (Lw ++ [b, a] ++ Rw).map base = l ++ u₀ ++ r) (hv : (Lw ++ Rw).map base = l ++ [] ++ r)
    (T : R.OMap [] (l ++ u₀ ++ r))
    (hT : ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) (ocast R rfl hu.symm T) = ocast R rfl hu.symm T) :
    ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw))
        (ocomp laws (ocast R hu.symm hu.symm (ocomp laws T (oadj laws T))) (capJ laws rd b a hba Lw Rw)) =
      ocast R hv.symm hv.symm (ocomp laws (ocomp laws (midOp laws l κ r) T)
        (oadj laws (ocomp laws (midOp laws l κ r) T))) := by
  have hJ : R.LeftLinear (capJ laws rd b a hba Lw Rw) :=
    (obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_readerWord_of laws hrb Lw)
      (obimod_capState hrb b a hba)) (obimod_readerWord_of laws hrb Rw))).1
  rw [← ocast_ocomp_oadj rfl hu.symm T, ← ocast_ocomp_oadj rfl hv.symm,
    ← capJ_adj_link hrb hra hp b a hba Lw Rw κ hκ hl hr hm hu hv T hT, oadj_ocomp, oadj_oadj laws _ hJ]
  simp only [ocomp_assoc]

include hrb hri hra hp in
/-- **The readers of the surviving word fix the next state.** -/
theorem readerWord_capJ_adj_link (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p))
    {l r u₀ : List (Fin R.letters)} (κ : R.OMap u₀ []) (hκ : HEq κ (ocap laws (base a)))
    (hl : Lw.map base = l) (hr : Rw.map base = r) (hm : [b, a].map base = u₀)
    (hu : (Lw ++ [b, a] ++ Rw).map base = l ++ u₀ ++ r) (hv : (Lw ++ Rw).map base = l ++ [] ++ r)
    (T : R.OMap [] (l ++ u₀ ++ r))
    (hT : ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) (ocast R rfl hu.symm T) = ocast R rfl hu.symm T) :
    ocomp laws (readerWord laws rd (Lw ++ Rw)) (ocast R rfl hv.symm (ocomp laws (midOp laws l κ r) T)) =
      ocast R rfl hv.symm (ocomp laws (midOp laws l κ r) T) := by
  rw [← capJ_adj_link hrb hra hp b a hba Lw Rw κ hκ hl hr hm hu hv T hT, ocomp_assoc,
    readerWord_capJ_adj hrb hri hra b a hba Lw Rw]

include hrb hra hp in
/-- **The record link at a letter-cap layer** (Section 15): on a state fixed by its readers, the adjoint of the
physical cap of a genuine cap is the opened layer of the natural letter cap at a label whose top is `1`. -/
theorem capJ_adj_link_letterCap (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p))
    {l r : List (Fin R.letters)} (k : Fin R.signature.coupons) (hPk : R.IsLetterCap k)
    (hk : R.signature.output k = [])
    (hXn : ∀ lab, R.termX laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) lab ≠ 0 →
      R.topLabel (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) lab = 1)
    (g : Expr.Labels R.Perms R.readerCount (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []))
    (hg : R.topLabel (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) g = 1)
    (hl : Lw.map base = l) (hr : Rw.map base = r) (hm : [b, a].map base = R.signature.input k)
    (hu : (Lw ++ [b, a] ++ Rw).map base = l ++ R.signature.input k ++ r) (hv : (Lw ++ Rw).map base = l ++ [] ++ r)
    (T : R.OMap [] (l ++ R.signature.input k ++ r))
    (hT : ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) (ocast R rfl hu.symm T) = ocast R rfl hu.symm T) :
    ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) (ocast R rfl hu.symm T) =
      ocast R rfl hv.symm (ocomp laws (midOp laws l (Record.termOf R laws
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) g) r) T) := by
  have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
    signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
  have hxa : base a = R.capLetterOf k hPk := by
    have h' := congrArg (fun z : List (Fin R.letters) => z[1]?) (hm.trans hin)
    simpa using h'
  refine capJ_adj_link hrb hra hp b a hba Lw Rw _ ?_ hl hr hm hu hv T hT
  rw [hxa]
  exact termOf_letterCap_heq k hPk hk hXn g hg

end Link

/-! ### The prefix invariant along the caps -/

section Chain

variable {W : R.WholeLifts laws} {V : VerShared R laws} {rd : R.PieceReaders V.base}

/-- **The prefix invariant sees a density only through its cut at the atom.** -/
theorem CapPrefixInv.of_ocut_eq {Ch : W.LocalCharts rd} {e : W.Atom}
    {op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} {U₀ : List (Fin V.pieces)}
    {ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ} {U : List (Fin V.pieces)}
    {D D' : R.OMap (U.map V.base) (U.map V.base)} {bl : List (Fin V.blockCount × List ℕ)} {orig : List ℕ}
    (h : CapPrefixInv Ch e op U₀ ψ U D bl orig) (hD : ocut R e.1 D = ocut R e.1 D') :
    CapPrefixInv Ch e op U₀ ψ U D' bl orig := by
  obtain ⟨h1, h2, x, c, hx, hc, hDx, hr⟩ := h
  exact ⟨h1, h2, x, c, hx, hc, hD.symm.trans hDx, hr⟩

/-- **The data of one genuine cap at an atom** (for Lemma 15.23): the pieces `[b, a]` of the cap after the pieces
`Lw` and before `Rw`, the atom `k` reached after `Lw` to which the cap returns, the words with and without the cap live
from `e`, the positive Gram `a₀` of the cap state at `k`, and the block `b'` whose density is the reading at `e` of the
transport along `Lw` of the normalized density of the cap. -/
def CapStepAt (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ)
    (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces) (b' : Fin V.blockCount) : Prop :=
  ∃ (hba : V.base a = R.dual (V.base b)) (k f f' : W.Atom) (a₀ : L.K),
    W.trm rd e Lw = some k ∧ W.trm rd k [b, a] = some k ∧
    W.trm rd e (Lw ++ [b, a] ++ Rw) = some f ∧ W.trm rd e (Lw ++ Rw) = some f' ∧
    (∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r) ∧
    ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []) ∧
    op [b, a] (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) =
      Matrix.vecMulVec (fun s : WordIdx V.spin [b, a] => V.blockCoeff b' (wordIdxNats s))
        (Star.star fun s : WordIdx V.spin [b, a] => V.blockCoeff b' (wordIdxNats s))

/-- **The data of the first `n` caps of a chain of layers at an atom**, the current word of pieces being `U`: at
every layer `(1_l ⊗ X ⊗ 1_r) ; rest`, `U` is `Lw ++ [b, a] ++ Rw` with `|Lw| = |l|`, the cap on `[b, a]` has its data
at `e` with the block `blk 0`, and the rest has its data on `Lw ++ Rw` with the blocks numbered from `blk 1`. -/
def CapChainAt (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    (ℕ → Fin V.blockCount) → ∀ {u v : List (Fin R.letters)} (_c : Expr R.signature u v),
      Expr.Labels R.Perms R.readerCount _c → List (Fin V.pieces) → ℕ → Prop
  | blk, _, _, .comp (.tensor (.tensor (.id l) _) (.id _)) rest, ℓ, U, n + 1 =>
      ∃ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces), U = Lw ++ [b, a] ++ Rw ∧ Lw.length = l.length ∧
        CapStepAt Ch e op Lw Rw b a (blk 0) ∧ CapChainAt Ch e op (fun i => blk (i + 1)) rest ℓ.2.2 (Lw ++ Rw) n
  | _, _, _, _, _, _, _ => True

variable (hW : W.Laws) {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends) (hp : R.PivotalBends')
  (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hT : TransportFacts Ch) (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf in
/-- **The prefix invariant along the first `n` caps of a cap system of letter caps** (for Lemma 15.23): a
left-linear state `T` on the current word `U`, fixed by its readers, whose density satisfies the prefix invariant at
`e`, followed by the prefix of depth `n` of a natural cap system of letter caps at labels `1` with the data of its
caps at `e`, has a density satisfying the prefix invariant, the blocks of the caps consumed at their positions. -/
theorem capPrefixInv_chain {e : W.Atom} (hez : R.prod e.1 z = e.1)
    {op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hop : PrefixReading Ch e op)
    (U₀ : List (Fin V.pieces)) (ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c → R.CapsNatural laws c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ), R.LayersOne c ℓ n →
      ∀ (blk : ℕ → Fin V.blockCount) (U : List (Fin V.pieces)) (hU : U.map V.base = u) (T : R.OMap [] u),
        R.LeftLinear T → ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm T) = ocast R rfl hU.symm T →
      ∀ (bl : List (Fin V.blockCount × List ℕ)) (orig : List ℕ),
        CapPrefixInv Ch e op U₀ ψ U (ocast R hU.symm hU.symm (ocomp laws T (oadj laws T))) bl orig →
        CapChainAt Ch e op blk c ℓ U n →
        ∃ (U' : List (Fin V.pieces)) (hU' : U'.map V.base = (R.spinePrefix c n).1),
          CapPrefixInv Ch e op U₀ ψ U'
            (ocast R hU'.symm hU'.symm
              (ocomp laws (ocomp laws (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ n)) T)
                (oadj laws (ocomp laws (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ n)) T))))
            (bl ++ ((capVertices c ℓ orig).take n).mapIdx fun i x => (blk i, x.positions))
            (R.capRemainPos c ℓ orig n) := by
  intro u c hcap
  induction hcap with
  | done =>
    intro _ ℓ n hones blk U hU T hTl _ bl orig hinv _
    have hg : (ℓ : R.Perms) = 1 := by cases n <;> exact hones
    have h3 : ocomp laws (Record.termOf R laws (Expr.id [] : Expr R.signature [] []) ℓ) T = T := by
      rw [VerificationData.termOf_id_word, ite_eq_left hg.symm, ocomp_oid_left laws T hTl]
    have hcv : capVertices (Expr.id [] : Expr R.signature [] []) ℓ orig = [] := rfl
    cases n with
    | zero =>
      refine ⟨U, hU, ?_⟩
      show CapPrefixInv Ch e op U₀ ψ U
        (ocast R hU.symm hU.symm (ocomp laws (ocomp laws (Record.termOf R laws (Expr.id []) ℓ) T)
          (oadj laws (ocomp laws (Record.termOf R laws (Expr.id []) ℓ) T))))
        (bl ++ ((capVertices (Expr.id [] : Expr R.signature [] []) ℓ orig).take 0).mapIdx
          fun i x => (blk i, x.positions)) orig
      rw [h3, hcv, List.take_nil, List.mapIdx_nil, List.append_nil]
      exact hinv
    | succ n =>
      refine ⟨U, hU, ?_⟩
      show CapPrefixInv Ch e op U₀ ψ U
        (ocast R hU.symm hU.symm (ocomp laws (ocomp laws (Record.termOf R laws (Expr.id []) ℓ) T)
          (oadj laws (ocomp laws (Record.termOf R laws (Expr.id []) ℓ) T))))
        (bl ++ ((capVertices (Expr.id [] : Expr R.signature [] []) ℓ orig).take (n + 1)).mapIdx
          fun i x => (blk i, x.positions)) orig
      rw [h3, hcv, List.take_nil, List.mapIdx_nil, List.append_nil]
      exact hinv
  | @cap l r k hk rest hPk hrestU ih =>
    intro hnat ℓ n hones blk U hU T hTl hTfix bl orig hinv hchain
    cases n with
    | zero =>
      have hg : ℓ.1 = 1 := hones
      refine ⟨U, hU, ?_⟩
      have h3 : ocomp laws (Record.termOf R laws (Expr.id (l ++ R.signature.input k ++ r)) ℓ.1) T = T := by
        rw [VerificationData.termOf_id_word, ite_eq_left hg.symm, ocomp_oid_left laws T hTl]
      show CapPrefixInv Ch e op U₀ ψ U
        (ocast R hU.symm hU.symm
          (ocomp laws (ocomp laws (Record.termOf R laws (Expr.id (l ++ R.signature.input k ++ r)) ℓ.1) T)
            (oadj laws (ocomp laws (Record.termOf R laws (Expr.id (l ++ R.signature.input k ++ r)) ℓ.1) T))))
        (bl ++ ((capVertices _ ℓ orig).take 0).mapIdx fun i x => (blk i, x.positions)) orig
      rw [h3, List.take_zero, List.mapIdx_nil, List.append_nil]
      exact hinv
    | succ m =>
      obtain ⟨h0, h1, h2, h3, h4, h5, hones'⟩ := hones
      obtain ⟨Lw, Rw, b, a, rfl, hlen, ⟨hba, k', f, f', a₀, hek, hret, hlive, hlive', ha₀, hgram, hprint⟩,
        hchain'⟩ := hchain
      obtain ⟨⟨-, hXn⟩, hnat'⟩ := hnat
      have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
        signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
      have hlen2 : (R.signature.input k).length = 2 := by rw [hin]; rfl
      have hU' : Lw.map V.base ++ ([b, a].map V.base ++ Rw.map V.base) = l ++ (R.signature.input k ++ r) := by
        simpa only [List.map_append, List.append_assoc] using hU
      obtain ⟨hl, hU''⟩ := List.append_inj hU' (by rw [List.length_map, hlen])
      obtain ⟨hm, hr⟩ := List.append_inj hU'' (by rw [hlen2]; rfl)
      have hxa : V.base a = R.capLetterOf k hPk := by
        have h' := congrArg (fun z : List (Fin R.letters) => z[1]?) (hm.trans hin)
        simpa using h'
      have hv : (Lw ++ Rw).map V.base = l ++ [] ++ r := by rw [List.map_append, hl, hr, List.append_nil]
      have hκ : HEq (Record.termOf R laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])
          ℓ.2.1.2.1.2.2) (ocap laws (V.base a)) := by
        rw [hxa]
        exact termOf_letterCap_heq k hPk hk hXn _ h4
      have hinv1 := capPrefixInv_step hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf hez hop b a hba k' f f' Lw Rw
        hek hret hlive hlive' a₀ ha₀ hgram (blk 0) hprint hinv
      rw [capJ_adj_density_link hrb hra hp b a hba Lw Rw _ hκ hl hr hm hU hv T hTfix] at hinv1
      have hT1l : R.LeftLinear (ocomp laws (midOp laws l (Record.termOf R laws
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2) r) T) :=
        R.leftLinear_compNode laws (leftLinear_otensor laws _ _) T
      have hT1fix := readerWord_capJ_adj_link hrb hri hra hp b a hba Lw Rw _ hκ hl hr hm hU hv T hTfix
      obtain ⟨U', hU', hres⟩ := ih hnat' ℓ.2.2 m hones' (fun i => blk (i + 1)) (Lw ++ Rw) hv _ hT1l hT1fix _ _
        hinv1 hchain'
      refine ⟨U', hU', ?_⟩
      have hdens : ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) (m + 1)).2
          (R.spinePrefixLabels (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ (m + 1))) T =
          ocomp laws (Record.termOf R laws (R.spinePrefix rest m).2 (R.spinePrefixLabels rest ℓ.2.2 m))
            (ocomp laws (midOp laws l (Record.termOf R laws
              (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2) r) T) := by
        rw [ocomp_assoc]
        exact congrArg (fun F => ocomp laws F T)
          (R.termOf_capPrefix_succ laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) rest m ℓ
            h0 h1 h2 h3 h4 h5 (topLabel_of_layersOne hrestU.is_cap_system ℓ.2.2 m hones'))
      obtain ⟨labels, hcv⟩ := capVertices_cap k hk rest ℓ orig
      have hblocks : bl ++ ((capVertices (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ orig).take
              (m + 1)).mapIdx (fun i x => (blk i, x.positions)) =
          (bl ++ [(blk 0, (orig.drop Lw.length).take 2)]) ++
            ((capVertices rest ℓ.2.2 (orig.take Lw.length ++ orig.drop (Lw.length + 2))).take m).mapIdx
              (fun i x => (blk (i + 1), x.positions)) := by
        rw [hcv, List.take_succ_cons, List.mapIdx_cons, hlen, hlen2, List.append_assoc bl, List.singleton_append]
      have horig : R.capRemainPos (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ orig (m + 1) =
          R.capRemainPos rest ℓ.2.2 (orig.take Lw.length ++ orig.drop (Lw.length + 2)) m := by
        show R.capRemainPos rest ℓ.2.2
          (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)) m = _
        rw [hlen, hlen2]
      rw [hdens, hblocks, horig]
      exact hres

include hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf in
/-- **The prefix invariant of the record prefixes at an atom** (for Lemma 15.23): after a flat tree state read on every
letter, at labels with the root `1`, the top of the tree state `1` and the labels of the first `n` layers and the top
label after them `1`, along a natural cap system of letter caps, the density of the prefix of depth `n + 1` of the
record satisfies the prefix invariant at the atom `e`: the tree blocks `tree` are read at `e` from the density of the
tree state (`hD₀`, `hread₀`: the product of the marginals of Theorem 15.20), and every cap has its data at `e` with the
block `blk i` (`hchain`: the stored block of its normalized density); the consumed blocks are the blocks `blk i` at
the positions of the caps, the remaining positions those after the first `n` caps. -/
theorem capPrefixInv_record {e : W.Atom} (hzC : R.IsCentral z) (hzs : R.star z = z)
    (hzz : R.prod z z = z) (hez : R.prod e.1 z = e.1)
    {op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hop : PrefixReading Ch e op)
    {w : List (Fin R.letters)} {t₀ : Expr R.signature [] w} {c : Expr R.signature w []}
    (hcap : R.CapsUse R.IsLetterCap c) (hnat : R.CapsNatural laws c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t₀) c)) (htop : R.topLabel _ ℓ = 1)
    (htm : R.topLabel (readAll t₀) ℓ.2.1 = 1) (n : ℕ) (hones : R.LayersOne c ℓ.2.2 n)
    (tree : List (Fin V.blockCount × List ℕ))
    (U₀ : List (Fin V.pieces)) (hU₀ : U₀.map V.base = w)
    (x₀ : R.OMap [] (W.wword (U₀.map Ch.ty)))
    (c₀ : L.K) (hx₀ : W.NeutralAt e (U := []) x₀) (hc₀ : ∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r)
    (hD₀ : ocut R e.1 (ocast R hU₀.symm hU₀.symm (ocomp laws (Record.termOf R laws (readAll t₀) ℓ.2.1)
        (oadj laws (Record.termOf R laws (readAll t₀) ℓ.2.1)))) =
      c₀ • ocut R e.1 (W.act Ch U₀ x₀))
    (hread₀ : op U₀ x₀ =
      Matrix.vecMulVec
        (V.blockVec U₀
          (productValueC V.blockCoeff tree) [] (List.range w.length)
          U₀)
        (Star.star (V.blockVec U₀
          (productValueC V.blockCoeff tree) [] (List.range w.length)
          U₀)))
    (blk : ℕ → Fin V.blockCount)
    (hchain : CapChainAt Ch e op blk c ℓ.2.2 U₀ n)
    (hfix₀ : ocomp laws (readerWord laws rd U₀)
        (ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))) =
      ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))) :
    ∃ (U : List (Fin V.pieces))
      (hU : U.map V.base = (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).1),
      CapPrefixInv Ch e op U₀
        (productValueC V.blockCoeff tree) U
        (ocast R hU.symm hU.symm
          (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
              (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1)))
            (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
              (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1))))))
        (((capVertices c ℓ.2.2 (List.range w.length)).take n).mapIdx fun i x => (blk i, x.positions))
        (R.capRemainPos c ℓ.2.2 (List.range w.length) n) := by
  have hlen0 : U₀.length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have hT₀l : R.LeftLinear (Record.termOf R laws (readAll t₀) ℓ.2.1) := R.term_leftLinear laws _ _
  have hT₀t : R.Twisted laws 1 (atUnit (R.regAlgebra laws) (Record.termOf R laws (readAll t₀) ℓ.2.1)) := by
    have h := R.twisted_termX laws (readAll t₀) ℓ.2.1
    rw [htm] at h
    exact h
  have hD₀' : ocut R e.1 (ocast R hU₀.symm hU₀.symm
      (ocomp laws (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))
        (oadj laws (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))))) =
      c₀ • ocut R e.1 (W.act Ch U₀ x₀) := by
    rw [ocut_ocast, ocut_density_ocut_twisted (e := e.1) hT₀l hT₀t e.2.1.1 hzC hzs hzz hez, ← ocut_ocast]
    exact hD₀
  have hinv₀ := capPrefixInv_nil Ch e op U₀
    (productValueC V.blockCoeff tree) (ocast R hU₀.symm hU₀.symm
      (ocomp laws (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))
        (oadj laws (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1)))))
    c₀ hx₀ hc₀ hD₀' (by rw [hlen0]; exact hread₀)
  rw [hlen0] at hinv₀
  obtain ⟨U', hU', hres⟩ := capPrefixInv_chain hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf hez hop _ _ hcap
    hnat ℓ.2.2 n hones blk _ hU₀ (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))
    (leftLinear_ocut_central laws hzC hT₀l) hfix₀ [] (List.range w.length) hinv₀ hchain
  refine ⟨U', hU', ?_⟩
  have hdens : Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
      (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1)) =
      ocomp laws (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ.2.2 n))
        (Record.termOf R laws (readAll t₀) ℓ.2.1) :=
    termOf_comp_of_top (readAll t₀) (R.spinePrefix c n).2 (ℓ.1, ℓ.2.1, R.spinePrefixLabels c ℓ.2.2 n) (by
      change R.topLabel (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ.2.2 n) * R.topLabel (readAll t₀) ℓ.2.1 = ℓ.1
      rw [R.topLabel_spinePrefix, topLabel_of_layersOne hcap.is_cap_system ℓ.2.2 n hones, htm, one_mul]
      exact htop.symm)
  rw [List.nil_append] at hres
  have hYl : R.LeftLinear (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ.2.2 n)) :=
    R.term_leftLinear laws _ _
  have hYAt : R.Twisted laws 1 (atUnit (R.regAlgebra laws) (ocomp laws
      (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ.2.2 n))
      (Record.termOf R laws (readAll t₀) ℓ.2.1))) := by
    rw [← hdens]
    exact twisted_one_spinePrefix laws (Expr.comp (readAll t₀) c) ℓ (n + 1) htop
  have hYt : R.Twisted laws 1 (atUnit (R.regAlgebra laws)
      (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ.2.2 n))) := by
    have h := R.twisted_termX laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ.2.2 n)
    rw [R.topLabel_spinePrefix, topLabel_of_layersOne hcap.is_cap_system ℓ.2.2 n hones] at h
    exact h
  rw [hdens]
  refine hres.of_ocut_eq ?_
  rw [ocomp_ocut_twisted laws hzC _ _ hYl hYt (by rw [laws.slotAction_one, Matrix.one_mulVec]), ocut_ocast, ocut_ocast,
    ocut_density_ocut_twisted (e := e.1) (A := ocomp laws (Record.termOf R laws (R.spinePrefix c n).2
      (R.spinePrefixLabels c ℓ.2.2 n)) (Record.termOf R laws (readAll t₀) ℓ.2.1)) (R.leftLinear_compNode laws hYl _)
      hYAt e.2.1.1 hzC hzs hzz hez]
  rfl

end Chain

end WholeLifts

/-! ### The labels of a nonzero spine -/

/-- **A natural cap layer passing a state, the top label of the rest being `1`, has the labels of its node `1`.** -/
theorem layerLabels_of_spineNext {l r u : List (Fin R.letters)} (X : Expr R.signature u [])
    (hnat : ∀ lab, R.termX laws X lab ≠ 0 → R.topLabel X lab = 1)
    {w : List (Fin R.letters)} (rest : Expr R.signature (l ++ [] ++ r) w)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (y : R.Reg × WordIdx R.letterDim (l ++ u ++ r) → L.K) (h : R.spineNext laws _ rest ℓ y ≠ 0)
    (htop : R.topLabel rest ℓ.2.2 = 1) :
    ℓ.1 = 1 ∧ ℓ.2.1.1 = 1 ∧ ℓ.2.1.2.1.1 = 1 ∧ ℓ.2.1.2.1.2.1 = 1 ∧ R.topLabel X ℓ.2.1.2.1.2.2 = 1 ∧
      ℓ.2.1.2.2 = 1 := by
  unfold spineNext LayerCond at h
  split_ifs at h with hc
  · rw [R.termX_capLayer laws X ℓ.2.1] at h
    split_ifs at h with hL
    · obtain ⟨h1, h2, h3, h4⟩ := hL
      have hXne : R.termX laws X ℓ.2.1.2.1.2.2 ≠ 0 := by
        intro h0
        rw [h0, R.growOp_zero laws, Matrix.zero_mulVec] at h
        exact h rfl
      have e4 := hnat _ hXne
      have e2 : ℓ.2.1.2.1.1 = 1 := by rw [← h2, ← h3, e4, one_mul]
      have e1 : ℓ.2.1.1 = 1 := by rw [← h1, e2, ← h4, one_mul]
      have e0 : ℓ.1 = 1 := by
        have := hc.1
        change R.topLabel rest ℓ.2.2 * ℓ.2.1.1 = ℓ.1 at this
        rw [htop, e1, one_mul] at this
        exact this.symm
      exact ⟨e0, e1, e2, h3.symm, e4, h4.symm⟩
    · exact absurd (by simp) h
  · exact absurd (by simp) h

/-- A nonzero state of the spine lies within the number of layers. -/
theorem le_capCount_of_spineNZ : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (y : R.Reg × WordIdx R.letterDim u → L.K) (n : ℕ),
    R.spineNZ laws c ℓ y n → n ≤ R.capCount c
  | _, _, _, _, _, 0, _ => Nat.zero_le _
  | _, _, .comp _ rest, ℓ, _, n + 1, h => Nat.succ_le_succ (le_capCount_of_spineNZ rest ℓ.2.2 _ n h)
  | _, _, .coupon _, _, _, _ + 1, h => h.elim
  | _, _, .id _, _, _, _ + 1, h => h.elim
  | _, _, .read _, _, _, _ + 1, h => h.elim
  | _, _, .tensor _ _, _, _, _ + 1, h => h.elim

/-- **Along a natural cap system, a nonzero state at a depth whose label is `1` has the labels of the earlier layers
and the top label after them `1`.** -/
theorem layersOne_of_spineNZ_depth {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (y : R.Reg × WordIdx R.letterDim w → L.K),
      R.spineNZ laws c ℓ y n → R.depthLab c ℓ n = 1 → R.LayersOne c ℓ n := by
  induction hc with
  | done =>
    intro ℓ n y _ hd
    cases n <;> exact hd
  | @cap l r k hk rest hrestc ih =>
    obtain ⟨⟨-, hXn⟩, hnr⟩ := hnat
    intro ℓ n y hnz hd
    cases n with
    | zero => exact hd
    | succ n =>
      have hnz' : R.spineNZ laws rest ℓ.2.2 (R.spineNext laws _ rest ℓ y) n := hnz
      have hd' : R.depthLab rest ℓ.2.2 n = 1 := hd
      have hrest := ih hnr ℓ.2.2 n _ hnz' hd'
      have hlab := layerLabels_of_spineNext _ hXn rest ℓ y (R.ne_zero_of_spineNZ laws rest ℓ.2.2 _ n hnz')
        (topLabel_of_layersOne hrestc ℓ.2.2 n hrest)
      exact ⟨hlab.1, hlab.2.1, hlab.2.2.1, hlab.2.2.2.1, hlab.2.2.2.2.1, hlab.2.2.2.2.2, hrest⟩

/-- **A nonzero state of the spine at depth `n + 1` has the labels of the first `n` layers of the cap system and the
top label after them `1`, and the top label of the first layer `1`** (natural cap system, root label `1`, last label
`1`): the labels `hones` and `htm` of `WholeLifts.capPrefixInv_record`. -/
theorem layersOne_of_spineNZ {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) {u : List (Fin R.letters)} (m : Expr R.signature u w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (n : ℕ) (htop : R.topLabel _ ℓ = 1)
    (hlast : R.lastLab (Expr.comp m c) ℓ (n + 1) = 1) (x : R.Reg × WordIdx R.letterDim u → L.K)
    (hnz : R.spineNZ laws (Expr.comp m c) ℓ x (n + 1)) : R.topLabel m ℓ.2.1 = 1 ∧ R.LayersOne c ℓ.2.2 n := by
  have hnz' : R.spineNZ laws c ℓ.2.2 (R.spineNext laws m c ℓ x) n := hnz
  have hd : R.depthLab c ℓ.2.2 n = 1 := by
    rcases Nat.lt_or_eq_of_le (le_capCount_of_spineNZ c ℓ.2.2 _ n hnz') with hlt | heq
    · rw [R.depthLab_eq_lastLab c ℓ.2.2 n hlt]
      exact hlast
    · subst heq
      exact R.depthLab_end_of_spineNZ laws hc m ℓ x hnz
  have hLO := layersOne_of_spineNZ_depth hc hnat ℓ.2.2 n _ hnz' hd
  refine ⟨?_, hLO⟩
  have hne := R.ne_zero_of_spineNZ laws c ℓ.2.2 _ n hnz'
  unfold spineNext at hne
  split_ifs at hne with hcond
  · have e := hcond.1
    rw [topLabel_of_layersOne hc ℓ.2.2 n hLO, one_mul] at e
    exact e.trans htop
  · exact absurd rfl hne

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
