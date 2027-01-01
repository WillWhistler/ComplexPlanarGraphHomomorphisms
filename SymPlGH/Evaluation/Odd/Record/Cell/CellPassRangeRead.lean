module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOpened
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMem
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut passage of a code of the cell moves its range columns past the letters (Lemma 15.17)

Lemma 15.17 (the half-passages of the bundles through `V` and `Vᵛ`), Lemma 15.17 (the bundle
columns), Lemma 13.19 (the passages of a code compressed to its range).

* `passInMat_conjTranspose_mul`: the passage of the points of a pair past a letter, beside a word, is an isometry;
* `letterMat_col`: a reading whose half-passage keeps a range moves the range columns past the letter by the
  compressed half-passage, the points passing back;
* `cellPassMap_read_rangeIso`: at the cell, the reading of the cut passage `(e ▷ W) p` of a code through a letter on
  its range columns.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Fine

without_info_trees
variable {A X Y r : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype r] [DecidableEq r]

/-- The passage-in matrix is `c ⊗ 1` reindexed by associativity. -/
alias passInMat_eq_kronecker := SymPlGH.Evaluation.Odd.Record.passInMat_eq_kron

/-- The passage matrix of an isometric passage is an isometry. -/
theorem passInMat_conjTranspose_mul {c : Matrix (Y × A) (A × Y) ℂ} (hc : cᴴ * c = 1) :
    (passInMat c X)ᴴ * passInMat c X = 1 := by
  rw [passInMat_eq_kronecker, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Fine

without_info_trees
variable {A X Y r : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype r] [DecidableEq r]

/-- **A reading moved past a letter by a passage whose half-passage keeps a range, on the range columns**: if
`letterMat c R (v ⊗ 1) = (1 ⊗ v) T'`, then `R` moves the column `v_a` left of `y` to `∑_{a', y''} T'(y'', a' ← a, y)`
times the column `v_{a'}`, the points passing back by `cᴴ`. -/
theorem letterMat_col {c : Matrix (Y × A) (A × Y) ℂ} (hc : cᴴ * c = 1) (R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ)
    (v : Matrix (A × X) r ℂ) (T' : Matrix (Y × r) (r × Y) ℂ)
    (hnat : letterMat c R * (v ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ v) * T') (a : r) (t : A) (y₁ : Y)
    (x : X) (y : Y) :
    ∑ t', ∑ x', R (t, (y₁, x)) (t', (x', y)) * v (t', x') a =
      ∑ a', ∑ y'', ∑ t₂, T' (y'', a') (a, y) * star (c (y'', t₂) (t, y₁)) * v (t₂, x) a' := by
  set LT := passInMat c X * R with hLT
  have hR : R = (passInMat c X)ᴴ * LT := by
    rw [hLT, ← Matrix.mul_assoc, passInMat_conjTranspose_mul hc, Matrix.one_mul]
  have hcol : ∀ y'' t₂, ∑ t', ∑ x', LT (y'', (t₂, x)) (t', (x', y)) * v (t', x') a =
      ∑ a', T' (y'', a') (a, y) * v (t₂, x) a' := by
    intro y'' t₂
    have e := congrFun (congrFun hnat (y'', (t₂, x))) (a, y)
    have hl : (letterMat c R * (v ⊗ₖ (1 : Matrix Y Y ℂ))) (y'', (t₂, x)) (a, y) =
        ∑ t', ∑ x', LT (y'', (t₂, x)) (t', (x', y)) * v (t', x') a := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single y (fun y₀ _ hy => by simp [Matrix.kroneckerMap_apply, hy]) (by simp)]
      simp [letterMat, hLT, Matrix.kroneckerMap_apply]
    have hr : (((1 : Matrix Y Y ℂ) ⊗ₖ v) * T') (y'', (t₂, x)) (a, y) = ∑ a', T' (y'', a') (a, y) * v (t₂, x) a' := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single y'' (fun y₀ _ hy => by simp [Matrix.kroneckerMap_apply, Ne.symm hy]) (by simp)]
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp [Matrix.kroneckerMap_apply, mul_comm]
    rw [← hl, ← hr, e]
  calc ∑ t', ∑ x', R (t, (y₁, x)) (t', (x', y)) * v (t', x') a
      = ∑ t', ∑ x', ∑ y'', ∑ t₂, star (c (y'', t₂) (t, y₁)) * LT (y'', (t₂, x)) (t', (x', y)) * v (t', x') a := by
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [hR, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [Finset.sum_mul, Finset.sum_eq_single x (fun x₂ _ hx => by
          simp [passInMat, Matrix.conjTranspose_apply, Matrix.one_apply, hx]) (by simp)]
        simp [passInMat, Matrix.conjTranspose_apply]
    _ = ∑ y'', ∑ t₂, star (c (y'', t₂) (t, y₁)) * ∑ t', ∑ x', LT (y'', (t₂, x)) (t', (x', y)) * v (t', x') a := by
        simp_rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine (Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun y'' _ => Finset.sum_comm).trans ?_
        exact Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun t' _ =>
          Finset.sum_congr rfl fun x' _ => by ring
    _ = _ := by
        simp_rw [hcol, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun y'' _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun t₂ _ =>
          by ring


/-- **A reading after a map fixing columns, tensored with a letter**: if `E` is, on split coordinates, `E₀ ⊗ 1` with
`E₀ v = v`, then the columns of `W E` at `v` are those of `W`. -/
theorem sum_mul_rtensor_fix {Rw M L : Type} [Fintype M] [DecidableEq L] [Fintype L] (W : Matrix Rw (A × M) ℂ)
    (E : Matrix (A × M) (A × M) ℂ) (σ : M ≃ X × L) (E₀ : Matrix (A × X) (A × X) ℂ)
    (hE : E.submatrix (Prod.map id σ.symm) (Prod.map id σ.symm) = rtensorMat E₀ L) (v : Matrix (A × X) r ℂ)
    (hv : E₀ * v = v) (row : Rw) (l : L) (a : r) :
    ∑ t', ∑ x', (W * E) row (t', σ.symm (x', l)) * v (t', x') a =
      ∑ t', ∑ x', W row (t', σ.symm (x', l)) * v (t', x') a := by
  have hE' : ∀ t'' x'' l'' t' x', E (t'', σ.symm (x'', l'')) (t', σ.symm (x', l)) =
      E₀ (t'', x'') (t', x') * (1 : Matrix L L ℂ) l'' l := by
    intro t'' x'' l'' t' x'
    have e := congrFun (congrFun hE (t'', (x'', l''))) (t', (x', l))
    simpa [rtensorMat] using e
  calc ∑ t', ∑ x', (W * E) row (t', σ.symm (x', l)) * v (t', x') a
      = ∑ t', ∑ x', ∑ t'', ∑ x'', ∑ l'', W row (t'', σ.symm (x'', l'')) *
          (E₀ (t'', x'') (t', x') * (1 : Matrix L L ℂ) l'' l) * v (t', x') a := by
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t'' _ => ?_
        rw [← σ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l'' _ => by rw [hE']
    _ = ∑ t'', ∑ x'', W row (t'', σ.symm (x'', l)) * ∑ t', ∑ x', E₀ (t'', x'') (t', x') * v (t', x') a := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        simp_rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine (Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun t'' _ => Finset.sum_comm).trans ?_
        exact Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun t' _ =>
          Finset.sum_congr rfl fun x' _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun x'' _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        have e := congrFun (congrFun hv (t'', x'')) a
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
        exact e

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CRY_2

without_info_trees
open scoped Notation.CRadj

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.JCY_2

without_info_trees
open scoped Notation.BWY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.TUPY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.WTY

without_info_trees
open scoped Notation.CRcomp

without_info_trees
open scoped Notation.CRwl

without_info_trees
open scoped Notation.CRaph

without_info_trees
open scoped Notation.CRapi

without_info_trees
open scoped Notation.CLcoiso

without_info_trees
open scoped Notation.CWcoiso

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.PBY

without_info_trees
open scoped Notation.FRY

without_info_trees
open scoped Notation.CL

without_info_trees
open scoped Notation.XWU

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

set_option maxHeartbeats 1600000 in
/-- **The cut passage of the code through a letter moves its range columns past the letter** (Lemma 15.17):
the reading at the cell of the cut passage carries the range column `a` left of the letter to the compressed
half-passage of the code through the letter times the range columns right of it, the points of the last two slots
passing back through the letter. -/
theorem cellPassMap_read_rangeIso (b : Bool) (a : Fin K.code.P.rank) (t : TUPY) (y₁ y : WTY ((ExtCY).letter b))
    (x : WTY (XWU)) :
    ∑ t', ∑ x', (CL) (cellPassMap Y Pp b) (t, ((WAY) [b] ((AlphY).rword U)).symm ((y₁, ()), x))
        (t', ((WAY) ((AlphY).rword U) [b]).symm (x', (y, ()))) * K.rangeIso (t', x') a =
      ∑ a', ∑ y'', ∑ t₂, K.code.compressPass K.rangeIso (letterT Y Pp b) (y'', a') (a, y) *
        star ((FRY ((ExtCY).letter b)) (y'', t₂) (t, y₁)) * K.rangeIso (t₂, x) a' := by
  have hP2 := letterMat_col (cellFrame_unitary Y ((ExtCY).letter b)).2 (cellLetterRead Y b (Pp.real b)) K.rangeIso
    (K.code.compressPass K.rangeIso (letterT Y Pp b))
    (K.code.compressPass_natural K.rangeIso K.rangeIso_iso K.rangeIso_range (letterT_support Y Pp b K.he))
    a t y₁ x y
  refine Eq.trans ?_ hP2
  have hg : cellPassMap Y Pp b = (e ⊗ₘ 𝟙 (wireLetterWord Y b)) ≫ wordPass Y Pp b := by
    rw [tensorHom_id]
    rfl
  have hid : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have het := actual_tensorHom_cell Y K.he hid
  have hcomp := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv het (wordPass_actual Y Pp b)
  have htens := cellLastRead_tensorHom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv K.he hid
  have h1 : (CL) (𝟙 (wireLetterWord Y b)) = 1 := by
    have hr : (AlphY).rproj (wireLetterWord Y b) = 𝟙 _ :=
      adjoint_rightUnitor_inv_comp_inv (d := EDagY) ((ExtCY).letter b)
    exact (congrArg (CRY) ((Detectors.Alpha.Realized.realize_id (AlphY) _).trans hr)).trans
      (cellRead_id_of_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv ((CWcoiso) ((AlphY).rword (wireLetterWord Y b))))
  have hE := htens.trans (ltensorMat_one_mul_rtensorMat (cellFrame_unitary Y (XWU)).2 h1 _)
  have hv : (CL) e * (Matrix.of fun q a' => K.rangeIso q a' : Matrix (TUPY × WTY (XWU)) (Fin K.code.P.rank) ℂ) =
      (Matrix.of fun q a' => K.rangeIso q a' : Matrix (TUPY × WTY (XWU)) (Fin K.code.P.rank) ℂ) := by
    ext q a'
    rw [Matrix.mul_apply]
    exact cellLastRead_e_rangeIso Y K q a'
  have hCL := (congrArg (CL) hg).trans hcomp
  have h1 := congrArg (fun M => ∑ t', ∑ x', M (t, ((WAY) [b] ((AlphY).rword U)).symm ((y₁, ()), x))
    (t', ((WAY) ((AlphY).rword U) [b]).symm (x', (y, ()))) * K.rangeIso (t', x') a) hCL
  beta_reduce at h1
  rw [h1]
  refine (sum_mul_rtensor_fix _ _ ((WAY) ((AlphY).rword U) [b]) _ hE
    (Matrix.of fun q a' => K.rangeIso q a' : Matrix (TUPY × WTY (XWU)) (Fin K.code.P.rank) ℂ) hv _ (y, ()) a).trans ?_
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun x' _ => ?_
  refine congrArg (· * _) ?_
  exact cellRead_wordPass_apply Y Pp b t t' y₁ y x x'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
