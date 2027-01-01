module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarBend
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The `*`-law of the turned action of the centre read at the pins (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

The bent turned action read at the pins (`centreTurn_bent_read`, `psi_entry_sum`) gives the pinned square law
(`Fine.pinned_square_blocks`) for `ψ`, `ℓ†` and `ℓ` at every pin (`centreTurn_pin_star`); inverted through the
projection blocks of the pin passage it is a `*`-law of the columns (`centreTurn_col_star`), hence the `*`-law
`A_xᴴ = Σ_v S(v, x) A_v` of the turned action of the coordinates of the opened host word (`centreTurnAct_star`) with
the star `S = centreStarZ`. The bend of the cup is the conjugate unit against the product (`cupBend_expand`), so `S`
is the star of the product against the unit of the code of the centre (`centreStarZ_eq`, `Fine.star_bridge`), and at
the codes of the cell at the sorts it restricts to the cup of the code (`centreStar_cup`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

/-- An entry of the adjoint of `G F` with `G = Mᴴ`: `((G F)ᴴ)(i, j) = Σ_m conj F(m, i) M(m, j)`. -/
theorem conjTranspose_mul_entry {I J K : Type} [Fintype K] (G : Matrix I K ℂ) (F : Matrix K J ℂ) (M : Matrix K I ℂ)
    (hG : G = Mᴴ) (j : J) (i : I) : (G * F)ᴴ j i = ∑ m, star (F m j) * M m i := by
  subst hG
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The ratio of the conjugate of `a / s` to `a / s`, `s` real and `a b = 1`, is `ā b`. -/
theorem star_div_ratio {a b s : ℂ} (hab : a * b = 1) (hs : s ≠ 0) (hsr : star s = s) :
    star (a / s) / (a / s) = star a * b := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  rw [star_div₀, hsr, hb]
  field_simp

/-- A product absorbs an idempotent factor that it absorbs after another one. -/
theorem mul_absorb_of_idem {A B : Type} [Fintype B] (X : Matrix A B ℂ) (L R : Matrix B B ℂ) (h1 : X * (L * R) = X)
    (hR : R * R = R) : X * R = X := by
  calc X * R = X * (L * R) * R := by rw [h1]
    _ = X * (L * R) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hR]
    _ = X := h1

/-- A product that absorbs `R` and in which `R` commutes past `L` reads through `L` alone. -/
theorem mul_of_absorb_comm {A B C : Type} [Fintype B] [Fintype C] {X : Matrix A B ℂ} {L : Matrix B C ℂ}
    {R : Matrix B B ℂ} {R' : Matrix C C ℂ} {M : Matrix A C ℂ} (hA : X * R = X) (hc : R * L = L * R')
    (hb : X * (L * R') = M) : X * L = M := by
  calc X * L = X * R * L := by rw [hA]
    _ = X * (L * R') := by rw [Matrix.mul_assoc, hc]
    _ = M := hb

/-- **The pinned square of a bent map read entrywise** (Lemma 15.17): for block diagonal `G`, `Θ`, `R` with
`G · ltensorMat c Θ = R`, `c` unitary, `G` the bend `β ⊗ δ` and `Θ` the adjoint of `R`,
`Σ_k c̄((z,t),(s,k)) R(s; w, (k, y)) = Σ_k c̄((z,t),(s,k)) Σ_k' β_s(k,k') conj R(t; y, (k', w))`. -/
theorem pin_star_of_bent {X Z W Y' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype W]
    [DecidableEq W] [Fintype Y'] [DecidableEq Y'] (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (G : Matrix (X × W) (X × (Z × Y')) ℂ) (Θ : Matrix (X × Y') (X × W) ℂ) (R : Matrix (X × W) (X × (Z × W)) ℂ)
    (hG : ∀ s s' w u, s ≠ s' → G (s, w) (s', u) = 0) (hΘ : ∀ s s' w u, s ≠ s' → Θ (s, w) (s', u) = 0)
    (hR : ∀ s s' w u, s ≠ s' → R (s, w) (s', u) = 0) (h : G * Fine.ltensorMat c Θ = R) (ap : Y' ≃ Z × W)
    (β : X → Z → Z → ℂ) (hGe : ∀ s w y k k', G (s, w) (s, (k, ap.symm (k', y))) = β s k k' * if w = y then 1 else 0)
    (hΘe : ∀ t k' w y, Θ (t, ap.symm (k', w)) (t, y) = star (R (t, y) (t, (k', w)))) (s : X) (z : Z) (t : X)
    (w y : W) :
    ∑ k, star (c (z, t) (s, k)) * R (s, w) (s, (k, y)) =
      ∑ k, star (c (z, t) (s, k)) * ∑ k', β s k k' * star (R (t, y) (t, (k', w))) := by
  have hp := Fine.pinned_square_blocks c hc G Θ R hG hΘ hR h s z t
  have e := congrFun (congrFun hp w) y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul] at e
  rw [← e]
  refine Finset.sum_congr rfl fun k _ => congrArg (star (c (z, t) (s, k)) * ·) ?_
  rw [← ap.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [hGe, hΘe]
  rw [Finset.sum_eq_single w (fun b _ hb => by rw [ite_eq_right (Ne.symm hb)]; ring)
    (fun hw => absurd (Finset.mem_univ w) hw), ite_eq_left rfl, mul_one]

namespace RNatCell


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.PosEY

without_info_trees
open scoped Notation.VIY

without_info_trees
open scoped Notation.WY

without_info_trees
open scoped Notation.padIncl_2

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.CrossEY

without_info_trees
open scoped Notation.MuCY

without_info_trees
open scoped Notation.padιY

without_info_trees
open scoped Notation.sY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.Mul₀Y_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.ιP

without_info_trees
open scoped Notation.MP

without_info_trees
open scoped Notation.CentreNY

without_info_trees
open scoped Notation.CentreY

without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.Unit₀Y_2

without_info_trees
open scoped Notation.MuZ

without_info_trees
open scoped Notation.ℓY

without_info_trees
open scoped Notation.PsiY

without_info_trees
open scoped Notation.dzY

without_info_trees
open scoped Notation.DtS

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


/-- **A map out of `Z ⊗ V` absorbs the reading of the identity of `Z`** on its first letter (any `V`). -/
theorem read_mul_rtensor_id_absorb {Z V V' : Detectors.Alpha.AWords (LObjY)} {Wm : Z ⊗ V ⟶ V'}
    (hW : Wm.hom ∈ (EActY).actual) :
    (pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) *
        Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) V)) =
      (pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) := by
  have hid : InducedCategory.Hom.hom (𝟙 V) ∈ (EActY).actual := (EActY).id_mem _
  have h0 := pairReadAll_whiskerLeft_comp_lift Y (Z := Z) hid hW
  have e0 : (Z ◁ 𝟙 V) ≫ Wm = Wm := by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have h1 := h0.trans (congrArg (fun g => (pairReadAll Y g).submatrix id
    (Prod.map id (cellAppendEquiv Y Z V).symm)) e0)
  have hidZ : InducedCategory.Hom.hom (𝟙 Z) ∈ (EActY).actual := (EActY).id_mem _
  have hE : pairReadAll Y (𝟙 Z) * pairReadAll Y (𝟙 Z) = pairReadAll Y (𝟙 Z) :=
    (pairReadAll_comp Y hidZ hidZ).symm.trans (congrArg (pairReadAll Y) (Category.comp_id _))
  have hidem : Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) V)) *
      Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) V)) =
      Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) V)) := by
    rw [← Fine.rtensorMat_mul, hE]
  exact mul_absorb_of_idem _ _ _ h1 hidem

/-- **The bend absorbs the reading of the identity of the host on its first letter.** -/
theorem psi_rtensor_absorb :
    (pairReadAll Y (PsiY)).submatrix id (Prod.map id (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm) *
        Fine.rtensorMat (pairReadAll Y (𝟙 (HostY).obj)) (Fine.wordTy (YB) ((CBaseY) ((HostY).obj ⊗ cellWv Y))) =
      (pairReadAll Y (PsiY)).submatrix id
        (Prod.map id (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm) :=
  read_mul_rtensor_id_absorb Y (psi_actual Y)

set_option maxHeartbeats 400000 in
/-- **The pinned `*`-law of the turned action of the centre** at the pin `s`, the coordinate `z` of the host word and
the pin `t`: `Σ_k c̄((z,t),(s,k)) ℓ̂(s; w, (k, y)) = Σ_k c̄((z,t),(s,k)) Σ_k' β_s(k,k') conj ℓ̂(t; y, (k', w))`. -/
theorem centreTurn_pin_star (s : oneSlotPt S) (z : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (t : oneSlotPt S)
    (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) *
        pairReadAll Y (ℓY) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y)) =
      ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) * ∑ k', cupBend Y s k k' *
        star (pairReadAll Y (ℓY) (t, y) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k', w))) := by
  have hℓ := centreTurn_actual Y (zWordCode Y).he
  have hθ : ((AWY).adjoint (ℓY)).hom ∈ (EActY).actual := (EActY).adjoint_mem hℓ
  have hidH : InducedCategory.Hom.hom (𝟙 (HostY).obj) ∈ (EActY).actual := (EActY).id_mem _
  have hcomm := Fine.rtensorMat_mul_ltensorMat_comm (cellPairPassMat Y (HostY).obj)
    (pairReadAll Y ((AWY).adjoint (ℓY))) (pairReadAll Y (𝟙 (HostY).obj)) (pairReadAll_pinDiag' Y hθ)
    (pairReadAll_pinDiag' Y hidH) (pairReadAll_pinKernel_comm Y hidH)
  have h := mul_of_absorb_comm (psi_rtensor_absorb Y) hcomm (centreTurn_bent_read Y)
  exact pin_star_of_bent (cellPairPassMat Y (HostY).obj) (cellPairPassMat_unitary Y _) _ _ _
    (fun a b w' u hab => pairReadAll_pinDiag' Y (psi_actual Y) a b w' _ hab) (pairReadAll_pinDiag' Y hθ)
    (fun a b w' u hab => pairReadAll_pinDiag' Y hℓ a b w' _ hab) h (cellAppendEquiv Y (HostY).obj (cellWv Y))
    (cupBend Y) (fun s' w' y' k k' => psi_entry_sum Y s' w' y' k k')
    (fun t' k' w' y' => (congrFun (congrFun (pairReadAll_adjoint Y hℓ) _) _).trans
      (Matrix.conjTranspose_apply _ _ _)) s z t w y

/-- **The `*`-law of the columns of the turned action of the centre**:
`ℓ̂(s; w, (k₀, y)) = Σ_(t,k') T(s,k₀,t,k') conj ℓ̂(t; y, (k', w))`, `T = Σ_k c((k,t),(s,k₀)) β_s(k,k')`. -/
theorem centreTurn_col_star (s : oneSlotPt S) (k₀ : Fine.wordTy (YB) ((CBaseY) (HostY).obj))
    (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    pairReadAll Y (ℓY) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k₀, y)) =
      ∑ t, ∑ k', (∑ k, cellPairPassMat Y (HostY).obj (k, t) (s, k₀) * cupBend Y s k k') *
        star (pairReadAll Y (ℓY) (t, y) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k', w))) :=
  Fine.pinned_star_invert (cellPairPassMat Y (HostY).obj) (cellPairPassMat_unitary' Y _)
    (fun t s k k₀ => Fine.blocks_proj_apply _ (cellPairPassMat_magic Y _) t s k k₀)
    (fun t w k y => pairReadAll Y (ℓY) (t, w) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y)))
    (fun s k k' => cupBend Y s k k') (fun s z t w y => centreTurn_pin_star Y s z t w y) s k₀ w y

/-- The coefficient of the `*`-law of the turned action: `T(s,k₀,t,k') = Σ_k c((k,t),(s,k₀)) β_s(k,k')`. -/
abbrev starCoef (s : oneSlotPt S) (k₀ : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (t : oneSlotPt S)
    (k' : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) : ℂ :=
  ∑ k, cellPairPassMat Y (HostY).obj (k, t) (s, k₀) * cupBend Y s k k'

/-- **The star of the coordinates of the opened host word** for the turned action of the centre. -/
abbrev centreStarZ : Matrix (openedIdx S (keptWord Y (HostY).obj)) (openedIdx S (keptWord Y (HostY).obj)) ℂ :=
  Matrix.of fun v x => star (centreKappa Y) / centreKappa Y *
    star (starCoef Y x.1 (cellKeptEquiv Y (HostY).obj x.2) v.1 (cellKeptEquiv Y (HostY).obj v.2))

/-- The scale `κ` of the centre is nonzero. -/
theorem centreKappa_ne : centreKappa Y ≠ 0 :=
  div_ne_zero (left_ne_zero_of_mul_eq_one (zWordCode Y).hab) (chartScale_ne Y)

/-- **The `*`-law of the turned action of the coordinates** (the `hstar` of `centreHostAction_placeAction`):
`A_xᴴ = Σ_v S(v, x) A_v`. -/
theorem centreTurnAct_star (x : openedIdx S (keptWord Y (HostY).obj)) :
    (centreTurnAct Y (centreKappa Y) (CentreY).e x)ᴴ =
      ∑ v, centreStarZ Y v x • centreTurnAct Y (centreKappa Y) (CentreY).e v :=
  Fine.star_of_column_star (cellKeptEquiv Y (HostY).obj) (cellWireLetterEquiv Y true).symm (centreKappa Y)
    (centreKappa_ne Y)
    (fun t w k y => pairReadAll Y (ℓY) (t, w) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y)))
    (starCoef Y) (fun s k₀ w y => centreTurn_col_star Y s k₀ w y) (centreTurnAct Y (centreKappa Y) (CentreY).e)
    (fun _ _ _ => rfl) x
/-- The adjoint of `f ≫ g†` read at an entry: `Σ_m conj f̂(m, i) ĝ(m, j)`. -/
theorem read_adjoint_comp_adjoint {A B C' : Detectors.Alpha.AWords (LObjY)} {f : A ⟶ B} {g : C' ⟶ B}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) (i : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) A))
    (j : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) C')) :
    pairReadAll Y ((AWY).adjoint (f ≫ (AWY).adjoint g)) i j =
      ∑ m, star (pairReadAll Y f m i) * pairReadAll Y g m j := by
  have hg' : ((AWY).adjoint g).hom ∈ (EActY).actual := (EActY).adjoint_mem hg
  have e : pairReadAll Y ((AWY).adjoint (f ≫ (AWY).adjoint g)) =
      (pairReadAll Y ((AWY).adjoint g) * pairReadAll Y f)ᴴ :=
    (pairReadAll_adjoint Y ((EActY).comp_mem hf hg')).trans (congrArg Matrix.conjTranspose (pairReadAll_comp Y hf hg'))
  exact (congrFun (congrFun e i) j).trans (conjTranspose_mul_entry _ _ _ (pairReadAll_adjoint Y hg) i j)

set_option maxHeartbeats 400000 in
/-- The bend of the cup at a pin as the conjugate unit against the product. -/
theorem cupBend_expand (s : oneSlotPt S) (k k' : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    cupBend Y s k k' = ∑ z₀, ∑ m : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (HostY).obj),
      star (pairReadAll Y (Unit₀Y) (m.1, m.2) (s, z₀)) *
        pairReadAll Y (MuZ) (m.1, m.2) (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k')) :=
  Finset.sum_congr rfl fun _ _ => read_adjoint_comp_adjoint Y (zWordCode Y).hu (zWordCode Y).hmu _ _

/-- The unit of a code on a word over the alphabet of the cell lies in its range. -/
theorem cellWordCode_unitW_range {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) :
    K.embR * K.embRᴴ * K.unitW = K.unitW := by
  have hE : rhat Y e * (K.b • (rhat Y u * CellWordCode.unitA Y)) = K.b • (rhat Y u * CellWordCode.unitA Y) :=
    (Matrix.mul_smul (rhat Y e) K.b (rhat Y u * CellWordCode.unitA Y)).trans (congrArg (K.b • ·)
      ((Matrix.mul_assoc (rhat Y e) (rhat Y u) (CellWordCode.unitA Y)).symm.trans
        (congrArg (· * CellWordCode.unitA Y) ((rhat_comp_actual Y K.hu K.he).symm.trans
          (congrArg (rhat Y) K.unit_proj)))))
  exact (congrArg (· * K.unitW) K.embR_range).trans hE

/-- The unit of the code of the centre at its opened word lies in its range. -/
theorem unitW_range : (zWordCode Y).embR * ((zWordCode Y).embR)ᴴ * (zWordCode Y).unitW = (zWordCode Y).unitW :=
  cellWordCode_unitW_range Y (zWordCode Y)

/-- The ratio `κ̄ / κ` is `ā b` for the word code `(a, b)`. -/
theorem kappa_star_ratio : star (centreKappa Y) / centreKappa Y = star (zWordCode Y).a * (zWordCode Y).b :=
  star_div_ratio (zWordCode Y).hab (chartScale_ne Y) star_sY

set_option maxHeartbeats 400000 in
/-- **The star of the coordinates is the conjugate product against the unit** of the code of the centre:
`S(v, x) = Σ_u conj μ(u, (x, v)) (P υ)(u)`. -/
theorem centreStarZ_eq (v x : openedIdx S (keptWord Y (HostY).obj)) :
    centreStarZ Y v x = ∑ u, star ((zWordCode Y).mulW u (x, v)) *
      ((zWordCode Y).embR * ((zWordCode Y).embR)ᴴ * (zWordCode Y).unitW) u () :=
  ((congrArg (fun z => star (centreKappa Y) / centreKappa Y * star z)
      (Finset.sum_congr rfl fun k _ => congrArg (cellPairPassMat Y (HostY).obj (k, v.1)
        (x.1, cellKeptEquiv Y (HostY).obj x.2) * ·) (cupBend_expand Y x.1 k (cellKeptEquiv Y (HostY).obj v.2)))).trans
    (Fine.star_bridge (cellKeptEquiv Y (HostY).obj) (cellKeptEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))
    (zWordCode Y).a (zWordCode Y).b (centreKappa Y) (kappa_star_ratio Y)
    (fun p h s k k' => pairReadAll Y (MuZ) (p, h) (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k')))
    (fun p h s z => pairReadAll Y (Unit₀Y) (p, h) (s, z))
    (fun k t s k₀ => cellPairPassMat Y (HostY).obj (k, t) (s, k₀))
    (fun p h s _ _ hp => pairReadAll_pinDiag' Y (zWordCode Y).hmu p s h _ hp)
    (fun p h s z hp => pairReadAll_pinDiag' Y (zWordCode Y).hu p s h z hp)
    (zWordCode Y).mulW (fun u => (zWordCode Y).unitW u ())
    (fun v s k₁ t v₂ => CellWordCode.mulW_pin Y (zWordCode Y) s t k₁ v₂ v)
    (fun p v => zWordCode_unitW_apply Y p v) v.1 x.1 v.2 x.2)).trans
  (congrArg (fun M : Matrix (openedIdx S (keptWord Y (HostY).obj)) Unit ℂ =>
    ∑ u, star ((zWordCode Y).mulW u (x, v)) * M u ()) (unitW_range Y).symm)

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- The star of the coordinates of the opened host word at the coordinates of the code of the centre at the sorts. -/
abbrev centreStarZD : Matrix (openedIdx S (DtS RNatSort.centre).word) (openedIdx S (DtS RNatSort.centre).word) ℂ :=
  centreStarZ Y

set_option maxHeartbeats 400000 in
/-- **The star of the coordinates restricts to the cup of the code of the centre** at the codes of the cell at the
sorts (the `hS` of `centreHostAction_placeAction`). -/
theorem centreStar_cup (L : CrossLaws (DtS))
    (c h : ((openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)).H) :
    (((DtS RNatSort.centre).emb)ᴴ * centreStarZD Y hper Hg Hz comp kc Dd *
      (DtS RNatSort.centre).emb.map (starRingEnd ℂ)) c h =
      ((openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)).cup h c := by
  have hSz : centreStarZD Y hper Hg Hz comp kc Dd = Matrix.of (fun w' w => ∑ v,
        star ((DtS RNatSort.centre).mulW v (w, w')) *
      ((DtS RNatSort.centre).emb * ((DtS RNatSort.centre).emb)ᴴ * (DtS RNatSort.centre).unitW) v ()) :=
    Matrix.ext fun v x => centreStarZ_eq Y v x
  exact (congrArg (fun M => (((DtS RNatSort.centre).emb)ᴴ * M * (DtS RNatSort.centre).emb.map (starRingEnd ℂ)) c h)
    hSz).trans (Codes.star_of_mul_unit _ _ _ _ _ (DtS RNatSort.centre).mulEq (DtS RNatSort.centre).unitEq c h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
