module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostInvBase
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The involutivity of the host crossings at the base from the two-pair symmetry on the wire (Lemmas 15.17 and 15.16)

Lemma 15.17 (the relative crossing between the transports at two independent slot pairs is an
actual ordinary crossing whose square with the reverse is the identity), Lemma 15.16.

Carry the projection `e` of the host `U` to the word `W` of its realization list along the inclusion `j : U ⟶ W`,
`p = (jᴴ ≫ e) ≫ j`, and the cable `T` of the cut passages to the crossing `x = (jᴴ ▷ W) ≫ T ≫ (W ◁ j)` of `W` with
itself. In pairs of host coordinates the transports of `p ▷ W` and `W ◁ p` are `e ⊗ 1` and `1 ⊗ e`
(`cellTransport_wireProj_whiskerRight`, `cellTransport_whiskerLeft_wireProj`), and `(W ◁ p) x (p ▷ W)` is
`(1 ⊗ e) T (e ⊗ 1)` (`cellTransport_wireCross_cut`). The two-pair symmetry of `p` and `x` at a slot permutation `g` is
then the matrix identity of `hinv_base_of_mat` (`hmat_of_wireSymm`), once the projection `B = α_g(e) ⊗ e` is
idempotent; this holds by the interchange law of the record (`hostEEkMat_idem`). Hence the base identity of
`ofOrbit_hinv_of_base` at a slot twist follows from the two-pair symmetry on the wire (`hinv_base_of_wireSymm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord Notation.BBY Notation.PcY Notation.TPk

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


open scoped Notation.cU Notation.TcY_aaY Notation.AWY Notation.CTcompY Notation.W0_2

set_option hygiene false in
local notation "jU" => hostIncl Y U

set_option hygiene false in
local notation "jUd" => (AWY).adjoint (hostIncl Y U)

set_option hygiene false in
local notation "wU" => Fine.wordTy (YB) ((CBaseY) U)

/-! ### Reindexing and the slot conjugation beside the tensor rules -/

/-- Reindexing along equal identifications. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.reix_congr {X₁ Y₁ Z₁ Y₂ Z₂ : Type} [Fintype X₁] [DecidableEq X₁]
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Z₁] [DecidableEq Z₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z₂]
    [DecidableEq Z₂] {eu eu' : Y₂ ≃ Y₁} {ev ev' : Z₂ ≃ Z₁} (hu : eu = eu') (hv : ev = ev')
    (f : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ) : reix eu ev f = reix eu' ev' f := by
  subst hu hv
  rfl

/-- Reindexing along identifications is injective. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.reix_injective {X₁ Y₁ Z₁ Y₂ Z₂ : Type} [Fintype X₁] [DecidableEq X₁]
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Z₁] [DecidableEq Z₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z₂]
    [DecidableEq Z₂] (eu : Y₂ ≃ Y₁) (ev : Z₂ ≃ Z₁) {f g : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ}
    (h : reix eu ev f = reix eu ev g) : f = g := by
  ext ⟨x, z⟩ ⟨x', y⟩
  have h' := congrFun (congrFun h (x, ev.symm z)) (x', eu.symm y)
  simpa only [reix, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.apply_symm_apply] using h'

/-- The slot conjugation commutes with the right tensor rule. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.kronConj_openWhiskerRight {X₁ Y₁ Z₁ : Type} [Fintype X₁]
    [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Z₁] [DecidableEq Z₁] (T : Type) [Fintype T]
    [DecidableEq T] (α : Matrix X₁ X₁ ℂ) (f : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ) :
    kronConj α (openWhiskerRight T f) = openWhiskerRight T (kronConj α f) := by
  have h : ∀ g : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ, openWhiskerRight T g = Fine.rtensorMat g T := fun g => by
    ext p q
    simp only [openWhiskerRight, Fine.rtensorMat, Matrix.of_apply, Matrix.one_apply]
  rw [h, h]
  exact (Fine.kronConj_rtensor f T).symm

/-- The slot conjugation commutes with the left tensor rule through the passage of a base word. -/
theorem kronConj_openWhiskerLeft_wireBase (l : List Bool) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    (M : Matrix (Fin Y.O.k × T₂) (Fin Y.O.k × T₁) ℂ) :
    kronConj (Y.O.res.α g₀) (openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y l)) Y.O.sort
      Y.O.res.ι) M) =
      openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y l)) Y.O.sort Y.O.res.ι)
        (kronConj (Y.O.res.α g₀) M) := by
  rw [← ltensorMat_eq_openWhiskerLeft, ← ltensorMat_eq_openWhiskerLeft]
  exact (Fine.kronConj_ltensor (Fine.slotAct_adj_pass (R := Y.O.res) (Fine.wordCar (PcY) (wireBase Y l)) g₀) M).symm

/-! ### The projection and the crossing carried to the word of the realization list -/

/-- The coordinates of the word of the realization list of the host beside itself, as pairs of host coordinates. -/
abbrev wirePairU : Fine.wordTy (YB) ((CBaseY) ((W0) ⊗ (W0))) ≃ (wU) × (wU) :=
  ((WAY) ((AlphY).rword (W0)) ((AlphY).rword (W0))).trans ((rwordCast Y U).symm.prodCongr (rwordCast Y U).symm)

/-- **The projection of the host carried to the word of its realization list**, `p = (jᴴ ≫ e) ≫ j`. -/
abbrev wireProj : (W0) ⟶ (W0) := ((jUd) ≫ e) ≫ (jU)

/-- **The cable of the cut passages carried to the word of the realization list on both sides**,
`x = (jᴴ ▷ W) ≫ T ≫ (W ◁ j)`. -/
abbrev wireCross : (W0) ⊗ (W0) ⟶ (W0) ⊗ (W0) := ((jUd) ▷ (W0)) ≫ (TcY) ≫ ((W0) ◁ (jU))

/-- The transport of the carried projection is the transport of the projection read along the identification of the
base words. -/
theorem cellTransport_wireProj :
    (CTY) (wireProj Y (e := e)) = reix (rwordCast Y U).symm (rwordCast Y U).symm ((CTY) e) := by
  refine (cellTransport_comp_hostIncl Y ((jUd) ≫ e)).trans ?_
  refine (congrArg (reix _ _) (cellTransport_adjoint_hostIncl_comp Y e)).trans ?_
  exact (Fine.reix_reix _ _ _ _ _).trans (Fine.reix_congr (Equiv.refl_trans _) (Equiv.trans_refl _) _)

/-- The adjoint of the inclusion followed by the projection, beside the word of the realization list. -/
theorem cellTransport_adjE_whiskerRight :
    (CTY) (((jUd) ≫ e) ▷ (W0)) = reix (wirePairU Y (U := U)) (twPairL Y (U := U) U)
      (openWhiskerRight (wU) ((CTY) e)) := by
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword (W0))))
  refine (congrArg (CTY) (MonoidalCategory.tensorHom_id ((jUd) ≫ e) (W0)).symm).trans ?_
  refine (cellTransport_tensorHom Y ((jUd) ≫ e) (𝟙 (W0))).trans ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ ((CTY) ((jUd) ≫ e)) * openWhiskerLeft _ M))
    (cellTransport_id_wire Y (wireListWord_wire Y _))) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ ((CTY) ((jUd) ≫ e)) * M))
    (Fine.openWhiskerLeft_one hcu.1)) ?_
  refine Eq.trans (congrArg (reix _ _) (Matrix.mul_one _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ M))
    (cellTransport_adjoint_hostIncl_comp Y e)) ?_
  refine Eq.trans (congrArg (reix _ _) (Fine.openWhiskerRight_reix _ _ _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (reix _ _ M))
    (openWhiskerRight_wireBase Y (rword_wireListWord Y ((AlphY).rword U)).symm ((CTY) e))) ?_
  refine (congrArg (reix _ _) (Fine.reix_reix _ _ _ _ _)).trans ((Fine.reix_reix _ _ _ _ _).trans ?_)
  exact Fine.reix_congr (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) _

/-- The projection followed by the inclusion, beside the word of the realization list on the left. -/
theorem cellTransport_whiskerLeft_EIncl :
    (CTY) ((W0) ◁ (e ≫ (jU))) = reix (twPairR Y (U := U) U) (wirePairU Y (U := U))
      (openWhiskerLeft (cU) ((CTY) e)) := by
  refine (congrArg (CTY) (MonoidalCategory.id_tensorHom (W0) (e ≫ (jU))).symm).trans ?_
  refine (cellTransport_tensorHom Y (𝟙 (W0)) (e ≫ (jU))).trans ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ M * openWhiskerLeft _ ((CTY) (e ≫ (jU)))))
    (cellTransport_id_wire Y (wireListWord_wire Y _))) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (M * openWhiskerLeft _ ((CTY) (e ≫ (jU)))))
    Fine.openWhiskerRight_one) ?_
  refine Eq.trans (congrArg (reix _ _) (Matrix.one_mul _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerLeft _ M)) (cellTransport_comp_hostIncl Y e)) ?_
  refine Eq.trans (congrArg (reix _ _) (Fine.openWhiskerLeft_reix _ _ _ _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (reix _ _ M))
    (openWhiskerLeft_wireBase Y (rword_wireListWord Y ((AlphY).rword U)).symm ((CTY) e))) ?_
  refine (congrArg (reix _ _) (Fine.reix_reix _ _ _ _ _)).trans ((Fine.reix_reix _ _ _ _ _).trans ?_)
  exact Fine.reix_congr (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) _

/-- **The carried projection beside the word of the realization list**: in pairs of host coordinates its transport
is `e ⊗ 1`. -/
theorem cellTransport_wireProj_whiskerRight :
    (CTY) (wireProj Y (e := e) ▷ (W0)) = reix (wirePairU Y (U := U)) (wirePairU Y (U := U))
      (openWhiskerRight (wU) ((CTY) e)) := by
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword (W0))))
  refine (congrArg (CTY) (MonoidalCategory.tensorHom_id (wireProj Y (e := e)) (W0)).symm).trans ?_
  refine (cellTransport_tensorHom Y (wireProj Y (e := e)) (𝟙 (W0))).trans ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ ((CTY) (wireProj Y (e := e))) *
    openWhiskerLeft _ M)) (cellTransport_id_wire Y (wireListWord_wire Y _))) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ ((CTY) (wireProj Y (e := e))) * M))
    (Fine.openWhiskerLeft_one hcu.1)) ?_
  refine Eq.trans (congrArg (reix _ _) (Matrix.mul_one _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ M)) (cellTransport_wireProj Y)) ?_
  refine Eq.trans (congrArg (reix _ _) (Fine.openWhiskerRight_reix _ _ _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (reix _ _ M))
    (openWhiskerRight_wireBase Y (rword_wireListWord Y ((AlphY).rword U)).symm ((CTY) e))) ?_
  refine (congrArg (reix _ _) (Fine.reix_reix _ _ _ _ _)).trans ((Fine.reix_reix _ _ _ _ _).trans ?_)
  exact Fine.reix_congr (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) _

/-- **The word of the realization list beside the carried projection**: in pairs of host coordinates its transport
is `1 ⊗ e`. -/
theorem cellTransport_whiskerLeft_wireProj :
    (CTY) ((W0) ◁ wireProj Y (e := e)) = reix (wirePairU Y (U := U)) (wirePairU Y (U := U))
      (openWhiskerLeft (cU) ((CTY) e)) := by
  refine (congrArg (CTY) (MonoidalCategory.id_tensorHom (W0) (wireProj Y (e := e))).symm).trans ?_
  refine (cellTransport_tensorHom Y (𝟙 (W0)) (wireProj Y (e := e))).trans ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ M *
    openWhiskerLeft _ ((CTY) (wireProj Y (e := e))))) (cellTransport_id_wire Y (wireListWord_wire Y _))) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (M * openWhiskerLeft _ ((CTY) (wireProj Y (e := e)))))
    Fine.openWhiskerRight_one) ?_
  refine Eq.trans (congrArg (reix _ _) (Matrix.one_mul _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerLeft _ M)) (cellTransport_wireProj Y)) ?_
  refine Eq.trans (congrArg (reix _ _) (Fine.openWhiskerLeft_reix _ _ _ _)) ?_
  refine Eq.trans (congrArg (fun M => reix _ _ (reix _ _ M))
    (openWhiskerLeft_wireBase Y (rword_wireListWord Y ((AlphY).rword U)).symm ((CTY) e))) ?_
  refine (congrArg (reix _ _) (Fine.reix_reix _ _ _ _ _)).trans ((Fine.reix_reix _ _ _ _ _).trans ?_)
  exact Fine.reix_congr (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) _

/-- The transport of the cable of the cut passages is the cable in pairs of host coordinates, read back. -/
theorem cellTransport_treeHostCab_pairs :
    (CTY) (TcY) = reix (twPairL Y (U := U) U) (twPairR Y (U := U) U) (hostCabMat Y Pp) :=
  (Fine.reix_refl _).symm.trans ((Fine.reix_congr (Equiv.self_trans_symm _).symm (Equiv.self_trans_symm _).symm
    _).trans (Fine.reix_reix _ _ _ _ _).symm)

/-- **The carried crossing cut by the carried projection on both sides**: in pairs of host coordinates its transport
is `(1 ⊗ e) T (e ⊗ 1)`. -/
theorem cellTransport_wireCross_cut :
    (CTY) ((W0) ◁ wireProj Y (e := e)) * (CTY) (wireCross Y Pp) * (CTY) (wireProj Y (e := e) ▷ (W0)) =
      reix (wirePairU Y (U := U)) (wirePairU Y (U := U))
        (openWhiskerLeft (cU) ((CTY) e) * hostCabMat Y Pp * openWhiskerRight (wU) ((CTY) e)) := by
  have hj : (jU) ≫ (jUd) = 𝟙 U := hostIncl_comp_adjoint Y
  have hmap : (wireProj Y (e := e) ▷ (W0)) ≫ wireCross Y Pp ≫ ((W0) ◁ wireProj Y (e := e)) =
      (((jUd) ≫ e) ▷ (W0)) ≫ (TcY) ≫ ((W0) ◁ (e ≫ (jU))) := by
    have pa : wireProj Y (e := e) ≫ (jUd) = (jUd) ≫ e :=
      (Category.assoc _ _ _).trans ((congrArg (((jUd) ≫ e) ≫ ·) hj).trans (Category.comp_id _))
    have pb : (jU) ≫ wireProj Y (e := e) = e ≫ (jU) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (jU)) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e) hj).trans (Category.id_comp e))))
    have a : (wireProj Y (e := e) ▷ (W0)) ≫ ((jUd) ▷ (W0)) = ((jUd) ≫ e) ▷ (W0) :=
      (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (W0)) pa)
    have b : ((W0) ◁ (jU)) ≫ ((W0) ◁ wireProj Y (e := e)) = (W0) ◁ (e ≫ (jU)) :=
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg ((W0) ◁ ·) pb)
    refine Eq.trans ?_ (congrArg₂ (fun A B => A ≫ (TcY) ≫ B) a b)
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
      (Category.assoc _ _ _).symm
  have h3 : (CTY) ((wireProj Y (e := e) ▷ (W0)) ≫ wireCross Y Pp ≫ ((W0) ◁ wireProj Y (e := e))) =
      (CTY) ((W0) ◁ wireProj Y (e := e)) * (CTY) (wireCross Y Pp) * (CTY) (wireProj Y (e := e) ▷ (W0)) :=
    ((CTcompY) _ _).trans (congrArg (· * _) ((CTcompY) _ _))
  have h4 : (CTY) ((((jUd) ≫ e) ▷ (W0)) ≫ (TcY) ≫ ((W0) ◁ (e ≫ (jU)))) =
      (CTY) ((W0) ◁ (e ≫ (jU))) * (CTY) (TcY) * (CTY) (((jUd) ≫ e) ▷ (W0)) :=
    ((CTcompY) _ _).trans (congrArg (· * _) ((CTcompY) _ _))
  refine h3.symm.trans ((congrArg (CTY) hmap).trans (h4.trans ?_))
  refine Eq.trans (congrArg₂ (fun A B => A * (CTY) (TcY) * B) (cellTransport_whiskerLeft_EIncl Y)
    (cellTransport_adjE_whiskerRight Y)) ?_
  refine Eq.trans (congrArg (fun A => reix _ _ _ * A * _) (cellTransport_treeHostCab_pairs Y Pp)) ?_
  exact (congrArg (· * _) (Fine.reix_mul_reix _ _ _ _ _)).trans (Fine.reix_mul_reix _ _ _ _ _)

/-- Four reindexed factors along one identification: an identity of the reindexed products is an identity of the
products. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.reix_mul_four_cancel {X₁ Y₁ Y₂ : Type} [Fintype X₁] [DecidableEq X₁]
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] (σ : Y₂ ≃ Y₁) (a b c d : Matrix (X₁ × Y₁) (X₁ × Y₁) ℂ)
    (h : reix σ σ a * reix σ σ b * reix σ σ c * reix σ σ d = reix σ σ a * reix σ σ d) : a * b * c * d = a * d := by
  have m : ∀ f g : Matrix (X₁ × Y₁) (X₁ × Y₁) ℂ, reix σ σ f * reix σ σ g = reix σ σ (f * g) :=
    fun f g => Fine.reix_mul_reix σ σ σ f g
  apply Fine.reix_injective σ σ
  rw [← m, ← m, ← m, ← m]
  exact h

/-- The regrouping of the factors of the base identity around the cut cable. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.mul_five_split {M : Type} [Fintype M] [DecidableEq M]
    (oE oF lE lF T T' : Matrix M M ℂ) :
    oE * lF * T' * (oF * lE) * T * (oE * lF) = oE * (lF * T' * oF) * (lE * T * oE) * lF := by
  simp only [Matrix.mul_assoc]

/-- The regrouping of the five factors of the two-pair symmetry. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.mul_five_regroup {M : Type} [Fintype M] [DecidableEq M]
    (a b x a' b' x' : Matrix M M ℂ) :
    (a * b') * x' * (a' * b) * x * (a * b') = a * (b' * x' * a') * (b * x * a) * b' := by
  simp only [Matrix.mul_assoc]

/-- **The matrix identity of the base involutivity from the two-pair symmetry on the wire** (Lemma 15.17): if the
carried projection `p` and the carried crossing `x` satisfy the two-pair identity at the slot permutation `g₀`, with
transports in the place of the compressed full transports, and the projection `B = α(e) ⊗ e` is idempotent, then
`(A · α(T) · B) · (B · T · A) = A`. -/
theorem hmat_of_wireSymm (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hW : ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
        kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
        (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
          (CTY) (wireCross Y Pp) *
          ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
      (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))))
    (hBB : hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) *
        hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) =
      hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e)) :
    (hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)) *
        (kronConj (Y.O.res.α g₀) (hostCabMat Y Pp) *
          hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e))) *
      (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) *
        (hostCabMat Y Pp * hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)))) =
      hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)) := by
  have hu := Fine.slotAct_adj_mul Y.O.res g₀
  have hA := cellTransport_wireProj_whiskerRight Y (e := e)
  have hB := cellTransport_whiskerLeft_wireProj Y (e := e)
  have hS := cellTransport_wireCross_cut Y Pp (e := e)
  have kB : kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))) =
      reix (wirePairU Y (U := U)) (wirePairU Y (U := U))
        (openWhiskerLeft (cU) (kronConj (Y.O.res.α g₀) ((CTY) e))) :=
    (congrArg (kronConj (Y.O.res.α g₀)) hB).trans ((Fine.kronConj_reix _ _ _ _).trans
      (congrArg (reix _ _) (kronConj_openWhiskerLeft_wireBase Y _ g₀ _)))
  have kS : kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))) *
      kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
      kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) =
      reix (wirePairU Y (U := U)) (wirePairU Y (U := U))
        (openWhiskerLeft (cU) (kronConj (Y.O.res.α g₀) ((CTY) e)) * kronConj (Y.O.res.α g₀) (hostCabMat Y Pp) *
          openWhiskerRight (wU) (kronConj (Y.O.res.α g₀) ((CTY) e))) := by
    refine ((Fine.kronConj_mul hu ((CTY) (wireProj Y (e := e) ▷ (W0)))
      ((CTY) ((W0) ◁ wireProj Y (e := e)) * (CTY) (wireCross Y Pp))).trans
      (congrArg (· * kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))))
        (Fine.kronConj_mul hu ((CTY) (wireCross Y Pp)) ((CTY) ((W0) ◁ wireProj Y (e := e)))))).symm.trans ?_
    refine (congrArg (kronConj (Y.O.res.α g₀)) hS).trans ((Fine.kronConj_reix _ _ _ _).trans
      (congrArg (reix _ _) ?_))
    exact (Fine.kronConj_mul hu (openWhiskerRight (wU) ((CTY) e))
      (openWhiskerLeft (cU) ((CTY) e) * hostCabMat Y Pp)).trans
      (congrArg₂ (· * ·) ((Fine.kronConj_mul hu (hostCabMat Y Pp) (openWhiskerLeft (cU) ((CTY) e))).trans
        (congrArg (· * kronConj (Y.O.res.α g₀) (hostCabMat Y Pp)) (kronConj_openWhiskerLeft_wireBase Y _ g₀ _)))
        (Fine.kronConj_openWhiskerRight _ _ _))
  have h1 := (Fine.mul_five_regroup ((CTY) (wireProj Y (e := e) ▷ (W0))) ((CTY) ((W0) ◁ wireProj Y (e := e)))
    ((CTY) (wireCross Y Pp)) (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))))
    (kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))))
    (kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)))).symm.trans hW
  have h1' := (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) hA.symm kS.symm) hS.symm) kB.symm).trans
    (h1.trans (congrArg₂ (· * ·) hA kB))
  have h2 := Fine.reix_mul_four_cancel _ _ _ _ _ h1'
  calc _ = hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)) *
        kronConj (Y.O.res.α g₀) (hostCabMat Y Pp) *
        (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) *
          hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e)) *
        hostCabMat Y Pp * hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hBB]
        exact (Fine.mul_five_split _ _ _ _ _ _).trans h2

include K in
/-- **The projection `α(e) ⊗ e` of the host beside its slot twist is idempotent** (the interchange law of the record
for the bimodule maps `e` and its slot twist). -/
theorem hostEEkMat_idem (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k)) :
    hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) *
        hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) =
      hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) := by
  have he := CellWordCode.he K
  have hEo := realNat_overL Y N R' X hO he
  have hEl := realNat_leftLin Y he
  have hKo := kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) he g₀
  have hKl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (kronConj (Y.O.res.α g₀) ((CTY) e)) :=
    Fine.leftLin_kronConj (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
      hEl
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have lB : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι)
      (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e)) :=
    Fine.leftLin_mul (leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2
      (Y.O.res.compPass_mul' _) hEl) (leftLin_openWhiskerRight hKl)
  have hBo : MatOverL X.L (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e)) :=
    (RecordDatum.openWhiskerRight_overL hKo).mul
      (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK _) hEo)
  have hEk : RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K) = realMat Y N R' X E hK hO _ hKo :=
    otwist_realNatAt Y N R' X E hK hO k g₀ hg₀ he (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)
  have hE0 : cellHostE Y N R' X E hK hO K = realMat Y N R' X E hK hO _ hEo := rfl
  have tB : RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
      (cellHostE Y N R' X E hK hO K) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) hBo := by
    rw [hEk, hE0]
    exact otensor_realMat Y N R' X E hK hO hKl hEl hKo hEo
  have i := RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) lB lB hBo hBo (hBo.mul hBo)
  have r : RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
        (cellHostE Y N R' X E hK hO K))
      (RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
        (cellHostE Y N R' X E hK hO K)) =
      RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
        (cellHostE Y N R' X E hK hO K) := by
    rw [RecordDatum.otensor_ocomp_obimod (RLaws) _ _ _ _ (RecordDatum.obimod_otwist (RLaws) k he₀) he₀,
      ← RecordDatum.otwist_ocomp (RLaws) k he₀.1, cellHostE_idem Y N R' X E hK hO K]
  exact RecordDatum.recordWordRealizeAtL_injective (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) (Fine.leftLin_mul lB lB) lB (hBo.mul hBo) hBo
    (i.symm.trans ((congrArg₂ (RecordDatum.ocomp (RLaws)) tB tB).symm.trans (r.trans tB)))

include K in
/-- **The involutivity of the crossings of the realized host at the base for a slot twist, from the two-pair symmetry
on the word of the realization list** (Lemmas 15.17 and 15.16): the base identity of `ofOrbit_hinv_of_base` at the
slot twist with old slot move `g₀` holds when the carried projection and the carried crossing satisfy the two-pair
identity at `g₀`. -/
theorem hinv_base_of_wireSymm
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    (hW : ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
        kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
        (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
          (CTY) (wireCross Y Pp) *
          ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
      (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otwist (RLaws) k (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
          (RecordDatum.otwist (RLaws) k⁻¹ (cellHostE Y N R' X E hK hO K)) pass))
        (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
          (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) pass) =
      RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) :=
  hinv_base_of_mat Y N R' X E hK hO K Pp pass hpass he₀ k g₀ hg₀
    (hmat_of_wireSymm Y Pp g₀ hW (hostEEkMat_idem Y N R' X E hK hO K he₀ k g₀ hg₀))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
