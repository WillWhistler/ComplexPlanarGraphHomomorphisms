module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBase
public import SymPlGH.Evaluation.Odd.Record.RecordChainReix
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The cable of the realized host is natural for slot twists of realized maps (Section 15)

See Section 15.

A square of the cable of the cut passages through the words of two realization lists with a map of the words is a
square of the transported matrices (`treeHostCab_square_mat`): the transport of the cable absorbs the transports of
the identity of the host on either side. The host beside the slot twist of a realized map, on either side, is the
realization of the slot conjugate of the transport of the map beside the host, read in pairs of coordinates
(`otensor_oid_otwist_realNatAt`, `otensor_otwist_realNatAt_oid`), and the record cable of the host through a word is
the realization of the cable of the cut passages (`letterCable_host_of_eq`). So the base cable is natural for the slot
twist of a realized map as soon as a map of the words of the realization lists, transported to the slot conjugate,
forms a square with the cables (`baseNat_otwist_realNatAt`); the instances are the projection, the product and the
passages through the letters of the wire (`baseNat_otwist_cellHostE`, `baseNat_otwist_cellHostMul`,
`baseNat_otwist_cellHostWirePass`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.TPk

without_info_trees
open scoped Notation.CTcompY

without_info_trees
open scoped Notation.cU

without_info_trees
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
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


/-- The transport of the identity of a word of the wire is the identity. -/
theorem cellTransport_id_wire {V : Detectors.Alpha.AWords (LObjY)} (hV : cellWireWords Y V) : (CTY) (𝟙 V) = 1 :=
  (congrArg (cellTransportE Y) ((Detectors.Alpha.Realized.realize_id (AlphY) _).trans (rproj_wire Y hV))).trans
    (cellTransportE_id_of_coiso Y (crWord ((AlphY).rword V)))

/-- **The transport of a tensor product of maps over the alphabet of the cell**, in the coordinates of the base word
of the tensor product: the right tensor rule of the transport of the first after the left tensor rule of the
transport of the second. -/
theorem cellTransport_tensorHom {U' V : Detectors.Alpha.AWords (LObjY)} (g : U' ⟶ V)
    {W W' : Detectors.Alpha.AWords (LObjY)} (h : W ⟶ W') :
    (CTY) (g ⊗ₘ h) = reix ((WAY) ((AlphY).rword U') ((AlphY).rword W)) ((WAY) ((AlphY).rword V) ((AlphY).rword W'))
      (openWhiskerRight _ ((CTY) g) *
        openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U'))) Y.O.sort Y.O.res.ι)
          ((CTY) h)) :=
  (Fine.reix_submatrix_symm _ _ _).symm.trans (congrArg (reix _ _) (cellPairMat_eq Y g h))

/-- The coordinates of the host beside the word of a list, as pairs. -/
abbrev hostWAL (U : Detectors.Alpha.AWords (LObjY)) (l : List Bool) :
    Fine.wordTy (YB) ((CBaseY) (U ⊗ wireListWord Y l)) ≃
      Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) (wireListWord Y l)) :=
  (WAY) ((AlphY).rword U) ((AlphY).rword (wireListWord Y l))

/-- The coordinates of the word of a list beside the host, as pairs. -/
abbrev hostWAR (U : Detectors.Alpha.AWords (LObjY)) (l : List Bool) :
    Fine.wordTy (YB) ((CBaseY) (wireListWord Y l ⊗ U)) ≃
      Fine.wordTy (YB) ((CBaseY) (wireListWord Y l)) × Fine.wordTy (YB) ((CBaseY) U) :=
  (WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U)

/-- The transport of the identity of the host beside the word of a list is the right tensor rule of the transport of
the identity of the host. -/
theorem cellTransport_id_hostWL (l : List Bool) :
    (CTY) (𝟙 (U ⊗ wireListWord Y l)) = reix (hostWAL Y U l) (hostWAL Y U l) (openWhiskerRight _ ((CTY) (𝟙 U))) :=
  (congrArg (CTY) (MonoidalCategory.id_tensorHom_id U (wireListWord Y l)).symm).trans
    ((cellTransport_tensorHom Y (𝟙 U) (𝟙 (wireListWord Y l))).trans (congrArg (reix _ _) ((congrArg (_ * ·)
      ((congrArg _ (cellTransport_id_wire Y (wireListWord_wire Y l))).trans
        (Fine.openWhiskerLeft_one
          (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))).1))).trans
      (Matrix.mul_one _))))

/-- The transport of the identity of the word of a list beside the host is the left tensor rule of the transport of
the identity of the host. -/
theorem cellTransport_id_hostWR (l : List Bool) :
    (CTY) (𝟙 (wireListWord Y l ⊗ U)) = reix (hostWAR Y U l) (hostWAR Y U l)
      (openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword (wireListWord Y l))))
        Y.O.sort Y.O.res.ι) ((CTY) (𝟙 U))) :=
  (congrArg (CTY) (MonoidalCategory.id_tensorHom_id (wireListWord Y l) U).symm).trans
    ((cellTransport_tensorHom Y (𝟙 (wireListWord Y l)) (𝟙 U)).trans
      (congrArg (reix _ _) ((congrArg (· * _) ((congrArg (openWhiskerRight _)
        (cellTransport_id_wire Y (wireListWord_wire Y l))).trans Fine.openWhiskerRight_one)).trans
          (Matrix.one_mul _))))

/-- **The transported squares of a cable** (Lemma 15.17): a square of cables of a word of the cell
through the words of two lists with a map of the words gives the square of the transported matrices, with
the left and the right tensor rules of the transport of the map; the transport of the cable absorbs the transports
of the identity of the host on either side. -/
theorem cab_square_mat {l l' : List Bool} (Cl : U ⊗ wireListWord Y l ⟶ wireListWord Y l ⊗ U)
    (Cl' : U ⊗ wireListWord Y l' ⟶ wireListWord Y l' ⊗ U) (ψ : wireListWord Y l ⟶ wireListWord Y l')
    (hS : (U ◁ ψ) ≫ Cl' = Cl ≫ (ψ ▷ U)) :
    (CTY) Cl' * reix (hostWAL Y U l) (hostWAL Y U l') (openWhiskerLeft (cU)
        ((CTY) ψ)) =
      reix (hostWAR Y U l) (hostWAR Y U l') (openWhiskerRight _ ((CTY) ψ)) *
        (CTY) Cl := by
  have aL : (CTY) Cl' *
      reix (hostWAL Y U l') (hostWAL Y U l') (openWhiskerRight _ ((CTY) (𝟙 U))) =
        (CTY) Cl' :=
    (congrArg ((CTY) Cl' * ·) (cellTransport_id_hostWL Y l').symm).trans
      (((CTcompY) (𝟙 _) _).symm.trans (congrArg (CTY) (Category.id_comp _)))
  have aR : reix (hostWAR Y U l) (hostWAR Y U l)
      (openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword (wireListWord Y l))))
        Y.O.sort Y.O.res.ι) ((CTY) (𝟙 U))) * (CTY) Cl =
        (CTY) Cl :=
    (congrArg (· * (CTY) Cl) (cellTransport_id_hostWR Y l).symm).trans
      (((CTcompY) _ (𝟙 _)).symm.trans (congrArg (CTY) (Category.comp_id _)))
  have hL : (CTY) (U ◁ ψ) = reix (hostWAL Y U l') (hostWAL Y U l') (openWhiskerRight _ ((CTY) (𝟙 U))) *
      reix (hostWAL Y U l) (hostWAL Y U l') (openWhiskerLeft (cU) ((CTY) ψ)) :=
    (congrArg (CTY) (MonoidalCategory.id_tensorHom U ψ).symm).trans ((cellTransport_tensorHom Y (𝟙 U) ψ).trans
      (Fine.reix_mul_reix _ _ _ _ _).symm)
  have hR : (CTY) (ψ ▷ U) = reix (hostWAR Y U l) (hostWAR Y U l') (openWhiskerRight _ ((CTY) ψ)) *
      reix (hostWAR Y U l) (hostWAR Y U l)
        (openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword (wireListWord Y l))))
          Y.O.sort Y.O.res.ι) ((CTY) (𝟙 U))) :=
    (congrArg (CTY) (MonoidalCategory.tensorHom_id ψ U).symm).trans ((cellTransport_tensorHom Y ψ (𝟙 U)).trans
      (Fine.reix_mul_reix _ _ _ _ _).symm)
  exact (congrArg (· * _) aL.symm).trans ((Matrix.mul_assoc _ _ _).trans
    ((congrArg ((CTY) Cl' * ·) hL.symm).trans (((CTcompY) _ _).symm.trans
      ((congrArg (CTY) hS).trans (((CTcompY) _ _).trans ((congrArg (· * _) hR).trans
        ((Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) aR))))))))

/-- **The transported squares of the cable of the cut passages** (Lemma 15.17). -/
theorem treeHostCab_square_mat {l l' : List Bool} (ψ : wireListWord Y l ⟶ wireListWord Y l')
    (hS : (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList l') = treeHostCab Y Pp (WireTree.ofList l) ≫ (ψ ▷ U)) :
    (CTY) (treeHostCab Y Pp (WireTree.ofList l')) * reix (hostWAL Y U l) (hostWAL Y U l') (openWhiskerLeft (cU)
        ((CTY) ψ)) =
      reix (hostWAR Y U l) (hostWAR Y U l') (openWhiskerRight _ ((CTY) ψ)) *
        (CTY) (treeHostCab Y Pp (WireTree.ofList l)) :=
  cab_square_mat Y _ _ ψ hS

/-- The coordinates of the host juxtaposed with a word identified with the record word of the word of the realization
list of a word `V`, on the base word of the host beside the word of the realization list. -/
abbrev twJL (V : Detectors.Alpha.AWords (LObjY)) {x : List (Fin (Rn).letters)}
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x) :
    WordIdx (Rn).letterDim (cellWord Y N R' X E U ++ x) ≃
      Fine.wordTy (YB) ((CBaseY) (U ⊗ wireListWord Y ((AlphY).rword V))) :=
  (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (cellWord Y N R' X E U ++ ·) hx.symm))).trans
    (jSrc Y N R' X E U (wireListWord Y ((AlphY).rword V)))

/-- The coordinates of a word identified with the record word of the word of the realization list of a word `V`
juxtaposed with the host, on the base word of the word of the realization list beside the host. -/
abbrev twJR (V : Detectors.Alpha.AWords (LObjY)) {x : List (Fin (Rn).letters)}
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x) :
    WordIdx (Rn).letterDim (x ++ cellWord Y N R' X E U) ≃
      Fine.wordTy (YB) ((CBaseY) (wireListWord Y ((AlphY).rword V) ⊗ U)) :=
  (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (· ++ cellWord Y N R' X E U) hx.symm))).trans
    (jSrc Y N R' X E (wireListWord Y ((AlphY).rword V)) U)

/-- The coordinates of the host beside the word of the realization list of a word `V`, as pairs of coordinates of
the host and of `V`. -/
abbrev twPairL (V : Detectors.Alpha.AWords (LObjY)) :
    Fine.wordTy (YB) ((CBaseY) (U ⊗ wireListWord Y ((AlphY).rword V))) ≃
      Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) V) :=
  (hostWAL Y U ((AlphY).rword V)).trans ((Equiv.refl _).prodCongr (rwordCast Y V).symm)

/-- The coordinates of the word of the realization list of a word `V` beside the host, as pairs of coordinates of
`V` and of the host. -/
abbrev twPairR (V : Detectors.Alpha.AWords (LObjY)) :
    Fine.wordTy (YB) ((CBaseY) (wireListWord Y ((AlphY).rword V) ⊗ U)) ≃
      Fine.wordTy (YB) ((CBaseY) V) × Fine.wordTy (YB) ((CBaseY) U) :=
  (hostWAR Y U ((AlphY).rword V)).trans ((rwordCast Y V).symm.prodCongr (Equiv.refl _))

/-- **The coordinates of the host juxtaposed with a word read as pairs**: along coordinates of the word compatible
with those of the record word of the word of its realization list. -/
theorem twPairL_coords (V : Detectors.Alpha.AWords (LObjY)) {x : List (Fin (Rn).letters)}
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V)) :
    (twJL Y N R' X E (U := U) V hx).trans (twPairL Y (U := U) V) =
      RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ex := by
  have s1 : (twJL Y N R' X E (U := U) V hx).trans (twPairL Y (U := U) V) =
      ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (cellWord Y N R' X E U ++ ·) hx.symm))).trans
        (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))))).trans
        ((Equiv.refl _).prodCongr (rwordCast Y V).symm) :=
    Equiv.ext fun _ => congrArg ((Equiv.refl _).prodCongr (rwordCast Y V).symm) (Equiv.apply_symm_apply _ _)
  refine s1.trans ((congrArg (fun e' => Equiv.trans e' ((Equiv.refl _).prodCongr (rwordCast Y V).symm))
    (RecordDatum.appendIdx_cast_right hx.symm _ _)).trans ?_)
  refine (congrArg (fun e' => Equiv.trans (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) e')
    ((Equiv.refl _).prodCongr (rwordCast Y V).symm)) cx).trans ?_
  exact Equiv.ext fun _ => Prod.ext rfl (Equiv.symm_apply_apply _ _)

/-- **The coordinates of a word juxtaposed with the host read as pairs**: along coordinates of the word compatible
with those of the record word of the word of its realization list. -/
theorem twPairR_coords (V : Detectors.Alpha.AWords (LObjY)) {x : List (Fin (Rn).letters)}
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V)) :
    (twJR Y N R' X E (U := U) V hx).trans (twPairR Y (U := U) V) =
      RecordDatum.appendIdx ex (cellWordEquiv Y N R' X E U) := by
  have s1 : (twJR Y N R' X E (U := U) V hx).trans (twPairR Y (U := U) V) =
      ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (· ++ cellWord Y N R' X E U) hx.symm))).trans
        (RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V)))
          (cellWordEquiv Y N R' X E U))).trans
        ((rwordCast Y V).symm.prodCongr (Equiv.refl _)) :=
    Equiv.ext fun _ => congrArg ((rwordCast Y V).symm.prodCongr (Equiv.refl _)) (Equiv.apply_symm_apply _ _)
  refine s1.trans ((congrArg (fun e' => Equiv.trans e' ((rwordCast Y V).symm.prodCongr (Equiv.refl _)))
    (RecordDatum.appendIdx_cast_left hx.symm _ _)).trans ?_)
  refine (congrArg (fun e' => Equiv.trans (RecordDatum.appendIdx e' (cellWordEquiv Y N R' X E U))
    ((rwordCast Y V).symm.prodCongr (Equiv.refl _))) cx).trans ?_
  exact Equiv.ext fun _ => Prod.ext (Equiv.symm_apply_apply _ _) rfl

/-- The slot conjugate of the transport of a map beside the host on the left, in pairs of coordinates. -/
abbrev twMatL {V W : Detectors.Alpha.AWords (LObjY)} (g : V ⟶ W) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :=
  reix (twPairL Y (U := U) V) (twPairL Y (U := U) W) (openWhiskerLeft (cU) (kronConj (Y.O.res.α g₀) ((CTY) g)))

/-- The slot conjugate of the transport of a map beside the host on the right, in pairs of coordinates. -/
abbrev twMatR {V W : Detectors.Alpha.AWords (LObjY)} (g : V ⟶ W) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :=
  reix (twPairR Y (U := U) V) (twPairR Y (U := U) W)
    (openWhiskerRight (Fine.wordTy (YB) ((CBaseY) U)) (kronConj (Y.O.res.α g₀) ((CTY) g)))

include E hK hO in
/-- The slot conjugate of the transport of an actual map beside the host on the left is over the field of the
record. -/
theorem twMatL_overL {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) : MatOverL X.L (twMatL Y (U := U) g g₀) := by
  have hc := kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) hg g₀
  have hA0 := RecordDatum.openWhiskerLeft_overL X.conj X.hconj
    (compPass_wireBase_overL Y N R' X E hK ((AlphY).rword U)) hc
  exact fun _ _ => hA0 _ _

include hO in
/-- The slot conjugate of the transport of an actual map beside the host on the right is over the field of the
record. -/
theorem twMatR_overL {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) : MatOverL X.L (twMatR Y (U := U) g g₀) := by
  have hc := kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) hg g₀
  have hB0 := RecordDatum.openWhiskerRight_overL (T := Fine.wordTy (YB) ((CBaseY) U)) hc
  exact fun _ _ => hB0 _ _

/-- **The host beside the slot twist of a realized map, on the left**, is the realization of the slot conjugate of
the transport of the map beside the host, in the coordinates of the host beside the words of the realization lists. -/
theorem otensor_oid_otwist_realNatAt (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W))
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (hy : cellWord Y N R' X E (wireListWord Y ((AlphY).rword W)) = y)
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V))
    (cy : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword W))) = ey.trans (rwordCast Y W)) :
    RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
        (RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO g hg ex ey)) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (twJL Y N R' X E (U := U) V hx)
        (twJL Y N R' X E (U := U) W hy) hK (oldUnitCol_overL Y N R' X hO)
        (twMatL_overL Y N R' X E hK hO (U := U) hg g₀) := by
  have hcl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (kronConj (Y.O.res.α g₀) ((CTY) g)) :=
    Fine.leftLin_kronConj (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
      (realNat_leftLin Y hg)
  have hc := kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) hg g₀
  have hA0 := RecordDatum.openWhiskerLeft_overL X.conj X.hconj
    (compPass_wireBase_overL Y N R' X E hK ((AlphY).rword U)) hc
  have rψ := otwist_realNatAt Y N R' X E hK hO k g₀ hg₀ hg ex ey
  have s2 := oid_otensor_realizeAtL Y N R' X E hK hO ((AlphY).rword U) ex ey hcl hc
  have s3 : RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
      (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ex)
      (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ey) hK (oldUnitCol_overL Y N R' X hO) hA0 =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        ((twJL Y N R' X E (U := U) V hx).trans (twPairL Y (U := U) V))
        ((twJL Y N R' X E (U := U) W hy).trans (twPairL Y (U := U) W)) hK (oldUnitCol_overL Y N R' X hO) hA0 :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
      (twPairL_coords Y N R' X E V hx ex cx).symm (twPairL_coords Y N R' X E W hy ey cy).symm rfl _ _
  have s4 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (twJL Y N R' X E (U := U) V hx) (twJL Y N R' X E (U := U) W hy)
    (twPairL Y (U := U) V) (twPairL Y (U := U) W) hA0 (twMatL_overL Y N R' X E hK hO (U := U) hg g₀)
  exact (congrArg (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))) rψ).trans
    (s2.trans (s3.trans s4.symm))

/-- **The slot twist of a realized map beside the host, on the right**, is the realization of the slot conjugate of
the transport of the map beside the host, in the coordinates of the words of the realization lists beside the
host. -/
theorem otensor_otwist_realNatAt_oid (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W))
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (hy : cellWord Y N R' X E (wireListWord Y ((AlphY).rword W)) = y)
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V))
    (cy : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword W))) = ey.trans (rwordCast Y W)) :
    RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO g hg ex ey))
        (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U)) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (twJR Y N R' X E (U := U) V hx)
        (twJR Y N R' X E (U := U) W hy) hK (oldUnitCol_overL Y N R' X hO)
        (twMatR_overL Y N R' X hO (U := U) hg g₀) := by
  have hc := kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) hg g₀
  have hB0 := RecordDatum.openWhiskerRight_overL (T := Fine.wordTy (YB) ((CBaseY) U)) hc
  have rψ := otwist_realNatAt Y N R' X E hK hO k g₀ hg₀ hg ex ey
  have s2 := RecordDatum.otensor_oid_recordWordRealizeAtL (RLaws) (Cfc) ex ey (cellWordEquiv Y N R' X E U)
    (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO) hc
  have s3 : RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
      (RecordDatum.appendIdx ex (cellWordEquiv Y N R' X E U))
      (RecordDatum.appendIdx ey (cellWordEquiv Y N R' X E U)) hK (oldUnitCol_overL Y N R' X hO) hB0 =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        ((twJR Y N R' X E (U := U) V hx).trans (twPairR Y (U := U) V))
        ((twJR Y N R' X E (U := U) W hy).trans (twPairR Y (U := U) W)) hK (oldUnitCol_overL Y N R' X hO) hB0 :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
      (twPairR_coords Y N R' X E V hx ex cx).symm (twPairR_coords Y N R' X E W hy ey cy).symm rfl _ _
  have s4 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (twJR Y N R' X E (U := U) V hx) (twJR Y N R' X E (U := U) W hy)
    (twPairR Y (U := U) V) (twPairR Y (U := U) W) hB0 (twMatR_overL Y N R' X hO (U := U) hg g₀)
  exact (congrArg (fun f => RecordDatum.otensor (RLaws) f (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U)))
    rψ).trans (s2.trans (s3.trans s4.symm))

/-- **The record cable of a word of the cell through a word identified with the record word of the word of a
realization list** is the realization of a cable of the word through the word of the list, when the record cable through
the record words of the words of all lists is the realization of the cable. -/
theorem letterCable_of_eq_cab (e₀ : (Rn).OMap (cellHostWord Y N R' X E U) (cellHostWord Y N R' X E U))
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (cab : ∀ l : List Bool, U ⊗ wireListWord Y l ⟶ wireListWord Y l ⊗ U)
    (hcab : ∀ l, (cab l).hom ∈ (EActY).actual)
    (hrec : ∀ l, RecordDatum.letterCable (RLaws) e₀ pass (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (cab l) (hcab l) (jSrc Y N R' X E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U))
    (V : Detectors.Alpha.AWords (LObjY))
    {x : List (Fin (Rn).letters)} (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x) :
    RecordDatum.letterCable (RLaws) e₀ pass x =
      realNatAt Y N R' X E hK hO (cab ((AlphY).rword V)) (hcab _) (twJL Y N R' X E (U := U) V hx)
        (twJR Y N R' X E (U := U) V hx) :=
  (RecordDatum.letterCable_congr_list _ pass hx).trans
    ((congrArg (RecordDatum.ocast (Rn) _ _) (hrec _)).trans (ocast_realNatAt Y N R' X E hK hO _ _ _ _ _ _))

include K in
/-- **The record cable of the realized host through a word identified with the record word of the word of a
realization list** is the realization of the cable of the cut passages through the word of the list. -/
theorem letterCable_host_of_eq
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b) (V : Detectors.Alpha.AWords (LObjY))
    {x : List (Fin (Rn).letters)} (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x) :
    RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass x =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)))
        (hostCable_actual Y K Pp _) (twJL Y N R' X E (U := U) V hx) (twJR Y N R' X E (U := U) V hx) :=
  letterCable_of_eq_cab Y N R' X E hK hO _ pass (fun l => treeHostCab Y Pp (WireTree.ofList l))
    (hostCable_actual Y K Pp) (letterCable_hostCable Y N R' X E hK hO K Pp pass hpass) V hx

/-- **A cable of a word of the cell is natural for the slot twist of a realized map** (Section 15): for a cable of
the word through the words of the lists of letters of the wire whose realization is the record cable, an actual map
`g : V → W` over the alphabet of the cell realized in coordinates compatible with those of the record words of the words
of the realization lists, and a map `ψ` of these words whose transport is the slot conjugate of the transport of `g`
and which forms a square with the cables. -/
theorem baseNat_otwist_realNatAt_of_cab (e₀ : (Rn).OMap (cellHostWord Y N R' X E U) (cellHostWord Y N R' X E U))
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (cab : ∀ l : List Bool, U ⊗ wireListWord Y l ⟶ wireListWord Y l ⊗ U)
    (hcab : ∀ l, (cab l).hom ∈ (EActY).actual)
    (hrec : ∀ l, RecordDatum.letterCable (RLaws) e₀ pass (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (cab l) (hcab l) (jSrc Y N R' X E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U))
    (he₀ : (Rn).OBimod (RLaws) e₀) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W))
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (hy : cellWord Y N R' X E (wireListWord Y ((AlphY).rword W)) = y)
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V))
    (cy : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword W))) = ey.trans (rwordCast Y W))
    (hφ : (Rn).OBimod (RLaws) (realNatAt Y N R' X E hK hO g hg ex ey))
    (ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W))
    (hψ : (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)))
    (hS : (U ◁ ψ) ≫ cab ((AlphY).rword W) = cab ((AlphY).rword V) ≫ (ψ ▷ U)) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) e₀) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO g hg ex ey))) := by
  have hcl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (kronConj (Y.O.res.α g₀) ((CTY) g)) :=
    Fine.leftLin_kronConj (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
      (realNat_leftLin Y hg)
  have hCx := hcab ((AlphY).rword V)
  have hCy := hcab ((AlphY).rword W)
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have hG := leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2 (Y.O.res.compPass_mul' _) hcl
  have hA := twMatL_overL Y N R' X E hK hO (U := U) hg g₀
  have hB := twMatR_overL Y N R' X hO (U := U) hg g₀
  have hMx := realNat_overL Y N R' X hO hCx
  have hMy := realNat_overL Y N R' X hO hCy
  have lA : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (twMatL Y (U := U) g g₀) := leftLin_reix hG _ _
  have lB : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (twMatR Y (U := U) g g₀) :=
    leftLin_reix (leftLin_openWhiskerRight hcl) _ _
  have hsq : (CTY) (cab ((AlphY).rword W)) * twMatL Y (U := U) g g₀ =
      twMatR Y (U := U) g g₀ * (CTY) (cab ((AlphY).rword V)) := by
    have h := cab_square_mat Y _ _ ψ hS
    have eL : reix (hostWAL Y U ((AlphY).rword V)) (hostWAL Y U ((AlphY).rword W)) (openWhiskerLeft (cU) ((CTY) ψ)) =
        twMatL Y (U := U) g g₀ :=
      (congrArg (fun M => reix (hostWAL Y U ((AlphY).rword V)) (hostWAL Y U ((AlphY).rword W))
        (openWhiskerLeft (cU) M)) hψ).trans
        ((congrArg (reix (hostWAL Y U ((AlphY).rword V)) (hostWAL Y U ((AlphY).rword W)))
          (Fine.openWhiskerLeft_reix _ _ _ _)).trans (Fine.reix_reix _ _ _ _ _))
    have eR : reix (hostWAR Y U ((AlphY).rword V)) (hostWAR Y U ((AlphY).rword W))
        (openWhiskerRight (Fine.wordTy (YB) ((CBaseY) U)) ((CTY) ψ)) = twMatR Y (U := U) g g₀ :=
      (congrArg (fun M => reix (hostWAR Y U ((AlphY).rword V)) (hostWAR Y U ((AlphY).rword W))
        (openWhiskerRight (Fine.wordTy (YB) ((CBaseY) U)) M)) hψ).trans
        ((congrArg (reix (hostWAR Y U ((AlphY).rword V)) (hostWAR Y U ((AlphY).rword W)))
          (Fine.openWhiskerRight_reix _ _ _)).trans (Fine.reix_reix _ _ _ _ _))
    exact (congrArg (_ * ·) eL.symm).trans (h.trans (congrArg (· * _) eR))
  exact RecordDatum.cabNat_of_realized (L := X.L) (Rr := Rn) (laws := RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) he₀ hp (RecordDatum.obimod_otwist (RLaws) k hφ) (twJL Y N R' X E (U := U) V hx)
    (twJR Y N R' X E (U := U) V hx) (twJL Y N R' X E (U := U) W hy) (twJR Y N R' X E (U := U) W hy) hMx hMy hA hB
    (realNat_leftLin Y hCx) (realNat_leftLin Y hCy) lA lB (hMy.mul hA) (hB.mul hMx)
    (letterCable_of_eq_cab Y N R' X E hK hO e₀ pass cab hcab hrec V hx)
    (letterCable_of_eq_cab Y N R' X E hK hO e₀ pass cab hcab hrec W hy)
    (otensor_oid_otwist_realNatAt Y N R' X E hK hO k g₀ hg₀ hg ex ey hx hy cx cy)
    (otensor_otwist_realNatAt_oid Y N R' X E hK hO k g₀ hg₀ hg ex ey hx hy cx cy) hsq

include K in
/-- **The base cable of the realized host is natural for the slot twist of a realized map**
(Section 15): for an actual map `g : V → W` over the alphabet of the cell realized in coordinates compatible with
those of the record words of the words of the realization lists, and a map `ψ` of these words whose transport is the
slot conjugate of the transport of `g` and which forms a square with the cables of the cut passages. -/
theorem baseNat_otwist_realNatAt
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W))
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (hy : cellWord Y N R' X E (wireListWord Y ((AlphY).rword W)) = y)
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V))
    (cy : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword W))) = ey.trans (rwordCast Y W))
    (hφ : (Rn).OBimod (RLaws) (realNatAt Y N R' X E hK hO g hg ex ey))
    (ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W))
    (hψ : (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)))
    (hS : (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword W)) =
      treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ U)) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K)) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO g hg ex ey))) :=
  baseNat_otwist_realNatAt_of_cab Y N R' X E hK hO (cellHostE Y N R' X E hK hO K) pass
    (fun l => treeHostCab Y Pp (WireTree.ofList l)) (hostCable_actual Y K Pp)
    (letterCable_hostCable Y N R' X E hK hO K Pp pass hpass) he₀ hp k g₀ hg₀ hg ex ey hx hy cx cy hφ ψ hψ hS

include K in
/-- **The base cable of the realized host is natural for the slot twist of its projection**
(Section 15), given a map of the word of the realization list of the host whose transport is the slot conjugate of
the transport of the projection and which forms a square with the cable of the cut passages. -/
theorem baseNat_otwist_cellHostE
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    (ψ : wireListWord Y ((AlphY).rword U) ⟶ wireListWord Y ((AlphY).rword U))
    (hψ : (CTY) ψ = reix (rwordCast Y U).symm (rwordCast Y U).symm (kronConj (Y.O.res.α g₀) ((CTY) e)))
    (hS : (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U)) =
      treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U)) ≫ (ψ ▷ U)) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K)) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))) :=
  baseNat_otwist_realNatAt Y N R' X E hK hO K Pp pass hpass he₀ hp k g₀ hg₀ (CellWordCode.he K)
    (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U) (cellWord_wireListWord_rword Y N R' X E U)
    (cellWord_wireListWord_rword Y N R' X E U) (cellWordEquiv_wireListWord_rword Y N R' X E U)
    (cellWordEquiv_wireListWord_rword Y N R' X E U) he₀ ψ hψ hS

/-- The record word of the word of the realization list of a tensor product is the juxtaposition of the record
words. -/
theorem cellWord_wireListWord_tensor (A B : Detectors.Alpha.AWords (LObjY)) :
    cellWord Y N R' X E (wireListWord Y ((AlphY).rword (A ⊗ B))) = cellWord Y N R' X E A ++ cellWord Y N R' X E B :=
  (congrArg (List.map (cw)) (rword_wireListWord Y ((AlphY).rword (A ⊗ B)))).trans
    (List.map_append (f := cw) (l₁ := (AlphY).rword A) (l₂ := (AlphY).rword B))

/-- **The coordinates of a juxtaposition of record words are compatible with those of the record word of the word
of the realization list of the tensor product.** -/
theorem cellWordEquiv_wireListWord_tensor (A B : Detectors.Alpha.AWords (LObjY)) :
    (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (cellWord_wireListWord_tensor Y N R' X E A B).symm)).trans
        (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword (A ⊗ B)))) =
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E A) (cellWordEquiv Y N R' X E B)).trans
        ((WAY) ((AlphY).rword A) ((AlphY).rword B)).symm).trans (rwordCast Y (A ⊗ B)) :=
  Fine.equiv_cast_trans_of_eq _ (congrArg (WordIdx (Rn).letterDim)
    (List.map_append (f := cw) (l₁ := (AlphY).rword A) (l₂ := (AlphY).rword B)).symm)
    (congrArg (WordIdx (Rn).letterDim) (cellWord_wireListWord_rword Y N R' X E (A ⊗ B)).symm) _ _ _ _
    (appendIdx_cellWordEquiv Y N R' X E A B) (cellWordEquiv_wireListWord_rword Y N R' X E (A ⊗ B))

include K in
/-- **The base cable of the realized host is natural for the slot twist of its product**
(Section 15), given a map of the words of the realization lists whose transport is the slot conjugate of the
transport of the unscaled product and which forms a square with the cables of the cut passages. -/
theorem baseNat_otwist_cellHostMul
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    (ψ : wireListWord Y ((AlphY).rword (U ⊗ U)) ⟶ wireListWord Y ((AlphY).rword U))
    (hψ : (CTY) ψ = reix (rwordCast Y (U ⊗ U)).symm (rwordCast Y U).symm (kronConj (Y.O.res.α g₀) ((CTY) mu)))
    (hS : (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U)) =
      treeHostCab Y Pp (WireTree.ofList ((AlphY).rword (U ⊗ U))) ≫ (ψ ▷ U)) (hNm : CellNatural Y N R' X E mu) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K)) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (cellHostMul Y N R' X E hK hO K))) := by
  have hφ : (Rn).OBimod (RLaws) (realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)) :=
    (congrArg (fun f => (Rn).OBimod (RLaws) f) (realNatAt_mul_eq_ocast Y N R' X E hK hO K)).mpr
      (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO (CellWordCode.hmu K) hNm))
  have hn := baseNat_otwist_realNatAt Y N R' X E hK hO K Pp pass hpass he₀ hp k g₀ hg₀ (CellWordCode.hmu K)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)
    (cellWord_wireListWord_tensor Y N R' X E U U) (cellWord_wireListWord_rword Y N R' X E U)
    (cellWordEquiv_wireListWord_tensor Y N R' X E U U) (cellWordEquiv_wireListWord_rword Y N R' X E U) hφ ψ hψ hS
  have ht := RecordDatum.obimod_otwist (RLaws) k hφ
  have e1 : RecordDatum.otwist (RLaws) k (cellHostMul Y N R' X E hK hO K) =
      X.ι K.a_field.choose • RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)) :=
    RecordDatum.otwist_smul (RLaws) k _ _
  rw [e1, RecordDatum.wordRd_smul (RLaws) _ ht (obimod_smul _ ht)]
  exact hn.smul _

include K in
/-- **The base cable of the realized host is natural for the slot twist of its passage through a letter of the
wire** (Section 15), given a map of the words of the realization lists whose transport is the slot
conjugate of the transport of the cut passage and which forms a square with the cables of the cut passages. -/
theorem baseNat_otwist_cellHostWirePass
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k)) (b : Bool)
    (ψ : wireListWord Y ((AlphY).rword (U ⊗ wireLetterWord Y b)) ⟶
      wireListWord Y ((AlphY).rword (wireLetterWord Y b ⊗ U)))
    (hψ : (CTY) ψ = reix (rwordCast Y (U ⊗ wireLetterWord Y b)).symm (rwordCast Y (wireLetterWord Y b ⊗ U)).symm
      (kronConj (Y.O.res.α g₀) ((CTY) (cellPassMap Y Pp b))))
    (hS : (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword (wireLetterWord Y b ⊗ U))) =
      treeHostCab Y Pp (WireTree.ofList ((AlphY).rword (U ⊗ wireLetterWord Y b))) ≫ (ψ ▷ U)) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K)) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (pass (cw b)))) := by
  rw [hpass b]
  exact baseNat_otwist_realNatAt Y N R' X E hK hO K Pp pass hpass he₀ hp k g₀ hg₀ (cellPassMap_actual Y K Pp b)
    (passSrcIdx Y N R' X E U b) (passTgtIdx Y N R' X E U b) (cellWord_wireListWord_tensor Y N R' X E U _)
    (cellWord_wireListWord_tensor Y N R' X E _ U) (cellWordEquiv_wireListWord_tensor Y N R' X E U _)
    (cellWordEquiv_wireListWord_tensor Y N R' X E _ U) ((congrArg (fun f => (Rn).OBimod (RLaws) f) (hpass b)).mp (hp (cw b))) ψ hψ hS

end RNatCell

end SymPlGH.Evaluation.Odd.Record
