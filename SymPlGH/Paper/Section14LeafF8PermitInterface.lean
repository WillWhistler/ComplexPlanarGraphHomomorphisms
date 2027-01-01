module

public import SymPlGH.Paper.Section14LeafF8RoutePerm
public import SymPlGH.Paper.Section14LeafF8Decoder
public import SymPlGH.Even.Direct.Route.RouteFrameOp

/-!
# The permitted lists of the leaf of `F₈` at the route: the statements of the two halves (Section 14)

"A leaf with two lists": the permitted lists of the readout `k_f` of the constant weight at the half-degree one, on the
numbers of the wires `D_{c₁}` and `D_{c₃}`, are the two reflections `r₀(K) = -K` and `r₁(K) = 2 - K`, read against a
regular list. This file fixes the objects in which the statement is read and states, as propositions, the facts that
the computation combines.

The objects:

* `IsRegular τ`: a tuple of the full frame of the route is regular when its fused points are distinct, so that on the
  slots of every sort it is a bijection onto the points of the code of the sort;
* `slotNum τ v k`: the number in `ℤ/4` read by the tuple `τ` at the `k`-th slot of the copy `D_v`;
* `moveTuple g τ`: the tuple `τ` moved by the slot permutation `g`;
* `copyTuple u τ`: the tuple `τ` moved by the copy permutation of the slots of `u` and relabelled by `u`;
* `IsDecoderCoupon m k`: the coupon `k` of the untyped signature of the route is the occurrence of the decoder of the
  normalized state `m` on its type.

The facts on the regular lists and the copies (`RegularNumbering`, `ExchangeOnRegular`, `CopyMoveOnRegular`), and the
statement of the leaf (`LeafColumnLists`): at every block at which the decoder coupon has a nonzero column there is a
regular list `τ` such that the restrictions to the copies `D_{c₁}`, `D_{c₃}` of the lists of the nonzero columns there
are exactly the lists `k ↦ slotNum⁻¹ (r (slotNum k))` for `r = r₀` and for `r = r₁`, the same reflection on both
copies; the permitted lists at a class are their union over the blocks of the class (`mem_permittedAt_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped Matrix

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The tuples of the full frame and their numbers -/

/-- The tuples of the full frame of the route: a point of the code of its sort at every slot. -/
abbrev Tup := (routeFamily X).Tup (routeSort X)

/-- **A regular tuple**: its fused points are distinct. On the slots of each sort it is then a bijection onto the
points of the code of the sort, every sort having as many slots as points. -/
def IsRegular (τ : Tup X) : Prop :=
  Function.Injective fun i => (⟨routeSort X i, τ i⟩ : (routeFamily X).Pt)

/-- **The number read by a tuple at a slot of a copy** `D_v`: the class of the point at the `k`-th slot of the sort of
`D_v`, read in `ℤ/4`. -/
def slotNum (τ : Tup X) (v : ClassVariant D DL DR C)
    (k : Fin ((routeFamily X).slotCount (routeSort X) (.inl v))) : ZMod 4 :=
  classNum DR.control.conjugate
    (cast (congrArg (routeFamily X).X (slotEquiv (routeSort X) (.inl v) k).2)
      (τ (slotEquiv (routeSort X) (.inl v) k).1))

/-- The slot permutations keep the sorts. -/
theorem sort_slotPerm_symm (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (i : Fin _) :
    routeSort X ((slotPerm (routeSort X) g).symm i) = routeSort X i := by
  have h := slotSigma_symm_sort (routeSort X)
    ⟨(slotSigma (routeSort X) ((slotPerm (routeSort X) g).symm i)).1,
      g _ (slotSigma (routeSort X) ((slotPerm (routeSort X) g).symm i)).2⟩
  rw [← slotPerm_apply, Equiv.apply_symm_apply, slotSigma_fst] at h
  exact h.symm

/-- **The tuple moved by a slot permutation**: the point of the slot `g⁻¹ i` at the slot `i`. -/
def moveTuple (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (τ : Tup X) : Tup X :=
  fun i => cast (congrArg (routeFamily X).X (sort_slotPerm_symm X g i)) (τ ((slotPerm (routeSort X) g).symm i))

/-- The count law of the copies of the full frame. -/
abbrev hcount := slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)

/-- The copy permutation of the slots moves the sorts by the relabelling. -/
theorem sort_copySlotPerm_symm (u : Equiv.Perm (ClassVariant D DL DR C)) (i : Fin _) :
    LocalCode.relabel u (routeSort X ((copySlotPerm (routeSort X) (hcount X) u).symm i)) = routeSort X i := by
  rw [← sort_copySlotPerm (routeSort X) (hcount X) u, Equiv.apply_symm_apply]

/-- **The tuple moved by the copies of `u`**: at the slot `i` the point of the slot `u⁻¹ i` of the copy permutation,
relabelled by `u` (the point `x` of `D_v` read as the point `x` of `D_(u v)`). -/
def copyTuple (u : Equiv.Perm (ClassVariant D DL DR C)) (τ : Tup X) : Tup X :=
  fun i => cast (congrArg (routeFamily X).X (sort_copySlotPerm_symm X u i))
    (relabelPt (routeCodes X) u ⟨routeSort X ((copySlotPerm (routeSort X) (hcount X) u).symm i),
      τ ((copySlotPerm (routeSort X) (hcount X) u).symm i)⟩).2

/-! ## The facts on the regular lists and the copies -/

/-- **A regular tuple numbers the slots of every copy bijectively.** -/
def RegularNumbering : Prop :=
  ∀ τ : Tup X, IsRegular X τ → ∀ v, Function.Bijective (slotNum X τ v)

/-- **The slot exchange moves a regular tuple**, up to a phase: the exchange of a slot permutation `g` sends the base
vector of a regular tuple `τ` to a phase times the base vector of `moveTuple g τ`. -/
def ExchangeOnRegular : Prop :=
  ∀ (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (τ : Tup X), IsRegular X τ →
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (routeFamily X).slotExchange (routeSort X) g *ᵥ Pi.single τ 1 = ζ • Pi.single (moveTuple X g τ) 1

/-- **The copy move of a lift moves a regular tuple**, up to a phase: the move of the copies of `u` (which the twist
`routeTwist` compresses) sends the base vector of a regular tuple `τ` to a phase times the base vector of
`copyTuple u τ`, on the fused cables of the tuples, at the lifts `u` given by the permutations of the letters (`routePerm`). -/
def CopyMoveOnRegular : Prop :=
  ∀ (x : Letter) (τ : Tup X), IsRegular X τ →
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      copyMove (routeCodes X) (routeSort X) (hcount X) (routePerm X x) *ᵥ
          Pi.single ((routeFamily X).sectorEmb (routeSort X) τ) 1 =
        ζ • Pi.single ((routeFamily X).sectorEmb (routeSort X) (copyTuple X (routePerm X x) τ)) 1

/-- **The fused crossing of the route is monomial on distinct points**: the crossing of two distinct fused points is
a multiple of their swap (a phase, the crossing being unitary). This is the property of the exchanges of the entrance
from which the facts on the regular lists and the copies are derived. -/
def Mono : Prop :=
  ∀ p q : (routeFamily X).Pt × (routeFamily X).Pt, p.1 ≠ p.2 → (routeFamily X).fusedCross q p ≠ 0 → q = (p.2, p.1)

/-! ## The statement of the leaf -/

/-- **The decoder coupon**: the coupon `k` of the untyped signature of the route is a coupon of the datum of the route
whose words are the type of the decoder of the normalized state `m` of the shore `R` (no input, the field word of the
decoder followed by the strand `A_R`), and whose table is the entry of the decoder. -/
def IsDecoderCoupon (m : NormalState D period true)
    (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons) : Prop :=
  ∃ h : k.val < (routeDatumAt X (routeTyping X)).coupons,
    (routeDatumAt X (routeTyping X)).couponWords ⟨k.val, h⟩ =
        (([] : Word), (routeTableInputs X).fieldWord true m ++ [((routeTable X (routeTyping X)).L.strand true, false)]) ∧
      ∀ o i, (routeDatumAt X (routeTyping X)).couponTable ⟨k.val, h⟩ o i =
        (routeTable X (routeTyping X)).alphabet.coupon
          (EvenTableInputs.labelNumber (.fieldDecoder true m : TableLabel (TableBank DL DR) (NormalState D period)
            (SeedCat D period))) [] ((routeTableInputs X).fieldWord true m ++
              [((routeTable X (routeTyping X)).L.strand true, false)]) o i

/-- The lifted letters of the route on the letters of its untyped datum. -/
abbrev lifted := routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

/-- **The permitted lists of a coupon of the route at a class** (Section 14.10). -/
abbrev permittedAt (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons) (β : (lifted X).ExtClass M) :
    Set (routeTDatum X).Perms :=
  (lifted X).permitted M (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) (routeReaders X)
    ((lifted X).liftedReader (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) k β

/-- **The list of a reflection on a copy, read against a regular tuple**: the slot permutation of `D_v` that moves the
slot of number `K` to the slot of number `r K`. -/
def reflectionList (τ : Tup X) (v : ClassVariant D DL DR C) (hτ : Function.Bijective (slotNum X τ v))
    (r : ZMod 4 → ZMod 4) (hr : Function.Bijective r) :
    Equiv.Perm (Fin ((routeFamily X).slotCount (routeSort X) (.inl v))) :=
  ((Equiv.ofBijective _ hτ).trans (Equiv.ofBijective r hr)).trans (Equiv.ofBijective _ hτ).symm

theorem r₀_bijective : Function.Bijective Examples14.r₀ := by
  unfold Examples14.r₀; decide

theorem r₁_bijective : Function.Bijective Examples14.r₁ := by
  unfold Examples14.r₁; decide

/-- **A nonzero column of a coupon of the route** (Section 14.10): the coupon `k` at the right lift `ρ` with the list
`g` has a nonzero column at the first matrix unit of the block `c` of its input. -/
abbrev columnNonzero (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (g : (routeTDatum X).Perms) (c : Fin M.blocks) : Prop :=
  twColumnNonzero (routeTDatum X) (routeTD_laws X (routeTyping X)) (lifted X)
    (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTwist X (routeTyping X)) (routeReaders X)
    ((lifted X).liftedReader (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) M k ρ
    g c

/-- **The permitted lists are the lists of the nonzero columns at the blocks of the class.** -/
theorem mem_permittedAt_iff (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons) (β : (lifted X).ExtClass M) (g : (routeTDatum X).Perms) :
    g ∈ permittedAt X M k β ↔
      ∃ c ∈ (LiftedLetters.ExtClass.word ((routeSignature (routeDatumAt X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).input k) β).blocks,
        columnNonzero X M k β.lift g c :=
  Iff.rfl

/-- **The leaf has two lists at each nonzero column of the route** (Section 14, "A leaf with two lists"): for the
normalized state `m` of the shore `R`, at every Morita lines `M`, every decoder coupon `k` of `m`, every right lift `ρ`
and every block `c` at which some list has a nonzero column, there is a regular tuple `τ` (the list read by the block)
such that the restrictions to the copies `D_{c₁}`, `D_{c₃}` (`c_t` the variant of the source `t`) of the lists with a
nonzero column at `c` are exactly the two pairs of lists of the reflections `r₀(K) = -K` and `r₁(K) = 2 - K` read
against `τ`, the same reflection on both copies. The permitted lists at a class are the union of these over the blocks
of the class (`mem_permittedAt_iff`). -/
def LeafColumnLists (m : NormalState D period true) (t₁ t₃ : NativeSourceUnit period phasePeriod) : Prop :=
  ∀ (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons), IsDecoderCoupon X m k →
    ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin M.blocks), (∃ g, columnNonzero X M k ρ g c) →
    ∃ (τ : Tup X) (_ : IsRegular X τ) (b₁ : Function.Bijective (slotNum X τ (sourceVariant D DL DR C t₁)))
      (b₃ : Function.Bijective (slotNum X τ (sourceVariant D DL DR C t₃))),
      {p | ∃ g, columnNonzero X M k ρ g c ∧
          p = (g (.inl (sourceVariant D DL DR C t₁)), g (.inl (sourceVariant D DL DR C t₃)))} =
        {(reflectionList X τ _ b₁ Examples14.r₀ r₀_bijective, reflectionList X τ _ b₃ Examples14.r₀ r₀_bijective),
          (reflectionList X τ _ b₁ Examples14.r₁ r₁_bijective, reflectionList X τ _ b₃ Examples14.r₁ r₁_bijective)}

end SymPlGH.Paper.LeafF8.Permit
