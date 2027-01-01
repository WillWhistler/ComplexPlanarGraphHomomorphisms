module

public import SymPlGH.Even.Direct.Route.RouteTableLeafL
public import SymPlGH.Even.Direct.Typed.TypedStripVanish
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateLaws
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands
public import SymPlGH.Paper.Section14RecordPlusEntryEvalCarries
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsWords

/-!
# The links of the typed leaves of the island cores of `D⁺`, and the vanishing of its leaves and strips off their
diagonals (Section 14.10; Lemma 14.37)

A leaf of an island core of the route, read in `D⁺`, is the enlarged leaf of its shore over the datum of `D⁺`, at the
rail coupons of the route (`plusOld_kitLeaf`); a strip is the read gate of its far word over the datum of `D⁺`
(`plusOld_kitStrip`). At every right lift, the typed image of a leaf at the typed datum of `D⁺` has the links of a typed
leaf and is compatible on its diagonal (`plusIslandLeaf_linksCompat`, `plusIslandTableI_leaf_linksCompat`), the letters
of its target unsummed: its passages are the typed rail coupons of the route, which pass their travelling letter at its
slot off the summed letters, its read cups are occurrences, and its caps carry.

A leaf node of the private expression whose target letters are unsummed vanishes off its diagonal
(`plusIslandLeaf_vanish`), and a strip node vanishes off the diagonal of its read cup (`plusIslandStrip_vanish`): its
typed image vanishes off its strands and is blind to the summed letters, so it vanishes where it is not compatible, and
it is compatible only on its diagonal (the leaf facts; the links of a read gate). The far word of a strip is a word of
old letters, so no premise on summed letters is needed there.

The arguments are those of the route, for any carrying coupons under which the
typed read cups of the letters of a leaf carry nothing and any coupon outputs under which the typed rail coupons pass
their travelling letter (`typedLeafCast_linksCompatOf`, `typedLeafCast_vanishOf`, `typedStrip_vanishOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed leaves at any carrying coupons -/

section TypedLeafOf

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) {laws : (TD.datum f conj).Laws}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  (hlet : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
    (couponOut k g su).letters = (TD.datum f conj).signature.output k)
  (carries : Fin (TD.datum f conj).signature.coupons → Bool)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hrail : ∀ sh z (ρ : Equiv.Perm V) g (su : SelWord (TD.datum f conj)),
    su.letters = (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) →
    (TD.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))) g →
    (TD.datum f conj).posOf (couponOut (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) g su) 1 =
      (TD.datum f conj).posOf su 0)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (hdimT : ∀ a, 0 < (TD.datum f conj).letterDim a)
  (hddT : ∀ a, (TD.datum f conj).letterDim ((TD.datum f conj).dual a) = (TD.datum f conj).letterDim a)
  (hcountT : ∀ a, (TD.datum f conj).readerCount ((TD.datum f conj).dual a) = (TD.datum f conj).readerCount a)

include hI hlet hfT hc in
/-- **A typed read cup of a letter whose typed cups carry nothing**: its typed cup is an
occurrence, its readers output their slots, and it reads one slot at its two legs where it does not vanish. -/
theorem readCupFacts_typedCupLROf (b : Letter) (ρ : Equiv.Perm V)
    (hb : carries (routeCupAt TD f conj s ρ (C.lo b)) = false)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (cupLR C f conj b)) :
    ReadCupFacts laws couponOut carries (LiftedLetters.typedImage I ρ (cupLR C f conj b) h) :=
  readCupFacts_typedReadCup I hlet ρ
    (letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
    (datumCup (C.datum f conj) (loD C f conj b)) _ _ rfl h (routeCupAt TD f conj s ρ (C.lo b))
    (by rw [hI]; exact routeTypedCoupon_cup hTC ρ (C.lo b)) hb
    (fun hin hout ℓ hcn hne => TD.readCup_diag hfT hc laws _ _ _ hin hout ℓ hcn hne)

omit [StarRing L.K] in
/-- A typed read cap reads its input on its diagonal. -/
theorem readCapFacts_typedCapLROf (b : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (capLR C f conj b)) :
    ReadCapFacts laws couponOut carries (LiftedLetters.typedImage I ρ (capLR C f conj b) h) :=
  readCapFacts_typedReadCap I ρ (capL C f conj b) (datumCap (C.datum f conj) (loD C f conj b)) _ _ rfl rfl h

include hI hrail in
/-- A typed rail coupon passes the position of the letter it passes. -/
theorem passLaw_typedRotCOf (sh : Bool) (z : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z)) :
    PassLaw laws couponOut
      (LiftedLetters.typedImage I ρ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) h) :=
  passLaw_typedCastCoupon I ρ (C.tableCoupon f conj (rotIdx sh z)) _ _ rfl h
    (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))
    (by rw [hI]; exact routeTypedCoupon_table hTC ρ (rotIdx sh z)) (hrail sh z ρ)

include hI hlet hfT hc hrail hB1 hcapN natural in
/-- **The strand of a letter through a typed passage of the left rail**: at every right lift
the four slots of the passage and the position of the letter at its output are the position of the letter at its
input, when its typed read cups carry nothing. -/
theorem passFacts_typedLeftPassOf (sh : Bool) (y : Letter)
    (hy : ∀ ρ' : Equiv.Perm V, carries (routeCupAt TD f conj s ρ' (C.lo y)) = false) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    PassFacts laws couponOut carries
      (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) := by
  refine passFacts_shape hlet _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by exact fun h => h) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_letterReadCup (lo := loD C f conj)
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) y)
  · exact forced_typedImage_of_liftForced I hB1 _ _ _ (liftForced_rotC (fun z => natural sh z) _)
  · exact forcedR_typedImage_of_liftForcedR I hB1 _ _ _ (forcedRBy_capLR hcapN y)
  · exact readCupFacts_typedCupLROf hI hlet carries hfT hc y _ (hy _) _
  · exact passLaw_typedRotCOf hI rotIn rotOut hrail sh _ _ _
  · exact readCapFacts_typedCapLROf carries y _ _

include hI hlet hfT hc hrail hB1 hcupN hcapN natural in
/-- **The strands of the letters through a typed leaf**: at every right lift, the typed read
cups of the letters of the leaf carrying nothing, the four slots of the letter `j` and its position at the output are
the position of the letter `j + 1` of the input. -/
theorem leafFacts_typedLeafOf (sh : Bool) :
    ∀ (Z : Word) (ρ : Equiv.Perm V)
      (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z)),
      (∀ y ∈ Z, ∀ ρ' : Equiv.Perm V, carries (routeCupAt TD f conj s ρ' (C.lo y)) = false) →
      SymPlGH.Record.Direct.LeafFacts laws couponOut carries
        (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
          (capL C f conj (T.L.strand sh, false)) Z) h)
  | [], _, _, _ => leafFacts_nil laws _ _ _
  | y :: Z, ρ, h, hZ => by
      refine leafFacts_step hlet _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_leftPass (lo := loD C f conj)
          (A := T.L.strand sh) (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
          (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
          (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
          (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) y)
      · exact forcedR_typedImage_of_liftForcedR I hB1 _ _ _
          (forcedRBy_leafFold (forcedBy_rotC (fun z => natural sh z)) (forcedRBy_cupLR hcupN) (forcedRBy_capLR hcapN) _
            (forcedRBy_of_forcedBy _ (forcedBy_capL hcapN _)) Z)
      · exact passFacts_typedLeftPassOf hI hlet carries hfT hc rotIn rotOut hrail hB1 hcapN natural sh y
          (hZ y List.mem_cons_self) _ _
      · exact leafFacts_typedLeafOf sh Z ρ _ fun b hb => hZ b (List.mem_cons_of_mem y hb)

include hI hlet hfT hc hrail hB1 natural hdimT hddT hcountT in
/-- **A typed passage of the left rail is compatible on its diagonal**: at every right lift, at a
consistent labelling whose four slots read the position of the letter at the input, when its typed read cups carry
nothing. -/
theorem exprCompat_typedLeftPassOf (sh : Bool) (y : Letter)
    (hy : ∀ ρ' : Equiv.Perm V, carries (routeCupAt TD f conj s ρ' (C.lo y)) = false) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    ∀ ℓ (σ : SelWord (TD.datum f conj)),
      σ.letters = (routeLifted TD f conj s).word [loD C f conj (T.L.strand sh, true), loD C f conj y]
        (leftLift (routeLifted TD f conj s).σ [loD C f conj (T.L.strand sh, true), loD C f conj y] ρ) →
      (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ℓ →
      (∀ i < 4, (readVals (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ℓ).getD i 0 =
          (TD.datum f conj).posOf σ 1) →
      ExprCompat laws couponOut carries
        (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ℓ σ := by
  refine exprCompat_passShape laws couponOut carries hlet _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl ?_ ?_
    (by exact fun h => h) (readCupFacts_typedCupLROf hI hlet carries hfT hc y _ (hy _) _)
    (passLaw_typedRotCOf hI rotIn rotOut hrail sh _ _ _) ?_ ?_ ?_
  · exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_letterReadCup (lo := loD C f conj)
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) y)
  · exact forced_typedImage_of_liftForced I hB1 _ _ _ (liftForced_rotC (fun z => natural sh z) _)
  · exact exprCompat_typedReadCup I (leftLift (routeLifted TD f conj s).σ
        [loD C f conj (T.L.strand sh, true), loD C f conj y] ρ)
      (letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) y)
      (datumCup (C.datum f conj) (loD C f conj y)) _ _ rfl h.1.1
      (routeCupAt TD f conj s (leftLift (routeLifted TD f conj s).σ
        [loD C f conj (T.L.strand sh, true), loD C f conj y] ρ) (C.lo y))
      (by rw [hI]; exact routeTypedCoupon_cup hTC _ (C.lo y)) (hy _)
      (fun hin hout ℓ hcn heq => TD.readCup_ne_zero hfT hc laws _ _ _ hin hout (hdimT _) (hddT _) (hcountT _) ℓ hcn
        heq)
  · exact exprCompat_typedCastCoupon I _ (C.tableCoupon f conj (rotIdx sh (dualLetter y))) _ _ rfl h.2.1.2.1
  · intro ℓK σ _ _ h0 h1 h01
    exact exprCompat_typedReadCap I _ (capL C f conj y) (datumCap (C.datum f conj) (loD C f conj y)) _ _ rfl rfl h.2.2.2
      ℓK σ h0 h1 h01

include hI hlet hfT hc hrail hB1 natural hdimT hddT hcountT in
/-- **A typed leaf is compatible on its diagonal**: at every right lift, the typed
read cups of the letters of the leaf carrying nothing, at a consistent labelling whose four slots of every letter `j`
read the position of the letter `j + 1` of the input. -/
theorem exprCompat_typedLeafOf (sh : Bool) :
    ∀ (Z : Word) (ρ : Equiv.Perm V)
      (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z)),
      (∀ y ∈ Z, ∀ ρ' : Equiv.Perm V, carries (routeCupAt TD f conj s ρ' (C.lo y)) = false) →
      ∀ ℓ (σ : SelWord (TD.datum f conj)),
        σ.letters = (routeLifted TD f conj s).word
          ([loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]))
          (leftLift (routeLifted TD f conj s).σ
            ([loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]))
            ρ) →
        (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
          (capL C f conj (T.L.strand sh, false)) Z) h) ℓ →
        (∀ j < ((routeLifted TD f conj s).word (Z.map (loD C f conj))
            (leftLift (routeLifted TD f conj s).σ (Z.map (loD C f conj)) ρ)).length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
            (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
            (capL C f conj (T.L.strand sh, false)) Z) h) ℓ).getD (4 * j + i) 0 = (TD.datum f conj).posOf σ (j + 1)) →
        ExprCompat laws couponOut carries
          (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
            (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
            (capL C f conj (T.L.strand sh, false)) Z) h) ℓ σ
  | [], ρ, h, _ => fun ℓ σ _ _ _ =>
      exprCompat_typedCastCoupon I ρ (datumCap (C.datum f conj) (loD C f conj (T.L.strand sh, false))) _ _ rfl h ℓ σ
  | y :: Z, ρ, h, hZ => by
      refine exprCompat_leafStepShape laws couponOut carries hlet _ _ _ _ rfl rfl rfl ?_
        (exprCompat_typedLeftPassOf hI hlet carries hfT hc rotIn rotOut hrail hB1 natural hdimT hddT hcountT sh y
          (hZ y List.mem_cons_self) _ h.1.1)
        (exprCompat_typedLeafOf sh Z _ h.2.2 fun b hb => hZ b (List.mem_cons_of_mem y hb))
      exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_leftPass (lo := loD C f conj)
        (A := T.L.strand sh) (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
        (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
        (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
        (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) y)

set_option hygiene false in
local notation "𝔏𝔉" => leafFold (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
  (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand sh, false)) Z

include hI hlet hfT hc hrail hB1 hcupN hcapN natural hdimT hddT hcountT in
/-- **A typed leaf retyped along its source has the links of a leaf and is compatible on its diagonal**: at every right lift, the typed read cups of the letters of the leaf carrying nothing, the typed
image of the leaf of the left rail retyped along its input word has the origins `dlOrig` and the links `dlSteps`, and
is compatible at every consistent labelling whose four slots of the letter `j` read the position of the letter `j + 1`
of the input. -/
theorem typedLeafCast_linksCompatOf (sh : Bool) (Z : Word) {U : List (Fin (C.datum f conj).letters)}
    (hu : [loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]) =
      U) (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ (castSource hu 𝔏𝔉))
    (hZ : (∀ y ∈ Z, ∀ ρ' : Equiv.Perm V, carries (routeCupAt TD f conj s ρ' (C.lo y)) = false)) :
    EntryLinks laws couponOut carries
        (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) (dlOrig Z.length) (dlSteps Z.length) ∧
      ∀ ℓ (σ : SelWord (TD.datum f conj)),
        σ.letters = (routeLifted TD f conj s).word U (leftLift (routeLifted TD f conj s).σ U ρ) →
        (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ →
        (∀ j < Z.length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ).getD (4 * j + i) 0 =
            (TD.datum f conj).posOf σ (j + 1)) →
        ExprCompat laws couponOut carries (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ σ := by
  subst hu
  refine ⟨?_, fun ℓ σ hσ hcn hv => exprCompat_typedLeafOf hI hlet carries hfT hc rotIn rotOut hrail hB1 natural
    hdimT hddT hcountT sh Z ρ h hZ ℓ σ hσ hcn fun j hj i hi =>
      hv j (hj.trans_eq (by rw [LiftedLetters.length_word]; exact List.length_map _)) i hi⟩
  have hR : (readSlots 𝔏𝔉).length = 4 * (Z.map (loD C f conj)).length := by
    rw [List.length_map]
    exact length_readSlots_leafFold (lo := loD C f conj) (A := T.L.strand sh)
      (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) _
      (readSlots_letterCapOf _ _ _) Z
  exact entryLinks_typedOfLeafFacts I ρ _ h
    (leafFacts_typedLeafOf hI hlet carries hfT hc rotIn rotOut hrail hB1 hcupN hcapN natural sh Z ρ h hZ)
    hR (length_singleton_append_singleton _ _ _) Z.length (List.length_map _)

end TypedLeafOf

/-! ## The typed leaves vanish off their diagonal -/

section TypedLeafVanish

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (laws : (TD.datum f conj).Laws)
  (carries : Fin (TD.datum f conj).signature.coupons → Bool)
  (carries₀ : Fin (C.datum f conj).signature.coupons → Bool)
  (hcar : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k)
  {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  (hrot₀ : ∀ sh z, carries₀ (C.tableCoupon f conj (rotIdx sh z)) = true)
  (hcap₀ : ∀ b, carries₀ (datumCap (C.datum f conj) b) = true)

include hcar in
/-- **The typed read cup of a letter whose cup carries nothing is an occurrence read at its output.** -/
theorem vanishNodes_typedCupLROf (y : Letter) (hy : carries₀ (datumCup (C.datum f conj) (C.lo y)) = false)
    (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ (cupLR C f conj y)) :
    Expr.VanishNodes laws carries (LiftedLetters.typedImage I ρ (cupLR C f conj y) h) := by
  have h0 : Expr.occHead carries₀ (cupL C f conj y) = true := by
    unfold cupL letterCupOf
    rw [occHead_castTarget', occHead_castSource']
    simp [Expr.occHead, loD, hy]
  refine vanishNodes_comp_occ laws _ ?_ ?_
  · exact (occHead_typedImage I hcar ρ _ h.1).trans h0
  · exact isReads_typedImage I ρ _ _ (isReads_readsOn _)

variable (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

include hI hfT hc mate in
/-- **The typed read cap of a letter vanishes off its diagonal**. -/
theorem vanishNodes_typedCapLROf (y : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (capLR C f conj y)) :
    Expr.VanishNodes laws carries (LiftedLetters.typedImage I ρ (capLR C f conj y) h) := by
  have hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) = datumCap (TD.datum f conj)
      (TD.lo (routeTypedLetter κ.names s a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))) := fun ρ a => by
    rw [hI]
    exact routeTypedCoupon_cap_lo hTC mate ρ a
  have hg := typedImage_letterCap (R₀ := C.datum f conj) (R := TD.datum f conj) (T := routeLifted TD f conj s)
    (lo := C.lo) (lo' := TD.lo)
    (tl := routeTypedLetter κ.names s) I (C.lo_dual_datum (f := f) (conj := conj))
    (TD.lo_dual_datum (f := f) (conj := conj)) hcap y ρ h.2
  have hw := congrArg Sigma.fst hg
  have hf := (congrArg (fun x => (⟨_, _, x⟩ : Σ u v, OExpr (TD.datum f conj).signature u v))
    (typedImage_readsOn I ρ [C.lo (dualLetter y), C.lo y] h.1)).trans (sigma_readsOn hw)
  exact vanishNodes_of_sigma laws _ (sigma_comp hf hg).symm
    (vanishNodes_readCapOf laws _ TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (TD.capsGenuine hfT)
      (fun b i j hij => TD.capDiag_ne hfT hc laws b i j hij) _)

include hrot₀ in
theorem selNodes_rotCOf (sh : Bool) (z : Letter) :
    Expr.SelNodes carries₀ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) :=
  (selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr (hrot₀ sh z))

include hcap₀ in
theorem selNodes_capLROf (y : Letter) : Expr.SelNodes carries₀ (capLR C f conj y) :=
  Or.inr ⟨selNodes_of_isReads _ _ (isReads_readsOn _),
    selNodes_letterCapOf (loD C f conj) (loD_dualLetter C f conj) hcap₀ y⟩

include hrot₀ hcap₀ in
theorem selNodes_leftPassOf (sh : Bool) (y : Letter) :
    Expr.SelNodes carries₀ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) :=
  Or.inr ⟨⟨selNodes_letterCupRead_any _ _ _ y, trivial⟩,
    Or.inr ⟨⟨trivial, selNodes_rotCOf carries₀ hrot₀ sh _, trivial⟩, ⟨trivial, selNodes_capLROf carries₀ hcap₀ y⟩⟩⟩

include hI hcar hrot₀ hcap₀ hfT hc mate in
/-- **The typed passage of the left rail through a letter whose cup carries nothing vanishes off its strands.** -/
theorem vanishNodes_typedLeftPassOf (sh : Bool) (y : Letter)
    (hy : carries₀ (datumCup (C.datum f conj) (C.lo y)) = false) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    Expr.VanishNodes laws carries (LiftedLetters.typedImage I ρ (leftPass (loD C f conj)
      (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)
      h) := by
  refine vanishNodes_passShape laws _ _ _ _ _ _ _ _ _ (fun h => h) ?_ ?_ ?_ ?_ ?_
  · exact selNodes_typedImage I hcar _ _ h.1 ⟨selNodes_letterCupRead_any _ _ _ y, trivial⟩
  · exact selNodes_typedImage I hcar _ _ h.2.1 ⟨trivial, selNodes_rotCOf carries₀ hrot₀ sh _, trivial⟩
  · exact vanishNodes_typedCupLROf laws carries carries₀ hcar y hy _ _
  · exact vanishNodes_typedImage_castCoupon laws I carries _ (C.tableCoupon f conj (rotIdx sh (dualLetter y))) _ _ _
  · exact vanishNodes_typedCapLROf hI laws carries hfT hc mate y _ _

include hI hcar hrot₀ hcap₀ hfT hc mate in
/-- **The typed leaves vanish off their strands**: at every right lift, the cups of the letters of the leaf
carrying nothing, passage by passage. -/
theorem vanishNodes_typedLeafOf (sh : Bool) :
    ∀ (Z : Word) (ρ : Equiv.Perm V)
      (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z)),
      (∀ y ∈ Z, carries₀ (datumCup (C.datum f conj) (C.lo y)) = false) →
      Expr.VanishNodes laws carries (LiftedLetters.typedImage I ρ (leafFold (loD C f conj)
        (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z) h)
  | [], ρ, h, _ => by
      show Expr.VanishNodes laws _ (LiftedLetters.typedImage I ρ (capL C f conj (T.L.strand sh, false)) h)
      exact vanishNodes_typedImage_castCoupon (R₀ := C.datum f conj) laws I carries ρ
        (datumCap (C.datum f conj) (C.lo (T.L.strand sh, false))) _ _ h
  | y :: Z, ρ, h, hZ => by
      refine vanishNodes_leafStep laws _ _ _ _ _ ?_ ?_ ?_ ?_
      · exact readSlots_typedLeftPass_ne_nil (I := I) sh y _ _
      · exact selNodes_typedImage I hcar _ _ h.1 ⟨selNodes_leftPassOf carries₀ hrot₀ hcap₀ sh y, trivial⟩
      · exact vanishNodes_typedLeftPassOf hI laws carries carries₀ hcar hrot₀ hcap₀ hfT hc mate sh y
          (hZ y List.mem_cons_self) _ _
      · exact vanishNodes_typedLeafOf sh Z _ _ fun b hb => hZ b (List.mem_cons_of_mem y hb)

include hrot₀ hcap₀ in
/-- **The enlarged leaf reads and takes only the letters of its word and their duals**, when its rail coupons and caps
carry positions. -/
theorem leafFold_lettersOf (sm : Fin (C.datum f conj).letters → Bool) (sh : Bool) (Z : Word)
    (hZ : ∀ y ∈ Z, sm (C.lo y) = false ∧ sm (C.lo (dualLetter y)) = false) :
    (∀ a ∈ Expr.readLetters (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z), sm a = false) ∧
      ∀ a ∈ Expr.occInputs carries₀ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z), sm a = false := by
  refine ⟨?_, ?_⟩
  · refine readLetters_leafFold_unsummed _ _ sm _ (fun a ha => ?_) Z fun y hy => ⟨fun a ha => ?_, fun a ha => ?_,
      fun a ha => ?_⟩
    · rw [capL, readLetters_letterCapOf] at ha
      cases ha
    · rw [cupLR, readLetters_letterCupRead] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      exacts [(hZ y hy).1, (hZ y hy).2]
    · have hr : Expr.readLetters (capLR C f conj y) = [loD C f conj (dualLetter y), loD C f conj y] := by
        show Expr.readLetters (readsOn [loD C f conj (dualLetter y), loD C f conj y]) ++
          Expr.readLetters (capL C f conj y) = _
        rw [readLetters_readsOn, capL, readLetters_letterCapOf, List.append_nil]
      rw [hr] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      exacts [(hZ y hy).2, (hZ y hy).1]
    · have hr : Expr.readLetters (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) (dualLetter y)) = [] :=
        (readLetters_castTarget _ _).trans (readLetters_castSource _ _)
      rw [hr] at ha
      cases ha
  · refine occInputs_leafFold_unsummed _ _ carries₀ sm _ (fun a ha => ?_) Z fun y hy => ⟨fun a ha => ?_,
      fun a ha => ?_, fun a ha => ?_⟩
    · rw [capL, occInputs_letterCapOf carries₀ _ _ _ (hcap₀ _)] at ha
      cases ha
    · rw [cupLR, occInputs_letterCupRead] at ha
      cases ha
    · have ho : Expr.occInputs carries₀ (capLR C f conj y) = [] := by
        show Expr.occInputs carries₀ (readsOn [loD C f conj (dualLetter y), loD C f conj y]) ++
          Expr.occInputs carries₀ (capL C f conj y) = _
        rw [occInputs_readsOn, capL, occInputs_letterCapOf carries₀ _ _ _ (hcap₀ _), List.append_nil]
      rw [ho] at ha
      cases ha
    · have ho : Expr.occInputs carries₀ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) (dualLetter y)) =
          [] := by
        refine (occInputs_castTarget carries₀ _ _).trans ((occInputs_castSource carries₀ _ _).trans ?_)
        simp [Expr.occInputs, hrot₀]
      rw [ho] at ha
      cases ha

end TypedLeafVanish

/-! ## The vanishing of a typed leaf off its diagonal -/

section TypedLeafDiag

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) {laws : (TD.datum f conj).Laws}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  (hlet : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
    (couponOut k g su).letters = (TD.datum f conj).signature.output k)
  (carries : Fin (TD.datum f conj).signature.coupons → Bool)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hrail : ∀ sh z (ρ : Equiv.Perm V) g (su : SelWord (TD.datum f conj)),
    su.letters = (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) →
    (TD.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))) g →
    (TD.datum f conj).posOf (couponOut (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) g su) 1 =
      (TD.datum f conj).posOf su 0)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (hdimT : ∀ a, 0 < (TD.datum f conj).letterDim a)
  (hddT : ∀ a, (TD.datum f conj).letterDim ((TD.datum f conj).dual a) = (TD.datum f conj).letterDim a)
  (hcountT : ∀ a, (TD.datum f conj).readerCount ((TD.datum f conj).dual a) = (TD.datum f conj).readerCount a)

  (carries₀ : Fin (C.datum f conj).signature.coupons → Bool)
  (hcar : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k)
  (hrot₀ : ∀ sh z, carries₀ (C.tableCoupon f conj (rotIdx sh z)) = true)
  (hcap₀ : ∀ b, carries₀ (datumCap (C.datum f conj) b) = true)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  {smC : Fin (C.datum f conj).letters → Bool} {smT : Fin (TD.datum f conj).letters → Bool}
  (hsm : ∀ l a, smT ((routeLifted TD f conj s).lo l a) = smC a)
  (couponSel : CouponSelS laws smT couponOut carries) (hflow : CouponFlowS smT couponOut)

set_option hygiene false in
local notation "𝔏𝔉" => leafFold (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
  (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand sh, false)) Z

include hI hlet hfT hc hrail hB1 hcupN hcapN natural hcar hrot₀ hcap₀ mate hsm couponSel hflow in
/-- **A typed leaf retyped along its source vanishes off its diagonal**: at every
right lift, the letters of the leaf unsummed and their cups carrying nothing, at a consistent labelling some four slots
of whose letter `j` do not all read the position of the letter `j + 1` of the input, the value of the typed image
vanishes on the selection of the input. -/
theorem typedLeafCast_vanishOf (sh : Bool) (Z : Word) {U : List (Fin (C.datum f conj).letters)}
    (hu : [loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]) =
      U) (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ (castSource hu 𝔏𝔉))
    (hZc : ∀ y ∈ Z, carries₀ (datumCup (C.datum f conj) (C.lo y)) = false)
    (hZs : ∀ y ∈ Z, smC (C.lo y) = false ∧ smC (C.lo (dualLetter y)) = false)
    (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h)) (σ : SelWord (TD.datum f conj))
    (hσ : σ.letters = (routeLifted TD f conj s).word U (leftLift (routeLifted TD f conj s).σ U ρ))
    (hcn : (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ)
    (hn : ¬ ∀ j < Z.length, ∀ i < 4,
      (readVals (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ).getD (4 * j + i) 0 =
        (TD.datum f conj).posOf σ (j + 1)) :
    (TD.datum f conj).unitOf laws (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ *
      (TD.datum f conj).selAt laws ((routeLifted TD f conj s).word U (leftLift (routeLifted TD f conj s).σ U ρ))
        ((TD.datum f conj).posOf σ) = 0 := by
  subst hu
  have hq : ∀ y ∈ Z, ∀ ρ' : Equiv.Perm V, carries (routeCupAt TD f conj s ρ' (C.lo y)) = false := by
    intro y hy ρ'
    have e := hcar ρ' (datumCup (C.datum f conj) (C.lo y))
    rw [hI, routeTypedCoupon_cup] at e
    exact e.trans (hZc y hy)
  have hV := vanishNodes_typedLeafOf hI laws carries carries₀ hcar hrot₀ hcap₀ hfT hc mate sh Z ρ h hZc
  have hLs := leafFold_lettersOf (T := T) (rotIn := rotIn) (rotOut := rotOut) carries₀ hrot₀ hcap₀ smC sh Z hZs
  have hB := sumBlind_typedImage_of_letters I smC smT hsm carries₀ carries ρ 𝔏𝔉 h (fun k _ ρ' => hcar ρ' k)
    hLs.1 hLs.2
  refine exprCompat_vanish hlet couponSel hflow _ hV hB ℓ σ hσ hcn fun hE => hn fun j hj i hi => ?_
  have hj' : j < ((routeLifted TD f conj s).word (Z.map (loD C f conj))
      (leftLift (routeLifted TD f conj s).σ (Z.map (loD C f conj)) ρ)).length := by
    rw [LiftedLetters.length_word]; exact hj.trans_eq (List.length_map _).symm
  have F := leafFacts_typedLeafOf hI hlet carries hfT hc rotIn rotOut hrail hB1 hcupN hcapN natural sh Z ρ h hq ℓ σ
    hσ hcn hE j hj'
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact F.1
  · exact F.2.1
  · exact F.2.2.1
  · exact F.2.2.2.1

end TypedLeafDiag

/-! ## The vanishing of a typed strip off the diagonal of its read cup -/

section TypedStripOf

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) {laws : (TD.datum f conj).Laws}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  (hlet : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
    (couponOut k g su).letters = (TD.datum f conj).signature.output k)
  (carries : Fin (TD.datum f conj).signature.coupons → Bool)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hrail : ∀ sh z (ρ : Equiv.Perm V) g (su : SelWord (TD.datum f conj)),
    su.letters = (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) →
    (TD.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))) g →
    (TD.datum f conj).posOf (couponOut (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) g su) 1 =
      (TD.datum f conj).posOf su 0)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (hdimT : ∀ a, 0 < (TD.datum f conj).letterDim a)
  (hddT : ∀ a, (TD.datum f conj).letterDim ((TD.datum f conj).dual a) = (TD.datum f conj).letterDim a)
  (hcountT : ∀ a, (TD.datum f conj).readerCount ((TD.datum f conj).dual a) = (TD.datum f conj).readerCount a)

  (carries₀ : Fin (C.datum f conj).signature.coupons → Bool)
  (hcar : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k)
  (hrot₀ : ∀ sh z, carries₀ (C.tableCoupon f conj (rotIdx sh z)) = true)
  {smC : Fin (C.datum f conj).letters → Bool} {smT : Fin (TD.datum f conj).letters → Bool}
  (hsm : ∀ l a, smT ((routeLifted TD f conj s).lo l a) = smC a)
  (couponSel : CouponSelS laws smT couponOut carries) (hflow : CouponFlowS smT couponOut)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hsA : ∀ sh, s (T.L.strand sh, true) = 1)

include hI hcar hrot₀ hsm couponSel hrail hA hsA in
/-- **The typed passage of a rail through an unsummed letter carries the letter**, at every
right lift: it keeps the selected parts off the summed letters and outputs the passed letter at its input position. -/
theorem typedSV_rotCOf (sh : Bool) (z : Letter) (hz : smC (C.lo z) = false) :
    TypedSV I laws (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) fun q p => q 1 = p 0 := by
  unfold rotC
  refine typedSV_castCoupon _ _ _ fun ρ => ?_
  have e : I.coupon ρ (C.tableCoupon f conj (rotIdx sh z)) =
      TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))) := by
    rw [hI]
    exact routeTypedCoupon_table hTC ρ (rotIdx sh z)
  have hc' : carries (I.coupon ρ (C.tableCoupon f conj (rotIdx sh z))) = true := (hcar ρ _).trans (hrot₀ sh z)
  rw [e] at hc' ⊢
  intro ℓ hcn
  refine (selVanish_of_selMapS smT
    (fun su => (TD.datum f conj).posOf (couponOut (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) ℓ su))
    fun su hsu => couponSel _ hc' ℓ su hsu hcn).mono ?_
  rintro q p ⟨su, hsu, ha, hq⟩
  have h1 := hrail sh z ρ ℓ su hsu hcn
  have hs : smT (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))) = false := by
    have e' : TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)) =
        (routeLifted TD f conj s).lo (railLineLift s κ.names z ρ) (C.lo z) := by
      change _ = TD.lo (typedLetter s (untypedLetter (C.lo z)) _)
      rw [untypedLetter_lo_canon C z]
    rw [e', hsm]
    exact hz
  have h2 := agreeS_second (railSwap_output (f := f) (conj := conj) hTC (hA sh) (hsA sh) (rotIn sh) (rotOut sh) z ρ)
    hs hq
  have hl : ((TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))).length = 2 :=
    by rw [railSwap_input (f := f) (conj := conj) hTC (hA sh) (hsA sh) (rotIn sh) (rotOut sh) z ρ]; rfl
  have h3 : (TD.datum f conj).posOf su 0 = p 0 := ha 0 (by rw [hl]; exact Nat.zero_lt_two)
  rw [← h2, h1, h3]

include hI hfT hc hcar hrot₀ hsm couponSel hrail hA hsA hB1 hcupN hcapN natural in
/-- **The typed strip gate at the leg port of a shore pairs an unsummed letter with its dual letter.** -/
theorem typedSV_stripGateOf (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (sh : Bool) (a : Fin (C.datum f conj).letters)
    (hga : smC (C.lo (gateLetter C f conj line ℓ₀ a)) = false)
    (hgd : smC (C.lo (dualLetter (gateLetter C f conj line ℓ₀ a))) = false) :
    TypedSV I laws (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a (legW C f conj T sh))
      fun q _ => q 0 = q 4 := by
  have hL : ∀ sh', TypedSV I laws (legGate C f conj nodup T sh' (rotIdx sh') (rotIn sh') (rotOut sh') line ℓ₀ a)
      fun q _ => q 0 = q 4 := fun sh' => by
    unfold legGate
    refine (typedSV_castSource _ _).mpr ((typedSV_castTarget _ _).mpr ?_)
    exact typedSV_gateY B hB1 (fun z => forcedBy_rotC (natural sh') z) (fun b => forcedBy_cupL hcupN b)
      (fun b => forcedBy_capL hcapN b) (typedSV_cupL hI laws hfT hc) (typedSV_capL hI laws hfT hc) _
      (typedSV_rotCOf (hI := hI) (carries := carries) (rotIn := rotIn) (rotOut := rotOut) (hrail := hrail)
        (carries₀ := carries₀) (hcar := hcar) (hrot₀ := hrot₀) (hsm := hsm) (couponSel := couponSel) (hA := hA)
        (hsA := hsA) sh' _ hga)
      (typedSV_rotCOf (hI := hI) (carries := carries) (rotIn := rotIn) (rotOut := rotOut) (hrail := hrail)
        (carries₀ := carries₀) (hcar := hcar) (hrot₀ := hrot₀) (hsm := hsm) (couponSel := couponSel) (hA := hA)
        (hsA := hsA) sh' _ hgd)
  unfold stripGate
  by_cases h₀ : legW C f conj T sh = legW C f conj T false
  · rw [dite_eq_left h₀]
    exact (typedSV_castSource _ _).mpr ((typedSV_castTarget _ _).mpr (hL false))
  · have h₁ : legW C f conj T sh = legW C f conj T true := by
      cases sh
      · exact absurd rfl h₀
      · rfl
    rw [dite_eq_right h₀, dite_eq_left h₁]
    exact (typedSV_castSource _ _).mpr ((typedSV_castTarget _ _).mpr (hL true))

set_option hygiene false in
local notation "𝔖" => readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
  (portNext (C.datum f conj) line ℓ₀ (SymPlGH.Record.Direct.legPorts C f conj T)) (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
  (Y.map (loD C f conj)) (legW C f conj T sh)

include hI hlet hfT hc hcar hrot₀ hsm couponSel hflow hrail hA hsA hB1 hcupN hcapN natural in
/-- **A typed strip vanishes off the diagonal of its read cup**: at every right lift,
on a word of unsummed line letters of the names, at a consistent labelling whose slots `j` and `2m - 1 - j` differ for
some letter `j` of the far word, the value of the typed read gate vanishes on the selection of its input. -/
theorem typedStrip_vanishOf (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (sh : Bool) (Y : Word) (hYn : ∀ y ∈ Y, y.1 ∈ κ.names)
    (hYl : ∀ y ∈ Y, line (loD C f conj y) = true)
    (hYs : ∀ y ∈ Y, smC (C.lo y) = false ∧ smC (C.lo (dualLetter y)) = false) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ 𝔖)
    (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (LiftedLetters.typedImage I ρ 𝔖 h))
    (σ : SelWord (TD.datum f conj))
    (hσ : σ.letters = (routeLifted TD f conj s).word (legW C f conj T sh)
      (leftLift (routeLifted TD f conj s).σ (legW C f conj T sh) ρ))
    (hcn : (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ 𝔖 h) ℓ)
    (hn : ¬ ∀ j < Y.length, (readVals (LiftedLetters.typedImage I ρ 𝔖 h) ℓ).getD j 0 =
      (readVals (LiftedLetters.typedImage I ρ 𝔖 h) ℓ).getD (Y.length + Y.length - 1 - j) 0) :
    (TD.datum f conj).unitOf laws (LiftedLetters.typedImage I ρ 𝔖 h) ℓ *
      (TD.datum f conj).selAt laws ((routeLifted TD f conj s).word (legW C f conj T sh)
        (leftLift (routeLifted TD f conj s).σ (legW C f conj T sh) ρ)) ((TD.datum f conj).posOf σ) = 0 := by
  have hgF : ∀ a Q, ForcedBy (fun k => ∀ ρ, (TD.datum f conj).LiftNatural laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B ρ k)
      (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) :=
    fun a Q => forcedBy_stripGate hcupN hcapN natural a Q
  have hV := vanishNodes_typedReadFold (I := I) B hB1 _ _ _ _ carries (fun P => P = legW C f conj T sh)
    (fun a P hP => by
      subst hP
      exact portNext_leg _ _ _ _ (legW_mem_legPorts C f conj T sh) a)
    hgF _ _ (fun a ha P hP => by
      subst hP
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      have hgl : gateLetter C f conj line ℓ₀ (loD C f conj y) = y := by
        unfold gateLetter toNames
        rw [farOf_of_line (hYl y hy)]
        exact RouteCoupons.nameLetterOf_lo (C := C) (hYn y hy)
      refine (typedSV_stripGateOf (hI := hI) (carries := carries) (hfT := hfT) (hc := hc) (rotIn := rotIn)
        (rotOut := rotOut) (hrail := hrail) (hB1 := hB1) (hcupN := hcupN) (hcapN := hcapN) (natural := natural)
        (carries₀ := carries₀) (hcar := hcar) (hrot₀ := hrot₀) (hsm := hsm) (couponSel := couponSel) (hA := hA)
        (hsA := hsA) nodup line ℓ₀ sh (loD C f conj y) (by rw [hgl]; exact (hYs y hy).1)
        (by rw [hgl]; exact (hYs y hy).2)).mono fun q p hq => ?_
      rw [portNext_leg _ _ _ _ (legW_mem_legPorts C f conj T sh)]
      exact hq) rfl ρ h
  have hR : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (e' : OExpr (C.datum f conj).signature u' v'),
      ForcedBy (fun _ => True) e' → readSlots e' = [] := by
    intro u' v' e' he'
    induction e' with
    | coupon _ => rfl
    | id _ => rfl
    | read _ => exact he'.elim
    | comp a b iha ihb => simp [readSlots, iha he'.1, ihb he'.2]
    | tensor a b iha ihb => simp [readSlots, iha he'.1, ihb he'.2]
  have hB := sumBlind_typedReadFold I smT carries
    (fun a Q => hR _ (forcedBy_stripGate (good := fun _ => True)
      (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) a Q)) _ _ ρ h
  refine exprCompat_vanish hlet couponSel hflow _ hV hB ℓ σ hσ hcn fun hE => hn fun j hj => ?_
  have hL := entryLinks_typedReadFold I laws (carries := carries) hlet hB1 hgF _ _ ρ h Y.length _ (List.length_map _) rfl
  have := hL.2.2.2 ℓ σ hσ hcn hE |>.2 (PosSrc.turn j, PosSrc.turn (Y.length + Y.length - 1 - j))
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  exact this

end TypedStripOf

/-! ## The enlarged leaves along a map of coupon types -/

section LeafMap

variable {n : ℕ} {S S' : CouponSignature n} (g : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (g k) = S.input k) (hout : ∀ k, S'.output (g k) = S.output k)
  (lo : Letter → Fin n) (A : ℕ)
  (rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z])
  (cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)])
  (cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] [])
  (railCap : OExpr S [lo (A, true), lo (A, false)] [])

/-- **The enlarged leaf along a map of coupon types** is the enlarged leaf of the mapped rail coupons, cups and caps. -/
theorem mapSig_leafFold : ∀ Z : Word,
    Expr.mapSig g hin hout (leafFold lo A rot cup cap railCap Z) =
      leafFold lo A (fun z => Expr.mapSig g hin hout (rot z)) (fun b => Expr.mapSig g hin hout (cup b))
        (fun b => Expr.mapSig g hin hout (cap b)) (Expr.mapSig g hin hout railCap) Z
  | [] => rfl
  | y :: Z => by
      simp only [leafFold, leftPass, Expr.mapSig]
      rw [mapSig_leafFold Z]

omit g hin hout in
theorem leafFold_congr {rot' : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z]}
    {cup' : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)]}
    {cap' : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] []} {railCap' : OExpr S [lo (A, true), lo (A, false)] []}
    (h₁ : rot = rot') (h₂ : cup = cup') (h₃ : cap = cap') (h₄ : railCap = railCap') (Z : Word) :
    leafFold lo A rot cup cap railCap Z = leafFold lo A rot' cup' cap' railCap' Z := by
  subst h₁ h₂ h₃ h₄
  rfl

omit lo A rot cup cap railCap g hin hout in
theorem comp_congr' {u v w : List (Fin n)} {e₁ e₁' : OExpr S u v} {e₂ e₂' : OExpr S v w} (h₁ : e₁ = e₁')
    (h₂ : e₂ = e₂') :
    SymPlGH.Evaluation.Odd.Record.Expr.comp e₁ e₂ = SymPlGH.Evaluation.Odd.Record.Expr.comp e₁' e₂' := by
  subst h₁ h₂
  rfl

end LeafMap

namespace EvenDatumCore'

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → L.K) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (T : ReplayTable L.K) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])

theorem oldExpr_cupLR (b : Letter) :
    oldExpr C ks words table f conj (cupLR C f conj b) = cupLR (withKeys C ks words table) f conj b := by
  refine comp_congr' ?_ ?_
  · exact oldExpr_cupL C ks words table f conj b
  · exact mapSig_readsOn _ _ _ _

theorem oldExpr_capLR (b : Letter) :
    oldExpr C ks words table f conj (capLR C f conj b) = capLR (withKeys C ks words table) f conj b := by
  refine comp_congr' ?_ ?_
  · exact mapSig_readsOn _ _ _ _
  · exact oldExpr_capL C ks words table f conj b

/-- **The enlarged leaf of the datum read over the datum with further coupons** is the enlarged leaf over that datum
at the old rail coupons. -/
theorem oldExpr_leafFold (s : Bool) (Z : Word) :
    oldExpr C ks words table f conj (leafFold (loD C f conj) (T.L.strand s)
        (rotC C f conj T s (rotIdx s) (rotIn s) (rotOut s)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand s, false)) Z) =
      leafFold (loD (withKeys C ks words table) f conj) (T.L.strand s)
        (rotC (withKeys C ks words table) f conj T s (oldRotIdx C ks words table rotIdx s)
          (oldRotIn C ks words table T rotIdx rotIn s) (oldRotOut C ks words table T rotIdx rotOut s))
        (cupLR (withKeys C ks words table) f conj) (capLR (withKeys C ks words table) f conj)
        (capL (withKeys C ks words table) f conj (T.L.strand s, false)) Z := by
  have hrot := funext (oldExpr_rotC C ks words table f conj T rotIdx rotIn rotOut s)
  have hcup := funext (oldExpr_cupLR C ks words table f conj)
  have hcap := funext (oldExpr_capLR C ks words table f conj)
  have hrc := oldExpr_capL C ks words table f conj (T.L.strand s, false)
  unfold oldExpr at hrot hcup hcap hrc ⊢
  refine (mapSig_leafFold _ _ _ _ _ _ _ _ _ Z).trans ?_
  exact leafFold_congr _ _ _ _ _ _ hrot hcup hcap hrc Z

/-- **A leaf entry of the datum retyped at its source, read over the datum with further coupons**, is the enlarged leaf
over that datum at the old rail coupons. -/
theorem oldExpr_dlEntry_heq (s : Bool) (Z : Word)
    {U : List (Fin (C.datum f conj).letters)}
    (h : (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map (loD C f conj)) = U) :
    HEq (oldExpr C ks words table f conj (castSource h (dlEntry C f conj T s (rotIdx s) (rotIn s) (rotOut s) Z)))
      (leafFold (loD (withKeys C ks words table) f conj) (T.L.strand s)
        (rotC (withKeys C ks words table) f conj T s (oldRotIdx C ks words table rotIdx s)
          (oldRotIn C ks words table T rotIdx rotIn s) (oldRotOut C ks words table T rotIdx rotOut s))
        (cupLR (withKeys C ks words table) f conj) (capLR (withKeys C ks words table) f conj)
        (capL (withKeys C ks words table) f conj (T.L.strand s, false)) Z) := by
  refine (mapSig_castSource_heq' _ _ _ _ _).trans ?_
  unfold dlEntry
  refine (mapSig_castSource_heq' _ _ _ _ _).trans ?_
  exact heq_of_eq (oldExpr_leafFold C ks words table f conj T rotIdx rotIn rotOut s Z)


theorem eq_castSource_castTarget_of_heq {n : ℕ} {S : CouponSignature n} {U V U' V' : List (Fin n)} (hU : U' = U)
    (hV : V' = V) (e : OExpr S U V) (x : OExpr S U' V') (h : HEq e x) : e = castSource hU (castTarget hV x) := by
  subst hU hV
  exact eq_of_heq h

/-- The output word of the read gate of a strip over the datum with further coupons. -/
theorem withKeys_slOut (line : Fin (2 * κ.names.length) → Bool) (ℓ₀ : Fin (2 * κ.names.length)) (sh : Bool)
    (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true) :
    List.append ((Y.map (loD (withKeys C ks words table) f conj)).map (farOf line ℓ₀))
      (List.append (innerPort (portNext ((withKeys C ks words table).datum f conj) line ℓ₀
        (SymPlGH.Record.Direct.legPorts (withKeys C ks words table) f conj T))
        (Y.map (loD (withKeys C ks words table) f conj)) (legW (withKeys C ks words table) f conj T sh))
      ((Y.map (loD (withKeys C ks words table) f conj)).map
        (dualOf ((withKeys C ks words table).datum f conj) line ℓ₀)).reverse) =
      (Y ++ (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord Y)).map C.lo :=
  slOut_eq (withKeys C ks words table) f conj T line ℓ₀ sh Y hY

/-- **A strip entry of the datum, retyped, read over the datum with further coupons** is the read gate over that datum
of the gate family at the old rail coupons. -/
theorem oldExpr_slEntry_heq (nodup : κ.names.Nodup) (line : Fin (2 * κ.names.length) → Bool)
    (ℓ₀ : Fin (2 * κ.names.length)) (sh : Bool) (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true)
    {U V' : List (Fin (C.datum f conj).letters)} (hu : legW C f conj T sh = U)
    (hv : (Y ++ (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord Y)).map (loD C f conj) = V') :
    HEq (oldExpr C ks words table f conj (castSource hu (castTarget hv
        (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ sh Y hY))))
      (readFold (R := (withKeys C ks words table).datum f conj) (farOf line ℓ₀)
        (dualOf ((withKeys C ks words table).datum f conj) line ℓ₀)
        (portNext ((withKeys C ks words table).datum f conj) line ℓ₀
          (SymPlGH.Record.Direct.legPorts (withKeys C ks words table) f conj T))
        (stripGate (withKeys C ks words table) f conj nodup T (oldRotIdx C ks words table rotIdx)
          (oldRotIn C ks words table T rotIdx rotIn) (oldRotOut C ks words table T rotIdx rotOut) line ℓ₀)
        (Y.map (loD (withKeys C ks words table) f conj)) (legW (withKeys C ks words table) f conj T sh)) := by
  refine (mapSig_castSource_heq' _ _ _ _ _).trans ((mapSig_castTarget_heq' _ _ _ _ _).trans ?_)
  unfold slEntry
  refine (mapSig_castTarget_heq' _ _ _ _ _).trans (heq_of_eq ?_)
  have hg : (fun a Q => oldExpr C ks words table f conj (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q)) =
      stripGate (withKeys C ks words table) f conj nodup T (oldRotIdx C ks words table rotIdx)
        (oldRotIn C ks words table T rotIdx rotIn) (oldRotOut C ks words table T rotIdx rotOut) line ℓ₀ :=
    funext fun a => funext fun Q => oldExpr_stripGate C ks words table f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q
  refine (oldExpr_readFold C ks words table f conj _ _ _ _ _ _).trans ?_
  exact congrArg (fun g => readFold (R := (withKeys C ks words table).datum f conj) (farOf line ℓ₀)
    (dualOf (C.datum f conj) line ℓ₀) (portNext (C.datum f conj) line ℓ₀ (SymPlGH.Record.Direct.legPorts C f conj T))
    g (Y.map (loD C f conj)) (legW C f conj T sh)) hg

end EvenDatumCore'

/-! ## The typed leaves at `D⁺` -/

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

section Irreducible

attribute [local irreducible] plusCore plusTD

/-- **A typed passage of a dual rail of the route at `D⁺` outputs its travelling letter at its slot**, off the summed
letters: its rails are colours, so no slot of a summed letter passes to a letter that is not summed. -/
theorem plusRot_passOut (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex))
    (hsu : su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusRotIdx X R ex sh z, ρ))))) :
    (plusTDatum X R ex).posOf (plusCouponOutS X R ex ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusRotIdx X R ex sh z, ρ)))) g su) 1 =
      (plusTDatum X R ex).posOf su 0 := by
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hrail : routePerm X ((routeTable X R).L.strand sh, true) = 1 := tablePerm_of_not_old X hAold true
  have hin := railSwap_input (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X R ex) hAn hrail (plusRotIn X R ex sh)
    (plusRotOut X R ex sh) z ρ
  have hout := railSwap_output (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X R ex) hAn hrail (plusRotIn X R ex sh)
    (plusRotOut X R ex sh) z ρ
  show (plusTDatum X R ex).posOf (summedOutSel _ _ _ _ _ su) 1 = _
  rw [hin, hout]
  rw [hin] at hsu
  refine posOf_summedOutSel_pass _ _ _ ?_ (plusTD_readerCount_colour X R ex sh true _ _) su hsu
  simp [summedLeak, plusSmT_colour]

/-- **The typed read cups of an unsummed letter of `D⁺` carry nothing** at every right lift. -/
theorem plusCarriesT_routeCupAt (cr : Fin (plusRD X R ex).signature.coupons → Bool) (y : Letter)
    (hy : plusSm X R ex (plusLo X R ex y) = false) (ρ' : Equiv.Perm 𝐕) :
    plusCarriesT X R ex cr (plusSmT X R ex) (routeCupAt (plusTD X R ex) 𝐟 𝐜 (routePerm X) ρ'
      ((plusCore X R ex).lo y)) = false := by
  unfold routeCupAt
  rw [plusCarriesT_cup]
  exact (plusSmT_lo X R ex _ _).trans hy

open Classical in
theorem plusLeafCarries_rot₁ (sh : Bool) (z : Letter) :
    plusLeafCarries X R ex ((plusTypedImage X R ex).coupon 1
      ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusRotIdx X R ex sh z))) = true := by
  unfold plusLeafCarries
  rw [plusTypedImage_coupon, routeTypedCoupon_table, plusCarriesT_table]
  exact decide_eq_true ⟨sh, z, rfl⟩

theorem plusLeafCarries_cap₁ (b : Fin (2 * (routeKeyData X R).names.length)) :
    plusLeafCarries X R ex ((plusTypedImage X R ex).coupon 1 (datumCap ((plusCore X R ex).datum 𝐟 𝐜) b)) = true := by
  unfold plusLeafCarries
  rw [plusTypedImage_coupon, routeTypedCoupon_cap, routeCapAt, plusCarriesT_cap]

theorem plusLeafCarries_cup₁ (y : Letter) (hy : plusSm X R ex (plusLo X R ex y) = false) :
    plusLeafCarries X R ex ((plusTypedImage X R ex).coupon 1
      (datumCup ((plusCore X R ex).datum 𝐟 𝐜) ((plusCore X R ex).lo y))) = false := by
  unfold plusLeafCarries
  rw [plusTypedImage_coupon, routeTypedCoupon_cup]
  exact plusCarriesT_routeCupAt X R ex _ y hy 1

end Irreducible

/-- The typed letters of `D⁺` have positive dimension. -/
theorem plusTDatum_dim_pos (a : Fin (plusTDatum X R ex).letters) : 0 < (plusTDatum X R ex).letterDim a :=
  routeTD_dim_pos X R (nameOf a)

/-- A typed letter of `D⁺` and its dual have one dimension. -/
theorem plusTDatum_dim_dual (a : Fin (plusTDatum X R ex).letters) :
    (plusTDatum X R ex).letterDim ((plusTDatum X R ex).dual a) = (plusTDatum X R ex).letterDim a :=
  (plusTD X R ex).dim_dual a

/-- A typed letter of `D⁺` and its dual have one number of readers. -/
theorem plusTDatum_readerCount_dual (a : Fin (plusTDatum X R ex).letters) :
    (plusTDatum X R ex).readerCount ((plusTDatum X R ex).dual a) = (plusTDatum X R ex).readerCount a :=
  congrArg (plusTDatum X R ex).slots ((plusTD X R ex).letterSort_dual a).symm

set_option hygiene false in
local notation "𝔏𝔉⁺" => leafFold (loD (plusCore X R ex) 𝐟 𝐜) ((routeTable X R).L.strand sh)
  (rotC (plusCore X R ex) 𝐟 𝐜 (routeTable X R) sh (plusRotIdx X R ex sh) (plusRotIn X R ex sh) (plusRotOut X R ex sh))
  (cupLR (plusCore X R ex) 𝐟 𝐜) (capLR (plusCore X R ex) 𝐟 𝐜)
  (capL (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, false)) Z

/-- **A typed leaf of `D⁺` retyped along its source has the links of a leaf and is compatible on its diagonal**
(Section 14.10): at every right lift, the letters of the leaf unsummed, the typed image
at the typed datum of `D⁺` of the leaf of the left rail over the datum of `D⁺`, at the rail coupons of the route,
retyped along its input word, has the origins `dlOrig` and the links `dlSteps` under the coupon outputs off the summed
letters and the carrying coupons `plusCarriesT`, and is compatible at every consistent labelling whose four slots of
the letter `j` read the position of the letter `j + 1` of the input. -/
theorem plusLeafCast_linksCompat (cr : Fin (plusRD X R ex).signature.coupons → Bool) (sh : Bool) (Z : Word)
    {U : List (Fin (plusRD X R ex).letters)}
    (hu : [loD (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, true)] ++
      (Z.map (loD (plusCore X R ex) 𝐟 𝐜) ++ [loD (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, false)]) = U)
    (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (castSource hu 𝔏𝔉⁺))
    (hZ : ∀ y ∈ Z, plusSm X R ex (plusLo X R ex y) = false) :
    EntryLinks (plusTD_laws X R ex) (plusCouponOutS X R ex) (plusCarriesT X R ex cr (plusSmT X R ex))
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (castSource hu 𝔏𝔉⁺) h) (dlOrig Z.length)
        (dlSteps Z.length) ∧
      ∀ ℓ (σ : SelWord (plusTDatum X R ex)),
        σ.letters = (𝐓𝐋𝐔).word U (leftLift (𝐓𝐋𝐔).σ U ρ) →
        (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
          (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (castSource hu 𝔏𝔉⁺) h) ℓ →
        (∀ j < Z.length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (castSource hu 𝔏𝔉⁺) h) ℓ).getD (4 * j + i) 0 =
            (plusTDatum X R ex).posOf σ (j + 1)) →
        ExprCompat (plusTD_laws X R ex) (plusCouponOutS X R ex) (plusCarriesT X R ex cr (plusSmT X R ex))
          (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (castSource hu 𝔏𝔉⁺) h) ℓ σ :=
  typedLeafCast_linksCompatOf (plusTypedImage_coupon X R ex) (plusCouponOutS_letters X R ex)
    (plusCarriesT X R ex cr (plusSmT X R ex)) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusRotIn X R ex) (plusRotOut X R ex) (fun sh z ρ g su hsu _ => plusRot_passOut X R ex sh z ρ g su hsu)
    (plusTwist_unit X R ex) (plusCup_liftNatural X R ex) (plusCap_liftNatural X R ex) (plusRot_liftNat X R ex)
    (plusTDatum_dim_pos X R ex) (plusTDatum_dim_dual X R ex) (plusTDatum_readerCount_dual X R ex) sh Z hu ρ h
    (fun y hy ρ' => plusCarriesT_routeCupAt X R ex cr y (hZ y hy) ρ')

/-- `plusLeafCast_linksCompat` at an expression equal to the retyped leaf. -/
theorem plusLeafCast_linksCompat_of_eq (cr : Fin (plusRD X R ex).signature.coupons → Bool) (sh : Bool) (Z : Word)
    {U : List (Fin (plusRD X R ex).letters)}
    (hu : [loD (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, true)] ++
      (Z.map (loD (plusCore X R ex) 𝐟 𝐜) ++ [loD (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, false)]) = U)
    (e : OExpr (plusRD X R ex).signature U (Z.map (loD (plusCore X R ex) 𝐟 𝐜))) (he : e = castSource hu 𝔏𝔉⁺)
    (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (hZ : ∀ y ∈ Z, plusSm X R ex (plusLo X R ex y) = false) :
    EntryLinks (plusTD_laws X R ex) (plusCouponOutS X R ex) (plusCarriesT X R ex cr (plusSmT X R ex))
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) (dlOrig Z.length) (dlSteps Z.length) ∧
      ∀ ℓ (σ : SelWord (plusTDatum X R ex)),
        σ.letters = (𝐓𝐋𝐔).word U (leftLift (𝐓𝐋𝐔).σ U ρ) →
        (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
          (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ →
        (∀ j < Z.length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ).getD (4 * j + i) 0 =
            (plusTDatum X R ex).posOf σ (j + 1)) →
        ExprCompat (plusTD_laws X R ex) (plusCouponOutS X R ex) (plusCarriesT X R ex cr (plusSmT X R ex))
          (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ σ := by
  subst he
  exact plusLeafCast_linksCompat X R ex cr sh Z hu ρ h hZ

/-- **A typed leaf of `D⁺` retyped along its source vanishes off its diagonal** (Section 14.10): at every right lift, the letters of the leaf unsummed, at a consistent labelling some four slots of
whose letter `j` do not all read the position of the letter `j + 1` of the input, the value of its typed image at the
typed datum of `D⁺` vanishes on the selection of the input. -/
theorem plusLeafCast_vanish_of_eq (sh : Bool) (Z : Word) {U : List (Fin (plusRD X R ex).letters)}
    (hu : [loD (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, true)] ++
      (Z.map (loD (plusCore X R ex) 𝐟 𝐜) ++ [loD (plusCore X R ex) 𝐟 𝐜 ((routeTable X R).L.strand sh, false)]) = U)
    (e : OExpr (plusRD X R ex).signature U (Z.map (loD (plusCore X R ex) 𝐟 𝐜))) (he : e = castSource hu 𝔏𝔉⁺)
    (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (hZ : ∀ y ∈ Z, plusSm X R ex (plusLo X R ex y) = false)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h)) (σ : SelWord (plusTDatum X R ex))
    (hσ : σ.letters = (𝐓𝐋𝐔).word U (leftLift (𝐓𝐋𝐔).σ U ρ))
    (hcn : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ)
    (hn : ¬ ∀ j < Z.length, ∀ i < 4,
      (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ).getD (4 * j + i) 0 =
        (plusTDatum X R ex).posOf σ (j + 1)) :
    (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ *
      (plusTDatum X R ex).selAt (plusTD_laws X R ex) ((𝐓𝐋𝐔).word U (leftLift (𝐓𝐋𝐔).σ U ρ))
        ((plusTDatum X R ex).posOf σ) = 0 := by
  subst he
  refine typedLeafCast_vanishOf (plusTypedImage_coupon X R ex) (plusCouponOutS_letters X R ex)
    (plusLeafCarries X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusRotIn X R ex) (plusRotOut X R ex) (fun sh z ρ g su hsu _ => plusRot_passOut X R ex sh z ρ g su hsu)
    (plusTwist_unit X R ex) (plusCup_liftNatural X R ex) (plusCap_liftNatural X R ex) (plusRot_liftNat X R ex)
    (fun k => plusLeafCarries X R ex ((plusTypedImage X R ex).coupon 1 k)) (plusLeafCarries_coupon X R ex)
    (fun sh z => ?_) (fun b => ?_) (tablePerm_dual D DL DR C X.fixed X.finite) (plusSmT_lo X R ex)
    (plusLeafCouponSelS X R ex) (couponFlowS_summedOut _ _ _) sh Z hu ρ h (fun y hy => ?_)
    (fun y hy => ⟨hZ y hy, (plusSm_dual X R ex y).trans (hZ y hy)⟩) ℓ σ hσ hcn hn
  · exact plusLeafCarries_rot₁ X R ex sh z
  · exact plusLeafCarries_cap₁ X R ex b
  · exact plusLeafCarries_cup₁ X R ex y (hZ y hy)

set_option hygiene false in
local notation "𝔖⁺" => readFold (farOf (routeLine X R) (plusGateL₀ X R)) (dualOf (plusRD X R ex) (routeLine X R)
  (plusGateL₀ X R)) (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R)
    (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R)))
  (stripGate (plusCore X R ex) 𝐟 𝐜 (routeNames_nodup X R) (routeTable X R) (plusRotIdx X R ex) (plusRotIn X R ex)
    (plusRotOut X R ex) (routeLine X R) (plusGateL₀ X R))
  (Y.map (loD (plusCore X R ex) 𝐟 𝐜)) (legW (plusCore X R ex) 𝐟 𝐜 (routeTable X R) sh)

/-- The output word of the read gate of a strip of `D⁺`. -/
abbrev plusStripOut (sh : Bool) (Y : Word) : List (Fin (2 * (routeKeyData X R).names.length)) :=
  List.append ((Y.map (loD (plusCore X R ex) 𝐟 𝐜)).map (farOf (routeLine X R) (plusGateL₀ X R)))
    (List.append (innerPort (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R)
      (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R))) (Y.map (loD (plusCore X R ex) 𝐟 𝐜))
      (legW (plusCore X R ex) 𝐟 𝐜 (routeTable X R) sh))
    ((Y.map (loD (plusCore X R ex) 𝐟 𝐜)).map (dualOf (plusRD X R ex) (routeLine X R) (plusGateL₀ X R))).reverse)

/-- **A typed strip of `D⁺` vanishes off the diagonal of its read cup** (Section 14.10):
at every right lift, on a word of unsummed line letters of the names, at a consistent labelling whose slots `j` and
`2m - 1 - j` differ for some letter `j` of the far word, the value of its typed image vanishes on the selection of its
input. -/
theorem plusStrip_vanish_of_eq (sh : Bool) (Y : Word) (hYn : ∀ y ∈ Y, y.1 ∈ (routeKeyData X R).names)
    (hYl : ∀ y ∈ Y, routeLine X R (loD (plusCore X R ex) 𝐟 𝐜 y) = true)
    (hYs : ∀ y ∈ Y, plusSm X R ex (plusLo X R ex y) = false)
    {U V' : List (Fin (plusRD X R ex).letters)} (hu : legW (plusCore X R ex) 𝐟 𝐜 (routeTable X R) sh = U)
    (hv : plusStripOut X R ex sh Y = V') (e : OExpr (plusRD X R ex).signature U V')
    (he : e = castSource hu (castTarget hv 𝔖⁺)) (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h)) (σ : SelWord (plusTDatum X R ex))
    (hσ : σ.letters = (𝐓𝐋𝐔).word U (leftLift (𝐓𝐋𝐔).σ U ρ))
    (hcn : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ)
    (hn : ¬ ∀ j < Y.length, (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ).getD j 0 =
      (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ).getD (Y.length + Y.length - 1 - j) 0) :
    (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ *
      (plusTDatum X R ex).selAt (plusTD_laws X R ex) ((𝐓𝐋𝐔).word U (leftLift (𝐓𝐋𝐔).σ U ρ))
        ((plusTDatum X R ex).posOf σ) = 0 := by
  subst he
  subst hu
  subst hv
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  exact typedStrip_vanishOf (hI := plusTypedImage_coupon X R ex) (hlet := plusCouponOutS_letters X R ex)
    (carries := plusLeafCarries X R ex) (hfT := plusTD_rangeSection X R ex) (hc := (routeLetters X).conj_emb)
    (rotIn := plusRotIn X R ex) (rotOut := plusRotOut X R ex)
    (hrail := fun sh z ρ g su hsu _ => plusRot_passOut X R ex sh z ρ g su hsu) (hB1 := plusTwist_unit X R ex)
    (hcupN := plusCup_liftNatural X R ex) (hcapN := plusCap_liftNatural X R ex) (natural := plusRot_liftNat X R ex)
    (carries₀ := fun k => plusLeafCarries X R ex ((plusTypedImage X R ex).coupon 1 k))
    (hcar := plusLeafCarries_coupon X R ex) (hrot₀ := plusLeafCarries_rot₁ X R ex) (hsm := plusSmT_lo X R ex)
    (couponSel := plusLeafCouponSelS X R ex) (hflow := couponFlowS_summedOut _ _ _)
    (hA := fun sh => (routeStrand_names X R sh).1)
    (hsA := fun sh => tablePerm_of_not_old X (routeStrand_names X R sh).2 true)
    (routeNames_nodup X R) (routeLine X R) (plusGateL₀ X R) sh Y hYn hYl
    (fun y hy => ⟨hYs y hy, (plusSm_dual X R ex y).trans (hYs y hy)⟩) ρ h ℓ σ hσ hcn hn

end Plus

/-! ## The typed leaves of the island cores at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) ex)

set_option hygiene false in
local notation "𝔏𝔉⁺" => leafFold (loD (plusCore X (routeTyping X) ex) 𝐟 𝐜) ((routeTable X (routeTyping X)).L.strand sh)
  (rotC (plusCore X (routeTyping X) ex) 𝐟 𝐜 (routeTable X (routeTyping X)) sh (plusRotIdx X (routeTyping X) ex sh)
    (plusRotIn X (routeTyping X) ex sh) (plusRotOut X (routeTyping X) ex sh))
  (cupLR (plusCore X (routeTyping X) ex) 𝐟 𝐜) (capLR (plusCore X (routeTyping X) ex) 𝐟 𝐜)
  (capL (plusCore X (routeTyping X) ex) 𝐟 𝐜 ((routeTable X (routeTyping X)).L.strand sh, false)) v

/-- **A leaf of an island core of the route at the kit, read in `D⁺`, is the enlarged leaf of its shore over the datum
of `D⁺`**, at the rail coupons of the route, retyped along its source `[Aᵛ] Z [A]`. -/
theorem plusOld_kitLeaf (sh : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.dl sh) u v = some e₀)
    (hu : u.map (routeDatumAt X 𝐑).lo = u.map (plusLo X 𝐑 ex))
    (hv : v.map (routeDatumAt X 𝐑).lo = v.map (plusLo X 𝐑 ex)) :
    ∃ hU : [loD (plusCore X 𝐑 ex) 𝐟 𝐜 ((routeTable X 𝐑).L.strand sh, true)] ++
        (v.map (loD (plusCore X 𝐑 ex) 𝐟 𝐜) ++ [loD (plusCore X 𝐑 ex) 𝐟 𝐜 ((routeTable X 𝐑).L.strand sh, false)]) =
        u.map (plusLo X 𝐑 ex),
      castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀)) = castSource hU 𝔏𝔉⁺ := by
  simp only [kitCoreAt, RouteCoupons.coreAt] at he
  split_ifs at he with h₁
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨-, rfl⟩ := dlAtOf_eq he'
  refine ⟨by rw [h₁]; simp only [List.map_append, List.map_cons, List.map_nil]; rfl, ?_⟩
  apply eq_of_heq
  refine (castSource_heq' _ _).trans ((castTarget_heq' _ _).trans ?_)
  exact (EvenDatumCore'.oldExpr_dlEntry_heq (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 ex)
    (plusWords (routeTable X 𝐑) (routeKeyData X 𝐑)) (plusTable (routeTable X 𝐑) (routeKeyData X 𝐑)) 𝐟 𝐜
    (routeTable X 𝐑) (routeRotIdx X 𝐑) (route_rot_in X 𝐑) (route_rot_out X 𝐑) sh v _).trans (castSource_heq' _ _).symm

set_option hygiene false in
local notation "𝔖⁺" => readFold (farOf (routeLine X (routeTyping X)) (plusGateL₀ X (routeTyping X)))
  (dualOf (plusRD X (routeTyping X) ex) (routeLine X (routeTyping X)) (plusGateL₀ X (routeTyping X)))
  (portNext (plusRD X (routeTyping X) ex) (routeLine X (routeTyping X)) (plusGateL₀ X (routeTyping X))
    (SymPlGH.Record.Direct.legPorts (plusCore X (routeTyping X) ex) 𝐟 𝐜 (routeTable X (routeTyping X))))
  (stripGate (plusCore X (routeTyping X) ex) 𝐟 𝐜 (routeNames_nodup X (routeTyping X)) (routeTable X (routeTyping X))
    (plusRotIdx X (routeTyping X) ex) (plusRotIn X (routeTyping X) ex) (plusRotOut X (routeTyping X) ex)
    (routeLine X (routeTyping X)) (plusGateL₀ X (routeTyping X)))
  ((RouteCoupons.farWordOf v).map (loD (plusCore X (routeTyping X) ex) 𝐟 𝐜))
  (legW (plusCore X (routeTyping X) ex) 𝐟 𝐜 (routeTable X (routeTyping X)) sh)

/-- **A strip of an island core of the route at the kit, read in `D⁺`, is the read gate of its far word over the datum
of `D⁺`** at the rail coupons of the route; its far word is a word of old line letters of the names. -/
theorem plusOld_kitStrip (sh : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.sl sh) u v = some e₀)
    (hu : u.map (routeDatumAt X 𝐑).lo = u.map (plusLo X 𝐑 ex))
    (hv : v.map (routeDatumAt X 𝐑).lo = v.map (plusLo X 𝐑 ex))
    (e : OExpr (plusRD X 𝐑 ex).signature (u.map (plusLo X 𝐑 ex)) (v.map (plusLo X 𝐑 ex)))
    (hee : e = castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) :
    (∀ y ∈ RouteCoupons.farWordOf v, y.1 ∈ (routeKeyData X 𝐑).names) ∧
      (∀ y ∈ RouteCoupons.farWordOf v, routeLine X 𝐑 (loD (plusCore X 𝐑 ex) 𝐟 𝐜 y) = true) ∧
      (∀ y ∈ RouteCoupons.farWordOf v, y.1 ∈ (routeTable X 𝐑).oldLetters) ∧
      ∃ (hU : legW (plusCore X 𝐑 ex) 𝐟 𝐜 (routeTable X 𝐑) sh = u.map (plusLo X 𝐑 ex))
        (hV : plusStripOut X 𝐑 ex sh (RouteCoupons.farWordOf v) = v.map (plusLo X 𝐑 ex)),
        e = castSource hU (castTarget hV 𝔖⁺) := by
  simp only [kitCoreAt, RouteCoupons.coreAt] at he
  split_ifs at he with hh
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  have hold := slAtOf_old he'
  obtain ⟨hY, rfl⟩ := slAtOf_eq he'
  refine ⟨hY.1, hY.2, hold, by rw [hh.1]; rfl, ?_, ?_⟩
  · exact (EvenDatumCore'.withKeys_slOut (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 ex)
      (plusWords (routeTable X 𝐑) (routeKeyData X 𝐑)) (plusTable (routeTable X 𝐑) (routeKeyData X 𝐑)) 𝐟 𝐜
      (routeTable X 𝐑) (routeLine X 𝐑) (plusGateL₀ X 𝐑) sh _ hY.2).trans
      ((congrArg (List.map (routeDatumAt X 𝐑).lo) hh.2.symm).trans (congrArg (List.map · v) (routeLo_eq_plusLo X 𝐑 ex)))
  · have H := EvenDatumCore'.oldExpr_slEntry_heq (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 ex)
      (plusWords (routeTable X 𝐑) (routeKeyData X 𝐑)) (plusTable (routeTable X 𝐑) (routeKeyData X 𝐑)) 𝐟 𝐜
      (routeTable X 𝐑) (routeRotIdx X 𝐑) (route_rot_in X 𝐑) (route_rot_out X 𝐑) (routeNames_nodup X 𝐑) (routeLine X 𝐑)
      (plusGateL₀ X 𝐑) sh _ hY.2 (congrArg (List.map _) hh.1.symm) (congrArg (List.map _) hh.2.symm)
    have H2 := (heq_of_eq hee).trans ((castSource_heq' _ _).trans (castTarget_heq' _ _))
    exact EvenDatumCore'.eq_castSource_castTarget_of_heq _ _ e _ (H2.trans H)

attribute [local irreducible] plusCore plusTD

/-- **The typed leaves of the island cores of `D⁺` at the kit have the links of a leaf and are compatible on their
diagonal** (Section 14.10, Lemma 14.37): at every right lift, at a leaf of an island
core of the route on the source `[Aᵛ] Z [A]` read in `D⁺`, the letters of `Z` unsummed, the typed image of the entry at
the typed datum of `D⁺` has the origins `dlOrig` and the links `dlSteps` under the coupon outputs off the summed letters
and the carrying coupons `plusCarriesT`, and is compatible at every consistent labelling whose four slots of the letter
`j` read the position of the letter `j + 1` of the input. -/
theorem plusIslandLeaf_linksCompat (cr : Fin (plusRD X 𝐑 ex).signature.coupons → Bool) (sh : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.dl sh) u v = some e₀)
    (hu : u.map (routeDatumAt X 𝐑).lo = u.map (plusLo X 𝐑 ex))
    (hv : v.map (routeDatumAt X 𝐑).lo = v.map (plusLo X 𝐑 ex)) (ρ : Equiv.Perm 𝐕)
    (hU : Expr.Untwisted (𝐓𝐋𝐔).σ (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))))
    (hZ : ∀ y ∈ v, plusSm X 𝐑 ex (plusLo X 𝐑 ex y) = false) :
    EntryLinks (plusTD_laws X 𝐑 ex) (plusCouponOutS X 𝐑 ex) (plusCarriesT X 𝐑 ex cr (plusSmT X 𝐑 ex))
        (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) hU)
        (dlOrig v.length) (dlSteps v.length) ∧
      ∀ ℓ (σ : SelWord (plusTDatum X 𝐑 ex)),
        σ.letters = (𝐓𝐋𝐔).word (u.map (plusLo X 𝐑 ex)) (leftLift (𝐓𝐋𝐔).σ (u.map (plusLo X 𝐑 ex)) ρ) →
        (plusTDatum X 𝐑 ex).ConsistentNode (plusTD_laws X 𝐑 ex) (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ
          (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) hU) ℓ →
        (∀ j < v.length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ
            (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) hU) ℓ).getD (4 * j + i) 0 =
            (plusTDatum X 𝐑 ex).posOf σ (j + 1)) →
        ExprCompat (plusTD_laws X 𝐑 ex) (plusCouponOutS X 𝐑 ex) (plusCarriesT X 𝐑 ex cr (plusSmT X 𝐑 ex))
          (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ
            (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) hU) ℓ σ := by
  obtain ⟨hU', heq⟩ := plusOld_kitLeaf X ex sh u v e₀ he hu hv
  exact plusLeafCast_linksCompat_of_eq X 𝐑 ex cr sh v hU' _ heq ρ hU hZ

/-- **The typed leaves of the island cores of `D⁺` at the kit vanish off their diagonal**: at every right lift, the letters of the target unsummed. -/
theorem plusIslandLeaf_vanishTyped (sh : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.dl sh) u v = some e₀)
    (hu : u.map (routeDatumAt X 𝐑).lo = u.map (plusLo X 𝐑 ex))
    (hv : v.map (routeDatumAt X 𝐑).lo = v.map (plusLo X 𝐑 ex))
    (e : OExpr (plusRD X 𝐑 ex).signature (u.map (plusLo X 𝐑 ex)) (v.map (plusLo X 𝐑 ex)))
    (hee : e = castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) (ρ : Equiv.Perm 𝐕)
    (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (hZ : ∀ y ∈ v, plusSm X 𝐑 ex (plusLo X 𝐑 ex y) = false)
    (ℓ : Expr.Labels (plusTDatum X 𝐑 ex).Perms (plusTDatum X 𝐑 ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU))
    (σ : SelWord (plusTDatum X 𝐑 ex))
    (hσ : σ.letters = (𝐓𝐋𝐔).word (u.map (plusLo X 𝐑 ex)) (leftLift (𝐓𝐋𝐔).σ (u.map (plusLo X 𝐑 ex)) ρ))
    (hcn : (plusTDatum X 𝐑 ex).ConsistentNode (plusTD_laws X 𝐑 ex)
      (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ)
    (hn : ¬ ∀ j < v.length, ∀ i < 4,
      (readVals (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ).getD (4 * j + i) 0 =
        (plusTDatum X 𝐑 ex).posOf σ (j + 1)) :
    (plusTDatum X 𝐑 ex).unitOf (plusTD_laws X 𝐑 ex) (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ *
      (plusTDatum X 𝐑 ex).selAt (plusTD_laws X 𝐑 ex) ((𝐓𝐋𝐔).word (u.map (plusLo X 𝐑 ex))
        (leftLift (𝐓𝐋𝐔).σ (u.map (plusLo X 𝐑 ex)) ρ)) ((plusTDatum X 𝐑 ex).posOf σ) = 0 := by
  obtain ⟨hU', heq⟩ := plusOld_kitLeaf X ex sh u v e₀ he hu hv
  exact plusLeafCast_vanish_of_eq X 𝐑 ex sh v hU' e (hee.trans heq) ρ hU hZ ℓ σ hσ hcn hn

/-- **The typed strips of the island cores of `D⁺` at the kit vanish off the diagonal of their read cup**, at every right lift. -/
theorem plusIslandStrip_vanishTyped (sh : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.sl sh) u v = some e₀)
    (hu : u.map (routeDatumAt X 𝐑).lo = u.map (plusLo X 𝐑 ex))
    (hv : v.map (routeDatumAt X 𝐑).lo = v.map (plusLo X 𝐑 ex))
    (e : OExpr (plusRD X 𝐑 ex).signature (u.map (plusLo X 𝐑 ex)) (v.map (plusLo X 𝐑 ex)))
    (hee : e = castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀))) (ρ : Equiv.Perm 𝐕)
    (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (ℓ : Expr.Labels (plusTDatum X 𝐑 ex).Perms (plusTDatum X 𝐑 ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU))
    (σ : SelWord (plusTDatum X 𝐑 ex))
    (hσ : σ.letters = (𝐓𝐋𝐔).word (u.map (plusLo X 𝐑 ex)) (leftLift (𝐓𝐋𝐔).σ (u.map (plusLo X 𝐑 ex)) ρ))
    (hcn : (plusTDatum X 𝐑 ex).ConsistentNode (plusTD_laws X 𝐑 ex)
      (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ)
    (hn : ¬ ∀ j < (RouteCoupons.farWordOf v).length,
      (readVals (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ).getD j 0 =
        (readVals (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ).getD
          ((RouteCoupons.farWordOf v).length + (RouteCoupons.farWordOf v).length - 1 - j) 0) :
    (plusTDatum X 𝐑 ex).unitOf (plusTD_laws X 𝐑 ex) (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ e hU) ℓ *
      (plusTDatum X 𝐑 ex).selAt (plusTD_laws X 𝐑 ex) ((𝐓𝐋𝐔).word (u.map (plusLo X 𝐑 ex))
        (leftLift (𝐓𝐋𝐔).σ (u.map (plusLo X 𝐑 ex)) ρ)) ((plusTDatum X 𝐑 ex).posOf σ) = 0 := by
  obtain ⟨hYn, hYl, hYo, hU', hV', heq⟩ := plusOld_kitStrip X ex sh u v e₀ he hu hv e hee
  exact plusStrip_vanish_of_eq X 𝐑 ex sh _ hYn hYl (fun y hy => plusSm_old X 𝐑 ex (hYo y hy)) hU' hV' e heq ρ hU
    ℓ σ hσ hcn hn

variable (B : KitBlocks X) (V : KitBanks B)

/-- **The typed leaf entries of the table of the island data of `D⁺` have the links of a leaf and are compatible on
their diagonal** (Section 14.10, Lemma 14.37): at a label of a leaf of an island core,
at every right lift, the letters of the target unsummed. -/
theorem plusIslandTableI_leaf_linksCompat (cr : Fin (plusRD X 𝐑 (kitExtra X B V)).signature.coupons → Bool)
    {l : ℕ} {sh : Bool} (hl : routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh))
    {u v : Word}
    {e : OExpr (plusRD X 𝐑 (kitExtra X B V)).signature (u.map (plusLo X 𝐑 (kitExtra X B V)))
      (v.map (plusLo X 𝐑 (kitExtra X B V)))}
    (he : plusIslandTableI X B V l u v = some e) (ρ : Equiv.Perm 𝐕)
    (hU : Expr.Untwisted (routeLiftedU (plusTD X 𝐑 (kitExtra X B V)) 𝐟 𝐜 (routePerm X)
      (plusCore X 𝐑 (kitExtra X B V))).σ e)
    (hZ : ∀ y ∈ v, plusSm X 𝐑 (kitExtra X B V) (plusLo X 𝐑 (kitExtra X B V) y) = false) :
    EntryLinks (plusTD_laws X 𝐑 (kitExtra X B V)) (plusCouponOutS X 𝐑 (kitExtra X B V))
        (plusCarriesT X 𝐑 (kitExtra X B V) cr (plusSmT X 𝐑 (kitExtra X B V)))
        (LiftedLetters.typedImage (plusTypedImage X 𝐑 (kitExtra X B V)) ρ e hU) (dlOrig v.length)
        (dlSteps v.length) ∧
      ∀ ℓ (σ : SelWord (plusTDatum X 𝐑 (kitExtra X B V))),
        σ.letters = (routeLiftedU (plusTD X 𝐑 (kitExtra X B V)) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 (kitExtra X B V))).word
          (u.map (plusLo X 𝐑 (kitExtra X B V))) (leftLift (routeLiftedU (plusTD X 𝐑 (kitExtra X B V)) 𝐟 𝐜
            (routePerm X) (plusCore X 𝐑 (kitExtra X B V))).σ (u.map (plusLo X 𝐑 (kitExtra X B V))) ρ) →
        (plusTDatum X 𝐑 (kitExtra X B V)).ConsistentNode (plusTD_laws X 𝐑 (kitExtra X B V))
          (LiftedLetters.typedImage (plusTypedImage X 𝐑 (kitExtra X B V)) ρ e hU) ℓ →
        (∀ j < v.length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage (plusTypedImage X 𝐑 (kitExtra X B V)) ρ e hU) ℓ).getD (4 * j + i) 0 =
            (plusTDatum X 𝐑 (kitExtra X B V)).posOf σ (j + 1)) →
        ExprCompat (plusTD_laws X 𝐑 (kitExtra X B V)) (plusCouponOutS X 𝐑 (kitExtra X B V))
          (plusCarriesT X 𝐑 (kitExtra X B V) cr (plusSmT X 𝐑 (kitExtra X B V)))
          (LiftedLetters.typedImage (plusTypedImage X 𝐑 (kitExtra X B V)) ρ e hU) ℓ σ := by
  have htr := ne_plusTrLabel_of_coreOf X hl
  have he' : kitIslandTableI X B V l u v = some e := by
    rw [← plusEvalTableT_ne X 𝐑 (kitExtra X B V) (kitIslandTableI X B V) htr u v]
    exact he
  rcases kitIslandTableI_cases X B V he' with ⟨s, b, hb, rfl, -⟩ | ⟨k, e₀, hk, -, hke, rfl⟩
  · rw [kitCloseLabel_coreOf X B V s hb] at hl
    cases hl
  · rw [hl] at hk
    cases hk
    exact plusIslandLeaf_linksCompat X (kitExtra X B V) cr sh u v e₀ hke _ _ ρ hU hZ

end Kit

/-! ## The typed leaves of the private expression vanish off their diagonal -/

section KitVanish

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (rail : Letter → Bool)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)

/-- **A leaf node of the private expression vanishes off its diagonal** at every right lift (Section 14.10, Lemma 14.37): at a table node at the label of a leaf of an island core whose target letters
are unsummed, at a labelling consistent at the lift and reading the slot tuple `τ`, when some four slots of a letter
`j` of the target do not all name the position of the letter `j + 1` of the source in the selection `tu`, the value at
the lift vanishes on `tu`. -/
theorem plusIslandLeaf_vanish (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws (.table l s t) = some (E, ps))
    (hl : coreLeafL (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) l = true) (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) E.2.2)
    (τ : List (Fin d)) (tu : TSel (fun a => (plusRD X 𝐑 𝐱).readerCount a))
    (hc : (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭
      (fun a => (plusRD X 𝐑 𝐱).readerCount a) ρ E.2.2 ℓ)
    (hy : Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ) (htu : tu.letters = E.1)
    (hZ : ∀ y ∈ portWordAt ws t, plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 y) = false)
    (hn : ¬ LeafDiag X 𝐑 𝐱 ((portWordAt ws s).map (plusLo X 𝐑 𝐱)) (portWordAt ws t).length τ tu) :
    (𝐓𝐋𝐔).unitL (plusTD_laws X 𝐑 𝐱) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱)
      (fun a => (plusRD X 𝐑 𝐱).readerCount a) (𝐡𝐫𝐝) ρ E.2.2 ℓ *
        (𝐓𝐋𝐔).selAtL (plusTD_laws X 𝐑 𝐱) E.1 (leftLift (𝐓𝐋𝐔).σ E.1 ρ) tu.pos = 0 := by
  obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  obtain ⟨sh, hk⟩ : ∃ sh, routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh) := by
    unfold coreLeafL at hl
    split at hl
    · exact ⟨_, by assumption⟩
    · cases hl
  have htr := ne_plusTrLabel_of_coreOf X hk
  have hU := plusIslandI_untwisted X B V l _ _ e htr he'
  have hi : kitIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := by
    rw [← plusEvalTableT_ne X 𝐑 𝐱 (kitIslandTableI X B V) htr]
    exact he'
  rcases kitIslandTableI_cases X B V hi with ⟨s', b, hb, hls, -⟩ | ⟨k, e₀, hk', -, hke, hee⟩
  · rw [hls, kitCloseLabel_coreOf X B V s' hb] at hk
    cases hk
  rw [hk] at hk'
  cases hk'
  refine (𝐓𝐋𝐔).unitL_mul_selAtL_eq_zero_of_typed (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱) (𝐡𝐫𝐝)
    (plusTwist X 𝐑 𝐱) (plusTwist_unit X 𝐑 𝐱) ρ e hU ℓ tu.pos ?_
  have hcn := ((𝐓𝐋𝐔).liftConsistentNode_iff_typed (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱)
    (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) (plusTwist X 𝐑 𝐱) (plusTwist_unit X 𝐑 𝐱) 𝐚𝐜𝐭
    (fun g => copySlotConj_one _ _ g) ρ e hU ℓ).mp hc
  have hyT := ((𝐓𝐋𝐔).agrees_typedLabel_iff (plusTypedImage X 𝐑 𝐱) (𝐡𝐫𝐝) code hr
    (plusTD_readerCount_le X 𝐑 𝐱 hr) ρ e hU ℓ (readSlots e) τ).mpr hy
  have hrv := readVals_of_agrees code (plusTD_readerCount_le X 𝐑 𝐱 hr)
    (LiftedLetters.typedImage (plusTypedImage X 𝐑 𝐱) ρ e hU)
    (LiftedLetters.typedLabel (plusTypedImage X 𝐑 𝐱) (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) ρ e hU ℓ) τ (by
    rw [readSlots_typedImage (plusTypedImage X 𝐑 𝐱) ρ e hU]
    exact hyT)
  have key := plusIslandLeaf_vanishTyped X 𝐱 sh _ _ e₀ hke _ _ e hee ρ hU hZ
    (LiftedLetters.typedLabel (plusTypedImage X 𝐑 𝐱) (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) ρ e hU ℓ)
    ((𝐓𝐋𝐔).selWord (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) tu
      (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusLo X 𝐑 𝐱)) ρ))
    ((𝐓𝐋𝐔).letters_selWord _ (𝐡𝐫𝐝) tu _ htu) hcn ?_
  · rwa [(𝐓𝐋𝐔).posOf_selWord] at key
  · intro H
    refine hn fun j hj _ _ i hi => ?_
    have h3 : (τ.map Fin.val).getD (4 * j + i) 0 = _ :=
      (congrArg (fun l => List.getD l (4 * j + i) 0) hrv).symm.trans (H j hj i hi)
    rw [(𝐓𝐋𝐔).posOf_selWord] at h3
    rw [← h3]
    simp [slotVal, List.getD_eq_getElem?_getD]

/-- **A strip node of the private expression vanishes off the diagonal of its read cup** at every right lift
(Section 14.10, Lemma 14.37): at a table node at the label of a strip of an island core,
at a labelling consistent at the lift and reading the slot tuple `τ`, when the slots `i` and `2m - 1 - i` of the read
cup of its far word of `m` letters differ for some `i`, the value at the lift vanishes on every selection. -/
theorem plusIslandStrip_vanish (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws (.table l s t) = some (E, ps))
    (hl : coreStripL (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) l = true) (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) E.2.2)
    (τ : List (Fin d)) (tu : TSel (fun a => (plusRD X 𝐑 𝐱).readerCount a))
    (hc : (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭
      (fun a => (plusRD X 𝐑 𝐱).readerCount a) ρ E.2.2 ℓ)
    (hy : Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ) (htu : tu.letters = E.1)
    (hn : ¬ StripDiagP (RouteCoupons.farWordOf (portWordAt ws t)).length τ) :
    (𝐓𝐋𝐔).unitL (plusTD_laws X 𝐑 𝐱) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱)
      (fun a => (plusRD X 𝐑 𝐱).readerCount a) (𝐡𝐫𝐝) ρ E.2.2 ℓ *
        (𝐓𝐋𝐔).selAtL (plusTD_laws X 𝐑 𝐱) E.1 (leftLift (𝐓𝐋𝐔).σ E.1 ρ) tu.pos = 0 := by
  obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  obtain ⟨sh, hk⟩ : ∃ sh, routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.sl sh) := by
    unfold coreStripL at hl
    split at hl
    · exact ⟨_, by assumption⟩
    · cases hl
  have htr := ne_plusTrLabel_of_coreOf X hk
  have hU := plusIslandI_untwisted X B V l _ _ e htr he'
  have hi : kitIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := by
    rw [← plusEvalTableT_ne X 𝐑 𝐱 (kitIslandTableI X B V) htr]
    exact he'
  rcases kitIslandTableI_cases X B V hi with ⟨s', b, hb, hls, -⟩ | ⟨k, e₀, hk', -, hke, hee⟩
  · rw [hls, kitCloseLabel_coreOf X B V s' hb] at hk
    cases hk
  rw [hk] at hk'
  cases hk'
  refine (𝐓𝐋𝐔).unitL_mul_selAtL_eq_zero_of_typed (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱) (𝐡𝐫𝐝)
    (plusTwist X 𝐑 𝐱) (plusTwist_unit X 𝐑 𝐱) ρ e hU ℓ tu.pos ?_
  have hcn := ((𝐓𝐋𝐔).liftConsistentNode_iff_typed (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱)
    (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) (plusTwist X 𝐑 𝐱) (plusTwist_unit X 𝐑 𝐱) 𝐚𝐜𝐭
    (fun g => copySlotConj_one _ _ g) ρ e hU ℓ).mp hc
  have hyT := ((𝐓𝐋𝐔).agrees_typedLabel_iff (plusTypedImage X 𝐑 𝐱) (𝐡𝐫𝐝) code hr
    (plusTD_readerCount_le X 𝐑 𝐱 hr) ρ e hU ℓ (readSlots e) τ).mpr hy
  have hrv := readVals_of_agrees code (plusTD_readerCount_le X 𝐑 𝐱 hr)
    (LiftedLetters.typedImage (plusTypedImage X 𝐑 𝐱) ρ e hU)
    (LiftedLetters.typedLabel (plusTypedImage X 𝐑 𝐱) (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) ρ e hU ℓ) τ (by
    rw [readSlots_typedImage (plusTypedImage X 𝐑 𝐱) ρ e hU]
    exact hyT)
  have key := plusIslandStrip_vanishTyped X 𝐱 sh _ _ e₀ hke _ _ e hee ρ hU
    (LiftedLetters.typedLabel (plusTypedImage X 𝐑 𝐱) (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) ρ e hU ℓ)
    ((𝐓𝐋𝐔).selWord (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) tu
      (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusLo X 𝐑 𝐱)) ρ))
    ((𝐓𝐋𝐔).letters_selWord _ (𝐡𝐫𝐝) tu _ htu) hcn ?_
  · rwa [(𝐓𝐋𝐔).posOf_selWord] at key
  · intro H
    refine hn fun i hi => ?_
    have h3 : (τ.map Fin.val).getD i 0 = (τ.map Fin.val).getD
        ((RouteCoupons.farWordOf (portWordAt ws t)).length + (RouteCoupons.farWordOf (portWordAt ws t)).length - 1 - i)
          0 :=
      (congrArg (fun l => List.getD l i 0) hrv).symm.trans ((H i hi).trans
        (congrArg (fun l => List.getD l _ 0) hrv))
    rw [two_mul]
    simpa [slotVal, List.getD_eq_getElem?_getD] using h3

end KitVanish

end SymPlGH.Paper.Section14Record
