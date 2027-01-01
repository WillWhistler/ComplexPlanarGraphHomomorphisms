module

public import SymPlGH.Problem.NativeSeam.NativeSeamRosterCurrent
public import SymPlGH.Problem.BlackFace.BlackFaceNativeRosterSource

/-!
# The deterministic checkerboard roster has the placed drawing

The coupon chart enumerates the original sites, signed edge
occurrences, selected face and unopened faces in writer order.
The shared numbers are the printed checkerboard wire numbers.
Private vertices and edge occurrences are then allocated mechanically.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted PlanarHom.MultiGraph
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (input : SeededCheckerboardInput P)

abbrev BlackFaceDeterministicRoster.host := input.source.graph
open BlackFaceDeterministicRoster
abbrev BlackFaceDeterministicRoster.neg := (publicNegativeRoster (host input)).length
abbrev BlackFaceDeterministicRoster.faces := (otherBlackFaceRoots (publicBlockFaceMap (host input))
  (by
    let g := (host input).toOrdinaryInput
    exact (g.val.computedMap_isPlanar (Classical.choose g.property) (Classical.choose_spec g.property)).1)
  input.seed.val).length
/-- Count the two exterior bands, original signed squares and all trace sites. -/
abbrev checkerboardNativeCouponCount := ((host input).val.leftVertices+(host input).val.rightVertices)+(neg input+(1+faces input))

local notation "Coupon" => CheckerboardNativeCoupon (host input) input.success input.seed
local notation "Socket" => CheckerboardNativeSocket (host input) input.success input.seed
local notation "Wire" => CheckerboardNativeWire (host input) input.success

def faceChoice {n : ℕ} : Fin 1 ⊕ Fin n ≃ Option (Fin n) where
  toFun := Sum.elim (fun _ => none) some
  invFun := fun f => f.elim (.inl 0) Sum.inr
  left_inv := by
    rintro (i|i)
    · exact congrArg Sum.inl (Fin.eq_zero i).symm
    · rfl
  right_inv := by intro f; cases f <;> rfl

abbrev faceOrder {others : ℕ} : Fin (1+others) ≃ Option (Fin others) :=
  finSumFinEquiv.symm.trans faceChoice

abbrev signedFaceOrder {negatives others : ℕ} {E : Type} (signed : Fin negatives ≃ E) :
    Fin (negatives+(1+others)) ≃ E ⊕ Option (Fin others) :=
  finSumFinEquiv.symm.trans (signed.sumCongr faceOrder)

def orderedCoupons {left right negatives others : ℕ} {E : Type} (signed : Fin negatives ≃ E) :
    Fin ((left+right)+(negatives+(1+others))) ≃ (Fin left ⊕ Fin right) ⊕ (E ⊕ Option (Fin others)) :=
  finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr (signedFaceOrder signed))

private theorem ofFn_split {X : Type} {m n : ℕ} (f : Fin m ⊕ Fin n → X) :
    List.ofFn (f ∘ finSumFinEquiv.symm) =
      List.ofFn (fun i => f (.inl i)) ++ List.ofFn (fun i => f (.inr i)) := by
  rw [List.ofFn_add]
  have first (i : Fin m) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right m n) i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  simp only [Function.comp_apply,first,finSumFinEquiv_symm_apply_natAdd]

private theorem orderedCoupons_word {left right negatives others : ℕ} {E X : Type}
    (signed : Fin negatives ≃ E) (f : (Fin left ⊕ Fin right) ⊕ (E ⊕ Option (Fin others)) → X) :
    List.ofFn (f ∘ orderedCoupons signed) =
      List.ofFn (fun v => f (.inl (.inl v))) ++ List.ofFn (fun v => f (.inl (.inr v))) ++
        List.ofFn (fun i => f (.inr (.inl (signed i)))) ++
          f (.inr (.inr none)) :: List.ofFn (fun i => f (.inr (.inr (some i)))) := by
  let atSite (s : Fin left ⊕ Fin right) := f (.inl s)
  let atFace (s : Option (Fin others)) := f (.inr (.inr s))
  let atBack (s : E ⊕ Option (Fin others)) := f (.inr s)
  have facesWord : List.ofFn (atFace ∘ faceOrder) =
      atFace none :: List.ofFn (atFace ∘ some) := by
    have split := ofFn_split (atFace ∘ (faceChoice : Fin 1 ⊕ Fin others ≃ _))
    change List.ofFn (atFace ∘ faceOrder) =
      List.ofFn (fun _ : Fin 1 => atFace none) ++ List.ofFn (atFace ∘ some) at split
    simpa only [List.ofFn_const,List.replicate_one,List.singleton_append] using split
  have signedFacesWord : List.ofFn (atBack ∘ signedFaceOrder signed) =
      List.ofFn (fun i => f (.inr (.inl (signed i)))) ++ atFace none :: List.ofFn (atFace ∘ some) := by
    have split := ofFn_split (atBack ∘ signed.sumCongr (faceOrder (others := others)))
    change List.ofFn (atBack ∘ signedFaceOrder signed) =
      List.ofFn (fun i => f (.inr (.inl (signed i)))) ++ List.ofFn (atFace ∘ faceOrder) at split
    exact split.trans (congrArg (_ ++ ·) facesWord)
  have front := ofFn_split atSite
  have both := ofFn_split (f ∘ finSumFinEquiv.symm.sumCongr (signedFaceOrder signed))
  change List.ofFn (f ∘ orderedCoupons signed) =
    List.ofFn (atSite ∘ finSumFinEquiv.symm) ++ List.ofFn (atBack ∘ signedFaceOrder signed) at both
  rw [both,front,signedFacesWord]
  simp only [List.append_assoc,atSite,atFace,Function.comp_def]

/-- The literal old owner numbers used by the native roster. -/
def checkerboardNativeCouponOrder : Fin (checkerboardNativeCouponCount input) ≃ Coupon :=
  orderedCoupons ((publicNegativeEdgeRank (host input) input.success).symm)

/-- The old owner numbers are exactly the five bands written by the program. -/
theorem checkerboardNativeCouponOrder_word {X : Type} (f : Coupon → X) :
    List.ofFn (f ∘ checkerboardNativeCouponOrder input) =
      List.ofFn (fun v => f (.inl (.inl v))) ++ List.ofFn (fun v => f (.inl (.inr v))) ++
        List.ofFn (fun i => f (.inr (.inl ((publicNegativeEdgeRank (host input) input.success).symm i)))) ++
          f (.inr (.inr none)) :: List.ofFn (fun i => f (.inr (.inr (some i)))) :=
  orderedCoupons_word ((publicNegativeEdgeRank (host input) input.success).symm) f


variable (pieces : CheckerboardNativePieces input.source.graph input.success input.seed R)
    (logical : ∀ c : CheckerboardNativeCoupon input.source.graph input.success input.seed,
      Fin (pieces c).width ≃ CheckerboardNativeSocket input.source.graph input.success input.seed c)

local notation "Seam" => checkerboardNativeSocketWire (host input) input.success input.seed
local notation "Side" => checkerboardNativeWireShore (host input) input.success
local notation "Assembly" => checkerboardNativeSeamGraph (host input) input.success input.seed R pieces

/-- The numbers chosen by the checkerboard socket and coupon writers. -/
def checkerboardNativeRosterNames : NativeSeamRosterNames Seam Side pieces where
  count := checkerboardNativeCouponCount input
  coupon := checkerboardNativeCouponOrder input
  shared := (checkerboardLeftRailCount (host input),checkerboardRightRailCount (host input))
  wire := checkerboardNativeWireNumber (host input) input.success
  wire_shore := checkerboardNativeWireNumber_shore (host input) input.success
  logical := logical

abbrev N_blackFaceDeterministicRoster := checkerboardNativeRosterNames R input pieces logical

/-- Literal checkerboard templates at the original coupon roles. -/
def checkerboardNativeBandsFromPieces : CheckerboardNativeTemplateBands P :=
  ((List.ofFn (fun v => (N_blackFaceDeterministicRoster R input pieces logical).literalTemplate (.inl (.inl v))),
    List.ofFn (fun v => (N_blackFaceDeterministicRoster R input pieces logical).literalTemplate (.inl (.inr v)))),
    (List.ofFn (fun i => (N_blackFaceDeterministicRoster R input pieces logical).literalTemplate
      (.inr (.inl ((publicNegativeEdgeRank (host input) input.success).symm i)))),
    ((N_blackFaceDeterministicRoster R input pieces logical).literalTemplate (.inr (.inr none)),
      List.ofFn (fun i => (N_blackFaceDeterministicRoster R input pieces logical).literalTemplate (.inr (.inr (some i)))))))

/-- The prepared native roster is the layout roster. -/
theorem checkerboardPreparedNativeRoster_eq_layout :
    (checkerboardPreparedNativeRosterProgram P).run
        (input,checkerboardNativeBandsFromPieces R input pieces logical) = (N_blackFaceDeterministicRoster R input pieces logical).layout := by
  rw [checkerboardPreparedNativeRosterProgram_run]
  unfold NativeSeamRosterNames.layout
  rw [templateRosterProgram_run]
  apply congrArg (templateRosterLayout P _)
  exact (checkerboardNativeCouponOrder_word input (N_blackFaceDeterministicRoster R input pieces logical).literalTemplate).symm

/-- Exact oracle legality for the deterministic prepared checkerboard.
The hypotheses concern only the original placed native operators. -/
theorem checkerboardPreparedNativeRoster_legal (compatible : Nonempty (Assembly).CompatibleDrawings)
    (balance : ∀ w : Wire, R.CurrentNeutral ((Side) w)
      (checkerboardNativeEndCurrent R (host input) input.success input.seed pieces w false +
        checkerboardNativeEndCurrent R (host input) input.success input.seed pieces w true)) :
    Legal R ((checkerboardPreparedNativeRosterProgram P).run
      (input,checkerboardNativeBandsFromPieces R input pieces logical)) := by
  rw [checkerboardPreparedNativeRoster_eq_layout]
  let D := N_blackFaceDeterministicRoster R input pieces logical
  let : Fintype Coupon := Fintype.ofEquiv (Fin D.count) D.coupon
  have original : (Assembly).graph.Planar :=
    ⟨(Assembly).sewDrawing (checkerboardNativeSeamGraph_covers (host input) input.success input.seed R pieces)
      (Classical.choice compatible)⟩
  exact D.layout_legal (checkerboardNativeSeam_injective (host input) input.success input.seed pieces)
    (checkerboardNativeSocketEnds (host input) input.success input.seed)
    (checkerboardNativeSocketEnds_wire (host input) input.success input.seed) balance original

end SymPlGH.Record
