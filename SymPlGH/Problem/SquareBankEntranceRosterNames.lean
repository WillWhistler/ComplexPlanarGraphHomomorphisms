module

public import SymPlGH.Problem.SquareBankEntranceGraph
public import SymPlGH.Problem.Mixed.MixedEntranceSeams
public import SymPlGH.Problem.NativeSeam.NativeSeamDiskAssembly
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterCurrent

/-!
# Legal address and occurrence names of the expanded entrance

The same numerical coupon prefix and rail bases are used by the
paid writer and the exact placed incidence graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {Exterior Square Trace E H : Type} {width : E × Bool → ℕ}

local notation "V" => (Exterior ⊕ (Square ⊕ Trace))
local notation "C" => EntrancePaidSite V E
local notation "SourceSite" => (C ⊕ (Square × Bool))
local notation "W" => MixedEntranceRail (H := H) width
local notation "ExpandedRail" => (W ⊕ (Square × Bool × Fin 2))

variable {port : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E → Type}
  (ends : ((c : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E) × port c) ≃ MixedEntranceRail (H := H) width × Bool)

/-- Distinct old ports stay distinct, and each attached bank
has only its two numbered leads. -/
theorem squareBankEntranceSeam_injective
    (oldDistinct : ∀ c : C, Function.Injective (fun p : port c => (ends ⟨c,p⟩).1)) :
    ∀ c : SourceSite, Function.Injective (squareBankEntranceSeam ends c) := by
  have kept {c : C} (p q : port c)
      (same : squareBankEntranceSeam ends (.inl c) (squareBankRetainedPort c p) =
        squareBankEntranceSeam ends (.inl c) (squareBankRetainedPort c q)) : p = q :=
    oldDistinct c (Sum.inl.inj ((squareBankEntranceSeam_old ends c p).symm.trans
      (same.trans (squareBankEntranceSeam_old ends c q))))
  rintro (((v | (s | f)) | c) | ⟨s,b⟩) p q same
  · exact kept p q same
  · rcases p with (a | ⟨b,i⟩) <;> rcases q with (c | ⟨d,j⟩)
    · exact congrArg Sum.inl (kept a c same)
    · have atLeft := squareBankEntranceSeam_old ends (squareBankEntranceOwner s) a
      rw [squareBankRetainedPort_atSquare] at atLeft
      exact (Sum.inl_ne_inr (atLeft.symm.trans (same.trans (squareBankEntranceSeam_owner ends s d j)))).elim
    · have atRight := squareBankEntranceSeam_old ends (squareBankEntranceOwner s) c
      rw [squareBankRetainedPort_atSquare] at atRight
      exact (Sum.inr_ne_inl ((squareBankEntranceSeam_owner ends s b i).symm.trans (same.trans atRight))).elim
    · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj same))
  · exact kept p q same
  · exact kept p q same
  · exact congrArg (Prod.snd ∘ Prod.snd) (Sum.inr.inj same)

variable {l r nv ns ne left right nh : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (side : MixedEntranceRail (H := H) width → Bool)
  (pieces : ∀ c : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E ⊕ (Square × Bool),
    NativeOrderedRailPiece R (SquareBankEntrancePort port c) (squareBankEntranceShore side ∘ squareBankEntranceSeam ends c))
  (vertex : Fin nv ≃ Exterior ⊕ (Square ⊕ Trace)) (square : Fin ns ≃ Square) (edge : Fin ne ≃ E)
  (host : H ≃ Fin nh) (oldNames : EntranceFineLane width ≃ Fin left ⊕ Fin right)

theorem socketAddress_shore {a b : ℕ} (s : Fin a ⊕ Fin b) :
    (entranceSocketAddress s).1 = shoreSide s := by cases s <;> rfl

/-- The typed graph uses exactly the same old and appended
site and wire numbering as the emitted paid query. -/
def squareBankEntranceRosterNames
    (signed : ∀ i, side (.inl (.inl i)) = shoreSide (oldNames i))
    (physical : ∀ h, side (.inr h) = false)
    (compare : ∀ e b i, side (.inl (.inr (e,b,i))) = b) :
    NativeSeamRosterNames (squareBankEntranceSeam ends) (squareBankEntranceShore side) pieces where
  count := nv+ns*2+ne*3
  coupon := (entranceWithSquareBankSiteNumber vertex square edge).trans entranceSitesWithSquareBanks.symm
  shared := (left+nh+ns*2+ne*2,right+ns*2+ne*2)
  wire := mixedEntranceSquareBankRailNumber oldNames host edge.symm square.symm
  wire_shore w := by
    rw [← socketAddress_shore]
    rcases w with (((lane | ⟨e,b,i⟩) | h) | ⟨s,b,i⟩)
    · rw [mixedEntranceSquareBankRailNumber_signed,socketAddress_shore]
      exact (signed lane).symm
    · rw [mixedEntranceSquareBankRailNumber_comparison]
      exact (compare e b i).symm
    · rw [mixedEntranceSquareBankRailNumber_host]
      exact (physical h).symm
    · rw [mixedEntranceSquareBankRailNumber_square]
      rfl
  logical c := (pieces c).order

open PlanarHom MultiGraph SymPlGH.TwoSorted.NativeRailPiece

local notation "N" => squareBankEntranceGraph ends side pieces
local notation "directed" => squareBankEntranceEnds ends

/-- The same actual paid roster is legal once each placed
shared rail satisfies its exact current cancellation. -/
theorem squareBankEntranceRoster_legal
    [Fintype Exterior] [Fintype Square] [Fintype Trace] [Fintype E] [Fintype H]
    (names : NativeSeamRosterNames (squareBankEntranceSeam ends) (squareBankEntranceShore side) pieces)
    (placement : (N).ConnectorPlacement (directed))
    (oldDistinct : ∀ c : C, Function.Injective (fun p : port c => (ends ⟨c,p⟩).1))
    (balance : ∀ rail : ExpandedRail,
      R.CurrentNeutral ((N).side rail) ((N).endCurrent (directed) R rail false + (N).endCurrent (directed) R rail true)) :
    NativeRailPlacement.Legal R names.layout := by
  let injective := squareBankEntranceSeam_injective ends oldDistinct
  have selected (c : SourceSite) (p : SquareBankEntrancePort port c) :
      ((directed) ⟨c,p⟩).1 = (N).seam c p := rfl
  have cover (w : ExpandedRail) : ∃ c p, (N).seam c p = w := by
    obtain ⟨⟨c,p⟩,read⟩ := (directed).surjective (w,false)
    exact ⟨c,p,congrArg Prod.fst read⟩
  obtain ⟨drawn⟩ := (N).compatibleDrawings_of_connectorPlacement (directed) placement selected injective
  exact names.layout_legal injective (directed) selected balance ⟨(N).sewDrawing cover drawn⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster
