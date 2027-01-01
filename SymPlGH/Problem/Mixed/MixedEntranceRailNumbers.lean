module

public import SymPlGH.Problem.Mixed.MixedEntranceSeams
public import SymPlGH.Problem.Entrance.EntranceSharedRailNumbers

/-!
# Print the old signed rails and the single physical host rails

Host numbers follow the old fine numbers on the left shore. Only
native midpoints receive extra bank numbers in the subsequent rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {E H : Type} {width : E × Bool → ℕ} {left right nh ne : ℕ}

/-- Distinguish the old shared rails from the appended bank rails. -/
def mixedEntranceBaseAndBank (width : E × Bool → ℕ) :
    MixedEntranceRail (H := H) width ≃ ((EntranceFineLane width ⊕ H) ⊕ (E × Bool × Fin 2)) where
  toFun
    | .inl (.inl lane) => .inl (.inl lane)
    | .inl (.inr bank) => .inr bank
    | .inr h => .inl (.inr h)
  invFun
    | .inl (.inl lane) => .inl (.inl lane)
    | .inr bank => .inl (.inr bank)
    | .inl (.inr h) => .inr h
  left_inv x := by cases x with | inl x => cases x <;> rfl | inr h => rfl
  right_inv x := by cases x with | inl x => cases x <;> rfl | inr p => rfl

def leftSlots : ((Fin left ⊕ Fin right) ⊕ Fin nh) ≃ ((Fin left ⊕ Fin nh) ⊕ Fin right) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inr i
    | .inr i => .inl (.inr i)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inr i => .inl (.inr i)
    | .inl (.inr i) => .inr i
  left_inv x := by cases x with | inl x => cases x <;> rfl | inr i => rfl
  right_inv x := by cases x with | inl x => cases x <;> rfl | inr i => rfl

def oldNumber (old : EntranceFineLane width ≃ Fin left ⊕ Fin right) (hosts : H ≃ Fin nh) :
    (EntranceFineLane width ⊕ H) ≃ Fin (left+nh) ⊕ Fin right :=
  (Equiv.sumCongr old hosts).trans (leftSlots.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)))

/-- One address per physical host, with bank rails appended only
for the printed signed midpoints. -/
def mixedEntranceRailNumber (old : EntranceFineLane width ≃ Fin left ⊕ Fin right) (hosts : H ≃ Fin nh)
    (edges : E ≃ Fin ne) : MixedEntranceRail (H := H) width ≃ Fin ((left+nh)+ne*2) ⊕ Fin (right+ne*2) :=
  (mixedEntranceBaseAndBank width).trans (entranceSharedNumberWithBanks (oldNumber old hosts) edges)

variable (old : EntranceFineLane width ≃ Fin left ⊕ Fin right) (hosts : H ≃ Fin nh) (edges : E ≃ Fin ne)

/-- The signed half-lane keeps its old numerical address. -/
theorem mixedEntranceRailNumber_signed (lane : EntranceFineLane width) :
    entranceSocketAddress (mixedEntranceRailNumber old hosts edges (.inl (.inl lane))) = entranceSocketAddress (old lane) := by
  change entranceSocketAddress (entranceSharedNumberWithBanks (oldNumber old hosts) edges (.inl (.inl lane))) = _
  rw [entranceSharedNumberWithBanks_old]
  change entranceSocketAddress ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) (leftSlots (.inl (old lane)))) = _
  cases old lane <;> rfl

/-- Both original host half-lanes resolve to this one left
address before the signed midpoints allocate their bank rows. -/
theorem mixedEntranceRailNumber_host (h : H) :
    entranceSocketAddress (mixedEntranceRailNumber old hosts edges (.inr h)) = (false,left+(hosts h).val) := by
  change entranceSocketAddress (entranceSharedNumberWithBanks (oldNumber old hosts) edges (.inl (.inr h))) = _
  rw [entranceSharedNumberWithBanks_old]
  rfl

/-- The native bank writer starts after the old rails on that
shore. On the left this includes the single physical host rails. -/
theorem mixedEntranceRailNumber_bank (e : E) (b : Bool) (i : Fin 2) :
    entranceSocketAddress (mixedEntranceRailNumber old hosts edges (.inl (.inr (e,b,i)))) =
      (b,(if b then right else left+nh)+(i.val+2*(edges e).val)) :=
  entranceSharedNumberWithBanks_vacuum (oldNumber old hosts) edges e b i

section SquareBanks

variable {S : Type} {ns : ℕ} (square : S ≃ Fin ns)

/-- The additional four original square rails use the exact
shore and original square occurrence before the comparison rails. -/
abbrev MixedEntranceRailWithSquareBanks :=
  MixedEntranceRail (H := H) width ⊕ (S × Bool × Fin 2)

def separateSquareBanks :
    MixedEntranceRailWithSquareBanks (H := H) (S := S) (width := width) ≃
      (((EntranceFineLane width ⊕ H) ⊕ (S × Bool × Fin 2)) ⊕ (E × Bool × Fin 2)) where
  toFun
    | .inl (.inl (.inl lane)) => .inl (.inl (.inl lane))
    | .inl (.inr h) => .inl (.inl (.inr h))
    | .inl (.inl (.inr bank)) => .inr bank
    | .inr bank => .inl (.inr bank)
  invFun
    | .inl (.inl (.inl lane)) => .inl (.inl (.inl lane))
    | .inl (.inl (.inr h)) => .inl (.inr h)
    | .inl (.inr bank) => .inr bank
    | .inr bank => .inl (.inl (.inr bank))
  left_inv := by rintro (((a | a) | a) | a) <;> rfl
  right_inv := by rintro (((a | a) | a) | a) <;> rfl

/-- Preserve all old half-lane and host numbers, allocate each
original square's banks, then use the original comparison writer. -/
def mixedEntranceSquareBankRailNumber :
    MixedEntranceRailWithSquareBanks (H := H) (S := S) (width := width) ≃
      Fin (left+nh+ns*2+ne*2) ⊕ Fin (right+ns*2+ne*2) :=
  separateSquareBanks.trans
    (entranceSharedNumberWithBanks (entranceSharedNumberWithBanks (oldNumber old hosts) square) edges)

/-- An old lane keeps its socket address in the square bank rail numbering. -/
theorem mixedEntranceSquareBankRailNumber_signed (lane : EntranceFineLane width) :
    entranceSocketAddress (mixedEntranceSquareBankRailNumber old hosts edges square (.inl (.inl (.inl lane)))) =
      entranceSocketAddress (old lane) := by
  change entranceSocketAddress (entranceSharedNumberWithBanks
    (entranceSharedNumberWithBanks (oldNumber old hosts) square) edges (.inl (.inl (.inl lane)))) = _
  rw [entranceSharedNumberWithBanks_old,entranceSharedNumberWithBanks_old]
  change entranceSocketAddress ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) (leftSlots (.inl (old lane)))) = _
  cases old lane <;> rfl

/-- Host `h` has left socket address `left + h` in the square bank rail numbering. -/
theorem mixedEntranceSquareBankRailNumber_host (h : H) :
    entranceSocketAddress (mixedEntranceSquareBankRailNumber old hosts edges square (.inl (.inr h))) =
      (false,left+(hosts h).val) := by
  change entranceSocketAddress (entranceSharedNumberWithBanks
    (entranceSharedNumberWithBanks (oldNumber old hosts) square) edges (.inl (.inl (.inr h)))) = _
  rw [entranceSharedNumberWithBanks_old,entranceSharedNumberWithBanks_old]
  rfl

/-- The socket of square `s` on side `b` at position `i` has address `i + 2 s` past the host block
    on the left, or past `right` on the right. -/
theorem mixedEntranceSquareBankRailNumber_square (s : S) (b : Bool) (i : Fin 2) :
    entranceSocketAddress (mixedEntranceSquareBankRailNumber old hosts edges square (.inr (s,b,i))) =
      (b,(if b then right else left+nh)+(i.val+2*(square s).val)) := by
  change entranceSocketAddress (entranceSharedNumberWithBanks
    (entranceSharedNumberWithBanks (oldNumber old hosts) square) edges (.inl (.inr (s,b,i)))) = _
  rw [entranceSharedNumberWithBanks_old]
  exact entranceSharedNumberWithBanks_vacuum (oldNumber old hosts) square s b i

/-- The comparison socket of edge `e` on side `b` at position `i` has address `i + 2 e` past the
    square block on its side. -/
theorem mixedEntranceSquareBankRailNumber_comparison (e : E) (b : Bool) (i : Fin 2) :
    entranceSocketAddress (mixedEntranceSquareBankRailNumber old hosts edges square (.inl (.inl (.inr (e,b,i))))) =
      (b,(if b then right+ns*2 else left+nh+ns*2)+(i.val+2*(edges e).val)) :=
  entranceSharedNumberWithBanks_vacuum (entranceSharedNumberWithBanks (oldNumber old hosts) square) edges e b i

end SquareBanks

end SymPlGH.TwoSorted.NativeSourceOneRoster
