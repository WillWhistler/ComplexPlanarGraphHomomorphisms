module

public import SymPlGH.Paper.Section15LegStar
public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue

/-!
# The bundles that move a weighted terminal

The proof of Lemma 15.6(a) turns a terminal `v` carrying weights into an inner vertex: in the
corner of `v` it places `m` new vertices of the other side and a new terminal `t` of the side
of `v`, each new vertex joined to `v` by `T - 1` parallel edges and to `t` by one edge. This
file builds that piece as an ordered gadget with the two terminals `t` and `s` (the vertex `s`
is later identified with `v`): the star with centre `t` and one edge to each of `m` leaves,
glued along the leaves to the star with centre `s` and `T - 1` edges to each leaf
(`ResidueBoundaryGadget.joinMarkedSeam`). Every leaf then has degree `T`.

Summing over the colour of a leaf gives the *bundle sum* `∑_y B(x,y) B(x',y)^(T-1)`. For the
normalised Hadamard block of Section 15 it is a nonzero constant times the bracket `[x = x']`
(the orthogonality of the rows, or of the columns, and Lemma 6.2 on bundles); this is the
hypothesis `BundleIdentity`. Under it the value of the piece is that constant to the power
`m` times the bracket that the colours of `t` and `s` are equal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LegRelay

open SymPlGH.TwoSorted.LegStar
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

/-- The bundle sum at two left colours: one edge to `x` and `T - 1` parallel edges to `x'`
from a right vertex, summed over the colour of that vertex. -/
def leftBundleSum (P : Presentation l r) (T : ℕ) (x x' : Fin l) : P.field.K :=
  ∑ y, P.block x y * P.block x' y ^ (T - 1)

/-- The bundle sum at two right colours. -/
def rightBundleSum (P : Presentation l r) (T : ℕ) (y y' : Fin r) : P.field.K :=
  ∑ x, P.block x y * P.block x y' ^ (T - 1)

/-- The bundle sums are nonzero constants times the bracket of equal colours, on both sides. -/
structure BundleIdentity (P : Presentation l r) (T : ℕ) where
  leftScale : P.field.K
  leftScale_ne : leftScale ≠ 0
  left : ∀ x x', leftBundleSum P T x x' = if x = x' then leftScale else 0
  rightScale : P.field.K
  rightScale_ne : rightScale ≠ 0
  right : ∀ y y', rightBundleSum P T y y' = if y = y' then rightScale else 0

/-- The constant of the bundle sums on one side. -/
def BundleIdentity.scale {T : ℕ} (I : BundleIdentity P T) (side : Bool) : P.field.K :=
  if side then I.rightScale else I.leftScale

theorem BundleIdentity.scale_ne {T : ℕ} (I : BundleIdentity P T) (side : Bool) : I.scale side ≠ 0 := by
  cases side
  · exact I.leftScale_ne
  · exact I.rightScale_ne

/-- The word of the star with its centre on the given side. -/
def starWord (side : Bool) (m : ℕ) : Fin (1 + m) → Bool :=
  Fin.append (fun _ : Fin 1 => side) (fun _ : Fin m => !side)

theorem starWord_false (m : ℕ) : starWord false m = leftWord m := rfl
theorem starWord_true (m : ℕ) : starWord true m = rightWord m := rfl

/-- The star with its centre on the given side. -/
def star (R : ResiduePalette P) : (side : Bool) → (m w : ℕ) → ResidueBoundaryGadget R (starWord side m)
  | false, m, w => leftGadget R m w
  | true, m, w => rightGadget R m w

/-- The entry of an edge from the centre colour `c` to a leaf colour `d`, to the power `w`. -/
def star_entry (P : Presentation l r) (side : Bool) (w : ℕ) (c d : Fin l ⊕ Fin r) : P.field.K :=
  if side then rightEntry P w c d else leftEntry P w c d

/-- One at a colour of the given side, zero otherwise. -/
def sideIndicator (P : Presentation l r) (side : Bool) (c : Fin l ⊕ Fin r) : P.field.K :=
  if side then rightIndicator P c else leftIndicator P c

variable (R : ResiduePalette P)

theorem star_tensor (side : Bool) (m w : ℕ) (c : Fin l ⊕ Fin r) (z : Fin m → Fin l ⊕ Fin r) :
    (star R side m w).tensor (Fin.append (fun _ => c) z) =
      sideIndicator P side c * ∏ k, star_entry P side w c (z k) := by
  cases side
  · exact leftGadget_tensor R m w c z
  · exact rightGadget_tensor R m w c z

theorem star_current_centre (side : Bool) (m w : ℕ) :
    (star R side m w).portCurrent (Fin.castAdd m 0) = R.currentAt (m * w) [] [] := by
  cases side
  · exact leftGadget_current_centre R m w
  · exact rightGadget_current_centre R m w

theorem star_current_leaf (side : Bool) (m w : ℕ) (k : Fin m) :
    (star R side m w).portCurrent (Fin.natAdd 1 k) = R.currentAt w [] [] := by
  cases side
  · exact leftGadget_current_leaf R m w k
  · exact rightGadget_current_leaf R m w k

theorem star_unmarked (side : Bool) (m w : ℕ) : (star R side m w).UnmarkedTerminals := by
  cases side
  · exact leftGadget_unmarked R m w
  · exact rightGadget_unmarked R m w

/-- The order of the given side divides the period. -/
def SideDivides (T : ℕ) : Prop := R.leftOrder ∣ T ∧ R.rightOrder ∣ T

theorem starLeaves_neutral {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (side : Bool) (m : ℕ)
    (j : Fin m) :
    R.CurrentNeutral (starWord side m (Fin.natAdd 1 j))
      ((star R side m 1).portCurrent (Fin.natAdd 1 j) +
        (star R side m (T - 1)).portCurrent (Fin.natAdd 1 j)) := by
  rw [star_current_leaf, star_current_leaf]
  have sum : ((1 : ℕ) : ZMod R.leftOrder) + ((T - 1 : ℕ) : ZMod R.leftOrder) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' one]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr divides.1
  have sum' : ((1 : ℕ) : ZMod R.rightOrder) + ((T - 1 : ℕ) : ZMod R.rightOrder) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' one]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr divides.2
  cases side
  · simp only [starWord, Fin.append_right, Bool.not_false, ResiduePalette.CurrentNeutral, ite_true,
      ResiduePalette.currentAt, List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero, Prod.snd_add]
    exact sum'
  · simp only [starWord, Fin.append_right, Bool.not_true, ResiduePalette.CurrentNeutral,
      Bool.false_eq_true, ite_false, ResiduePalette.currentAt, List.map_nil, List.sum_nil, Nat.cast_zero,
      sub_zero, Prod.fst_add]
    exact sum

/-- The word of the bundle piece: both terminals on the given side. -/
abbrev relayWord (side : Bool) (m : ℕ) : Fin (1 + 1) → Bool :=
  boundarySeamWord (starWord side m) (starWord side m)

theorem relayWord_apply (side : Bool) (m : ℕ) (i : Fin (1 + 1)) : relayWord side m i = side := by
  fin_cases i <;> rfl

/-- The bundle piece: the star with centre `t` and one edge to each of `m` leaves, glued along
the leaves to the star with centre `s` and `T - 1` edges to each leaf. Its terminals are `t`
then `s`. -/
def relay {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (side : Bool) (m : ℕ) :
    ResidueBoundaryGadget R (relayWord side m) :=
  (star R side m 1).joinMarkedSeam (star R side m (T - 1)) (fun _ => rfl)
    ((star R side m 1).markedSeamLaw_of_portCurrents _ (starLeaves_neutral R divides one side m))

theorem relay_current {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (side : Bool) (m : ℕ) :
    (relay R divides one side m).portCurrent =
      ![R.currentAt m [] [], R.currentAt (m * (T - 1)) [] []] := by
  rw [relay, joinMarkedSeam_portCurrent]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    simp only [boundarySeamWord, Fin.append_left, star_current_centre, mul_one]
    rfl
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    simp only [boundarySeamWord, Fin.append_right, Fin.rev_zero]
    rw [show (Fin.castAdd m (Fin.last 0) : Fin (1 + m)) = Fin.castAdd m 0 from rfl, star_current_centre]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The value of the bundle piece at the colours `p` of `t` and `q` of `s`, before the sums
over the leaves are evaluated. -/
theorem relay_tensor_sum {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (side : Bool) (m : ℕ)
    (p q : Fin l ⊕ Fin r) :
    (relay R divides one side m).tensor (Fin.append (fun _ => p) (fun _ => q)) =
      sideIndicator P side p * sideIndicator P side q *
        ∏ _k : Fin m, ∑ c, star_entry P side 1 p c * star_entry P side (T - 1) q c := by
  rw [relay, joinMarkedSeam_tensor]
  unfold boundarySeamContraction
  have first : (fun i : Fin 1 => (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) :
      Fin (1 + 1) → Fin l ⊕ Fin r) (Fin.castAdd 1 i)) = fun _ => p := by
    funext i
    simp [Fin.append_left]
  have second : (fun j : Fin 1 => (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) :
      Fin (1 + 1) → Fin l ⊕ Fin r) (Fin.natAdd 1 j.rev)) = fun _ => q := by
    funext j
    have : j = 0 := Subsingleton.elim _ _
    subst this
    rfl
  rw [first, second]
  simp only [star_tensor]
  calc ∑ z : Fin m → Fin l ⊕ Fin r, sideIndicator P side p * (∏ k, star_entry P side 1 p (z k)) *
          (sideIndicator P side q * ∏ k, star_entry P side (T - 1) q (z k))
      = sideIndicator P side p * sideIndicator P side q *
          ∑ z : Fin m → Fin l ⊕ Fin r, ∏ k, (star_entry P side 1 p (z k) * star_entry P side (T - 1) q (z k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = _ := by
        rw [← Fintype.prod_sum (fun (_ : Fin m) c => star_entry P side 1 p c * star_entry P side (T - 1) q c)]

theorem starEntry_bundle (T : ℕ) (side : Bool) (p q : Fin l ⊕ Fin r) :
    ∑ c, star_entry P side 1 p c * star_entry P side (T - 1) q c =
      match side, p, q with
      | false, .inl x, .inl x' => leftBundleSum P T x x'
      | true, .inr y, .inr y' => rightBundleSum P T y y'
      | _, _, _ => 0 := by
  cases side <;> rcases p with x | y <;> rcases q with x' | y' <;>
    simp [star_entry, leftEntry, rightEntry, Fintype.sum_sum_type, leftBundleSum, rightBundleSum]

/-- **The bundle piece reads the bracket of equal colours.** Under the bundle identity, the
value of the piece with `m ≥ 1` leaves at colours `p` of `t` and `q` of `s` is the constant
of the side to the power `m` if `p = q` is a colour of that side, and zero otherwise. -/
theorem relay_tensor {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (I : BundleIdentity P T)
    (side : Bool) {m : ℕ} (positive : 0 < m) (p q : Fin l ⊕ Fin r) :
    (relay R divides one side m).tensor (Fin.append (fun _ => p) (fun _ => q)) =
      if p = q ∧ shoreSide p = side then I.scale side ^ m else 0 := by
  rw [relay_tensor_sum, starEntry_bundle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have zero : (0 : P.field.K) ^ m = 0 := zero_pow positive.ne'
  cases side <;> rcases p with x | y <;> rcases q with x' | y' <;>
    simp [sideIndicator, leftIndicator, rightIndicator, I.left, I.right, BundleIdentity.scale,
      shoreSide, zero] <;> split_ifs <;> simp_all

/-- The terminal `t` of the bundle piece carries no weights. -/
theorem relay_unmarked {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (side : Bool) (m : ℕ) :
    (relay R divides one side m).seamPieceLeftRows (a := 1) (b := 1) (.inl 0) = [] ∧
      (relay R divides one side m).seamPieceRightRows (a := 1) (b := 1) (.inl 0) = [] := by
  obtain ⟨_, left, right⟩ := (star R side m 1).joinMarkedSeam_keptLeft (star R side m (T - 1))
    (fun _ => rfl) ((star R side m 1).markedSeamLaw_of_portCurrents _ (starLeaves_neutral R divides one side m)) 0
  refine ⟨left.trans ?_, right.trans ?_⟩
  · simp only [seamPieceLeftRows, seamPieceNumber_kept]
    rcases h : (star R side m 1).ports (Fin.castAdd m 0) with v | v
    · exact (star_unmarked R side m 1).1 v ⟨_, h⟩
    · rfl
  · simp only [seamPieceRightRows, seamPieceNumber_kept]
    rcases h : (star R side m 1).ports (Fin.castAdd m 0) with v | v
    · rfl
    · exact (star_unmarked R side m 1).2 v ⟨_, h⟩

end SymPlGH.TwoSorted.LegRelay
