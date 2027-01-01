module

public import SymPlGH.Evaluation.Odd.Record.TraceChain
public import SymPlGH.Evaluation.Odd.Phase.ContourTrees
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePhys
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotCodes

/-!
# The contour of the trace trees

See Section 15.

The contour of the trace trees (`traceContour`) has a start, an end at every block, and before every letter a point
recording the block, the number of its wires delivered and the piece of the letter; its states there are the two `R`
indices of the window and the coordinates of the remaining wires (`MidState`). The map at the leaf of the `R` line cuts
the line at the atom and reads the stored state of the block; the map at a letter is the entry of the step delivering a
wire or passing the letter. Along a word whose points are typed by a mask (`ChainTypes`), the contour map is the entry
of the action of the placed state (`chainVal_traceContour`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct
open SymPlGH.Evaluation.Odd.Phase (ContourData)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
variable {B : Type} [Fintype B] (sites : B → List (Fin V.pieces))

/-! ### The contour types and states -/

/-- The largest number of sites of a block. -/
def sitesMax : ℕ := Finset.univ.sup fun b : B => (sites b).length

/-- Every site list has length at most the maximal number of sites. -/
theorem length_le_sitesMax (b : B) : (sites b).length ≤ sitesMax sites :=
  Finset.le_sup (f := fun b : B => (sites b).length) (Finset.mem_univ b)

/-- **The contour types of the trace trees**: the start (`none`), the end at a block, and the point before a letter
with its block, the number of the wires of the block delivered and the piece of the letter. -/
abbrev TraceType := Option (B ⊕ (B × Fin (sitesMax sites + 1) × Fin V.pieces))

variable (W Ch) in
/-- **The states before a letter**: the two `R` indices of the window and the coordinates of the remaining wires of the
block. -/
abbrev MidState (b : B) (j : ℕ) : Type :=
  R.Reg × R.Reg × WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty))

variable (W Ch) in
/-- The state of a contour index before a letter, `none` for the padding. -/
def decState (b : B) (j m : ℕ) : Option (W.MidState Ch sites b j) :=
  if h : m < Fintype.card (Option (W.MidState Ch sites b j)) then (Fintype.equivFin _).symm ⟨m, h⟩ else none

variable (W Ch) in
/-- The contour index of a state before a letter. -/
def encState (b : B) (j : ℕ) (st : W.MidState Ch sites b j) : ℕ :=
  (Fintype.equivFin (Option (W.MidState Ch sites b j)) (some st)).val

omit [Fintype B] in
/-- Decoding the encoding of a middle state recovers it. -/
theorem decState_encState (b : B) (j : ℕ) (st : W.MidState Ch sites b j) :
    W.decState Ch sites b j (W.encState Ch sites b j st) = some st := by
  unfold decState encState
  rw [dite_eq_left (Fin.isLt _)]
  simp

omit [Fintype B] in
/-- Decoding a code beyond the number of middle states fails. -/
theorem decState_ge (b : B) (j m : ℕ) (hm : Fintype.card (Option (W.MidState Ch sites b j)) ≤ m) :
    W.decState Ch sites b j m = none := by
  unfold decState
  rw [dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hm))]

omit [Fintype B] in
/-- Decoding the default code fails. -/
theorem decState_none (b : B) (j : ℕ) :
    W.decState Ch sites b j (Fintype.equivFin (Option (W.MidState Ch sites b j)) none).val = none := by
  unfold decState
  rw [dite_eq_left (Fin.isLt _)]
  simp

/-- The recast of the coordinates of the wires along an equality of the remaining pieces. -/
abbrev castWires {M M' : List (Fin V.pieces)} (h : M = M') (w : WordIdx R.letterDim (W.wword (M.map Ch.ty))) :
    WordIdx R.letterDim (W.wword (M'.map Ch.ty)) :=
  cast (congrArg (fun M => WordIdx R.letterDim (W.wword (M.map Ch.ty))) h) w

/-! ### The maps at the leaves -/

variable (W Ch) in
/-- **The map at the leaf of the `R` line before a letter**: the line cut at `z`, the stored state `sv b` of the block
read at the coordinates of the wires. -/
def rLeafMid (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (j x x' m' : ℕ) : L.K :=
  match W.decState Ch sites b j m' with
  | some (r₁, r₂, w) =>
    if hx : x < R.rdim then
      if hx' : x' < R.rdim then
        if h : (sites b).drop j = sites b then
          R.leftMul z ⟨x, hx⟩ r₁ *
            atUnit (R.regAlgebra laws) (sv b) (r₂, castWires (W := W) (Ch := Ch) h w) (⟨x', hx'⟩, ())
        else 0
      else 0
    else 0
  | none => 0

variable (W Ch) in
/-- **The map at the leaf of the `R` line at the end** (the empty word): the line cut at `z`, the stored state of a
block without sites closing it. -/
def rLeafFin (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (x x' : ℕ) : L.K :=
  if hx : x < R.rdim then
    if hx' : x' < R.rdim then
      if h : ([] : List (Fin V.pieces)) = sites b then
        ∑ r₁ : R.Reg, R.leftMul z ⟨x, hx⟩ r₁ * atUnit (R.regAlgebra laws) (sv b)
          (r₁, castWires (W := W) (Ch := Ch) h (() : WordIdx R.letterDim (W.wword (([] : List (Fin V.pieces)).map
            Ch.ty)))) (⟨x', hx'⟩, ())
      else 0
    else 0
  else 0

variable (W Ch) in
/-- **The map at a letter between two points**: the entry of the step delivering a wire (when the remaining pieces
lose the piece of the letter) or passing the letter (when they are kept). -/
def letterMid (b : B) (j : ℕ) (q : Fin V.pieces) (b' : B) (j' x x' m m' : ℕ) : L.K :=
  match W.decState Ch sites b j m, W.decState Ch sites b' j' m' with
  | some (r₁, r₂, w), some (s₂, σ, w') =>
    if hx : x < R.letterDim (V.base q) then
      if hx' : x' < R.letterDim (V.base q) then
        if h : (sites b).drop j = q :: (sites b').drop j' then
          stepEntry laws (W.wstepT Ch q (((sites b').drop j').map Ch.ty)) r₁ ⟨x, hx⟩ r₂
            (castWires (W := W) (Ch := Ch) h w) ⟨x', hx'⟩ s₂ σ w'
        else if h' : (sites b).drop j = (sites b').drop j' then
          stepEntry laws (W.wstepF Ch q (((sites b').drop j').map Ch.ty)) r₁ ⟨x, hx⟩ r₂
            (castWires (W := W) (Ch := Ch) h' w) ⟨x', hx'⟩ s₂ σ w'
        else 0
      else 0
    else 0
  | _, _ => 0

variable (W Ch) in
/-- **The map at the last letter**: the entry of the step delivering the last wire or passing the letter, the two
`R` indices of the window closed. -/
def letterFin (b : B) (j : ℕ) (q : Fin V.pieces) (x x' m : ℕ) : L.K :=
  match W.decState Ch sites b j m with
  | some (r₁, r₂, w) =>
    if hx : x < R.letterDim (V.base q) then
      if hx' : x' < R.letterDim (V.base q) then
        if h : (sites b).drop j = [q] then
          ∑ s : R.Reg, stepEntry laws (W.wstepT Ch q ([] : List W.T)) r₁ ⟨x, hx⟩ r₂
            (castWires (W := W) (Ch := Ch) h w) ⟨x', hx'⟩ s s ()
        else if h' : (sites b).drop j = [] then
          ∑ s : R.Reg, stepEntry laws (W.wstepF Ch q ([] : List W.T)) r₁ ⟨x, hx⟩ r₂
            (castWires (W := W) (Ch := Ch) h' w) ⟨x', hx'⟩ s s ()
        else 0
      else 0
    else 0
  | none => 0

variable (W Ch) in
/-- The map at a leaf between two contour types. -/
def traceLeaf (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (o o' : TraceType sites) (x x' m m' : ℕ) : L.K :=
  match o, o' with
  | none, some (Sum.inr (b, j, _)) => W.rLeafMid Ch sites z sv b j.val x x' m'
  | none, some (Sum.inl b) => W.rLeafFin Ch sites z sv b x x'
  | some (Sum.inr (b, j, q)), some (Sum.inr (b', j', _)) => W.letterMid Ch sites b j.val q b' j'.val x x' m m'
  | some (Sum.inr (b, j, q)), some (Sum.inl _) => W.letterFin Ch sites b j.val q x x' m
  | _, _ => 0

variable (W Ch) in
/-- The number of the states of a contour type. -/
def traceDim : TraceType sites → ℕ
  | some (Sum.inr (b, j, _)) => Fintype.card (Option (W.MidState Ch sites b j.val))
  | _ => 1

variable (W Ch) in
/-- The dimension of the contour indices: the largest number of the states of a contour type. -/
def traceDimMax : ℕ := Finset.univ.sup (W.traceDim Ch sites)

/-- Every trace dimension is at most the maximal trace dimension. -/
theorem traceDim_le (o : TraceType sites) : W.traceDim Ch sites o ≤ W.traceDimMax Ch sites :=
  Finset.le_sup (f := W.traceDim Ch sites) (Finset.mem_univ o)

/-- The maximal trace dimension is positive. -/
theorem traceDimMax_pos : 0 < W.traceDimMax Ch sites :=
  lt_of_lt_of_le Nat.one_pos (traceDim_le (W := W) (Ch := Ch) sites none)

/-- The number of middle states at a valid position is at most the maximal trace dimension. -/
theorem card_midState_le (b : B) (j : ℕ) (hj : j < sitesMax sites + 1) (q : Fin V.pieces) :
    Fintype.card (Option (W.MidState Ch sites b j)) ≤ W.traceDimMax Ch sites :=
  traceDim_le (W := W) (Ch := Ch) sites (some (Sum.inr (b, ⟨j, hj⟩, q)))

variable (W Ch) in
/-- **The contour of the trace trees** at the cut `z` with the stored states `sv` of the blocks. -/
def traceContour (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty))) :
    ContourData L R.physSites where
  types := Fintype.card (TraceType sites)
  dim := W.traceDimMax Ch sites
  start := Fintype.equivFin (TraceType sites) none
  leaf _ c c' x x' m m' := W.traceLeaf Ch sites z sv ((Fintype.equivFin (TraceType sites)).symm c)
    ((Fintype.equivFin (TraceType sites)).symm c') x x' m m'

/-- The trace contour has positive dimension. -/
theorem traceContour_dim_pos (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty))) :
    0 < (W.traceContour Ch sites z sv).dim :=
  traceDimMax_pos (W := W) (Ch := Ch) sites

/-! ### The contour along a word -/

/-- **The contour types along a word at a mask** from the position `p`, `j` wires of the block `b` delivered before
the word: before every letter the point with its block, the number of the wires delivered and its piece, the end of
the block after the last letter. -/
def ChainTypes (b : B) (τ : ℕ → Fin (Fintype.card (TraceType sites))) :
    ℕ → List (Fin V.pieces) → List Bool → ℕ → Prop
  | p, [], _, _ => τ p = Fintype.equivFin (TraceType sites) (some (Sum.inl b))
  | p, q :: U, bm :: m, j => (∃ hj : j < sitesMax sites + 1,
      τ p = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨j, hj⟩, q)))) ∧
        ChainTypes b τ (p + 1) U m (if bm then j + 1 else j)
  | _, _ :: _, [], _ => False

/-- Sums over the contour indices of a padded state space. -/
theorem sum_range_card_option {T : Type} [Fintype T] (F : ℕ → L.K) :
    ∑ m ∈ Finset.range (Fintype.card (Option T)), F m =
      F (Fintype.equivFin (Option T) none).val + ∑ t : T, F (Fintype.equivFin (Option T) (some t)).val := by
  rw [← Fin.sum_univ_eq_sum_range, ← (Fintype.equivFin (Option T)).sum_comp, Fintype.sum_option]

/-- Sums over the contour indices padded beyond the states of a type. -/
theorem sum_traceDimMax_mid (b : B) (j : ℕ) (hj : j < sitesMax sites + 1) (q : Fin V.pieces) (F : ℕ → L.K)
    (hF : ∀ m, Fintype.card (Option (W.MidState Ch sites b j)) ≤ m → F m = 0) :
    ∑ m ∈ Finset.range (W.traceDimMax Ch sites), F m =
      ∑ m ∈ Finset.range (Fintype.card (Option (W.MidState Ch sites b j))), F m := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (card_midState_le sites b j hj q)) ?_
  intro m _ hm
  exact hF m (Nat.not_lt.mp (fun h => hm (Finset.mem_range.mpr h)))

/-- Sums over the contour index before the end of the contour. -/
theorem sum_traceDimMax_nil (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (τ : ℕ → Fin (Fintype.card (TraceType sites))) (p : ℕ) (xs ys : List ℕ) (F : ℕ → L.K) :
    ∑ m ∈ Finset.range (W.traceDimMax Ch sites),
        F m * ContourData.chainVal (W.traceContour Ch sites z sv) τ p [] xs ys m 0 = F 0 := by
  rw [Finset.sum_eq_single 0]
  · simp [ContourData.chainVal]
  · intro m _ hm
    simp [ContourData.chainVal, hm]
  · intro h
    exact absurd (Finset.mem_range.mpr (traceDimMax_pos (W := W) (Ch := Ch) sites)) h

/-- Summing over cast wires is summing over the wires. -/
theorem sum_castWires {M M' : List (Fin V.pieces)} (h : M = M')
    (G : WordIdx R.letterDim (W.wword (M.map Ch.ty)) → L.K) :
    ∑ w, G w = ∑ w' : WordIdx R.letterDim (W.wword (M'.map Ch.ty)), G (castWires (W := W) (Ch := Ch) h.symm w') := by
  subst h
  rfl

omit [Fintype B] in
/-- The marked middle letter entry is the step entry at the cast wires. -/
theorem letterMid_marked (b : B) (j : ℕ) (q : Fin V.pieces) (j' : ℕ)
    (hc : (sites b).drop j = q :: (sites b).drop j') (r₁ r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty))) (s₂ σ : R.Reg)
    (w' : WordIdx R.letterDim (W.wword (((sites b).drop j').map Ch.ty))) (xa ya : Fin (R.letterDim (V.base q))) :
    W.letterMid Ch sites b j q b j' xa.val ya.val (W.encState Ch sites b j (r₁, r₂, w))
        (W.encState Ch sites b j' (s₂, σ, w')) =
      stepEntry laws (W.wstepT Ch q (((sites b).drop j').map Ch.ty)) r₁ xa r₂
        (castWires (W := W) (Ch := Ch) hc w) ya s₂ σ w' := by
  unfold letterMid
  simp only [decState_encState]
  rw [dite_eq_left_of_eq_true (eq_true xa.isLt), dite_eq_left_of_eq_true (eq_true ya.isLt),
    dite_eq_left_of_eq_true (eq_true hc)]

omit [Fintype B] in
/-- The unmarked middle letter entry is the step entry of the transported types. -/
theorem letterMid_unmarked (b : B) (j : ℕ) (q : Fin V.pieces) (r₁ r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty))) (s₂ σ : R.Reg)
    (w' : WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty))) (xa ya : Fin (R.letterDim (V.base q))) :
    W.letterMid Ch sites b j q b j xa.val ya.val (W.encState Ch sites b j (r₁, r₂, w))
        (W.encState Ch sites b j (s₂, σ, w')) =
      stepEntry laws (W.wstepF Ch q (((sites b).drop j).map Ch.ty)) r₁ xa r₂ w ya s₂ σ w' := by
  unfold letterMid
  simp only [decState_encState]
  rw [dite_eq_left_of_eq_true (eq_true xa.isLt), dite_eq_left_of_eq_true (eq_true ya.isLt),
    dite_eq_right_of_eq_false (eq_false (List.cons_ne_self q _).symm), dite_true]
  rfl

omit [Fintype B] in
/-- The middle letter entry vanishes beyond the number of states. -/
theorem letterMid_ge (b : B) (j : ℕ) (q : Fin V.pieces) (b' : B) (j' x x' m m' : ℕ)
    (hm : Fintype.card (Option (W.MidState Ch sites b' j')) ≤ m') :
    W.letterMid Ch sites b j q b' j' x x' m m' = 0 := by
  unfold letterMid
  rw [decState_ge sites b' j' m' hm]
  rcases W.decState Ch sites b j m with _ | ⟨_, _, _⟩ <;> rfl

omit [Fintype B] in
/-- The middle letter entry vanishes at the default code. -/
theorem letterMid_none (b : B) (j : ℕ) (q : Fin V.pieces) (b' : B) (j' x x' m : ℕ) :
    W.letterMid Ch sites b j q b' j' x x' m (Fintype.equivFin (Option (W.MidState Ch sites b' j')) none).val = 0 := by
  unfold letterMid
  rw [decState_none]
  rcases W.decState Ch sites b j m with _ | ⟨_, _, _⟩ <;> rfl

omit [Fintype B] in
/-- The marked final letter entry is the sum over the diagonal of the closing register of the true
    step entry at the cast wires. -/
theorem letterFin_marked (b : B) (j : ℕ) (q : Fin V.pieces) (hc : (sites b).drop j = [q])
    (r₁ r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty)))
    (xa ya : Fin (R.letterDim (V.base q))) :
    W.letterFin Ch sites b j q xa.val ya.val (W.encState Ch sites b j (r₁, r₂, w)) =
      ∑ s : R.Reg, stepEntry laws (W.wstepT Ch q ([] : List W.T)) r₁ xa r₂ (castWires (W := W) (Ch := Ch) hc w) ya
        s s () := by
  unfold letterFin
  simp only [decState_encState]
  rw [dite_eq_left_of_eq_true (eq_true xa.isLt), dite_eq_left_of_eq_true (eq_true ya.isLt),
    dite_eq_left_of_eq_true (eq_true hc)]

omit [Fintype B] in
/-- The unmarked final letter entry is the sum over the diagonal of the closing register of the
    false step entry at the cast wires. -/
theorem letterFin_unmarked (b : B) (j : ℕ) (q : Fin V.pieces) (hc : (sites b).drop j = [])
    (r₁ r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty)))
    (xa ya : Fin (R.letterDim (V.base q))) :
    W.letterFin Ch sites b j q xa.val ya.val (W.encState Ch sites b j (r₁, r₂, w)) =
      ∑ s : R.Reg, stepEntry laws (W.wstepF Ch q ([] : List W.T)) r₁ xa r₂ (castWires (W := W) (Ch := Ch) hc w) ya
        s s () := by
  unfold letterFin
  simp only [decState_encState]
  have hne : ¬ (sites b).drop j = [q] := by
    rw [hc]
    exact fun h => List.cons_ne_nil q [] h.symm
  rw [dite_eq_left_of_eq_true (eq_true xa.isLt), dite_eq_left_of_eq_true (eq_true ya.isLt),
    dite_eq_right_of_eq_false (eq_false hne),
    dite_eq_left_of_eq_true (eq_true hc)]

/-- Closing the window sums the diagonal. -/
theorem sum_window_close (F : R.Reg → R.Reg → L.K) :
    ∑ s₂ : R.Reg, ∑ σ : R.Reg, F s₂ σ * (if s₂ = σ then 1 else 0) = ∑ s : R.Reg, F s s := by
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Finset.sum_eq_single s₂ (fun σ _ h => by rw [ite_eq_right (Ne.symm h), mul_zero])
    (fun h => absurd (Finset.mem_univ s₂) h), ite_eq_left rfl, mul_one]

/-- The chain value of the trace contour at `p + 1` steps unfolds by one letter. -/
theorem chainVal_traceContour_cons (z : R.Reg → L.K)
    (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (τ : ℕ → Fin (Fintype.card (TraceType sites))) (p : ℕ) (a : Fin R.physSites.types)
    (ws : List (Fin R.physSites.types))
    (xs ys : List ℕ) (m m' : ℕ) :
    ContourData.chainVal (W.traceContour Ch sites z sv) τ p (a :: ws) xs ys m m' =
      ∑ m₁ ∈ Finset.range (W.traceDimMax Ch sites),
        W.traceLeaf Ch sites z sv ((Fintype.equivFin (TraceType sites)).symm (τ p))
            ((Fintype.equivFin (TraceType sites)).symm (τ (p + 1))) (xs.headD 0) (ys.headD 0) m m₁ *
          ContourData.chainVal (W.traceContour Ch sites z sv) τ (p + 1) ws xs.tail ys.tail m₁ m' := rfl

/-- The true step entry is unchanged by recasting the wires. -/
theorem stepEntry_wstepT_recast (q : Fin V.pieces) {D M M' : List (Fin V.pieces)} (hM : D = q :: M')
    (hc : D = q :: M) (hM' : M = M') (r₁ : R.Reg) (xa : Fin (R.letterDim (V.base q))) (r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword ((q :: M').map Ch.ty))) (ya : Fin (R.letterDim (V.base q))) (s₂ σ : R.Reg)
    (w'' : WordIdx R.letterDim (W.wword (M'.map Ch.ty))) :
    stepEntry laws (W.wstepT Ch q (M.map Ch.ty)) r₁ xa r₂
        (castWires (W := W) (Ch := Ch) hc (castWires (W := W) (Ch := Ch) hM.symm w)) ya s₂ σ
        (castWires (W := W) (Ch := Ch) hM'.symm w'') =
      stepEntry laws (W.wstepT Ch q (M'.map Ch.ty)) r₁ xa r₂ w ya s₂ σ w'' := by
  subst hM'
  subst hM
  rfl

/-- The false step entry is unchanged by recasting the wires. -/
theorem stepEntry_wstepF_recast (q : Fin V.pieces) {D M' : List (Fin V.pieces)} (hM : D = M') (hM' : D = M')
    (r₁ : R.Reg) (xa : Fin (R.letterDim (V.base q))) (r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword (M'.map Ch.ty)))
    (ya : Fin (R.letterDim (V.base q))) (s₂ σ : R.Reg) (w'' : WordIdx R.letterDim (W.wword (M'.map Ch.ty))) :
    stepEntry laws (W.wstepF Ch q (D.map Ch.ty)) r₁ xa r₂ (castWires (W := W) (Ch := Ch) hM.symm w) ya s₂ σ
        (castWires (W := W) (Ch := Ch) hM'.symm w'') =
      stepEntry laws (W.wstepF Ch q (M'.map Ch.ty)) r₁ xa r₂ w ya s₂ σ w'' := by
  subst hM
  rfl

/-- **The contour map at the last letter of a block** (Section 15). -/
theorem chainVal_traceContour_last (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (τ : ℕ → Fin (Fintype.card (TraceType sites))) (q : Fin V.pieces) (bm : Bool)
    (m₀ : List Bool) (j p : ℕ) (hj : j < sitesMax sites + 1)
    (hM : (sites b).drop j = maskW (V.gensWith proj pass) [q] (bm :: m₀))
    (hτp : τ p = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨j, hj⟩, q))))
    (hτ1 : τ (p + 1) = Fintype.equivFin (TraceType sites) (some (Sum.inl b))) (r₁ r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) [q] (bm :: m₀)).map Ch.ty)))
    (xa ya : Fin (R.letterDim (V.base q))) :
    ContourData.chainVal (W.traceContour Ch sites z sv) τ p ([q].map fun q => R.physLetter (V.base q))
        (R.wordCodes ([q].map V.base) (xa, ())) (R.wordCodes ([q].map V.base) (ya, ()))
        (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w)) 0 =
      W.chainEntry Ch [q] (bm :: m₀) r₁ (xa, ()) r₂ w (ya, ()) := by
  have hu : ∀ G : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) [] m₀).map Ch.ty)) → L.K,
      ∑ w', G w' = G () := fun G =>
    Finset.sum_eq_single () (fun w' _ h => absurd rfl h) (fun h => absurd (Finset.mem_univ _) h)
  rw [List.map_cons, chainVal_traceContour_cons, hτ1, hτp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine (sum_traceDimMax_nil sites z sv τ (p + 1) _ _ fun _ => W.letterFin Ch sites b j q xa.val ya.val
    (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w))).trans ?_
  cases bm
  · have hc : (sites b).drop j = [] := hM
    rw [letterFin_unmarked sites b j q hc r₁ r₂ _ xa ya,
      chainEntry_cons_false hW hC hR hrb hri snake q [] m₀ r₁ xa () r₂ w ya ()]
    simp only [chainEntry_nil hW, hu]
    rw [sum_window_close]
    rfl
  · have hc : (sites b).drop j = [q] := hM
    rw [letterFin_marked sites b j q hc r₁ r₂ _ xa ya,
      chainEntry_cons_true hW hC hR hrb hri snake q [] m₀ r₁ xa () r₂ w ya ()]
    simp only [chainEntry_nil hW, hu]
    rw [sum_window_close]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact stepEntry_wstepT_recast (M' := []) q hM hc rfl r₁ xa r₂ w ya s s ()

/-- **One step of the contour map before a letter passed by the wires.** -/
theorem chainVal_traceContour_pass (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (τ : ℕ → Fin (Fintype.card (TraceType sites))) (q q' : Fin V.pieces) (U : List (Fin V.pieces))
    (m : List Bool) (j p : ℕ) (hj : j < sitesMax sites + 1)
    (hM : (sites b).drop j = maskW (V.gensWith proj pass) (q :: q' :: U) (false :: m))
    (hM' : (sites b).drop j = maskW (V.gensWith proj pass) (q' :: U) m)
    (hτp : τ p = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨j, hj⟩, q))))
    (hτp1 : τ (p + 1) = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨j, hj⟩, q'))))
    (ih : ∀ (s₂ σ : R.Reg) (w'' : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) (q' :: U) m).map Ch.ty)))
      (x' y' : WordIdx R.letterDim ((q' :: U).map V.base)),
      ContourData.chainVal (W.traceContour Ch sites z sv) τ (p + 1) ((q' :: U).map fun q => R.physLetter (V.base q))
          (R.wordCodes _ x') (R.wordCodes _ y')
          (W.encState Ch sites b j (s₂, σ, castWires (W := W) (Ch := Ch) hM'.symm w''))
          0 = W.chainEntry Ch (q' :: U) m s₂ x' σ w'' y')
    (r₁ r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) (q :: q' :: U) (false :: m)).map
      Ch.ty))) (xa ya : Fin (R.letterDim (V.base q))) (x' y' : WordIdx R.letterDim ((q' :: U).map V.base)) :
    ContourData.chainVal (W.traceContour Ch sites z sv) τ p ((q :: q' :: U).map fun q => R.physLetter (V.base q))
        (R.wordCodes ((q :: q' :: U).map V.base) (xa, x')) (R.wordCodes ((q :: q' :: U).map V.base) (ya, y'))
        (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w)) 0 =
      W.chainEntry Ch (q :: q' :: U) (false :: m) r₁ (xa, x') r₂ w (ya, y') := by
  rw [chainEntry_cons_false hW hC hR hrb hri snake q (q' :: U) m r₁ xa x' r₂ w ya y', List.map_cons,
    chainVal_traceContour_cons, hτp1, hτp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  show ∑ m₂ ∈ Finset.range (W.traceDimMax Ch sites),
      W.letterMid Ch sites b j q b j xa.val ya.val
          (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w)) m₂ *
        ContourData.chainVal (W.traceContour Ch sites z sv) τ (p + 1) ((q' :: U).map fun q => R.physLetter (V.base q))
          (R.wordCodes _ x') (R.wordCodes _ y') m₂ 0 = _
  rw [sum_traceDimMax_mid sites b j hj q' _ fun m₂ hm₂ => by rw [letterMid_ge sites b j q b j _ _ _ m₂ hm₂, zero_mul]]
  rw [sum_range_card_option, letterMid_none, zero_mul, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_castWires hM']
  refine Finset.sum_congr rfl fun w'' _ => ?_
  rw [show (Fintype.equivFin (Option (W.MidState Ch sites b j)) (some (s₂, σ, castWires (W := W) (Ch := Ch)
      hM'.symm w''))).val = W.encState Ch sites b j (s₂, σ, castWires (W := W) (Ch := Ch) hM'.symm w'') from rfl,
    letterMid_unmarked sites b j q r₁ r₂ _ s₂ σ _ xa ya, ih s₂ σ w'' x' y']
  congr 1
  exact stepEntry_wstepF_recast q hM hM' r₁ xa r₂ w ya s₂ σ w''

/-- **One step of the contour map before a letter delivered from the wires.** -/
theorem chainVal_traceContour_deliver (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (τ : ℕ → Fin (Fintype.card (TraceType sites))) (q q' : Fin V.pieces) (U : List (Fin V.pieces))
    (m : List Bool) (j p : ℕ) (hj : j < sitesMax sites + 1) (hj' : j + 1 < sitesMax sites + 1)
    (hM : (sites b).drop j = maskW (V.gensWith proj pass) (q :: q' :: U) (true :: m))
    (hM' : (sites b).drop (j + 1) = maskW (V.gensWith proj pass) (q' :: U) m)
    (hτp : τ p = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨j, hj⟩, q))))
    (hτp1 : τ (p + 1) = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨j + 1, hj'⟩, q'))))
    (ih : ∀ (s₂ σ : R.Reg) (w'' : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) (q' :: U) m).map Ch.ty)))
      (x' y' : WordIdx R.letterDim ((q' :: U).map V.base)),
      ContourData.chainVal (W.traceContour Ch sites z sv) τ (p + 1) ((q' :: U).map fun q => R.physLetter (V.base q))
          (R.wordCodes _ x') (R.wordCodes _ y')
          (W.encState Ch sites b (j + 1) (s₂, σ, castWires (W := W) (Ch := Ch) hM'.symm w'')) 0 =
        W.chainEntry Ch (q' :: U) m s₂ x' σ w'' y')
    (r₁ r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) (q :: q' :: U) (true :: m)).map
      Ch.ty))) (xa ya : Fin (R.letterDim (V.base q))) (x' y' : WordIdx R.letterDim ((q' :: U).map V.base)) :
    ContourData.chainVal (W.traceContour Ch sites z sv) τ p ((q :: q' :: U).map fun q => R.physLetter (V.base q))
        (R.wordCodes ((q :: q' :: U).map V.base) (xa, x')) (R.wordCodes ((q :: q' :: U).map V.base) (ya, y'))
        (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w)) 0 =
      W.chainEntry Ch (q :: q' :: U) (true :: m) r₁ (xa, x') r₂ w (ya, y') := by
  have hc : (sites b).drop j = q :: (sites b).drop (j + 1) := by
    rw [hM']
    exact hM
  rw [chainEntry_cons_true hW hC hR hrb hri snake q (q' :: U) m r₁ xa x' r₂ w ya y', List.map_cons,
    chainVal_traceContour_cons, hτp1, hτp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  show ∑ m₂ ∈ Finset.range (W.traceDimMax Ch sites),
      W.letterMid Ch sites b j q b (j + 1) xa.val ya.val
          (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w)) m₂ *
        ContourData.chainVal (W.traceContour Ch sites z sv) τ (p + 1) ((q' :: U).map fun q => R.physLetter (V.base q))
          (R.wordCodes _ x') (R.wordCodes _ y') m₂ 0 = _
  rw [sum_traceDimMax_mid sites b (j + 1) hj' q' _ fun m₂ hm₂ => by
    rw [letterMid_ge sites b j q b (j + 1) _ _ _ m₂ hm₂, zero_mul]]
  rw [sum_range_card_option, letterMid_none, zero_mul, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_castWires hM']
  refine Finset.sum_congr rfl fun w'' _ => ?_
  rw [show (Fintype.equivFin (Option (W.MidState Ch sites b (j + 1))) (some (s₂, σ, castWires (W := W) (Ch := Ch)
      hM'.symm w''))).val = W.encState Ch sites b (j + 1) (s₂, σ, castWires (W := W) (Ch := Ch) hM'.symm w'') from rfl,
    letterMid_marked sites b j q (j + 1) hc r₁ r₂ _ s₂ σ _ xa ya, ih s₂ σ w'' x' y']
  congr 1
  exact stepEntry_wstepT_recast q hM hc hM' r₁ xa r₂ w ya s₂ σ w''

/-- **The contour map along a word is the entry of the wires of the placement** (Section 15): from
the point before the first letter at the state `(r₁, r₂, w)` to the end of the block. -/
theorem chainVal_traceContour (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (τ : ℕ → Fin (Fintype.card (TraceType sites))) :
    ∀ (U : List (Fin V.pieces)) (m : List Bool) (j p : ℕ), U ≠ [] →
      ∀ (hM : (sites b).drop j = maskW (V.gensWith proj pass) U m), ChainTypes sites b τ p U m j →
      ∀ (r₁ r₂ : R.Reg) (w : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)))
        (x y : WordIdx R.letterDim (U.map V.base)),
      ContourData.chainVal (W.traceContour Ch sites z sv) τ p (U.map fun q => R.physLetter (V.base q))
          (R.wordCodes _ x) (R.wordCodes _ y)
          (W.encState Ch sites b j (r₁, r₂, castWires (W := W) (Ch := Ch) hM.symm w)) 0 =
        W.chainEntry Ch U m r₁ x r₂ w y
  | [], _, _, _, h, _, _, _, _, _, _, _ => absurd rfl h
  | [_], [], _, _, _, _, hτ, _, _, _, _, _ => hτ.elim
  | _ :: _ :: _, [], _, _, _, _, hτ, _, _, _, _, _ => hτ.elim
  | [q], bm :: m₀, j, p, _, hM, hτ, r₁, r₂, w, ⟨xa, ()⟩, ⟨ya, ()⟩ =>
    chainVal_traceContour_last sites hW hC hR hrb hri snake z sv b τ q bm m₀ j p hτ.1.1 hM hτ.1.2 hτ.2 r₁ r₂ w xa ya
  | _ :: _ :: _, _ :: [], _, _, _, _, hτ, _, _, _, _, _ => hτ.2.elim
  | q :: q' :: U, false :: bm' :: m₁, j, p, _, hM, hτ, r₁, r₂, w, ⟨xa, x'⟩, ⟨ya, y'⟩ =>
    chainVal_traceContour_pass sites hW hC hR hrb hri snake z sv b τ q q' U (bm' :: m₁) j p hτ.1.1 hM hM hτ.1.2
      hτ.2.1.2 (chainVal_traceContour hW hC hR hrb hri snake z sv b τ (q' :: U) (bm' :: m₁) j (p + 1)
        (List.cons_ne_nil _ _) hM hτ.2) r₁ r₂ w xa ya x' y'
  | q :: q' :: U, true :: bm' :: m₁, j, p, _, hM, hτ, r₁, r₂, w, ⟨xa, x'⟩, ⟨ya, y'⟩ =>
    have hM' : (sites b).drop (j + 1) = maskW (V.gensWith proj pass) (q' :: U) (bm' :: m₁) := by
      rw [← List.tail_drop, hM]
      rfl
    chainVal_traceContour_deliver sites hW hC hR hrb hri snake z sv b τ q q' U (bm' :: m₁) j p hτ.1.1 hτ.2.1.1 hM hM'
      hτ.1.2 hτ.2.1.2 (chainVal_traceContour hW hC hR hrb hri snake z sv b τ (q' :: U) (bm' :: m₁) (j + 1) (p + 1)
        (List.cons_ne_nil _ _) hM' hτ.2) r₁ r₂ w xa ya x' y'

/-- The stored state of a block recast to the marked pieces of a mask. -/
abbrev castState {M M' : List (Fin V.pieces)} (h : M = M') (s : R.OMap [] (W.wword (M.map Ch.ty))) :
    R.OMap [] (W.wword (M'.map Ch.ty)) :=
  ocast R rfl (congrArg (fun M => W.wword (M.map Ch.ty)) h) s

/-- The unit reading of a cast state is the unit reading at the cast wires. -/
theorem atUnit_castState {M M' : List (Fin V.pieces)} (h : M = M') (s : R.OMap [] (W.wword (M.map Ch.ty)))
    (r : R.Reg) (w : WordIdx R.letterDim (W.wword (M'.map Ch.ty))) (r' : R.Reg) :
    atUnit (R.regAlgebra laws) (castState (W := W) (Ch := Ch) h s) (r, w) (r', ()) =
      atUnit (R.regAlgebra laws) s (r, castWires (W := W) (Ch := Ch) h.symm w) (r', ()) := by
  subst h
  rfl

omit [Fintype B] in
/-- The right leaf middle entry vanishes beyond the number of states. -/
theorem rLeafMid_ge (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty))) (b : B)
    (j x x' m : ℕ) (hm : Fintype.card (Option (W.MidState Ch sites b j)) ≤ m) :
    W.rLeafMid Ch sites z sv b j x x' m = 0 := by
  unfold rLeafMid
  rw [decState_ge sites b j m hm]

omit [Fintype B] in
/-- The right leaf middle entry vanishes at the default code. -/
theorem rLeafMid_none (z : R.Reg → L.K)
    (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty))) (b : B)
    (j x x' : ℕ) :
    W.rLeafMid Ch sites z sv b j x x' (Fintype.equivFin (Option (W.MidState Ch sites b j)) none).val = 0 := by
  unfold rLeafMid
  rw [decState_none]

omit [Fintype B] in
/-- The right leaf middle entry at a state is the unit reading of the cast state. -/
theorem rLeafMid_some (z : R.Reg → L.K)
    (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty))) (b : B) (j : ℕ)
    (h : (sites b).drop j = sites b) (r r' r₁ r₂ : R.Reg)
    (w : WordIdx R.letterDim (W.wword (((sites b).drop j).map Ch.ty))) :
    W.rLeafMid Ch sites z sv b j r.val r'.val (W.encState Ch sites b j (r₁, r₂, w)) =
      R.leftMul z r r₁ * atUnit (R.regAlgebra laws) (sv b) (r₂, castWires (W := W) (Ch := Ch) h w) (r', ()) := by
  unfold rLeafMid
  simp only [decState_encState, dite_eq_left_of_eq_true (eq_true r.isLt), dite_eq_left_of_eq_true (eq_true r'.isLt),
    dite_eq_left_of_eq_true (eq_true h)]

/-- **The contour map from the leaf of the `R` line is the entry of the action of the placed stored state**
(Section 15): the line cut at `z`, the stored state of the block `b` placed on the marked pieces of
the mask `m`, and the wires along the word. -/
theorem chainVal_traceContour_root (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (z : R.Reg → L.K) (sv : ∀ b : B, R.OMap [] (W.wword ((sites b).map Ch.ty)))
    (b : B) (τ : ℕ → Fin (Fintype.card (TraceType sites))) (U : List (Fin V.pieces)) (m : List Bool)
    (hM : sites b = maskW (V.gensWith proj pass) U m) (hτ0 : τ 0 = Fintype.equivFin (TraceType sites) none)
    (hτ : ChainTypes sites b τ 1 U m 0) (r r' : R.Reg) (x y : WordIdx R.letterDim (U.map V.base)) :
    ContourData.chainVal (W.traceContour Ch sites z sv) τ 0 (R.physRoot :: U.map fun q => R.physLetter (V.base q))
        (r.val :: R.wordCodes _ x) (r'.val :: R.wordCodes _ y) 0 0 =
      atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (W.wchain proj pass Ch U m)
        (otensor laws (castState (W := W) (Ch := Ch) hM (sv b)) (oid laws (U.map V.base))))) (r, x) (r', y) := by
  rw [atUnit_ocut_wchain, chainVal_traceContour_cons, hτ0, Equiv.symm_apply_apply]
  cases U with
  | nil =>
    have hτ1 : τ 1 = Fintype.equivFin (TraceType sites) (some (Sum.inl b)) := hτ
    have h0 : ([] : List (Fin V.pieces)) = sites b := hM.symm
    have hu : ∀ G : WordIdx R.letterDim (W.wword ((maskW (V.gensWith proj pass) [] m).map Ch.ty)) → L.K,
        ∑ w', G w' = G () := fun G =>
      Finset.sum_eq_single () (fun w' _ h => absurd rfl h) (fun h => absurd (Finset.mem_univ _) h)
    rw [hτ1, Equiv.symm_apply_apply]
    refine (sum_traceDimMax_nil sites z sv τ (0 + 1) _ _ fun _ => W.rLeafFin Ch sites z sv b r.val r'.val).trans ?_
    unfold rLeafFin
    rw [dite_eq_left_of_eq_true (eq_true r.isLt), dite_eq_left_of_eq_true (eq_true r'.isLt),
      dite_eq_left_of_eq_true (eq_true h0)]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    simp only [chainEntry_nil hW, hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (atUnit_castState (W := W) (Ch := Ch) hM (sv b) r₁ () r').symm
  | cons q U' =>
    rcases m with _ | ⟨bm, m'⟩
    · exact hτ.elim
    obtain ⟨⟨hj, hτ1⟩, hτ'⟩ := hτ
    have hτ1' : τ 1 = Fintype.equivFin (TraceType sites) (some (Sum.inr (b, ⟨0, hj⟩, q))) := hτ1
    have hM0 : (sites b).drop 0 = maskW (V.gensWith proj pass) (q :: U') (bm :: m') := hM
    rw [hτ1', Equiv.symm_apply_apply]
    show ∑ m₂ ∈ Finset.range (W.traceDimMax Ch sites),
        W.rLeafMid Ch sites z sv b 0 r.val r'.val m₂ *
          ContourData.chainVal (W.traceContour Ch sites z sv) τ 1 ((q :: U').map fun q => R.physLetter (V.base q))
            (R.wordCodes _ x) (R.wordCodes _ y) m₂ 0 = _
    rw [sum_traceDimMax_mid sites b 0 hj q _ fun m₂ hm₂ => by rw [rLeafMid_ge sites z sv b 0 _ _ m₂ hm₂, zero_mul]]
    rw [sum_range_card_option, rLeafMid_none, zero_mul, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [sum_castWires hM0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show (Fintype.equivFin (Option (W.MidState Ch sites b 0)) (some (r₁, r₂, castWires (W := W) (Ch := Ch)
        hM0.symm w))).val = W.encState Ch sites b 0 (r₁, r₂, castWires (W := W) (Ch := Ch) hM0.symm w) from rfl,
      rLeafMid_some sites z sv b 0 rfl r r' r₁ r₂ _,
      chainVal_traceContour sites hW hC hR hrb hri snake z sv b τ (q :: U') (bm :: m') 0 1 (List.cons_ne_nil _ _) hM0
        ⟨⟨hj, hτ1⟩, hτ'⟩ r₁ r₂ w x y, atUnit_castState, mul_assoc,
      mul_comm (atUnit (R.regAlgebra laws) (sv b) _ _)]
    rfl

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
