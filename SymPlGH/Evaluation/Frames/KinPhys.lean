module

public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Frames.WordRealization
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Evaluation.Frames.SlotPassage
public import SymPlGH.Core.Physical.PhysicalDistinctTupleTrace
public import SymPlGH.Evaluation.Frames.CodeLibrary

/-!
# The named point of the regular opening of a code

See Lemma 13.19. For a code carried by the point flips at
`p`, the slot images of `e_p` are central in the regular algebra (`CodeFamily.slotPoint_central`,
the matrix form of `regularSlots_central`). At full width they sum to the regular unit, which is
nonzero because the regular summand counts the injective tuples
(`physicalDistinctTupleProjection_trace`); hence some slot `x₀` has a nonzero slot image of `e_p`
(`CodeFamily.exists_slotPoint_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- **The point images are central**, in matrix form: left and right multiplication by the slot
image of a point carried by the point flips agree. -/
theorem slotPoint_central {p : F.X s} (flips : F.PointFlips s p) (i : Fin (n + 2)) :
    physicalRegularProduct (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) *
      insertLeftUnit (physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s)
        (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
        (oneWireBasisPoint (fun _ => p)) i) =
    physicalRegularProduct (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) *
      insertRightUnit (physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s)
        (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
        (oneWireBasisPoint (fun _ => p)) i) := by
  have slot := (F.single s).slotMap_passNatural () (F.frameCarrier s n) n i
  exact physicalRegularSlotPoint_central (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (orderedCablePassage (F.framePass s (n + 2)) 1) (oneWireBasisPoint (fun _ => p))
    (F.frame_pointTransparent flips n) i
    (by rw [F.physicalCableBlockExchange_eq_frame s n]; exact slot)

end CodeFamily

namespace WordOpening

variable {n : ℕ} (R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- At full width the regular summand is nonzero: it counts the injective tuples. -/
theorem regular_ne_zero : O ≠ 0 := by
  intro h
  have tr := physicalDistinctTupleProjection_trace (n := n) R square braid self fix natural
  rw [h, Matrix.trace_zero] at tr
  have pos : (∑ x : Fin (n + 2) → Fin (n + 2), if Function.Injective x then (1 : ℂ) else 0) =
      ((Finset.univ.filter fun x : Fin (n + 2) → Fin (n + 2) => Function.Injective x).card : ℂ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [pos] at tr
  have one : 0 < (Finset.univ.filter fun x : Fin (n + 2) → Fin (n + 2) => Function.Injective x).card :=
    Finset.card_pos.mpr ⟨id, by simp [Function.injective_id]⟩
  exact (Nat.cast_ne_zero.mpr one.ne') tr.symm

include flip in
/-- Some slot carries a nonzero image of a given point. -/
theorem exists_slotPoint_ne_zero (a₀ : Fin (n + 2)) :
    ∃ x₀ : Fin (n + 2), physicalRegularSlotPoint (n := n) R square braid self fix natural
      (oneWireBasisPoint (fun _ => a₀)) x₀ ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have sum := physicalRegularSlotPoint_sum (n := n) R square braid self fix natural flip (by simp)
    (oneWireBasisPoint (fun _ => a₀)) (oneWireBasisPoint_copyPoint _)
  simp only [h, Finset.sum_const_zero] at sum
  have laws := physicalRegularProduct_specialDaggerFrobenius (n := n) R square braid self fix natural flip
  have unit := laws.leftUnit
  rw [← sum] at unit
  apply regular_ne_zero R square braid self fix natural
  rw [← unit]
  ext a b
  simp [insertLeftUnit, Matrix.mul_apply]

include flip in
/-- The multiplicity of the named point of the regular opening is nonzero. -/
theorem pointMultiplicity_ne_zero (a₀ x₀ : Fin (n + 2))
    (h : physicalRegularSlotPoint (n := n) R square braid self fix natural
      (oneWireBasisPoint (fun _ => a₀)) x₀ ≠ 0) :
    pointMultiplicity R square braid self fix natural a₀ x₀ ≠ 0 := by
  intro hQ
  apply h
  have laws := physicalRegularProduct_specialDaggerFrobenius (n := n) R square braid self fix natural flip
  have supp := physicalRegularSlotPoint_supported (n := n) R square braid self fix natural
    (oneWireBasisPoint (fun _ => a₀)) x₀
  have read : pointMultiplicity R square braid self fix natural a₀ x₀ *
      physicalRegularProductUnit (n := n) R square braid self fix natural =
      physicalRegularSlotPoint (n := n) R square braid self fix natural
        (oneWireBasisPoint (fun _ => a₀)) x₀ := by
    rw [pointMultiplicity, rightMul, Matrix.mul_assoc, insertRightUnit_mul_column,
      ← insertLeftUnit_mul_column, ← Matrix.mul_assoc, laws.leftUnit, supp]
  rw [← read, hQ, Matrix.zero_mul]

/-- An intertwined physical map is unique when the multiplicity is nonzero. -/
theorem Intertwines.unique {Q : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ}
    (left : O * Q = Q) (hQ : Q ≠ 0) {X Y : Word Bool}
    {M g g' : Matrix (Word.Index (fun _ : Bool => n + 2) Y) (Word.Index (fun _ : Bool => n + 2) X) ℂ}
    (h : Intertwines R square braid self fix natural Q M g)
    (h' : Intertwines R square braid self fix natural Q M g') : g = g' := by
  unfold Intertwines at h h'
  have e := congrArg (fun A => (wordOpen R square braid self fix natural Y)ᴴ * A) (h.symm.trans h')
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (wordOpen_projections R square braid self fix natural Y).1,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, left, Matrix.one_mul, Matrix.one_mul] at e
  obtain ⟨x, y, hxy⟩ : ∃ x y, Q x y ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hQ (Matrix.ext hne)
  ext i j
  have := congrFun (congrFun e (x, i)) (y, j)
  simp only [Matrix.kronecker_apply] at this
  exact mul_left_cancel₀ hxy this

end WordOpening

namespace CodeOpeningCoordinates

namespace CopyCoordinates

open WordOpening SymPlGH.Evaluation.Structural

variable {F₁ : Alphabet Unit} {T : Passage F₁} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)
  {n : ℕ} (hk : B.k = n + 2)

/-- The coordinate multiplication of the reindexed code is the literal multiplication. -/
theorem coordMul_reindex_eq : (B.reindex (n + 2) hk).coordMul = litMul (n := n) := by
  rw [coordMul_eq]
  ext (i : Fin (n + 2)) ⟨(a : Fin (n + 2)), (b : Fin (n + 2))⟩
  change star (coordinateCopy (C := Fin (n + 2)) (a, b) i) = if a = i ∧ b = i then 1 else 0
  simp only [coordinateCopy, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The self-ports of the reindexed code, reindexed to pairs of colours, are its self-passage. -/
theorem selfPorts_reindex_submatrix :
    ((B.reindex (n + 2) hk).codeFamily.selfPorts ()).submatrix (twoCodeIndex (Fin (n + 2))).symm
      (twoCodeIndex (Fin (n + 2))).symm = (B.reindex (n + 2) hk).selfPassage := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

local notation "K₂" => CopyCoordinates.reindex B (n + 2) hk
local notation "R₂" => CodeFamily.selfPorts (CopyCoordinates.codeFamily (CopyCoordinates.reindex B (n + 2) hk)) ()

/-- The point multiplicity of the code of the first opening. -/
abbrev kinMultiplicity (a₀ x₀ : Fin (n + 2)) :=
  pointMultiplicity R₂ ((K₂).codeFamily.selfPorts_square ()) ((K₂).codeFamily.selfPorts_braid ())
    ((K₂).codeFamily.selfPorts_adjoint ()) ((K₂).codeFamily.selfPorts_fix ())
    ((K₂).codeFamily.selfPorts_natural ()) a₀ x₀

/-- **The coordinate rule for the code of the first opening**: every generated literal map of an
ordinary reading on the copy basis is intertwined by the opening of words with a physical map whose
image on the pair words is generated, when the given generators are. -/
theorem code_coordinate_rule {G : Word Bool → Word Bool → Type}
    (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y) (a₀ x₀ : Fin (n + 2))
    (ha₀ : Kin.point = (K₂).e a₀)
    (given : ∀ {X Y : Word Bool} (g : G X Y), ∃ h ∈ (K₂).physGen X Y,
      Intertwines R₂ ((K₂).codeFamily.selfPorts_square ()) ((K₂).codeFamily.selfPorts_braid ())
        ((K₂).codeFamily.selfPorts_adjoint ()) ((K₂).codeFamily.selfPorts_fix ())
        ((K₂).codeFamily.selfPorts_natural ()) (B.kinMultiplicity hk a₀ x₀) (t g) h)
    (X Y : Word Bool) (M : Word.Mat (fun _ => n + 2) X Y)
    (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    ∃ g ∈ (K₂).physGen X Y,
      Intertwines R₂ ((K₂).codeFamily.selfPorts_square ()) ((K₂).codeFamily.selfPorts_braid ())
        ((K₂).codeFamily.selfPorts_adjoint ()) ((K₂).codeFamily.selfPorts_fix ())
        ((K₂).codeFamily.selfPorts_natural ()) (B.kinMultiplicity hk a₀ x₀) M g := by
  have flip := (K₂).codeFamily.selfPorts_flip ()
  have flips := (K₂).codeFamily_pointFlips ha₀
  have central := (K₂).codeFamily.slotPoint_central () n flips x₀
  obtain ⟨adjQ, idem, left, right⟩ := pointMultiplicity_laws R₂ _ _ _ _ _ flip a₀ x₀
  have hQ := qcomm_point R₂ _ _ _ _ _ flip a₀ x₀ central
  refine ordinary_intertwined R₂ _ _ _ _ _ t _ hQ idem adjQ left right (K₂).physGen
    (fun hg hh => (K₂).physGen_comp hg hh) (fun hg hh => (K₂).physGen_tensor hg hh)
    (fun hg => (K₂).physGen_adjoint hg) (K₂).physGen_one (K₂).physGen_assoc (K₂).physGen_unitL
    (K₂).physGen_unitR ?_ (K₂).physGen_unit ?_ given X Y M hM
  · intro a b c
    rw [← B.coordMul_reindex_eq hk]
    exact (K₂).physGen_mul a b c
  · intro a b
    have h := (K₂).physGen_flip a b
    rw [← B.selfPorts_reindex_submatrix hk] at h
    exact h

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
