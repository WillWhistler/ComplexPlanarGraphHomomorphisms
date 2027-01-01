module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyReorder
public import SymPlGH.Evaluation.Frames.FusedLabels
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage

/-!
# Frames whose fused crossing is monomial: the statements

For a code family whose fused crossing is monomial on distinct points (`FusedMono`: the crossing of two distinct fused
points is a multiple of their swap), the frame is the frame of the regular tuples with the pointwise product: the
coherent exchanges move the tuples (up to phases), the regular projection is the projection onto the tuples with
distinct points, the frame product is the pointwise product, and in the coordinates of a slot resolution the images
of the regular tuples are an orthonormal basis of the regular range in which the product is pointwise, the slot
action and the copy reorders move the tuples, the unit is the sum of the basis, and the idempotents are the sums of
basis vectors over sets of regular tuples.

This file states these facts as propositions (`MonoCross`, …, `MonoCopyReorder`); they are proved elsewhere.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MonoFrame

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Opened
open scoped Matrix

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The fused crossing is monomial on distinct points**: the crossing of two distinct fused points `p.1 ≠ p.2` has its
only entry at their swap. -/
def FusedMono : Prop :=
  ∀ p q : F.Pt × F.Pt, p.1 ≠ p.2 → F.fusedCross q p ≠ 0 → q = (p.2, p.1)

/-- **A regular tuple**: its fused points are distinct. -/
def IsRegularTup {N : ℕ} (sort : Fin N → σ) (τ : F.Tup sort) : Prop :=
  Function.Injective (F.sectorEmb sort τ)

/-- The slot permutations keep the sorts. -/
theorem sort_slotPerm_symm {N : ℕ} (sort : Fin N → σ) (g : SlotPerm (F.slotCount sort)) (i : Fin N) :
    sort ((slotPerm sort g).symm i) = sort i := by
  have h := slotSigma_symm_sort sort
    ⟨(slotSigma sort ((slotPerm sort g).symm i)).1, g _ (slotSigma sort ((slotPerm sort g).symm i)).2⟩
  rw [← slotPerm_apply, Equiv.apply_symm_apply, slotSigma_fst] at h
  exact h.symm

/-- **The tuple moved by a slot permutation**: the point of the slot `g⁻¹ i` at the slot `i`. -/
def moveTup {N : ℕ} (sort : Fin N → σ) (g : SlotPerm (F.slotCount sort)) (τ : F.Tup sort) : F.Tup sort :=
  fun i => cast (congrArg F.X (sort_slotPerm_symm F sort g i)) (τ ((slotPerm sort g).symm i))

/-- (1a) **The crossing is monomial on all pairs**: every pair of fused points is sent to a phase times its swap. -/
def MonoCross : Prop :=
  FusedMono F → ∀ x y : F.Pt, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
    F.fusedCross *ᵥ Pi.single (x, y) 1 = ζ • Pi.single (y, x) 1

/-- (1b) **The coherent exchanges move the cables**: the exchange of a permutation `g` of the slots sends the base
vector of a cable `v` to a phase times the base vector of `v ∘ g⁻¹`. -/
def MonoExchange : Prop :=
  FusedMono F → ∀ (N : ℕ) (g : Equiv.Perm (Fin N)) (v : Fin N → F.Pt), ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
    F.fusedExchangeOn N g *ᵥ Pi.single v 1 = ζ • Pi.single (fun i => v (g.symm i)) 1

open Classical in
/-- (1c) **The regular projection is the projection onto the regular tuples.** -/
def MonoRegular : Prop :=
  FusedMono F → ∀ (N : ℕ) (sort : Fin N → σ) (x y : F.Tup sort),
    F.regularProjectionOn sort x y = if x = y ∧ IsRegularTup F sort x then 1 else 0

/-- (1d) **The frame product is the pointwise product.** -/
def MonoFrameMul : Prop :=
  FusedMono F → ∀ (N : ℕ) (sort : Fin N → σ) (z x y : F.Tup sort),
    F.frameMul sort z (x, y) = if x = z ∧ y = z then 1 else 0

/-- (1e) **The slot exchanges move the tuples**, up to phases. -/
def MonoSlotExchange : Prop :=
  FusedMono F → ∀ (N : ℕ) (sort : Fin N → σ) (g : SlotPerm (F.slotCount sort)) (τ : F.Tup sort), ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
    F.slotExchange sort g *ᵥ Pi.single τ 1 = ζ • Pi.single (moveTup F sort g τ) 1

/-- (1g) **The passage blocks of distinct points through a carrier commute** (from the braid law of the carrier, the
crossing being a phase times the swap): for input points `a ≠ c` and output points `b ≠ d`. -/
def MonoBlocksCommute : Prop :=
  FusedMono F → ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (a b c d : F.Pt), a ≠ c → b ≠ d →
    F.carrierBlock P b a * F.carrierBlock P d c = F.carrierBlock P d c * F.carrierBlock P b a

section Resolution

variable {N : ℕ} (sort : Fin N → σ) {k : ℕ} (Rs : F.SlotResolution sort k)

/-- **The image of a tuple in the regular range**: its base vector read in the coordinates of the resolution. -/
def basisVec (τ : F.Tup sort) : Fin k → ℂ := Rs.ιᴴ *ᵥ Pi.single τ 1

/-- (2a) **The images of the regular tuples are an orthonormal basis of the regular range**: the coordinates send the
image of a regular tuple back to its base vector, and a tuple that is not regular has the image zero. -/
def MonoBasis : Prop :=
  FusedMono F → ∀ τ : F.Tup sort,
    (IsRegularTup F sort τ → Rs.ι *ᵥ basisVec F sort Rs τ = Pi.single τ 1) ∧
      (¬ IsRegularTup F sort τ → basisVec F sort Rs τ = 0)

/-- (2b) **The product of the regular range is pointwise in the basis.** -/
def MonoCompMul : Prop :=
  FusedMono F → ∀ x y : F.Tup sort, IsRegularTup F sort x → IsRegularTup F sort y →
    F.compMul sort Rs.ι *ᵥ (fun ab => basisVec F sort Rs x ab.1 * basisVec F sort Rs y ab.2) =
      if x = y then basisVec F sort Rs x else 0

/-- (2c) **The slot action moves the basis**, up to phases, and keeps the regular tuples. -/
def MonoAlpha : Prop :=
  FusedMono F → ∀ (g : SlotPerm (F.slotCount sort)) (τ : F.Tup sort), IsRegularTup F sort τ →
    IsRegularTup F sort (moveTup F sort g τ) ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Rs.α g *ᵥ basisVec F sort Rs τ = ζ • basisVec F sort Rs (moveTup F sort g τ)

open Classical in
/-- (2d) **The unit of the regular range is the sum of the basis.** -/
def MonoCompUnit : Prop :=
  FusedMono F → F.compUnit sort Rs.ι =
    ∑ τ ∈ Finset.univ.filter (fun τ : F.Tup sort => IsRegularTup F sort τ), basisVec F sort Rs τ

/-- (2e) **The idempotents of the regular range are the sums of basis vectors over sets of regular tuples.** -/
def MonoIdempotents : Prop :=
  FusedMono F → ∀ e : Fin k → ℂ,
    F.compMul sort Rs.ι *ᵥ (fun ab => e ab.1 * e ab.2) = e ↔
      ∃ S : Finset (F.Tup sort), (∀ τ ∈ S, IsRegularTup F sort τ) ∧ e = ∑ τ ∈ S, basisVec F sort Rs τ

/-- (2g) **The compressed passage of a carrier on the basis**: the image of a regular tuple `τ` and a coordinate `z`
of the carrier passes to the sum over the tuples `τ'` of the image of `τ'` and the product of the passage blocks of the
points of `τ` to those of `τ'` along the slots, applied to `z`. -/
def MonoCompPass : Prop :=
  FusedMono F → ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (τ : F.Tup sort), IsRegularTup F sort τ →
    ∀ z : Y, F.compPass P sort Rs.ι *ᵥ (fun rz => basisVec F sort Rs τ rz.1 * (if rz.2 = z then 1 else 0)) =
      fun yr => ∑ τ' : F.Tup sort, basisVec F sort Rs τ' yr.2 *
        cableBlocks (fun _ : Fin N => F.fusedPass P) (F.sectorEmb sort τ') (F.sectorEmb sort τ) yr.1 z

end Resolution

end Generic

section Copies

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode) {n : ℕ}
  (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

/-- The copy permutation of the slots moves the sorts by the relabelling. -/
theorem sort_copySlotPerm_symm (u : Equiv.Perm R) (i : Fin (n + 2)) :
    LocalCode.relabel u (sort ((copySlotPerm sort hcount u).symm i)) = sort i := by
  rw [← sort_copySlotPerm sort hcount u, Equiv.apply_symm_apply]

/-- **The tuple moved by the copies of `u`**: at the slot `i` the point of the slot `u⁻¹ i` of the copy permutation,
relabelled by `u`. -/
def copyTup (u : Equiv.Perm R) (τ : (localFamily (R := R) F₀).Tup sort) : (localFamily (R := R) F₀).Tup sort :=
  fun i => cast (congrArg (localFamily (R := R) F₀).X (sort_copySlotPerm_symm sort hcount u i))
    (relabelPt F₀ u ⟨sort ((copySlotPerm sort hcount u).symm i), τ ((copySlotPerm sort hcount u).symm i)⟩).2

/-- (1f) **The copy move moves the cables**, up to phases: the move of the copies of `u` sends the base vector of a
cable `v` to a phase times the base vector of the cable relabelled by `u` and moved by the copy permutation. -/
def MonoCopyMove : Prop :=
  FusedMono (localFamily (R := R) F₀) → ∀ (u : Equiv.Perm R) (v : Fin (n + 2) → (localFamily (R := R) F₀).Pt),
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ copyMove F₀ sort hcount u *ᵥ Pi.single v 1 =
      ζ • Pi.single (fun i => relabelPt F₀ u (v ((copySlotPerm sort hcount u).symm i))) 1

/-- (2f) **The copy reorders of the regular range move the basis**, up to phases, and keep the regular tuples. -/
def MonoCopyReorder {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k) : Prop :=
  FusedMono (localFamily (R := R) F₀) → ∀ (u : Equiv.Perm R) (τ : (localFamily (R := R) F₀).Tup sort),
    IsRegularTup (localFamily (R := R) F₀) sort τ →
      IsRegularTup (localFamily (R := R) F₀) sort (copyTup F₀ sort hcount u τ) ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        copyReorderComp F₀ sort hcount Rs u *ᵥ basisVec (localFamily (R := R) F₀) sort Rs τ =
          ζ • basisVec (localFamily (R := R) F₀) sort Rs (copyTup F₀ sort hcount u τ)

end Copies

end SymPlGH.Paper.MonoFrame
