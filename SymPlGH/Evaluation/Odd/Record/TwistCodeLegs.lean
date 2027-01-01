module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays
public import SymPlGH.Evaluation.Odd.Record.TwistedRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code legs of a record datum at the twisted nodes

Lemma 13.27 (the list read on one leg per slot, merged at the other reference), Lemma 15.24 (a slot edge reversed
by the new gap uses its inverse twist), read in the labelled frame of
Section 14: at a node of twist `t` the resolution is `(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)`,
the component of the stored list `α_g A_t`, and its labels are read on the code legs of the twisted second
reference (the probes of the rectangular edge). The twist moves the slots of the second reference
and moves them back, so the
twisted resolution with its legs is the labelled resolution conjugated by the twist; the twist alone is not a map
with legs.

At an adjoint the list is inverted and the two types are interchanged (Lemma 13.27): the adjoint of a node
of twist `t⁻¹` and label `g` is a node of twist `t` (an adjoint inverts the difference of the node) carrying
`(α_g A_(t⁻¹))⁻¹ = A_t α_(g⁻¹) = α_(t g⁻¹) A_t`, where `t g` is the action of the lifts on the slot permutations
(`TwistLaws.slotAction`). So the reversed edge at twist `t` reads `Π^t_(t g⁻¹)` on the legs of `g`; at `t = 1` it is
the labelled reversed resolution `Π_(g⁻¹)`.

* `RecordCodeLegs.twRes`, `twRes_block`, `twRes_off`: the labelled twisted resolution, `Π^t_g` on the block of `g`
  and zero on a block of no slot permutation.
* `RecordCodeLegs.twResRev`, `twResRev_block`, `twResRev_off`: the labelled twisted reversed resolution,
  `Π^t_(t g⁻¹)` on the block of `g`.
* `TwGens`, `twPlanarFamily`: the two labelled twisted resolutions as generators with free legs at every twist, and
  the closed family of the planar maps with free legs that they generate with the record datum.
* `TwistClosure`, `TwistClosure.physicalGens`, `twPlanarFamily_rays_finite_of_physical`: the physical realization
  of the labelled twisted resolutions in a physical frame, and the finitely many rays of the family it gives.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} (CL : RecordCodeLegs R laws q)
  {H : Type} (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)

local notation "⟦" s "⟧" => Shape.Idx R.Reg R.letterDim s

namespace RecordCodeLegs

/-- **The labelled twisted resolution** (Section 14): the labelled resolution conjugated by the twist of
the second reference, `(1 ⊗ A_t)^* res(u) (1 ⊗ A_t)`. -/
def twRes (t : H) (u : Fin CL.resWord.length → Fin q) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K :=
  R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t) * CL.res u * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t)

/-- On the block of `g` the labelled twisted resolution is `Π^t_g`. -/
theorem twRes_block (t : H) (g : R.Perms) : CL.twRes A t (CL.resBlock g) = twistedResolution R A t g := by
  rw [twRes, CL.res_block]
  rfl

/-- On a block of no slot permutation the labelled twisted resolution vanishes. -/
theorem twRes_off (t : H) (u : Fin CL.resWord.length → Fin q) (h : ∀ g, CL.resBlock g ≠ u) :
    CL.twRes A t u = 0 := by
  rw [twRes, CL.res_off u h, Matrix.mul_zero, Matrix.zero_mul]

open Classical in
/-- **The labelled twisted reversed resolution** (Lemma 15.24 and Section 14): on the block of `g` the
twisted resolution of the inverse list `(α_g A_(t⁻¹))⁻¹ = α_(t g⁻¹) A_t`, zero on other blocks. -/
def twResRev (t : H) (u : Fin CL.resWord.length → Fin q) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K :=
  if h : ∃ g, CL.resBlock g = u then twistedResolution R A t (act t (Classical.choose h)⁻¹) else 0

/-- On the block of `g` the labelled twisted reversed resolution is `Π^t_(t g⁻¹)`. -/
theorem twResRev_block (t : H) (g : R.Perms) :
    CL.twResRev A act t (CL.resBlock g) = twistedResolution R A t (act t g⁻¹) := by
  classical
  have h : ∃ g', CL.resBlock g' = CL.resBlock g := ⟨g, rfl⟩
  unfold twResRev
  simp only [h, ↓reduceDIte]
  rw [CL.resBlock_injective (Classical.choose_spec h)]

/-- On a block of no slot permutation the labelled twisted reversed resolution vanishes. -/
theorem twResRev_off (t : H) (u : Fin CL.resWord.length → Fin q) (h : ∀ g, CL.resBlock g ≠ u) :
    CL.twResRev A act t u = 0 := by
  classical
  unfold twResRev
  have h' : ¬ ∃ g, CL.resBlock g = u := fun ⟨g, e⟩ => h g e
  simp only [h', ↓reduceDIte]

end RecordCodeLegs

/-- **The twisted generators with free legs**: the labelled twisted resolution and the labelled twisted reversed
resolution at every twist. -/
inductive TwGens : ∀ {m : ℕ} {a b : Shape R.letters}, ((Fin m → Fin q) → Matrix ⟦b⟧ ⟦a⟧ L.K) → Prop
  | twRes (t : H) : TwGens (a := .prod .ref .ref) (b := .prod .ref .ref) (CL.twRes A t)
  | twResRev (t : H) : TwGens (a := .prod .ref .ref) (b := .prod .ref .ref) (CL.twResRev A act t)

/-- **The family of the labelled frame** (Lemma 13.28 and Section 14): the readings of the planar maps with free
code legs of the record datum and the labelled twisted resolutions. -/
abbrev twPlanarFamily : ClosedRecordFamily (L.toMatrixValuePresentation q) :=
  planarFamily R laws CL (TwGens CL A act)

/-- **The physical realization of the labelled twisted resolutions** (Lemma 13.27: open the probe at the right copy,
move it through the reference segment, merge at the left copy; Lemma 13.27): in a physical frame, the labelled
twisted resolution and the labelled twisted reversed resolution at every twist are realized. -/
structure TwistClosure (PF : PhysicalFrame R q) : Prop where
  twRes : ∀ t, PhysHolds PF (s := .prod .ref .ref) (t := .prod .ref .ref) (CL.twRes A t)
  twResRev : ∀ t, PhysHolds PF (s := .prod .ref .ref) (t := .prod .ref .ref) (CL.twResRev A act t)

variable {CL A act} {PF : PhysicalFrame R q}

/-- The twisted generators are realized physically. -/
theorem TwistClosure.physicalGens (h : TwistClosure CL A act PF) : PhysicalGens PF (TwGens CL A act) := by
  intro m a b T hT
  cases hT with
  | twRes t => exact h.twRes t
  | twResRev t => exact h.twResRev t

/-- **Finitely many rays of the family of the labelled frame from its physical realization**
(Lemmas 17.24 and 15.19). -/
theorem twPlanarFamily_rays_finite_of_physical (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (h : TwistClosure CL A act PF) (n : ℕ) :
    (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions n).Finite :=
  planarFamily_rays_finite_of_physical_gens C top finite h.physicalGens n

end SymPlGH.Evaluation.Odd.Record
