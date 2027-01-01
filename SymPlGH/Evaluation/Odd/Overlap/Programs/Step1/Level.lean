module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.ProjCorners
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.MarginalActual
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedDensity

/-!
# The corner data of Step 1

Theorem 15.22.

For an actual collection `C` the corner sites are those of all actual projections of the collection
with zero admitted (`projSet`), over one extension field (`Kc`). The projections `x ↦ r x r` of the
corners are actual (`projActual`), so the compressions of the members form an actual collection over the
corner alphabet (`Cc`, zero admitted), in which every compressed spinor has an actual density
(`compressed_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Level

variable (C : ActualCollection L S conj)

/-- The number of actual projections of each site, zero admitted. -/
def pm (t : Fin S.types) : ℕ := projCount (ActualCollection.withZero C) t

/-- The actual projections of each site, zero admitted. -/
def pr (t : Fin S.types) (d : Fin (pm C t)) : SiteTensor L S [] [t] :=
  projAt (ActualCollection.withZero C) t d

/-- The projections of Step 1 are actual projections. -/
theorem pr_mem (t : Fin S.types) (d : Fin (pm C t)) :
    pr C t d ∈ projSet (ActualCollection.withZero C) t :=
  projAt_mem _ t d

/-- **The corner sites of all actual projections.** -/
def Kc : ProjCorners (ActualCollection.withZero C) (pm C) (pr C) :=
  Classical.choice (exists_projCorners _ (pm C) (pr C) fun t d => (pr_mem C t d).2)

/-- The collection read in the corner field. -/
def Cm : ActualCollection (Kc C).E S (Kc C).conjE :=
  (ActualCollection.withZero C).map (Kc C).ι (Kc C).conjE (Kc C).hι (Kc C).hconjE

/-- The entries of each corner projection are self-adjoint. -/
theorem selfAdj_ent (t : Fin S.types) (d : Fin (pm C t)) (x y : Fin (S.spin t)) :
    pr C t d ((x, y), ()) () = conj (pr C t d ((y, x), ()) ()) :=
  (pr_mem C t d).2.selfAdj x y

/-- The corner columns reproduce the entries of the projection. -/
theorem vv_corner (t : Fin S.types) (d : Fin (pm C t)) (s s' : ℕ) :
    ∑ a ∈ Finset.range ((Kc C).S'.spin ((Kc C).corner t d)),
        Compress.Vn (Kc C).data ((Kc C).corner t d) s a *
          (Kc C).conjE (Compress.Vn (Kc C).data ((Kc C).corner t d) s' a) =
      (Kc C).ι (siteEntry (pr C t d) s s') := by
  rw [(Kc C).vvc]
  have h := (Kc C).corner_inj _ _ t d ((Kc C).corner_point ((Kc C).corner t d))
  have key : ∀ p : (Σ t, Fin (pm C t)), p = ⟨t, d⟩ → siteEntry (pr C p.1 p.2) s s' = siteEntry (pr C t d) s s' := by
    rintro _ rfl; rfl
  rw [key _ h]

/-- The spin of a corner site is the trace of its projection. -/
theorem spin_corner (t : Fin S.types) (d : Fin (pm C t)) :
    (((Kc C).S'.spin ((Kc C).corner t d) : ℕ) : L.K) = ∑ s, ResCorners.projMat (pr C t d) s s := by
  rw [(Kc C).spin_tr]
  have h := (Kc C).corner_inj _ _ t d ((Kc C).corner_point ((Kc C).corner t d))
  have key : ∀ p : (Σ t, Fin (pm C t)), p = ⟨t, d⟩ →
      ∑ s, ResCorners.projMat (pr C p.1 p.2) s s = ∑ s, ResCorners.projMat (pr C t d) s s := by
    rintro _ rfl; rfl
  rw [key _ h]

/-- The corner site of a projection lies over its site. -/
theorem base_corner (t : Fin S.types) (d : Fin (pm C t)) : (Kc C).data.base ((Kc C).corner t d) = t :=
  (Kc C).base_corner t d

/-- The columns of a corner, on the indices of its base site. -/
theorem vv_fin (c : Fin (Kc C).S'.types) (s s' : Fin (S.spin ((Kc C).data.base c))) :
    ∑ a, (Kc C).data.V c s a * (Kc C).conjE ((Kc C).data.V c s' a) =
      (Kc C).ι (pr C ((Kc C).data.base c) ((Kc C).point c) ((s, s'), ()) ()) := by
  have h := (Kc C).vvc c s.val s'.val
  rw [Finset.sum_range, ResCorners.siteEntry_of_lt _ _ _ s.2 s'.2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ResCorners.Vn_of_lt (Kc C).data c s.val a.val s.2 a.2,
    ResCorners.Vn_of_lt (Kc C).data c s'.val a.val s'.2 a.2]

/-- **The corner projections are actual.** -/
theorem projActual : Corner.ProjActual (Cm C) (Kc C).data := by
  intro c
  have hp := (pr_mem C ((Kc C).data.base c) ((Kc C).point c)).1
  refine ⟨1, one_ne_zero, 1, one_ne_zero,
    Pins.cornerProj (pr C ((Kc C).data.base c) ((Kc C).point c)), ResCorners.cornerProj_mem_of hp, ?_⟩
  rw [one_smul, one_smul]
  ext y y'
  change (Corner.Φ (Kc C).data (Kc C).conjE [c] * Corner.adjM (Kc C).conjE (Corner.Φ (Kc C).data (Kc C).conjE [c])) y y' =
    (Kc C).ι (Pins.cornerProj (pr C ((Kc C).data.base c) ((Kc C).point c)) y y')
  obtain ⟨Y, ⟨⟩⟩ := y
  obtain ⟨Y', ⟨⟩⟩ := y'
  rw [Corner.Φ_single_mul_adj, ResCorners.cornerProj_apply, map_mul]
  have hinv : ∀ z, (Kc C).conjE ((Kc C).conjE z) = z := (Kc C).laws.involutive
  calc ∑ x, Corner.φ (Kc C).data (Kc C).conjE c Y x * (Kc C).conjE (Corner.φ (Kc C).data (Kc C).conjE c Y' x)
      = (∑ a, (Kc C).data.V c Y.1 a * (Kc C).conjE ((Kc C).data.V c Y'.1 a)) *
          (Kc C).conjE (∑ b, (Kc C).data.V c Y.2 b * (Kc C).conjE ((Kc C).data.V c Y'.2 b)) := by
        rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Corner.φ, Matrix.of_apply, map_mul, hinv]
        ring
    _ = _ := by
        rw [vv_fin, vv_fin, ← (Kc C).hι, ← selfAdj_ent]

/-- **The collection over the corner alphabet**, zero admitted. -/
def Cc : ActualCollection (Kc C).E (Kc C).S' (Kc C).conjE :=
  ActualCollection.withZero (Corner.cornerCollection (Cm C) (Kc C).laws (projActual C))

/-- The compressed spinors over the corner alphabet. -/
def chis (spinors : SpinorList L S) : SpinorList (Kc C).E (Kc C).S' :=
  Compress.compressedSpinors (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι)

/-- Actual spinors remain actual when the zero tensor is admitted. -/
theorem spinorsActual_withZero {spinors : SpinorList L S} (hsp : C.SpinorsActual spinors) :
    (ActualCollection.withZero C).SpinorsActual spinors := by
  intro k
  obtain ⟨c, hc, hmem⟩ := hsp k
  exact ⟨c, hc, Or.inl hmem⟩

/-- **The compressed spinors have actual densities.** -/
theorem compressed_actual {spinors : SpinorList L S} (hsp : C.SpinorsActual spinors) :
    (Cc C).SpinorsActual (chis C spinors) :=
  Compress.compressed_spinorsActual (Cm C) (Kc C).laws (projActual C) _
    (ActualCollection.spinorsActual_map _ spinors (spinorsActual_withZero C hsp) _ _ _ _)

end Level

end Step1

end SymPlGH.Evaluation.Odd.Overlap
