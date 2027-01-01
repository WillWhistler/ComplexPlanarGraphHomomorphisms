module

public import SymPlGH.Problem.OrientedBoundaryTorsion
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedSignature
public import SymPlGH.Problem.Local.LocalPeriodRawType

/-!
# The binary graph frame of an oriented two-shore block

To use the common-colour graph calculus, extend the rectangular
interactions by zero. Every nonzero graph entry forces a compatible
orientation at all incident vertices. The common-colour frame is
finite when the sorted binary values have torsion ratios in the
fixed coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix

section SortForcing

variable {C S A K : Type} [Fintype C] [Field K] [NumberField K]

/-- An indexed language of sort-forcing tables inherits a finite
ambient binary frame from the torsion ratios of its typed reads. -/
theorem finite_ambientBinaryFrame_of_sortForcing
    (table : A → Matrix C C K) (tag : C → S) (srcSort dstSort : A → S)
    (supported : ∀ i x y, table i x y ≠ 0 → tag x = srcSort i ∧ tag y = dstSort i)
    (ambient : 0 < Fintype.card C) (inhabited : ∀ s : S, Nonempty {c // tag c = s})
    (typed : ∀ (V E : Type) [Fintype V] [Fintype E] (G : TwoTerminal V E),
      PlanarEdgeGadget G → ∀ labels : E → A, ∀ sort : Bool ⊕ V → S,
        (∀ e, sort (G.src e) = srcSort (labels e) ∧ sort (G.dst e) = dstSort (labels e)) →
        HasTorsionRatios (typedBoundaryGraphValue G (table ∘ labels) tag sort)) :
    (projectiveRay K '' {B | PlanarBinaryGraphValue (Set.range table) B}).Finite := by
  let values : Set ((C × C) → K) :=
    {f | PlanarBinaryGraphValue (Set.range table) (Matrix.of fun i j => f (i,j))}
  have finite : (projectiveRay K '' values).Finite := by
    apply finite_projectiveFrame_of_finite_ratios values
      {z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} (SymPlGH.Problem.finite_roots_of_unity_in_number_field K)
    rintro h ⟨V,E,_,_,G,plane,W,mem,c,scale⟩ x y hx hy
    choose labels mapEq using mem
    let padded := fun e => table (labels e)
    have sourceEq (e : E) : W e = padded e := (mapEq e).symm
    have torsion := boundaryGraphValue_hasTorsionRatios_of_typed G padded tag
      (srcSort ∘ labels) (dstSort ∘ labels) (fun e => supported (labels e))
      ambient inhabited (typed V E G plane labels)
    let pins (p : C × C) (b : Bool) : C := if b then p.2 else p.1
    have eq (p : C × C) :
        h p = (c : K) * boundaryGraphValue G padded (fun _ => 1) (pins p) := by
      have hscale := congrArg (fun M : Matrix C C K => M p.1 p.2) scale
      have colour (f : V → C) (v : Bool ⊕ V) :
          extend p.1 p.2 f v = Sum.elim (pins p) f v := by
        rcases v with (b | v)
        · cases b <;> rfl
        · rfl
      simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, coloredSignature,
        boundaryGraphValue,colour,sourceEq] using hscale
    have alive (p : C × C) (live : h p ≠ 0) :
        boundaryGraphValue G padded (fun _ => 1) (pins p) ≠ 0 := by
      intro zero
      apply live
      rw [eq,zero,mul_zero]
    obtain ⟨n,pos,hpow⟩ := (torsion (pins x) (pins y) (alive x hx) (alive y hy)).exists_pow_eq_one
    refine ⟨n,pos,?_⟩
    rw [eq x,eq y,mul_div_mul_left _ _ c.ne_zero,hpow]
  apply (finite_projectiveRay_image K matrixFromEntries.toLinearMap _ finite).subset
  rintro _ ⟨A,hA,rfl⟩
  refine ⟨A,⟨fun p => A p.1 p.2,?_⟩,rfl⟩
  refine ⟨?_,?_⟩
  · exact hA
  · rfl

end SortForcing

variable {L R K : Type} [Fintype L] [Fintype R] [Nonempty L] [Nonempty R]
  [Field K] [NumberField K]

end SymPlGH.TwoSorted
