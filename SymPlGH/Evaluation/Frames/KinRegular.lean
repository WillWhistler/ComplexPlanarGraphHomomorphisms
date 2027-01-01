module

public import SymPlGH.Evaluation.Frames.KinBraid
public import SymPlGH.Evaluation.Frames.KinRealization

/-!
# The physical rule of the code at width at least two

See Theorem 13.16 (the coordinate rule) and Lemma 17.6: for a
copy basis of the code `K` of size `n + 2`, the realization `phys` of the coordinate rule (through
the regular opening, with the point multiplicity of a slot `x₀` carrying a nonzero image of the
vacuum) is a physical rule for the literal code category (`RealizationData.rule`), so the literal
code category is realized (`CopyCoordinates.exists_codeRealization`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open WordOpening SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  {B : CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2} {x₀ a₀ : Fin (n + 2)}

variable (B hk a₀ x₀) in
/-- The realization data of the literal code category: the generators are intertwined. -/
theorem realization_data (point : Kin.point = (B.reindex (n + 2) hk).e a₀)
    (slot : physicalRegularSlotPoint (n := n) (B.kinR hk)
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ())
      (oneWireBasisPoint (fun _ => a₀)) x₀ ≠ 0) :
    B.RealizationData hk (codeGenRead x₀) a₀ x₀ := by
  have flip := (B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()
  have hQ : QComm (B.kinR hk) _ _ _ _ _ (B.kinMultiplicity hk a₀ x₀) :=
    qcomm_point (B.kinR hk) _ _ _ _ _ flip a₀ x₀
      ((B.reindex (n + 2) hk).codeFamily.slotPoint_central () n
        ((B.reindex (n + 2) hk).codeFamily_pointFlips point) x₀)
  obtain ⟨_, _, _, right⟩ := pointMultiplicity_laws (B.kinR hk) _ _ _ _ _ flip a₀ x₀
  refine ⟨point, slot, ?_⟩
  intro X Y g
  cases g with
  | mul =>
    refine ⟨litMul (n := n), ?_, (intertwines_mul (B.kinR hk) _ _ _ _ _ true true true).restrict hQ right⟩
    rw [← B.coordMul_reindex_eq hk]
    exact (B.reindex (n + 2) hk).physGen_mul true true true
  | unit =>
    exact ⟨unitVector (n := n), (B.reindex (n + 2) hk).physGen_unit true,
      (intertwines_unit (B.kinR hk) _ _ _ _ _ true).restrict hQ right⟩
  | point =>
    exact ⟨litPoint (n := n) a₀, (B.reindex (n + 2) hk).physGen_point point true,
      intertwines_point (B.kinR hk) _ _ _ _ _ flip a₀ x₀ true⟩

/-- The realization of the coordinate rule is a physical rule for the literal code category. -/
def RealizationData.rule (D : B.RealizationData hk (codeGenRead x₀) a₀ x₀) :
    PhysicalRule Kin (n + 2) x₀ where
  phys M hM := D.phys M hM
  phys_mem M hM := D.phys_mem M hM
  phys_comp hM hN := D.phys_comp hM hN
  phys_tensor hM hN := D.phys_tensor hM hN
  phys_adjoint hM := D.phys_adjoint hM
  phys_one X := D.phys_one X
  phys_assoc X Y Z hM := D.phys_assoc X Y Z hM
  phys_unitL X hM := D.phys_unitL X hM
  phys_unitR X hM := D.phys_unitR X hM
  phys_cross X Y hM := D.phys_cross X Y hM
  phys_mul hM := D.phys_mul true true true hM
  phys_unit hM := D.phys_unit true hM
  phys_point hM := D.phys_point true hM

variable (B) in
/-- **The literal code category is realized** (for Theorem 13.16): for a copy basis of size `n + 2`, some
slot `x₀` carries the code letter to the code `K` by a braided central functor. -/
theorem exists_codeRealization (hk : B.k = n + 2) :
    ∃ x₀ : Fin (n + 2), Nonempty (CodeRealization Φ Kin (n + 2) x₀) := by
  obtain ⟨a, ha⟩ := B.exists_point_eq
  have point : Kin.point = (B.reindex (n + 2) hk).e (Fin.cast hk a) := by
    rw [ha]
    change B.e a = B.e (Fin.cast hk.symm (Fin.cast hk a))
    simp
  have flip := (B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()
  obtain ⟨x₀, slot⟩ := WordOpening.exists_slotPoint_ne_zero (B.kinR hk)
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ()) flip (Fin.cast hk a)
  exact ⟨x₀, ⟨(realization_data B hk x₀ (Fin.cast hk a) point slot).rule.realization⟩⟩

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
