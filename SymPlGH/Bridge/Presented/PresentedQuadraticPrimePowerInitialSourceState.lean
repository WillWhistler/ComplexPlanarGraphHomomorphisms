module

public import SymPlGH.Core.Finite.FinitePrimaryCirclePhaseSourceState
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceState
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerGramSourceSymmetry

/-!
# Initial semantic state from a paid prime-power packet

The source printer's canonical numeric square and field phase row
become a full physical Schur state once their pointwise meanings,
surjective coefficient word, and nondegenerate primary phase are
known. Symmetry is derived from the primitive root and semantic
polarization rather than assumed on the printed word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)

/-- Package an accepted semantic numeric/phase packet into the
source state consumed by exact physical block elimination. -/
noncomputable def PrimePowerSourceState.ofSemanticPacket
    {A : Type*} [AddCommGroup A]
    (embedding : P.K →+* ℂ)
    (p a width : ℕ) (hp : p.Prime)
    (phase : A → ℂ)
    (hquadratic : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (hradical : hquadratic.radical = ⊥)
    (root : P.K)
    (hroot : IsPrimitiveRoot root (p ^ a))
    (generatorMap :
      (Fin width → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (rows : List (List ℕ))
    (phases : List P.K)
    (hsquare : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hphaseLength : phases.length = width)
    (hphaseRows : ∀ i : Fin width,
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit (p ^ a) width i)))
    (hgramRows : ∀ i j : Fin width,
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) width i), trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) width j), trivial⟩ =
      (embedding root) ^
        primePowerGramRead rows i.val j.val) :
    PrimePowerSourceState P embedding p a width phase := by
  have hrootComplex :
      IsPrimitiveRoot (embedding root) (p ^ a) :=
    hroot.map_of_injective (RingHom.injective embedding)
  have hsymm : PrimePowerSymmetricGramWord rows :=
    primePowerGramSource_symmetric
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      (p ^ a) width (pow_pos hp.pos a)
      (embedding root) hrootComplex rows hsquare
      (fun i =>
        (⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) width i), trivial⟩ :
            (⊤ : AddSubgroup A)))
      (fun i j => (hgramRows i j).symm)
  exact {
    root := root
    primitive := hroot
    generatorMap := generatorMap
    surjective := hsurj
    rows := rows
    phases := phases
    square := hsquare
    symmetric := hsymm
    phaseLength := hphaseLength
    quadratic := hquadratic
    radicalZero := hradical
    phaseRows := hphaseRows
    gramRows := hgramRows
  }

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
