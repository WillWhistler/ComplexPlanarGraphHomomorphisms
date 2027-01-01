module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceKernelState
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerNoUnitSemanticDescent

/-!
# No-unit descent for the current finite carrier

When a nondegenerate source state has no unit Gram entry at exponent
`p^a`, the semantic descent lowers the common coefficient
modulus to `p^(a-1)` on the same carrier. This wrapper keeps the
source-word codomain an ordinary finite group, as required by the
recursive unit-step state.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical Matrix

/-- With no unit entry, the top source descends to a lower exponent. -/
theorem Presentation.primePowerNoUnit_topSourceDescent
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (hzeroRadical : hphase.radical = ⊥)
    (embedding : P.K →+* ℂ)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (hprimitive : IsPrimitiveRoot root (p ^ a))
    (generatorMap :
      (Fin width → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hphases : phases.length = width)
    (hphaseRows : ∀ i : Fin width,
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit (p ^ a) width i)))
    (hsourceGram : ∀ i j : Fin width,
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) width i),
          trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) width j),
          trivial⟩ =
        (embedding root) ^
          primePowerGramRead rows i.val j.val)
    (hselected : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        rows).2.2.2 : ZMod (p ^ a))) :
    let lowerGram :=
      (primePowerGramLevelDropProgram p).run rows
    ∃ lowerMap :
        (Fin width → ZMod (p ^ (a - 1))) →+ A,
      Function.Surjective lowerMap ∧
      PrimePowerSquareGramWord
        (p ^ (a - 1)) width lowerGram ∧
      PrimePowerSymmetricGramWord lowerGram ∧
      phases.length = width ∧
      IsPrimitiveRoot (root ^ p) (p ^ (a - 1)) ∧
      (∀ i : Fin width,
        lowerMap
          (groupCopyCyclicUnit
            (p ^ (a - 1)) width i) =
          generatorMap
            (groupCopyCyclicUnit (p ^ a) width i)) ∧
      (∀ i : Fin width,
        embedding phases[i.val] =
          phase (lowerMap
            (groupCopyCyclicUnit
              (p ^ (a - 1)) width i))) ∧
      (∀ i : Fin width,
        phases[i.val] ^ (2 * (p ^ (a - 1))) = 1) ∧
      ∀ i j : Fin width,
        groupCopyPolarization
          (⊤ : AddSubgroup A)
          (fun x => phase x.val)
          ⟨lowerMap
            (groupCopyCyclicUnit
              (p ^ (a - 1)) width i), trivial⟩
          ⟨lowerMap
            (groupCopyCyclicUnit
              (p ^ (a - 1)) width j), trivial⟩ =
          (embedding (root ^ p)) ^
            primePowerGramRead lowerGram i.val j.val := by
  let topMap :
      (Fin width → ZMod (p ^ a)) →+
        (⊤ : AddSubgroup A) :=
    (AddSubgroup.topEquiv.symm.toAddMonoidHom).comp
      generatorMap
  have htopSurj : Function.Surjective topMap := by
    intro y
    obtain ⟨word, hword⟩ := hsurj y.val
    refine ⟨word, ?_⟩
    exact Subtype.ext hword
  have htopGenerator (i : Fin width) :
      (topMap (groupCopyCyclicUnit
        (p ^ a) width i)).val =
      generatorMap
        (groupCopyCyclicUnit (p ^ a) width i) := rfl
  have hrowTop : ∀ i : Fin width,
      embedding phases[i.val] =
        (fun x : (⊤ : AddSubgroup A) => phase x.val)
          (topMap (groupCopyCyclicUnit
            (p ^ a) width i)) := by
    intro i
    simpa only [htopGenerator i] using hphaseRows i
  have hgramTop : ∀ i j : Fin width,
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (topMap (groupCopyCyclicUnit
          (p ^ a) width i))
        (topMap (groupCopyCyclicUnit
          (p ^ a) width j)) =
        (embedding root) ^
          primePowerGramRead rows i.val j.val := by
    intro i j
    change groupCopyPolarization
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      ⟨generatorMap
        (groupCopyCyclicUnit (p ^ a) width i), trivial⟩
      ⟨generatorMap
        (groupCopyCyclicUnit (p ^ a) width j), trivial⟩ = _
    exact hsourceGram i j
  obtain ⟨lowerMapTop, hlowerSurj, hshape,
      hsymmLower, hphaseLength, hrootLower,
      hgenerators, hrowsLower, htorsion,
      hgramLower⟩ :=
    P.primePowerNoUnit_semanticDescent
      hphase hzeroRadical embedding
      p a width hp ha root hprimitive
      topMap htopSurj rows phases hrows hsymm
      hphases hrowTop hgramTop hselected
  let lowerMap :
      (Fin width → ZMod (p ^ (a - 1))) →+ A :=
    AddSubgroup.topEquiv.toAddMonoidHom.comp
      lowerMapTop
  refine ⟨lowerMap, ?_, hshape, hsymmLower,
    hphaseLength, hrootLower, ?_, ?_, htorsion, ?_⟩
  · intro x
    obtain ⟨word, hword⟩ := hlowerSurj
      ((AddSubgroup.topEquiv :
        (⊤ : AddSubgroup A) ≃+ A).symm x)
    refine ⟨word, ?_⟩
    exact congrArg Subtype.val hword
  · intro i
    have h := hgenerators i
    exact congrArg Subtype.val h
  · intro i
    change embedding phases[i.val] =
      phase (lowerMapTop
        (groupCopyCyclicUnit
          (p ^ (a - 1)) width i)).val
    exact hrowsLower i
  · intro i j
    change groupCopyPolarization
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      (lowerMapTop
        (groupCopyCyclicUnit
          (p ^ (a - 1)) width i))
      (lowerMapTop
        (groupCopyCyclicUnit
          (p ^ (a - 1)) width j)) = _
    exact hgramLower i j

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
