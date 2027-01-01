module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerInitialSourceState
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimaryScalarFieldRows
public import SymPlGH.Core.Finite.FinitePrimaryProjectionNaturality

/-!
# Seed a primary Schur state after radical descent

A surjective common-modulus Smith word passes through the radical
quotient and the canonical primary projection without increasing
the printed generator count. The costed primary field/numeric table
is then the exact initial state for physical cyclic and pair Schur
elimination.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]


/-- A semantically exact common-modulus Smith field table and a
trivial-radical quotient phase produce an actual accepted
prime-power source state, with the physical phase and numeric rows
printed by the paid primary packet. -/
theorem Presentation.exists_primary_source_state_of_descended_table
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (R : AddSubgroup A)
    (qbar : A ⧸ R → Circle)
    (hbarzero : qbar 0 = 1)
    (hbarleft : ∀ x y z,
      groupPolar qbar (x + y) z =
        groupPolar qbar x z * groupPolar qbar y z)
    (hbarright : ∀ x y z,
      groupPolar qbar x (y + z) =
        groupPolar qbar x y * groupPolar qbar x z)
    (hdesc : ∀ x : A,
      qbar ((QuotientAddGroup.mk' R) x) =
        groupCopyCirclePhase hphase.norm_one
          ⟨x, trivial⟩)
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (root : P.K) (hroot : IsPrimitiveRoot root e)
    (width : ℕ)
    (word : (Fin width → ZMod e) →+ A)
    (hsurj : Function.Surjective word)
    (p : e.primeFactors)
    (hdetect : ∀ v :
      AddCommGroup.primaryComponent (A ⧸ R) p.val,
        (∀ w : AddCommGroup.primaryComponent (A ⧸ R) p.val,
          groupPolar qbar v.val w.val = 1) → v = 0)
    (q : Fin width → P.K)
    (b : Fin width → Fin width → P.K)
    (hq : ∀ i,
      embedding (q i) =
        phase (word (groupCopyCyclicUnit e width i)))
    (hb : ∀ i j,
      embedding (b i j) =
        groupCopyPolarization
          (⊤ : AddSubgroup A)
          (fun x => phase x.val)
          ⟨word (groupCopyCyclicUnit e width i), trivial⟩
          ⟨word (groupCopyCyclicUnit e width j), trivial⟩) :
    let B := AddCommGroup.primaryComponent (A ⧸ R) p.val
    let phasePrimary : B → ℂ := fun x => (qbar x.val : ℂ)
    let scalar := fixedExponentPrimaryProjectionScalar e he p
    let projectedPhases :=
      (P.primaryScalarPhaseFromTableProgram scalar).run
        (List.ofFn q, List.ofFn fun i => List.ofFn (b i))
    ∃ numeric : List (List ℕ),
      ∃ state : PrimePowerSourceState P embedding p.val
          (e.factorization p.val) width phasePrimary,
        (P.primaryScalarNumericTableProgram scalar
          (p.val ^ e.factorization p.val)
          (root ^ (e / (p.val ^ e.factorization p.val)))).run
            (List.ofFn q,
              List.ofFn fun i => List.ofFn (b i)) =
          (projectedPhases, some numeric) ∧
        state.rows = numeric ∧
        state.phases = projectedPhases ∧
        state.root =
          root ^ (e / (p.val ^ e.factorization p.val)) := by
  let m := p.val ^ e.factorization p.val
  let scalar := fixedExponentPrimaryProjectionScalar e he p
  let rootPrimary := root ^ (e / m)
  let oldGen : Fin width → A :=
    fun i => word (groupCopyCyclicUnit e width i)
  let Q := A ⧸ R
  let B := AddCommGroup.primaryComponent Q p.val
  let phasePrimary : B → ℂ := fun x => (qbar x.val : ℂ)
  let projectedPhases :=
    (P.primaryScalarPhaseFromTableProgram scalar).run
      (List.ofFn q, List.ofFn fun i => List.ofFn (b i))
  let quotientMap := QuotientAddGroup.mk' R
  let quotientWord : (Fin width → ZMod e) →+ Q :=
    quotientMap.comp word
  have hsurjQuotient : Function.Surjective quotientWord :=
    (QuotientAddGroup.mk'_surjective R).comp hsurj
  have hkillA : ∀ x : A, e • x = 0 :=
    sourceZModWord_killed e width word hsurj
  have hkillQ : ∀ x : Q, e • x = 0 :=
    fixedExponent_quotient_killed e hkillA R
  obtain ⟨primaryWord, hsurjPrimary, hunit⟩ :=
    exists_fixedExponent_primary_generatorWord_scalar
      e he hkillQ width quotientWord hsurjQuotient p
  obtain ⟨hquadPrimary, hradicalPrimary⟩ :=
    fixedExponent_primary_circle_source_phase
      e p qbar hbarzero hbarleft hbarright hdetect
  obtain ⟨numeric, hpacket, hnumericLength,
      hnumericRows⟩ :=
    Presentation.primaryScalarNumericTableProgram_accept P
      phase hphase embedding e he hkillA p
      root hroot width oldGen q b hq hb
  have hfield :=
    Presentation.primaryScalarFieldTableProgram_semantic P
      phase hphase embedding e he hkillA p
      width oldGen q b hq hb
  have hrootPrimary : IsPrimitiveRoot rootPrimary m :=
    fixedExponent_primary_root_primitive P
      e he p root hroot
  have hphaseLength : projectedPhases.length = width := by
    simp [projectedPhases,
      P.primaryScalarPhaseFromTableProgram_run]
  have hprimaryUnit (i : Fin width) :
      (primaryWord (groupCopyCyclicUnit m width i)).val =
        quotientMap (scalar • oldGen i) := by
    rw [hunit i]
    change scalar • quotientMap (oldGen i) =
      quotientMap (scalar • oldGen i)
    exact (map_nsmul quotientMap scalar (oldGen i)).symm
  have hphaseRows (i : Fin width) :
      embedding projectedPhases[i.val] =
        phasePrimary
          (primaryWord (groupCopyCyclicUnit m width i)) := by
    have hentry := congrArg
      (fun row : List ℂ => row[i.val]?) hfield.1
    have hi : i.val < projectedPhases.length := by
      rw [hphaseLength]
      exact i.isLt
    have hsource :
        embedding projectedPhases[i.val] =
          phase
            ((fixedExponentPrimaryProjection
              e he hkillA p (oldGen i)).val) := by
      simpa [projectedPhases, hi] using hentry
    calc
      embedding projectedPhases[i.val] =
          phase ((fixedExponentPrimaryProjection
            e he hkillA p (oldGen i)).val) := hsource
      _ = phase (scalar • oldGen i) := by
        rw [← fixedExponent_primary_projection_scalar_apply
          e he hkillA p (oldGen i)]
      _ = (qbar (quotientMap (scalar • oldGen i)) : ℂ) :=
        (groupCopyQuadraticPhase_quotient_phase
          phase hphase R qbar hdesc
          (scalar • oldGen i)).symm
      _ = phasePrimary
          (primaryWord (groupCopyCyclicUnit m width i)) := by
        change
          (qbar (quotientMap (scalar • oldGen i)) : ℂ) =
            (qbar
              (primaryWord
                (groupCopyCyclicUnit m width i)).val : ℂ)
        rw [hprimaryUnit]
  have hgramRows (i j : Fin width) :
      groupCopyPolarization
          (⊤ : AddSubgroup B)
          (fun x => phasePrimary x.val)
          ⟨primaryWord (groupCopyCyclicUnit m width i), trivial⟩
          ⟨primaryWord (groupCopyCyclicUnit m width j), trivial⟩ =
        (embedding rootPrimary) ^
          primePowerGramRead numeric i.val j.val := by
    have hnumeric :=
      Presentation.primaryScalarNumericTableProgram_semantic_entry P
        phase hphase embedding e he hkillA p
        root width oldGen q b hq hb numeric hpacket i j
    have hleft :
        groupCopyPolarization
          (⊤ : AddSubgroup B)
          (fun x => phasePrimary x.val)
          ⟨primaryWord (groupCopyCyclicUnit m width i), trivial⟩
          ⟨primaryWord (groupCopyCyclicUnit m width j), trivial⟩ =
        groupCopyPolarization
          (⊤ : AddSubgroup A) (fun x => phase x.val)
          ⟨(fixedExponentPrimaryProjection
            e he hkillA p (oldGen i)).val, trivial⟩
          ⟨(fixedExponentPrimaryProjection
            e he hkillA p (oldGen j)).val, trivial⟩ := by
      calc
        groupCopyPolarization
            (⊤ : AddSubgroup B)
            (fun x => phasePrimary x.val)
            ⟨primaryWord (groupCopyCyclicUnit m width i), trivial⟩
            ⟨primaryWord (groupCopyCyclicUnit m width j), trivial⟩ =
          groupCopyPolarization
            (⊤ : AddSubgroup Q)
            (fun x => (qbar x.val : ℂ))
            ⟨(primaryWord
              (groupCopyCyclicUnit m width i)).val, trivial⟩
            ⟨(primaryWord
              (groupCopyCyclicUnit m width j)).val, trivial⟩ :=
          groupCopyQuadraticPhase_primary_polar
            e p qbar
            (primaryWord (groupCopyCyclicUnit m width i))
            (primaryWord (groupCopyCyclicUnit m width j))
        _ = groupCopyPolarization
            (⊤ : AddSubgroup A) (fun x => phase x.val)
            ⟨scalar • oldGen i, trivial⟩
            ⟨scalar • oldGen j, trivial⟩ := by
          rw [hprimaryUnit i, hprimaryUnit j]
          exact groupCopyQuadraticPhase_quotient_polar
            phase hphase R qbar hdesc
            (scalar • oldGen i) (scalar • oldGen j)
        _ = groupCopyPolarization
            (⊤ : AddSubgroup A) (fun x => phase x.val)
            ⟨(fixedExponentPrimaryProjection
              e he hkillA p (oldGen i)).val, trivial⟩
            ⟨(fixedExponentPrimaryProjection
              e he hkillA p (oldGen j)).val, trivial⟩ := by
          rw [← fixedExponent_primary_projection_scalar_apply
            e he hkillA p (oldGen i),
            ← fixedExponent_primary_projection_scalar_apply
              e he hkillA p (oldGen j)]
    rw [hleft]
    simpa only [m, rootPrimary, primePowerGramRead,
      ← fixedExponent_primary_projection_scalar_apply
        e he hkillA p (oldGen i),
      ← fixedExponent_primary_projection_scalar_apply
        e he hkillA p (oldGen j)] using hnumeric
  have hsquare : PrimePowerSquareGramWord
      m width numeric :=
    ⟨hnumericLength, hnumericRows⟩
  let state := PrimePowerSourceState.ofSemanticPacket P
    embedding p.val (e.factorization p.val) width
    (Nat.prime_of_mem_primeFactors p.property)
    phasePrimary hquadPrimary hradicalPrimary
    rootPrimary hrootPrimary primaryWord hsurjPrimary
    numeric projectedPhases hsquare hphaseLength
    hphaseRows hgramRows
  exact ⟨numeric, state, hpacket, rfl, rfl, rfl⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
