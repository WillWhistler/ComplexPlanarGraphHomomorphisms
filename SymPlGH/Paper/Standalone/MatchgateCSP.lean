module

public import SymPlGH.Paper.Standalone.MatchgateTractable
public import SymPlGH.Paper.Standalone.MatchgateProdMG
public import SymPlGH.Paper.Standalone.CSPHard.Statement

/-!
# Planar #CSP on a cube: the tractable side

Theorem 27.1, the converse: when every nonzero member of `F` has this
form, the problem is in FP. For the planar #CSP of a finite signature set `atoms` on
`F_2^e` (the plane Holant problem `CSPHard.cspPresentation F atoms`: the atoms and the
ternary equality on one side, the binary identity on the other), it suffices that every
nonzero atom of positive arity has matchgate product form over the tie classes
(`cspPresentation_hasPolynomialTimeAlgorithm_of_atoms`). In particular the conclusion
`CSPHard.MatchgateProducts` of the hard side, which concerns every gadget, makes the problem
tractable (`cspPresentation_hasPolynomialTimeAlgorithm`). The ternary equality and the identity
are equalities, and atoms of arity zero or with zero table have the form trivially.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Hardness.Sorted
open PlanarCounting.Statement (ExactFieldPresentation)

variable {d e : ℕ} {G : Type}

/-- A signature of arity zero has tied matchgate Walsh form. -/
theorem hasTiedMatchgateWalshForm_of_arity_zero (group : Fin e → G) (cube : Fin d ≃ Cube e)
    (s : SymPlGH.Statement.Signature ℂ d) (h0 : s.arity = 0) :
    HasTiedMatchgateWalshForm group cube s := by
  obtain ⟨n, t⟩ := s
  change n = 0 at h0
  subst h0
  refine ⟨t (fun i => i.elim0), fun _ _ => 1, fun _ => caiFuMatchgateIdentities_fin_zero _,
    fun a => ?_⟩
  unfold walsh
  rw [Finset.sum_eq_single (fun i => i.elim0)]
  · simp
  · intro x _ hx
    exact absurd (funext fun i => i.elim0) hx
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The zero signature has tied matchgate Walsh form. -/
theorem hasTiedMatchgateWalshForm_of_table_eq_zero (group : Fin e → G) (cube : Fin d ≃ Cube e)
    (s : SymPlGH.Statement.Signature ℂ d) (h0 : ∀ x, s.table x = 0) :
    HasTiedMatchgateWalshForm group cube s := by
  refine ⟨0, fun _ _ => 0, fun _ => ?_, fun a => ?_⟩
  · intro a b
    simp
  · unfold walsh
    simp [h0]

theorem isEqualitySignature_eqSig (K : Type) [Field K] :
    IsEqualitySignature (CSPHard.eqSig K d) := by
  intro (x : Fin 3 → Fin d)
  change (if x 0 = x 1 ∧ x 1 = x 2 then (1 : K) else 0) = _
  by_cases h : x 0 = x 1 ∧ x 1 = x 2
  · have hall : ∀ j k : Fin 3, x j = x k := by
      intro j k
      fin_cases j <;> fin_cases k <;> simp [h.1, h.2]
    rw [ite_true_of h]
    exact (ite_true_of hall _ _).symm
  · have hall : ¬ ∀ j k : Fin 3, x j = x k := fun hall => h ⟨hall 0 1, hall 1 2⟩
    rw [ite_false_of h]
    exact (ite_false_of hall _ _).symm

theorem isEqualitySignature_idSig (K : Type) [Field K] :
    IsEqualitySignature (Cycles.Extract.idSig K d) := by
  intro (x : Fin 2 → Fin d)
  change (if x 0 = x 1 then (1 : K) else 0) = _
  by_cases h : x 0 = x 1
  · have hall : ∀ j k : Fin 2, x j = x k := by
      intro j k
      fin_cases j <;> fin_cases k <;> simp [h]
    rw [ite_true_of h]
    exact (ite_true_of hall _ _).symm
  · have hall : ¬ ∀ j k : Fin 2, x j = x k := fun hall => h (hall 0 1)
    rw [ite_false_of h]
    exact (ite_false_of hall _ _).symm

/-- **Planar #CSP on a cube with matchgate atoms is in FP** (Theorem 27.1, the converse). If every
nonzero atom of positive arity has a Hadamard transform of matchgate product form over the tie
classes `grp`, the planar #CSP of the atoms is solvable in polynomial time. -/
theorem cspPresentation_hasPolynomialTimeAlgorithm_of_atoms (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (grp : Fin e → G) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (hatoms : ∀ σ ∈ atoms, 0 < σ.arity → (∃ x, σ.table x ≠ 0) →
      Cycles.ProdMG grp σ.arity
        (fun as => Cycles.walshL as (Cycles.signatureTensor F.complexEmbedding cube σ))) :
    HasPolynomialTimeAlgorithm (CSPHard.cspPresentation F atoms) := by
  apply hasPolynomialTimeAlgorithm_of_tiedMatchgateWalshForm _ cube grp
  · intro σ hσ
    change σ ∈ atoms ++ [CSPHard.eqSig F.K d] at hσ
    change HasTiedMatchgateWalshForm grp cube (σ.map F.complexEmbedding)
    rcases List.mem_append.mp hσ with hσ | hσ
    · rcases Nat.eq_zero_or_pos σ.arity with h0 | hpos
      · exact hasTiedMatchgateWalshForm_of_arity_zero grp cube _ h0
      · by_cases hz : ∃ x, σ.table x ≠ 0
        · exact (hasTiedMatchgateWalshForm_map_iff_prodMG _ grp cube σ).mpr
            (hatoms σ hσ hpos hz)
        · push Not at hz
          refine hasTiedMatchgateWalshForm_of_table_eq_zero grp cube _ fun x => ?_
          change F.complexEmbedding (σ.table x) = 0
          rw [hz x]
          exact map_zero F.complexEmbedding
    · rw [List.mem_singleton.mp hσ]
      exact hasTiedMatchgateWalshForm_equality grp cube _
        (isEqualitySignature_map _ (isEqualitySignature_eqSig F.K))
  · intro σ hσ
    change σ ∈ [Cycles.Extract.idSig F.K d] at hσ
    rw [List.mem_singleton.mp hσ]
    exact isEqualitySignature_idSig F.K

/-- A nonzero atom of positive arity has a nonzero tensor on the cube. -/
theorem exists_signatureTensor_ne_zero {K : Type} [Field K] (emb : K →+* ℂ)
    (cube : Fin d ≃ Cube e) (σ : SymPlGH.Statement.Signature K d) {n : ℕ}
    (hn : σ.arity = n + 1) (hz : ∃ x, σ.table x ≠ 0) :
    ∃ x : Fin (n + 1) → Cube e, Cycles.signatureTensor emb cube σ (List.ofFn x) ≠ 0 := by
  obtain ⟨x0, hx0⟩ := hz
  refine ⟨fun j => cube (x0 (Fin.cast hn.symm j)), ?_⟩
  unfold Cycles.signatureTensor
  rw [dite_true_of (by rw [List.length_ofFn, hn])]
  have harg : (fun i : Fin σ.arity =>
      cube.symm ((List.ofFn fun j => cube (x0 (Fin.cast hn.symm j))).get
        ⟨i.val, by rw [List.length_ofFn, ← hn]; exact i.isLt⟩)) = x0 := by
    funext i
    rw [List.get_ofFn, Equiv.symm_apply_apply]
    rfl
  rw [harg]
  exact (map_ne_zero emb).mpr hx0

/-- **The tractable side of the planar #CSP dichotomy on a cube** (Theorem 27.1). If every
nonzero gadget of positive arity of the signature set is a matchgate product over the tie
classes `grp` (`CSPHard.MatchgateProducts`, the conclusion of the hard side), the planar #CSP
of the atoms is solvable in polynomial time. Only the atoms are used. -/
theorem cspPresentation_hasPolynomialTimeAlgorithm (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (grp : Fin e → G) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (h : CSPHard.MatchgateProducts grp (Cycles.coeffField F) (CSPHard.atomTensors F cube atoms)) :
    HasPolynomialTimeAlgorithm (CSPHard.cspPresentation F atoms) := by
  refine cspPresentation_hasPolynomialTimeAlgorithm_of_atoms F cube grp atoms
    fun σ hσ hpos hz => ?_
  obtain ⟨n, hn⟩ : ∃ n, σ.arity = n + 1 := ⟨σ.arity - 1, by omega⟩
  have hmem : Cycles.signatureTensor F.complexEmbedding cube σ ∈
      CSPHard.atomTensors F cube atoms (n + 1) := ⟨σ, hσ, hn, rfl⟩
  have hp := (h (Cycles.GenMem.atom hmem)
    (exists_signatureTensor_ne_zero F.complexEmbedding cube σ hn hz)).1
  rw [hn]
  exact hp

end SymPlGH.Paper.Standalone
