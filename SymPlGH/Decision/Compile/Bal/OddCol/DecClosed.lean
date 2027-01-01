module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatPrePost
public import SymPlGH.Decision.Compile.Bal.OddCol.DecTests

/-!
# The membership maps of the answer tests of the decoding lie in every closed class with the components

Section 44 (each path block of an original specified map is replaced by `f̃ = J_Y L(f) J_X^*`; for adjacent
letters the test is `b b^*`, and for adjacent letters or empty paths with at least one empty path it is `b`
itself) with Theorem 44.4 (the unit and its adjoint, the free presentations and the decoding are native on the
ambient legs), completeness
direction. For every class of maps of the balanced word category closed under its operations
(`MapClosed`) that contains the components of a graded table (`GradTab.CompIn`) and the original generators, every
membership map of the answer tests of the decoding lies in the class (`GradTab.decMaps_closed`): the blocks of the bent
normal forms between the flat presentations (`GradTab.bentMaps_closed`), of the blocks of the original generators
(`GradTab.tildeMap_closed`) and of the comparisons (`GradTab.cmpMems` through `Cut.ins`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

attribute [local instance] Bridges.fin

variable (T : GradTab G R D z O Gs) (hci : T.CutIns)
  {P : ∀ {X Y : BalObj (extA G R D z O)}, (X ⟶ Y) → Prop} (hP : MapClosed P) (hT : T.CompIn P)
include hP hT

/-- **The bent normal form of a map in the class lies in the class.** -/
theorem ansBend_closed {es es' : List T.inp.ι} (Pa : T.AnsPaths es es')
    {φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')} (hφ : P φ) :
    P (GradAll.ansBend Pa.PM Pa.PL Pa.hl φ) := by
  have hD := hP.dag_closed
  have hl := hT.strand_in hD
  have hS := strandIn_strS hD T.gc.ltr hl Pa.PM.last
  have hN₁ := nmap_in hD T.gc T.inp hl hT.e (inWord T.gc T.inp es)
  have hN₂ := nmap_in hD T.gc T.inp hl hT.e (inWord T.gc T.inp es')
  have hM₁ := mapTo_in hD T.gc.Rs hl hT.R Pa.PM (rfl : Pa.PM.last = Pa.PM.last)
  have hM₂ := mapTo_in hD T.gc.Rs hl hT.R Pa.PL Pa.hl
  unfold GradAll.ansBend GStrand.bend conjLM nform
  exact hD.comp (hD.rightUnitor_inv _) (hD.comp (hD.whiskerLeft _ hS.c) (hD.comp (hD.associator_inv _ _ _)
    (hD.comp (hD.whiskerRight (hD.comp (hD.associator _ _ _) (hD.comp (hD.whiskerLeft _ (hD.adjoint hM₁))
      (hD.comp (hD.comp (hD.adjoint hN₁) (hD.comp hφ hN₂)) (hD.comp (hD.whiskerLeft _ hM₂)
        (hD.associator_inv _ _ _))))) _) (hD.associator _ _ _))))

/-- **The blocks of the bent normal form of a map in the class lie in the class.** -/
theorem bentMaps_closed {es es' : List T.inp.ι} (Pa : T.AnsPaths es es')
    {φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')} (hφ : P φ) :
    ∀ μ ∈ T.bentMaps Pa φ, P μ.2.2 := by
  have hD := hP.dag_closed
  intro μ hμ
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
  unfold GradAll.memMap
  exact hD.comp (hD.adjoint (hD.smul _ (hT.sumIn_ansSrc hD Pa p.1)))
    (hD.comp (T.ansBend_closed hP hT Pa hφ) (hD.smul _ (hT.sumIn_ansTgt hD Pa p.2)))

/-- **The membership maps of the answer test of a map in the class lie in the class.** -/
theorem ansMemMaps_closed (es es' : List T.inp.ι)
    {φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')} (hφ : P φ) :
    ∀ μ ∈ T.ansMemMaps es es' φ, P μ.2.2 := by
  intro μ hμ
  unfold ansMemMaps at hμ
  split at hμ
  · exact T.bentMaps_closed hP hT _ hφ μ hμ
  · exact absurd hμ List.not_mem_nil

/-- **The block of an original generator in the class lies in the class.** -/
theorem tildeMap_closed (og : OrigGen G R D z O) (hog : P og.φ) (i k : T.br.I) (p q : List T.br.I) :
    P (T.tildeMap hci og i k p q) := by
  have hD := hP.dag_closed
  have hJ₁ := JI_in hD T.br hT.a (Cut.flatW (rnest og.lx)) i k p
  have hJ₂ := JI_in hD T.br hT.a (Cut.flatW (rnest og.ly)) i k q
  have hφ₁ := phiW_in hD (Ro := woR G R D z O) (Do := woD G R D z O) (rnest og.lx)
  have hφ₂ := phiW_in hD (Ro := woR G R D z O) (Do := woD G R D z O) (rnest og.ly)
  unfold tildeMap GradRd.tildeI Cut.listc
  exact hD.comp (hD.eqToHom _) (hD.comp (hD.comp (hD.adjoint hJ₁) (hD.comp (hD.whiskerLeft _ (hD.whiskerRight
    (hD.comp (hD.adjoint hφ₁) (hD.comp hog hφ₂)) _)) hJ₂)) (hD.eqToHom _))

/-- A comparison read on the input letters of its cut letters lies in the class when the comparison does. -/
theorem liftCorner_closed {U V : Word (Cut.CL T.br)} {h : real (Cut.Lc T.br) U ⟶ real (Cut.Lc T.br) V}
    (hh : P h) : P (T.liftCorner hci h) := by
  have hD := hP.dag_closed
  unfold liftCorner liftMV
  exact hD.comp (hD.eqToHom _) (hD.comp hh (hD.eqToHom _))

/-- **Every membership map of the answer tests of the decoding lies in the class** when the original generators do
(Section 44). -/
theorem decMaps_closed (gens : List (OrigGen G R D z O)) (hgens : ∀ og ∈ gens, P og.φ) :
    ∀ μ ∈ T.decMaps hci gens, P μ.2.2 := by
  have hD := hP.dag_closed
  have hins : ∀ (w w' : List (Bool ⊕ Empty)) (i j k : T.br.I), P (Cut.ins T.br w w' i j k) :=
    fun w w' i j k => ins_in hD T.br hT.a w w' i j k
  intro μ hμ
  simp only [decMaps, List.mem_append, List.mem_flatMap] at hμ
  rcases hμ with ⟨og, hog, h⟩ | h
  · simp only [tildeMems, List.mem_flatMap] at h
    obtain ⟨ik, -, p, -, q, -, h⟩ := h
    exact T.ansMemMaps_closed hP hT _ _ (T.tildeMap_closed hci hP hT og (hgens og hog) ik.1 ik.2 p q) μ h
  · simp only [cmpMems, List.mem_append, List.mem_flatMap] at h
    rcases h with ((⟨x, -, h⟩ | ⟨x, -, h | h⟩) | ⟨i, -, h⟩)
    · exact T.ansMemMaps_closed hP hT _ _ (T.liftCorner_closed hci hP hT
        (hD.comp (hD.adjoint (hins _ _ _ _ _)) (hins _ _ _ _ _))) μ h
    · exact T.ansMemMaps_closed hP hT _ _ (T.liftCorner_closed hci hP hT (hins _ _ _ _ _)) μ h
    · exact T.ansMemMaps_closed hP hT _ _ (T.liftCorner_closed hci hP hT (hins _ _ _ _ _)) μ h
    · exact T.ansMemMaps_closed hP hT _ _ (T.liftCorner_closed hci hP hT (hins _ _ _ _ _)) μ h

end GradTab

end SymPlGH.Decision.Compile.Bal.OddCol
