module

public import SymPlGH.Decision.Compile.Bal.OddCol.CarryMems
public import SymPlGH.Decision.Compile.Bal.OddCol.MemLeaves
public import SymPlGH.Decision.Compile.Bal.OddCol.NatTab

@[expose] public section

attribute [local simp] Function.swap

/-!
# The membership maps of the graded table of the natural category are carried (Section 44)

Section 44 with Theorem 44.4 (since `T` is full, the required maps belong to `T`), completeness
direction. Every listed membership map of the graded table of graded data of
the natural category carried into the balanced data with outer letters (`gTab`) is the carried map of a map between
the same words of the natural category (`gTab_memList_carried`): the blocks of the presented wraps, of the objects
`B_r` and of the objects `A_Z`, and the membership maps of the grading letters, of the checks, of the overlaps
and of the input letters, when the carried generators are the listed generators of the shape.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F)
  (Ob' : List (natRanges Od)) (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)
  (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs))
  {ι₀ : Type} [Fintype ι₀] (Z₀ : ι₀ → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0)
  (Zs : inp.ι → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
  (uZ : ∀ y, Zs y ≅ cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
    (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (huZ : ∀ y, (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob')).adjoint (uZ y).hom = (uZ y).inv)
  (br : Bridges (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
    (woR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
    (woD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))))
  (cD cD' : br.I → ℕ) (hD : ∀ i, br.Db i = ⟨.letter (cD i)⟩) (hD' : ∀ i, br.Db' i = ⟨.letter (cD' i)⟩)
  (exps : inp.ι ⊕ ι₀ → List ℤ)
  (hv : ∀ x, ((gInputs Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv Z₀ h₀ Zs uZ huZ).v x).map (FactorsC.cl gc.Φ) =
    ansStr (FactorsC.fac gc.Φ) (exps x))

/-- The membership maps of the input letters of the graded table of the carried graded data are carried. -/
theorem gTab_ansMaps_carried
    (i : (gTab Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hEq Z₀ h₀ Zs uZ huZ br cD cD' hD hD' exps hv).inp.ι) :
    ∀ μ ∈ (gTab Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hEq Z₀ h₀ Zs uZ huZ br cD cD' hD hD' exps hv).ansMapsAt i,
      CarriedW (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') μ.2.2 := by
  intro μ h
  rw [GradTab.ansMapsAt_eq] at h
  exact ansMaps_ofGens_carried (gNames Od e R D Gs gc inp) hEq inp (gnZ Od G₀ e R D z Gs gc inp Oc Ob')
    (gnA Od G₀ e R D z Gs gc inp Oc Ob') Z₀ h₀ Zs uZ huZ i μ h

/-- **Every listed membership map of the graded table of the carried graded data is carried**
(Section 44 and Theorem 44.4): it is the map of the word functor of the named objects of a map
between the same words of the natural
category. -/
theorem gTab_memList_carried :
    ∀ μ ∈ (gTab Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hEq Z₀ h₀ Zs uZ huZ br cD cD' hD hD' exps hv).memList,
      CarriedW (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') μ.2.2 := by
  have hgens := carried_of_listed hEq
  intro μ hμ
  simp only [GradTab.memList, List.mem_append] at hμ
  rcases hμ with (((((h | h) | h) | h) | h) | h) | h
  · simp only [GradTab.wrapBlocks, List.mem_flatMap] at h
    obtain ⟨a, -, c, -, h⟩ := h
    unfold GradTab.wrapObj at h
    split at h
    · exact unitBlocks_carried (gNames Od e R D Gs gc inp) hEq a _ μ h
    · exact letterBlocks_carried (gNames Od e R D Gs gc inp) hEq a _ _ μ h
  · simp only [GradTab.ruleBlocks, List.mem_flatMap] at h
    obtain ⟨x, -, h⟩ := h
    unfold GradTab.ruleB at h
    exact blockMapsG_dite (fun _ => ruleBlocks_carried (gNames Od e R D Gs gc inp) hEq _ _)
      (fun _ => emptyBlocks_carried hEq) _ μ h
  · simp only [GradTab.ansBlocks, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    unfold GradTab.ansA at h
    exact blockMapsG_dite (fun _ => ansBlocks_carried (gNames Od e R D Gs gc inp) hEq inp
        (gnZ Od G₀ e R D z Gs gc inp Oc Ob') (gnA Od G₀ e R D z Gs gc inp Oc Ob') Z₀ h₀ Zs uZ huZ _)
      (fun _ => emptyBlocks_carried hEq) _ μ h
  · simp only [GradTab.letMaps, List.mem_flatMap] at h
    obtain ⟨a, -, h⟩ := h
    rw [GradTab.letMapsAt_eq] at h
    exact letMaps_ofGens_carried (gNames Od e R D Gs gc inp) hEq hgens a μ h
  · simp only [GradTab.nMaps, List.mem_flatMap] at h
    obtain ⟨y, -, h⟩ := h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨c, -, h⟩ := h
      rw [GradTab.nMapsAt_eq] at h
      exact nMaps_ofGens_carried (gNames Od e R D Gs gc inp) hEq _ _ c μ h
    · exact absurd h List.not_mem_nil
  · simp only [GradTab.ovlMaps, List.mem_flatMap] at h
    obtain ⟨o, -, h⟩ := h
    split at h
    · rw [GradTab.ovlMapsOf_eq] at h
      exact ovlMaps_ofGens_carried (gNames Od e R D Gs gc inp) hEq _ μ h
    · exact absurd h List.not_mem_nil
  · simp only [GradTab.ansMaps, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    split at h
    · exact gTab_ansMaps_carried Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hEq Z₀ h₀ Zs uZ huZ br cD cD' hD hD' exps
        hv _ μ h
    · exact absurd h List.not_mem_nil

/-- **Every listed membership map of the graded table of the carried graded data is a map between words of bounded
leaves** (Theorem 44.4): at most `memD0 M nr S mg` leaves in all, when the presented wraps of the grading letters, the
objects `B_r` and the objects `A_Z` of the graded data have summands of at most `M ≥ 1` leaves, its legal rules left
sides of at most `nr` letters, its input letters strings of at most `S` letters and the listed generators of the shape
at most `mg` leaves in all. -/
theorem gTab_memList_leaves {M nr S mg : ℕ} (hM : 1 ≤ M) (hU : ∀ a, LeavesLe M (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe M ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe M (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe M (inp.A y)) (hvS : ∀ y, (inp.v y).length ≤ S)
    (hnr : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → (r.lhs gc.Φ).length ≤ nr)
    (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) :
    ∀ μ ∈ (gTab Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hEq Z₀ h₀ Zs uZ huZ br cD cD' hD hD' exps hv).memList,
      wleaves μ.1 + wleaves μ.2.1 ≤ memD0 M nr S mg := by
  refine GradTab.memList_leaves _ hM (fun a i => hU a i) (fun a l i => hL a l i)
    (fun r h => leavesLe_ofGens_B hEq _ r h (fun i => hB r h i)) ?_ ?_ hnr hGs
  · rintro (y | y)
    · exact fun i => hA y i
    · exact leavesLe_ofWord_empty hM
  · rintro (y | y)
    · exact hvS y
    · exact Nat.zero_le _

end SymPlGH.Decision.Compile.Bal.OddCol
