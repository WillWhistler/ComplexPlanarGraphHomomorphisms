module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradMems2

/-!
# The grading part of a graded table passes at a completion

Section 43 (the test `gpOK` of a grading part), completeness direction. At a completion whose
appended slots after `N₀` are those of a graded table whose codes fit the letter table:

* the further identities of the grading part (`gradEx`): the identities it requires, the map tests of its listed maps
  and the identities of its input letters and bridges, all hold (`idOK_gradEx`);
* when they are further identities of the completion and the grading part requests its memberships, the grading part
  passes its test (`gpOK_gpart`), the answer entries passing their combinatorial conditions (`ansComb_gpart`).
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

section Ex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

variable (hz : 𝟙 z = 0)

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- **The further identities of the grading part** at a shape: the required identities, the map tests of the listed
maps, and the identities of the input letters and of the bridges. -/
def gradEx (S : Shape) (k N₀ : ℕ) (ms : List MemC) : List (List MTok × List MTok) :=
  reqIds S (T.gpartOf hz k N₀ ms) ++
    (slotsG S (T.gpartOf hz k N₀ ms)).flatMap (fun x => rdIds (ltabOf S (T.gpartOf hz k N₀ ms)) x.1 x.2.1 x.2.2) ++
    (T.gpartOf hz k N₀ ms).ans.flatMap
      (ansIds (ltabOf S (T.gpartOf hz k N₀ ms)) (T.gpartOf hz k N₀ ms).lets (T.gpartOf hz k N₀ ms).fac) ++
    brgIds (ltabOf S (T.gpartOf hz k N₀ ms)) (T.gpartOf hz k N₀ ms).brg

end GradTab

end Ex

section OK

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {pre : List DSlot}
  {N₀ : ℕ} (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (MS : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre
  (T.gtlOf hz F.k [])) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre
  (T.gtlOf hz F.k []))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ MS

include hN in
/-- **The further identities of the grading part hold** at the completion. -/
theorem idOK_gradEx (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ e ∈ T.gradEx hz (SS) F.k N₀ MS, (SS).IdOK (AA) e := by
  have hO := T.nO_gpart hz [] s₀ hN ex MS (by rw [hF.dims])
  intro e he
  unfold gradEx at he
  simp only [List.mem_append, List.mem_flatMap] at he
  rcases he with (((he | ⟨x, hx, he⟩) | ⟨a, ha, he⟩) | he)
  · exact T.idOK_reqIds hz [] hN ex MS hF hk hT e he
  · exact T.idOK_slotsG hz [] hN ex MS hF hk hT x hx e he
  · exact T.idOK_ansIds hz [] hN ex MS hF hk hT a ha e he
  · exact T.idOK_brgIds hz [] s₀ A₀ hN ex MS hF hk
      (fun i => by rw [hO]; exact hT.D i) hT.nI e he

include hN in
/-- **The answer entries pass their combinatorial conditions**: the letter lists are nonempty codes of the letter
table, the words of the summands of `A_Z` are nonempty words of the shape, and negative exponents occur only at
infinite factors (the strings of the labels are valid). -/
theorem ansComb_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hT : T.Fits) {a : AnsC} (ha : a ∈ (GP).ans) :
    ansComb (SS) (nO (SS) (GP)) (GP).fac a = true := by
  have hO := T.nO_gpart hz [] s₀ hN ex MS (by rw [hF.dims])
  have hdims : (SS).dims.length = (bimDims G R D z).length := by
    show s₀.dims.length = _; rw [hF.dims]
  rw [T.ans_gpartOf hz F.k N₀ MS] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  have hA := T.ansA_of hzi'
  have hcard : 0 < Fintype.card (T.ansA zi).ι := by rw [hA]; exact Fintype.card_pos_iff.2 (hT.ANe _)
  unfold ansComb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨?_, ?_, ?_⟩, fun c hc => ?_⟩, fun c hc => ?_⟩, fun x hx => ?_⟩, fun j hj hneg => ?_⟩
  · simp only [ansEntry, hzi', ↓reduceDIte]
    exact List.length_pos_of_ne_nil (wflatU_ne_nil _)
  · exact List.length_pos_of_ne_nil (wflatU_ne_nil _)
  · simpa [ansEntry, presC, presSums] using hcard
  · simp only [ansEntry, hzi', ↓reduceDIte] at hc
    rw [hO]; exact hT.Z _ c hc
  · have hc' : c ∈ wflatU (T.ansA zi).X.word := hc
    rw [hA] at hc'
    rw [hO]; exact hT.A _ c hc'
  · obtain ⟨q, hq, rfl⟩ := mem_presSums (Db := extData G R D hz O) (T.ansA zi) _ hx
    refine ⟨List.length_pos_of_ne_nil (wflatU_ne_nil _), fun c hc => ?_⟩
    rw [hdims]
    rw [ol_extGl O hz] at hc
    exact gcodes_le_bimDims G R D _ c hc
  · simp only [ansEntry, hzi', ↓reduceDIte] at hneg
    have hmem : (j, false) ∈ ansStr (GP).fac (T.exps (T.eZ ⟨zi, hzi'⟩)) := by
      simp only [ansStr, List.mem_flatMap, List.mem_range, List.mem_replicate]
      refine ⟨j, hj, Int.natAbs_ne_zero.2 (by omega), by
        simp only [Prod.mk.injEq, true_and]; exact (decide_eq_false (by omega)).symm⟩
    have hv := T.hv (T.eZ ⟨zi, hzi'⟩)
    rw [show (GP).fac = FactorsC.fac T.gc.Φ from rfl, ← hv] at hmem
    obtain ⟨b, hb, hbj⟩ := List.mem_map.1 hmem
    simp only [FactorsC.cl, Prod.mk.injEq] at hbj
    have hord := T.inp.v_valid _ b hb hbj.2
    show (FactorsC.fac T.gc.Φ).getD j 0 = 0
    rw [List.getD_eq_getElem (FactorsC.fac T.gc.Φ) 0 hj]
    simp only [FactorsC.fac, List.getElem_ofFn]
    rw [← hord]
    congr 1
    exact Fin.ext hbj.1.symm

include hN in
/-- **The grading part of the table passes its test** (`gpOK`) at the completion, when it requests the memberships
of its checks and the further identities of the grading part are further identities of the completion. -/
theorem gpOK_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    (hW : ∀ m ∈ reqList (SS) (GP), packRequest m ∈ MS)
    (hex : ∀ e ∈ T.gradEx hz (SS) F.k N₀ MS, e ∈ ex) :
    gpOK (SS) (GP) = true := by
  have hO := T.nO_gpart hz [] s₀ hN ex MS (by rw [hF.dims])
  have hmem : ∀ e ∈ T.gradEx hz (SS) F.k N₀ MS, memE e (SS).extra = true :=
    fun e he => memE_of_mem' (hex e he)
  have hc : ∀ a, T.cS a + 1 ≤ nO (SS) (GP) ∧ T.cSb a + 1 ≤ nO (SS) (GP) := fun a => by rw [hO]; exact hT.s a
  have hD : ∀ i, T.cD i + 1 ≤ nO (SS) (GP) ∧ T.cD' i + 1 ≤ nO (SS) (GP) := fun i => by rw [hO]; exact hT.D i
  unfold gpOK
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨T.combOK_gpart hz [] s₀ A₀ hN ex MS hF hk hc (overlaps_all_ovlEq T.gc.Φ),
    List.all_eq_true.2 fun e he => hmem e ?_⟩, List.all_eq_true.2 fun m hm =>
      memE_of_mem' (hW m (mem_reqList_reqMems hm))⟩, ?_⟩, ?_⟩
  · unfold gradEx
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))
  · unfold gpExtra
    rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨T.allLets_gpart hz F.k N₀ MS, T.wordsOK_gpart hz [] hN ex MS hF hT⟩,
      List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun e he => hmem e ?_⟩
    unfold gradEx
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨x, hx, he⟩)))
  · unfold gpIn
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, List.all_eq_true.2 fun a ha => ?_⟩, ?_⟩
    · rw [Bool.or_eq_true]
      right
      exact T.envOK_gpart hz [] s₀ A₀ hN ex MS hF hk
    · rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨T.ansComb_gpart hz hN ex MS hF hT ha, List.all_eq_true.2 fun e he => hmem e ?_⟩,
        List.all_eq_true.2 fun m hm => memE_of_mem' (hW m (mem_reqList_ansMems ha hm))⟩
      unfold gradEx
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, he⟩))
    · rw [Bool.or_eq_true]
      right
      rw [Bool.and_eq_true]
      refine ⟨T.brgComb_gpart hz F.k N₀ MS hD, List.all_eq_true.2 fun e he => hmem e ?_⟩
      unfold gradEx
      exact List.mem_append_right _ he

end GradTab

end OK

end SymPlGH.Decision.Compile.Bal.OddCol
