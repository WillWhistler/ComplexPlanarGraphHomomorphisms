module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutDims
public import SymPlGH.Decision.Compile.Bal.OddCol.GradBrg
public import SymPlGH.Decision.Compile.Bal.OddCol.GradRdInst

/-!
# The outer letters of the grading part of a graded table of the natural category (Theorem 44.4)

The outer letters of the grading part `gpartOf` of a graded table of the natural category, in the order of the table:
the two leg wires (the carriers), the grade wires `s` and their duals `s̄` (four for each factor), the wires `D` of the
relations (one for each listed rule), the objects `Z` of the carried wires, the wires `A` of the carried wires (one each
for each input letter of the graded inputs), and the two connecting wires `D_i`, `D′_i` of each bridge index.

* `OuterLayout`: the outer entries of a grading part in this layout, with bounds on the six kinds of entries;
* `outerLayout_gpartOf`: **the outer entries of the grading part of a graded table are in this layout**, within the
  bounds of the realized sizes of the six kinds of outer letters.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **The outer entries of a grading part in the layout of a graded table of the natural category**: there is a
number `N ≤ |ans|` of carried wires with `2 + 4F + R + 2N + 2|brg|` outer entries (`F` factors, `R` listed rules),
and the entries are at most `dL` for the two leg wires, `dG` for the grade wires and their duals, `dR` for the wires
of the relations, `dZ` for the objects `Z` of the carried wires, `dA` for the wires `A` of the carried wires and `dC`
for the connecting wires. -/
def OuterLayout (dL dG dR dZ dA dC : ℕ) (g : GPart) : Prop :=
  ∃ N, N ≤ g.ans.length ∧
    g.outer.length = 2 + 4 * g.fac.length + (allRules g.fac).length + 2 * N + 2 * g.brg.length ∧
    ∀ i, i < g.outer.length →
      (i < 2 → (g.outer.getD i (0, [], [])).1 ≤ dL) ∧
      (2 ≤ i → i < 2 + 4 * g.fac.length → (g.outer.getD i (0, [], [])).1 ≤ dG) ∧
      (2 + 4 * g.fac.length ≤ i → i < 2 + 4 * g.fac.length + (allRules g.fac).length →
        (g.outer.getD i (0, [], [])).1 ≤ dR) ∧
      (2 + 4 * g.fac.length + (allRules g.fac).length ≤ i →
        i < 2 + 4 * g.fac.length + (allRules g.fac).length + N → (g.outer.getD i (0, [], [])).1 ≤ dZ) ∧
      (2 + 4 * g.fac.length + (allRules g.fac).length + N ≤ i →
        i < 2 + 4 * g.fac.length + (allRules g.fac).length + 2 * N → (g.outer.getD i (0, [], [])).1 ≤ dA) ∧
      (2 + 4 * g.fac.length + (allRules g.fac).length + 2 * N ≤ i → (g.outer.getD i (0, [], [])).1 ≤ dC)

/-- An entry of `l₁ ++ l₂ ++ l₃` at a position of `l₂` is a member of `l₂`. -/
theorem getElem_append_mem_mid {α : Type*} (l₁ l₂ l₃ : List α) {j : ℕ} (h₁ : l₁.length ≤ j)
    (h₂ : j < l₁.length + l₂.length) (h : j < (l₁ ++ l₂ ++ l₃).length) : (l₁ ++ l₂ ++ l₃)[j] ∈ l₂ := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right h₁]
  exact List.getElem_mem _

section Layout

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
  (Oc : Bool → BimCat F)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))

/-- **The realized outer letters of the natural category in their layout**: the carriers, then the named objects
`s`, `s̄`, `B`, `Z`, `A`, then the bridges, each within its bound. -/
theorem card_natOuter_layout {dL dG dR dZ dA dC : ℕ} (hL : ∀ b, Fintype.card (Oc b).bim.ι ≤ dL)
    (hS : ∀ a, Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).g.s)).bim.ι ≤ dG ∧
      Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).g.sb)).bim.ι ≤ dG)
    (hB : ∀ r (h : r.Legal gc.Φ), Fintype.card ((natReal Od G₀).obj (widen (gc.Rs.B r h).X)).bim.ι ≤ dR)
    (hZ : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (inp.Z y))).bim.ι ≤ dZ)
    (hA : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (inp.A y).X)).bim.ι ≤ dA)
    (hC : ∀ i, Fintype.card ((natReal Od G₀).obj (natUnit Od (UB.Db i))).bim.ι ≤ dC ∧
      Fintype.card ((natReal Od G₀).obj (natUnit Od (UB.Db' i))).bim.ι ≤ dC)
    (i : ℕ) (hi : i < (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length) :
    let M := (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))[i]
    let F' := gc.Φ.n
    let R' := (allRules (FactorsC.fac gc.Φ)).length
    let N := Fintype.card inp.ι
    (i < 2 → Fintype.card M.bim.ι ≤ dL) ∧
      (2 ≤ i → i < 2 + 4 * F' → Fintype.card M.bim.ι ≤ dG) ∧
      (2 + 4 * F' ≤ i → i < 2 + 4 * F' + R' → Fintype.card M.bim.ι ≤ dR) ∧
      (2 + 4 * F' + R' ≤ i → i < 2 + 4 * F' + R' + N → Fintype.card M.bim.ι ≤ dZ) ∧
      (2 + 4 * F' + R' + N ≤ i → i < 2 + 4 * F' + R' + 2 * N → Fintype.card M.bim.ι ≤ dA) ∧
      (2 + 4 * F' + R' + 2 * N ≤ i → Fintype.card M.bim.ι ≤ dC) := by
  intro M F' R' N
  have hlo := length_objList gc inp
  -- the entries after the carriers
  have hafter : ∀ (h2 : 2 ≤ i), M = (natReal Od G₀).obj ((gOb Od e R D Gs gc inp (brObs Od UB))[i - 2]'(by
      have : (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length =
        2 + (gOb Od e R D Gs gc inp (brObs Od UB)).length := by simp [natOuter]; omega
      omega)) := by
    intro h2
    show (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))[i] = _
    simp only [natOuter]
    rw [List.getElem_append_right (by simp; omega), List.getElem_map]
    congr 2
  -- the named objects
  have hnamed : ∀ (h2 : 2 ≤ i) (hj : i - 2 < (objList gc inp).length),
      M = (natReal Od G₀).obj (widen (objV gc inp ((objList gc inp)[i - 2]))) := by
    intro h2 hj
    rw [hafter h2]
    congr 1
    simp only [gOb]
    rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
  refine ⟨fun h => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_, fun h2 => ?_⟩
  · -- the carriers
    show Fintype.card (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))[i].bim.ι ≤ dL
    simp only [natOuter]
    rw [List.getElem_append_left (by simp; omega)]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hL false
    · exact hL true
  · -- the grade wires and their duals
    have hj : i - 2 < (objList gc inp).length := by omega
    rw [hnamed (by omega) hj]
    have hmem : (objList gc inp)[i - 2] ∈ (letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb := by
      have e := getElem_append_mem_mid ([] : List (ObjName gc.Φ.n inp.ι))
        ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb)
        ((allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)) ++
          (Finset.univ : Finset inp.ι).toList.map ObjName.Z ++ (Finset.univ : Finset inp.ι).toList.map ObjName.A)
        (j := i - 2) (by simp) (by simp [length_letsOf]; omega) (by simpa [objList, List.append_assoc] using hj)
      have h' : objList gc inp = [] ++ ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb) ++
          ((allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)) ++
            (Finset.univ : Finset inp.ι).toList.map ObjName.Z ++ (Finset.univ : Finset inp.ι).toList.map ObjName.A) := by
        unfold objList
        simp [List.append_assoc]
      simp only [h'] at e ⊢
      exact e
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨a, -, ha⟩ := List.mem_map.1 h
      rw [← ha]
      exact (hS a).1
    · obtain ⟨a, -, ha⟩ := List.mem_map.1 h
      rw [← ha]
      exact (hS a).2
  · -- the wires of the relations
    have hj : i - 2 < (objList gc inp).length := by omega
    rw [hnamed (by omega) hj]
    have hmem : (objList gc inp)[i - 2] ∈
        (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)) := by
      have h' : objList gc inp = ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb) ++
          (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)) ++
            ((Finset.univ : Finset inp.ι).toList.map ObjName.Z ++ (Finset.univ : Finset inp.ι).toList.map ObjName.A) := by
        unfold objList
        simp [List.append_assoc]
      have e := getElem_append_mem_mid ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb)
        ((allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)))
        ((Finset.univ : Finset inp.ι).toList.map ObjName.Z ++ (Finset.univ : Finset inp.ι).toList.map ObjName.A)
        (j := i - 2) (by simp [length_letsOf]; omega) (by simp [length_letsOf]; omega) (by rw [← h']; exact hj)
      simp only [h'] at e ⊢
      exact e
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hmem
    rw [← hx]
    have hl := legal_of_B_mem Od e R D Gs gc inp (hx ▸ List.getElem_mem hj : ObjName.B (ruleOfCode gc x.2) ∈ objList gc inp)
    show Fintype.card ((natReal Od G₀).obj (widen (dite ((ruleOfCode gc x.2).Legal gc.Φ)
      (fun h => (gc.Rs.B (ruleOfCode gc x.2) h).X) (fun _ => 𝟙_ _)))).bim.ι ≤ _
    rw [dite_eq_left hl]
    exact hB _ hl
  · -- the objects of the carried wires
    have hj : i - 2 < (objList gc inp).length := by omega
    rw [hnamed (by omega) hj]
    have h' : objList gc inp = ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb ++
        (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2))) ++
          (Finset.univ : Finset inp.ι).toList.map ObjName.Z ++ (Finset.univ : Finset inp.ι).toList.map ObjName.A := by
      unfold objList
      rfl
    have e := getElem_append_mem_mid ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb ++
        (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)))
      ((Finset.univ : Finset inp.ι).toList.map ObjName.Z) ((Finset.univ : Finset inp.ι).toList.map ObjName.A)
      (j := i - 2) (by simp [length_letsOf]; omega) (by simp [length_letsOf]; omega) (by rw [← h']; exact hj)
    simp only [← h'] at e
    obtain ⟨y, -, hy⟩ := List.mem_map.1 e
    rw [← hy]
    exact hZ y
  · -- the wires of the carried wires
    have hj : i - 2 < (objList gc inp).length := by omega
    rw [hnamed (by omega) hj]
    have h' : objList gc inp = ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb ++
        (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)) ++
          (Finset.univ : Finset inp.ι).toList.map ObjName.Z) ++ (Finset.univ : Finset inp.ι).toList.map ObjName.A ++
            [] := by
      unfold objList
      simp
    have e := getElem_append_mem_mid ((letsOf gc.Φ.n).map ObjName.s ++ (letsOf gc.Φ.n).map ObjName.sb ++
        (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => ObjName.B (ruleOfCode gc x.2)) ++
          (Finset.univ : Finset inp.ι).toList.map ObjName.Z)
      ((Finset.univ : Finset inp.ι).toList.map ObjName.A) []
      (j := i - 2) (by simp [length_letsOf]; omega) (by simp [length_letsOf]; omega) (by rw [← h']; exact hj)
    simp only [← h'] at e
    obtain ⟨y, -, hy⟩ := List.mem_map.1 e
    rw [← hy]
    exact hA y
  · -- the connecting wires
    rw [hafter (by omega)]
    have hj : (objList gc inp).length ≤ i - 2 := by omega
    have hmem : (gOb Od e R D Gs gc inp (brObs Od UB))[i - 2]'(by
        have : (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length =
          2 + (gOb Od e R D Gs gc inp (brObs Od UB)).length := by simp [natOuter]; omega
        omega) ∈ brObs Od UB := by
      simp only [gOb]
      rw [List.getElem_append_right (by simpa using hj)]
      exact List.getElem_mem _
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      rw [← hj]
      exact (hC _).1
    · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      rw [← hj]
      exact (hC _).2

local notation "nT" => List.length (bimDims (tcSymReal Od G₀ e) R D z)

/-- **The outer entries of the grading part of a graded table of the natural category are in its layout**
(`OuterLayout`), within the bounds of the realized sizes of the six kinds of outer letters, when the factors and the
bridge indices of the table are those of the graded checks and of the bridges and the table has at least the input
letters of the graded inputs. -/
theorem outerLayout_gpartOf
    (T : GradTab (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
    (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC) (hfac : T.fac = FactorsC.fac gc.Φ)
    (hnI : T.nI = @Fintype.card UB.I UB.fin) (hnZ : Fintype.card inp.ι ≤ T.nZ) {dL dG dR dZ dA dC : ℕ}
    (hL : ∀ b, Fintype.card (Oc b).bim.ι ≤ dL)
    (hS : ∀ a, Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).g.s)).bim.ι ≤ dG ∧
      Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).g.sb)).bim.ι ≤ dG)
    (hB : ∀ r (h : r.Legal gc.Φ), Fintype.card ((natReal Od G₀).obj (widen (gc.Rs.B r h).X)).bim.ι ≤ dR)
    (hZ : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (inp.Z y))).bim.ι ≤ dZ)
    (hA : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (inp.A y).X)).bim.ι ≤ dA)
    (hC : ∀ i, Fintype.card ((natReal Od G₀).obj (natUnit Od (UB.Db i))).bim.ι ≤ dC ∧
      Fintype.card ((natReal Od G₀).obj (natUnit Od (UB.Db' i))).bim.ι ≤ dC) :
    OuterLayout dL dG dR dZ dA dC (T.gpartOf hz k N₀ ms) := by
  have hO : (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length =
      2 + (4 * gc.Φ.n + (allRules (FactorsC.fac gc.Φ)).length + 2 * Fintype.card inp.ι) +
        2 * @Fintype.card UB.I UB.fin := by
    simp only [natOuter, gOb, List.length_append, List.length_map, List.length_cons, List.length_nil,
      length_objList, length_brObs]
    omega
  have hF : (T.gpartOf hz k N₀ ms).fac.length = gc.Φ.n := by
    show T.fac.length = _
    rw [hfac, FactorsC.length_fac]
  have hRl : (allRules (T.gpartOf hz k N₀ ms).fac).length = (allRules (FactorsC.fac gc.Φ)).length := by
    show (allRules T.fac).length = _
    rw [hfac]
  have hlen : (T.gpartOf hz k N₀ ms).outer.length = (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length := by
    rw [GradTab.outer_gpartOf, outerEntries, List.length_map, List.length_range]
  have hent : ∀ i (hi : i < (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length),
      ((T.gpartOf hz k N₀ ms).outer.getD i (0, [], [])).1 =
        Fintype.card ((natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))[i]).bim.ι := by
    intro i hi
    rw [GradTab.outer_gpartOf, outerEntries, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem_range]
    show (extData (tcSymReal Od G₀ e) R D hz (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))).dimU
      (nT + 1 + i) = _
    rw [show nT + 1 + i = (nT + i) + 1 by omega]
    show (extDims (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))).getD
      (nT + i) 0 = _
    rw [extDims, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  refine ⟨Fintype.card inp.ι, ?_, ?_, fun i hi => ?_⟩
  · rw [GradTab.ans_gpartOf, List.length_map, List.length_range]
    exact hnZ
  · rw [hlen, hO, hF, hRl, GradTab.length_brg_gpartOf, hnI]
    omega
  · have hi' : i < (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length := hlen ▸ hi
    have H := card_natOuter_layout Od G₀ e R D Gs gc inp Oc UB hL hS hB hZ hA hC i hi'
    rw [hent i hi', hF, hRl]
    exact H

end Layout

end SymPlGH.Decision.Compile.Bal.OddCol
