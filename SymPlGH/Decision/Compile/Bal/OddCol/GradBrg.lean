module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradLet

/-!
# The bridges of a graded table at a completion

Section 44, completeness direction. At a completion whose appended slots after
`N₀` are those of a graded table, with the letter table of its grading part:

* the bridge entries of the grading part (`brgEntry`) pass the combinatorial check (`brgComb_gpart`): the chosen
  index of a component is an index whose chosen index is itself, and the codes are codes of the letter table;
* the isometries `a_i` are read by their slots (`rd_brgA`), so the projections `e_i = a_i a_i^†` are read by `brgE`;
* the identities of the bridges hold (`idOK_brgIds`): the map tests of the `a_i`, the supports of `D_i` and `D'_i`,
  the projections orthogonal and summing to one.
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

section Brg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- **The entry of the bridge number `i`** in the grading part: the index of the chosen index of its component, the
codes of `D_i` and `D'_i`, and the slot of `a_i`. -/
def brgEntry (k N₀ i : ℕ) : BrgC :=
  (0, if h : i < T.nI then (T.eI.symm (T.br.o (T.eI ⟨i, h⟩))).val else 0,
    (if h : i < T.nI then T.cD (T.eI ⟨i, h⟩) + 1 else 0, if h : i < T.nI then T.cD' (T.eI ⟨i, h⟩) + 1 else 0),
    T.idx k N₀ (.brgA i))

/-- The bridges of the grading part of a graded table are its bridge entries. -/
theorem brg_gpartOf (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).brg = (List.range T.nI).map (T.brgEntry k N₀) := rfl

/-- The grading part of the table has one bridge for each bridge index. -/
theorem length_brg_gpartOf (k N₀ : ℕ) (ms : List MemC) : (T.gpartOf hz k N₀ ms).brg.length = T.nI := by
  simp [brg_gpartOf]

/-- The `i`-th bridge of the grading part of the table is its bridge entry. -/
theorem brg_getD (k N₀ : ℕ) (ms : List MemC) {i : ℕ} (hi : i < T.nI) :
    (T.gpartOf hz k N₀ ms).brg.getD i default = T.brgEntry k N₀ i := by
  rw [brg_gpartOf, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- **The bridge entries pass the combinatorial check** when the codes of the bridges are codes of the table. -/
theorem brgComb_gpart (k N₀ : ℕ) (ms : List MemC) {n : ℕ} (hD : ∀ i, T.cD i + 1 ≤ n ∧ T.cD' i + 1 ≤ n) :
    brgComb n (T.gpartOf hz k N₀ ms).brg = true := by
  unfold brgComb
  rw [List.all_eq_true]
  intro b hb
  rw [brg_gpartOf] at hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have hi' : i < T.nI := List.mem_range.1 hi
  have hj := (T.eI.symm (T.br.o (T.eI ⟨i, hi'⟩))).isLt
  simp only [decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [brgEntry, hi', ↓reduceDIte, length_brg_gpartOf]; exact hj
  · simp only [brgEntry, hi', ↓reduceDIte]
    rw [T.brg_getD hz k N₀ ms hj]
    simp only [brgEntry, hj, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply, T.br.o_o]
  · simp only [brgEntry, hi', ↓reduceDIte]; exact (hD _).1
  · simp only [brgEntry, hi', ↓reduceDIte]; exact (hD _).2

/-- The slot of a bridge item is the slot of the corresponding bridge map. -/
theorem slotOf_brgA {i : ℕ} (hi : i < T.nI) :
    T.slotOf hz (.brgA i) = mapSlot (extData G R D hz O) (T.br.a (T.eI ⟨i, hi⟩)) := by
  simp [slotOf, hi]

/-- The source object of the bridge at `i` has the one-letter list of its code. -/
theorem ol_Db (i : T.br.I) : (extData G R D hz O).flatCat.ol (T.br.Db i) = [T.cD i + 1] := by
  rw [T.hD i]; rfl

/-- The target object of the bridge at `i` has the one-letter list of its code. -/
theorem ol_Db' (i : T.br.I) : (extData G R D hz O).flatCat.ol (T.br.Db' i) = [T.cD' i + 1] := by
  rw [T.hD' i]; rfl

variable (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
include hN

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

/-- **The isometry of a bridge is read by its slot.** -/
theorem rd_brgA {i : ℕ} (hi : i < T.nI) : Rd (brgA (T.brgEntry F.k N₀ i)) (T.br.a (T.eI ⟨i, hi⟩)) := by
  have h : Rd (LTab.tslot ((extData G R D hz O).flatCat.ol (𝟙_ (BalObj (extA G R D z O))))
      ((extData G R D hz O).flatCat.ol (T.br.Db (T.eI ⟨i, hi⟩) ⊗ T.br.Db' (T.eI ⟨i, hi⟩))) (T.idx F.k N₀ (.brgA i)))
      (T.br.a (T.eI ⟨i, hi⟩)) :=
    T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_brgA hi) _ (T.slotOf_brgA hz hi)
  rw [(extData G R D hz O).flatCat.ol_tensor, T.ol_Db hz, T.ol_Db' hz, ol_unit (O := O) hz] at h
  simpa [brgA, brgEntry, hi] using h

/-- **The projection of a bridge is read by `brgE`.** -/
theorem rd_brgE {i : ℕ} (hi : i < T.nI) :
    Rd (brgE (T.brgEntry F.k N₀ i))
      (T.br.a (T.eI ⟨i, hi⟩) ≫ (BalObj.monoidalDagger (extA G R D z O)).adjoint (T.br.a (T.eI ⟨i, hi⟩))) :=
  Reads.tcomp (T.rd_brgA hz sc s₀ A₀ hN ex hi) (Reads.tadj (T.rd_brgA hz sc s₀ A₀ hN ex hi))

variable {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot}

/-- **The identities of the bridges hold** (Section 44): the map tests of the isometries `a_i`, the supports of `D_i`
and `D'_i`, the projections `e_i` orthogonal and summing to one. -/
theorem idOK_brgIds (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
    (hD : ∀ i, T.cD i + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cD' i + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (hnI : 0 < T.nI) :
    ∀ e ∈ brgIds (ltabOf (SS) (T.gpartOf hz F.k N₀ ms)) (T.gpartOf hz F.k N₀ ms).brg, (SS).IdOK (AA) e := by
  have hB := T.balFacts_gpart hz sc hN ex ms hF hk
  have hns : (SS).nsym ≤ (SS).dims.length := by
    show s₀.nsym ≤ s₀.dims.length
    rw [hF.nsym, hF.dims]
    exact length_bimDims_ge G R D z
  have hV := T.modelTab_gpart hz sc hN ex ms hF hk
  have hT := hB.tab_facts hns
  have gu := GoodOb.unit (N := nO (SS) (T.gpartOf hz F.k N₀ ms)) hV.unit
  have gD : ∀ x, GoodOb (extData G R D hz O).flatCat (nO (SS) (T.gpartOf hz F.k N₀ ms)) (T.br.Db x) :=
    fun x => GoodOb.of_ol (T.ol_Db hz x) (by simp) (by simpa using (hD x).1)
  have gD' : ∀ x, GoodOb (extData G R D hz O).flatCat (nO (SS) (T.gpartOf hz F.k N₀ ms)) (T.br.Db' x) :=
    fun x => GoodOb.of_ol (T.ol_Db' hz x) (by simp) (by simpa using (hD x).2)
  intro e he
  simp only [brgIds, List.mem_append, List.mem_flatMap, List.mem_singleton] at he
  rcases he with (⟨b, hb, he⟩ | ⟨i, hi, j, hj, he⟩) | rfl
  · rw [brg_gpartOf] at hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    have hi' : i < T.nI := List.mem_range.1 hi
    have hrd := T.rd_brgA hz sc s₀ A₀ hN ex hi'
    have hcD : (T.brgEntry F.k N₀ i).2.2.1.1 = T.cD (T.eI ⟨i, hi'⟩) + 1 := by simp [brgEntry, hi']
    have hcD' : (T.brgEntry F.k N₀ i).2.2.1.2 = T.cD' (T.eI ⟨i, hi'⟩) + 1 := by simp [brgEntry, hi']
    rcases he with he | he
    · -- the map test of `a_i`
      have e2 : (hB.outerModel hns).r.ol (T.br.Db (T.eI ⟨i, hi'⟩) ⊗ T.br.Db' (T.eI ⟨i, hi'⟩)) =
          [(T.brgEntry F.k N₀ i).2.2.1.1, (T.brgEntry F.k N₀ i).2.2.1.2] := by
        show (extData G R D hz O).flatCat.ol (T.br.Db _ ⊗ T.br.Db' _) = _
        rw [(extData G R D hz O).flatCat.ol_tensor, T.ol_Db hz, T.ol_Db' hz, hcD, hcD']
        rfl
      exact idOK_rdIds (hB.outerModel hns) hV hT gu ((gD _).tensor (gD' _)) rfl e2 hrd e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hE := T.rd_brgE hz sc s₀ A₀ hN ex hi'
      rcases he with rfl | rfl
      · -- the support of `D_i`
        have hl : (extData G R D hz O).flatCat.ol (T.br.Db (T.eI ⟨i, hi'⟩)) = [(T.brgEntry F.k N₀ i).2.2.1.1] := by
          rw [T.ol_Db hz, hcD]
        have h := Reads.tcomp (Reads.tcomp (Reads.tlam_i' hV (gD _) hl) (Reads.twr' hV hE gu (gD _) hl))
          (Reads.tlam' hV (gD _) hl)
        refine idOK_teq h (Reads.tid' hV (gD _) hl) ?_
        simp only [Category.assoc]
        exact T.br.Db_left _
      · -- the support of `D'_i`
        have hl : (extData G R D hz O).flatCat.ol (T.br.Db' (T.eI ⟨i, hi'⟩)) = [(T.brgEntry F.k N₀ i).2.2.1.2] := by
          rw [T.ol_Db' hz, hcD']
        have h := Reads.tcomp (Reads.tcomp (Reads.trho_i' hV (gD' _) hl) (Reads.twl' hV (gD' _) hl hE gu))
          (Reads.trho' hV (gD' _) hl)
        refine idOK_teq h (Reads.tid' hV (gD' _) hl) ?_
        simp only [Category.assoc]
        exact T.br.Db'_right _
  · -- the projections are orthogonal
    rw [length_brg_gpartOf] at hi hj
    have hi' : i < T.nI := List.mem_range.1 hi
    have hj' : j < T.nI := List.mem_range.1 hj
    split_ifs at he with hij
    · simp at he
    · simp only [List.mem_singleton] at he
      subst he
      rw [T.brg_getD hz F.k N₀ ms hi', T.brg_getD hz F.k N₀ ms hj']
      have h := Reads.tcomp (T.rd_brgE hz sc s₀ A₀ hN ex hi') (T.rd_brgE hz sc s₀ A₀ hN ex hj')
      have hne : T.eI ⟨i, hi'⟩ ≠ T.eI ⟨j, hj'⟩ := fun h' => hij (by simpa using T.eI.injective h')
      rw [T.br.e_orth _ _ hne] at h
      exact idOK_zeroId h
  · -- the projections sum to one
    let _inst : Fintype T.br.I := T.br.fin
    have hsum := Reads.sum_tr (r := (extData G R D hz O).flatCat) (mat := (SS).mat (AA)) (rows := (SS).rows)
      (cols := (SS).cols) (X := 𝟙_ (BalObj (extA G R D z O))) (Y := 𝟙_ (BalObj (extA G R D z O)))
      (t := fun i => brgE (T.brgEntry F.k N₀ i))
      (φ := fun i => if h : i < T.nI then T.br.a (T.eI ⟨i, h⟩) ≫
        (BalObj.monoidalDagger (extA G R D z O)).adjoint (T.br.a (T.eI ⟨i, h⟩)) else 0) hnI
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact T.rd_brgE hz sc s₀ A₀ hN ex hi)
      (ol_unit (O := O) hz) (ol_unit (O := O) hz)
    have e1 : (∑ i ∈ Finset.range T.nI, (if h : i < T.nI then T.br.a (T.eI ⟨i, h⟩) ≫
        (BalObj.monoidalDagger (extA G R D z O)).adjoint (T.br.a (T.eI ⟨i, h⟩)) else 0)) =
        𝟙 (𝟙_ (BalObj (extA G R D z O))) := by
      rw [Finset.sum_range (fun i => if h : i < T.nI then T.br.a (T.eI ⟨i, h⟩) ≫
        (BalObj.monoidalDagger (extA G R D z O)).adjoint (T.br.a (T.eI ⟨i, h⟩)) else 0)]
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
      rw [Equiv.sum_comp T.eI (fun x => T.br.a x ≫ (BalObj.monoidalDagger (extA G R D z O)).adjoint (T.br.a x))]
      exact T.br.e_sum
    rw [e1] at hsum
    have e2 : (T.gpartOf hz F.k N₀ ms).brg.map (fun b => (brgE b).2.2) =
        (List.range T.nI).map fun i => (brgE (T.brgEntry F.k N₀ i)).2.2 := by
      rw [brg_gpartOf, List.map_map]; rfl
    rw [e2]
    exact idOK_teq hsum (Reads.tid' hV gu (ol_unit (O := O) hz)) rfl

end GradTab

end Brg

end SymPlGH.Decision.Compile.Bal.OddCol
