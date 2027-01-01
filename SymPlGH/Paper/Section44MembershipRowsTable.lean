module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradMems2
public import SymPlGH.Decision.Compile.Bal.OddCol.DecTests
public import SymPlGH.Paper.PlainLengths.MemLeaves2
public import SymPlGH.Paper.Section44MembershipRows
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeGP

/-!
# The plain wires of the memberships of a graded table (Table 44.lengths; Table 45.bounds, row 24b)

At a completion whose appended slots are those of a graded table `T`, every membership that the
grading part asks for reads a membership map of the table (`rd_reqMems`, `rd_ansMems`). The maps are
sorted here by the place where the checker forms the membership:

* `memListFix`: the membership maps without further tensors, all those of `memList` except the wraps
  of the listed generators (`letMapsGen`); `memListFix_leaves` bounds their leaves by
  `memD0P Mw Mr nr S 0`, independently of the generators, and `letMapsGen_leaves` bounds the wraps of the
  generators by `Mw mg`;
* `rd_fixMems`, `rd_genMems`: a membership of `fixMems` reads a map of `memListFix`, one of `genMems`
  a map of `letMapsGen`;
* `memRows_of_reads`: the bounds of `MemRows` from these readings, the letter lists of a membership
  having as many letters as the words of the map it reads have leaves.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Loops.Cut
open PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}


namespace GradTab

variable (T : GradTab G R D z O Gs)

local notation "GL" => gl (extR G R D z O) (extD G R D z O)

/-- **The membership maps of a grading letter without the generators**: the blocks of its outside actions
at the unit and at the letters, and of its second cup. -/
def letMapsFixAt (a : GLetter T.gc.Φ.n) : List (MemMap G R D z O) :=
  memMaps (A := (T.gc.ltr a).W.unit.obj.tensor (T.gc.ltr a).W.unit.obj) (B := (T.gc.ltr a).W.unit.obj)
      (fun p => Real.sqrt ((T.gc.ltr a).W.unit.w p.1) * Real.sqrt ((T.gc.ltr a).W.unit.w p.2))
      (fun u => Real.sqrt ((T.gc.ltr a).W.unit.w u)) ((T.gc.ltr a).g.rho (𝟙_ _)) ++
    memMaps (A := (T.gc.ltr a).W.unit.obj.tensor (T.gc.ltr a).W.unit.obj) (B := (T.gc.ltr a).W.unit.obj)
      (fun p => Real.sqrt ((T.gc.ltr a).W.unit.w p.1) * Real.sqrt ((T.gc.ltr a).W.unit.w p.2))
      (fun u => Real.sqrt ((T.gc.ltr a).W.unit.w u)) ((T.gc.ltr a).g.ell (𝟙_ _)) ++
    (Finset.univ : Finset (Bool ⊕ κ)).toList.flatMap (fun x =>
      memMaps (A := ((T.gc.ltr a).W.letter x).obj.tensor (T.gc.ltr a).W.unit.obj)
        (B := ((T.gc.ltr a).W.letter x).obj)
        (fun p => Real.sqrt (((T.gc.ltr a).W.letter x).w p.1) * Real.sqrt ((T.gc.ltr a).W.unit.w p.2))
        (fun u => Real.sqrt (((T.gc.ltr a).W.letter x).w u)) ((T.gc.ltr a).g.rho (GL x)) ++
      memMaps (A := (T.gc.ltr a).W.unit.obj.tensor ((T.gc.ltr a).W.letter x).obj)
        (B := ((T.gc.ltr a).W.letter x).obj)
        (fun p => Real.sqrt ((T.gc.ltr a).W.unit.w p.1) * Real.sqrt (((T.gc.ltr a).W.letter x).w p.2))
        (fun u => Real.sqrt (((T.gc.ltr a).W.letter x).w u)) ((T.gc.ltr a).g.ell (GL x))) ++
    memMaps (A := PObj.ofWord _ .empty) (B := (T.gc.ltr a).W.unit.obj) (fun _ => 1)
      (fun u => Real.sqrt ((T.gc.ltr a).W.unit.w u))
      ((T.gc.ltr a).cupR ≫ (T.gc.ltr a).g.s ◁ (λ_ (T.gc.ltr a).g.sb).inv)

/-- **The membership maps of a grading letter at the generators**: the blocks of the wraps of the listed
generators between the presented wraps of the right-nested words. -/
def letMapsGenAt (a : GLetter T.gc.Φ.n) : List (MemMap G R D z O) :=
    (extGens G R D z O Gs).flatMap (fun g =>
      memMaps (A := ((T.gc.ltr a).W.wp (T.gc.ltr a).hW (rnest (leaves g.1))).1.obj)
        (B := ((T.gc.ltr a).W.wp (T.gc.ltr a).hW (rnest (leaves g.2.1))).1.obj)
        (GradAll.wpS (T.gc.ltr a).W (T.gc.ltr a).hW (leaves g.1))
        (GradAll.wpS (T.gc.ltr a).W (T.gc.ltr a).hW (leaves g.2.1))
        ((T.gc.ltr a).g.Fm (toNest GL g.1).inv ≫ (T.gc.ltr a).g.Fm g.2.2 ≫
          (T.gc.ltr a).g.Fm (toNest GL g.2.1).hom))

/-- The membership maps of all grading letters without the generators. -/
def letMapsFix : List (MemMap G R D z O) := T.lets.flatMap T.letMapsFixAt

/-- The membership maps of all grading letters at the generators. -/
def letMapsGen : List (MemMap G R D z O) := T.lets.flatMap T.letMapsGenAt

/-- **The membership maps of the graded table without further tensors**: all of `memList` except the
wraps of the generators. -/
def memListFix : List (MemMap G R D z O) :=
  T.wrapBlocks ++ T.ruleBlocks ++ T.ansBlocks ++ T.letMapsFix ++ T.nMaps ++ T.ovlMaps ++ T.ansMaps

theorem mem_memList_cases {μ : MemMap G R D z O} (h : μ ∈ T.memList) : μ ∈ T.memListFix ∨ μ ∈ T.letMapsGen := by
  simp only [memList, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (by simp only [memListFix, List.mem_append]; tauto)
  · exact Or.inl (by simp only [memListFix, List.mem_append]; tauto)
  · exact Or.inl (by simp only [memListFix, List.mem_append]; tauto)
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    have h' : μ ∈ T.letMapsFixAt a ∨ μ ∈ T.letMapsGenAt a := by
      simp only [letMapsAt, letMapsFixAt, letMapsGenAt, List.mem_append] at h ⊢
      tauto
    rcases h' with h' | h'
    · refine Or.inl ?_
      simp only [memListFix, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨a, ha, h'⟩))))
    · exact Or.inr (List.mem_flatMap.2 ⟨a, ha, h'⟩)
  · exact Or.inl (by simp only [memListFix, List.mem_append]; tauto)
  · exact Or.inl (by simp only [memListFix, List.mem_append]; tauto)
  · exact Or.inl (by simp only [memListFix, List.mem_append]; tauto)

/-- **The plain wires of the memberships of a completion by the leaves of the membership maps**: at the shape `s`
with the grading part of the table and the layout `lay`, the bounds of `MemRows` hold whenever the membership maps
without further tensors and those of the answer tests of the decoding have at most `fixB` leaves in their two words,
and the wraps of the generators at most `genB`. -/
def MemQ (hz : 𝟙 z = 0) (hci : T.CutIns) (gens : List (OrigGen G R D z O)) (k N₀ : ℕ) (ms : List MemC) (s : Shape)
    (lay : Cols.ColsLayout) : Prop :=
  ∀ fixB genB : ℕ, (∀ μ ∈ T.memListFix, wleaves μ.1 + wleaves μ.2.1 ≤ fixB) →
    (∀ μ ∈ T.letMapsGen, wleaves μ.1 + wleaves μ.2.1 ≤ genB) →
    (∀ μ ∈ T.decMaps hci gens, wleaves μ.1 + wleaves μ.2.1 ≤ fixB) →
    SymPlGH.Paper.PrintedRows.MemRows fixB genB s (T.gpartOf hz k N₀ ms) lay

end GradTab

end Table


/-! ### The leaves of the membership maps -/

section Leaves

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) {Mw Mr nr S : ℕ} (hM : 1 ≤ Mw)
  (hU : ∀ a, LeavesLe Mw (T.gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((T.gc.ltr a).W.letter l).obj)
  (hB : ∀ r h, LeavesLe Mr (T.gc.Rs.B r h))
  (hA : ∀ i, (LeavesLe Mr (T.inp.A i) ∧ (T.inp.v i).length ≤ S) ∨ (LeavesLe 1 (T.inp.A i) ∧ (T.inp.v i).length = 0))
  (hnr : ∀ r : Rule T.gc.Φ.n, r.Legal T.gc.Φ → (r.lhs T.gc.Φ).length ≤ nr)

include hM hU hL hB hA hnr in
/-- **The membership maps without further tensors are maps between words of bounded leaves**, independently of
the generators: at most `memD0P Mw Mr nr S 0` leaves in all (Table 44.lengths, third to fifth rows). -/

theorem memListFix_leaves : ∀ μ ∈ T.memListFix, wleaves μ.1 + wleaves μ.2.1 ≤ memD0P Mw Mr nr S 0 := by
  have b1 : 3 * Mw + 1 ≤ memD0P Mw Mr nr S 0 := le_max_left _ _
  have b3 : 2 * Mr + 2 * Mw ^ nr ≤ memD0P Mw Mr nr S 0 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b4 : 2 * (1 + redB (2 * nr) * (Mw ^ (2 * nr) * Mr)) + Mw ^ (2 * nr) ≤ memD0P Mw Mr nr S 0 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b5 : 2 * Mr + Mw ^ S ≤ memD0P Mw Mr nr S 0 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have p0 : 1 ≤ Mw ^ nr := Nat.one_le_pow _ _ hM
  have hE : LeavesLe 1 (PObj.ofWord (genWordCat (BalObj.monoidalDagger (extA G R D z O))
      (listedGens (extGens G R D z O Gs))) .empty) := leavesLe_ofWord_empty le_rfl
  intro μ hμ
  simp only [memListFix, List.mem_append] at hμ
  rcases hμ with (((((h | h) | h) | h) | h) | h) | h
  · simp only [wrapBlocks, List.mem_flatMap] at h
    obtain ⟨a, -, c, -, h⟩ := h
    have hP : LeavesLe Mw (T.wrapObj a c) := by
      unfold wrapObj
      split
      exacts [hU a, hL a _]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [ruleBlocks, List.mem_flatMap] at h
    obtain ⟨x, -, h⟩ := h
    have hP : LeavesLe (max Mr 1) (T.ruleB x) := by
      unfold ruleB
      split
      exacts [(hB _ _).mono (le_max_left _ _), hE.mono (le_max_right _ _)]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [ansBlocks, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    have hP : LeavesLe (max Mr 1) (T.ansA zi) := by
      unfold ansA
      split
      · rcases hA _ with hA' | hA'
        exacts [hA'.1.mono (le_max_left _ _), hA'.1.mono (le_max_right _ _)]
      · exact hE.mono (le_max_right _ _)
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [letMapsFix, letMapsFixAt, List.mem_flatMap, List.mem_append] at h
    obtain ⟨a, -, ((h | h) | ⟨x, -, h | h⟩) | h⟩ := h
    · have := memMapsG_leaves (leavesLe_tensor (hU a) (hU a)) (hU a) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_tensor (hU a) (hU a)) (hU a) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_tensor (hL a x) (hU a)) (hL a x) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_tensor (hU a) (hL a x)) (hL a x) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_ofWord (T := genWordCat (BalObj.monoidalDagger (extA G R D z O))
        (listedGens (extGens G R D z O Gs))) .empty) (hU a) _ _ _ μ h
      have h1 : wleaves (Word.empty : Word (Bool ⊕ κ)) = 1 := rfl
      omega
  · simp only [nMaps, List.mem_flatMap] at h
    obtain ⟨y, -, h⟩ := h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨c, -, h⟩ := h
      rename_i hy
      have hcw : wleaves (codeWord G R D z c) = 1 := wleaves_leafO _
      have hA' := leavesLe_tensor (leavesLe_flatW T.gc.ltr hU hL ((T.rule hy).lhs T.gc.Φ)
        (leavesLe_ofWord (T := genWordCat (BalObj.monoidalDagger (extA G R D z O))
          (listedGens (extGens G R D z O Gs))) (codeWord G R D z c))) (hB (T.rule hy) (T.rule_legal hy))
      have hB' := leavesLe_tensor (hB (T.rule hy) (T.rule_legal hy)) (leavesLe_flatW T.gc.ltr hU hL (T.rule hy).rhs
        (leavesLe_ofWord (T := genWordCat (BalObj.monoidalDagger (extA G R D z O))
          (listedGens (extGens G R D z O Gs))) (codeWord G R D z c)))
      have := memMapsG_leaves hA' hB' _ _ _ μ h
      have hl := hnr (T.rule hy) (T.rule_legal hy)
      have hr := (length_rhs_le (T.rule hy)).trans hl
      have p1 : Mw ^ ((T.rule hy).lhs T.gc.Φ).length ≤ Mw ^ nr := Nat.pow_le_pow_right hM hl
      have p2 : Mw ^ (T.rule hy).rhs.length ≤ Mw ^ nr := Nat.pow_le_pow_right hM hr
      rw [hcw] at this
      omega
    · exact absurd h List.not_mem_nil
  · simp only [ovlMaps, List.mem_flatMap] at h
    obtain ⟨o, ho, h⟩ := h
    split at h
    · rename_i hdd
      have hfit := Classical.choose_spec hdd
      have hw : (Classical.choose hdd).w.length ≤ 2 * nr := by
        have h1 := length_fst_le_of_mem_overlaps hnr ho
        rw [hfit.1, List.length_map] at h1
        exact h1
      set dd := Classical.choose hdd
      have hA' := leavesLe_flatPath₂ T.gc.ltr T.gc.Rs hM hU hL hB (SPath.step dd.s₂ dd.J)
      have hB' := leavesLe_tensor (leavesLe_flatPath₂ T.gc.ltr T.gc.Rs hM hU hL hB (SPath.step dd.s₁ dd.H))
        (leavesLe_flatPv T.gc.ltr hU hL dd.H.last)
      have := memMapsG_leaves hA' hB' _ _ _ μ h
      have s1 := (pathSteps_le (SPath.step dd.s₂ dd.J)).trans (redB_mono hw)
      have s2 := (pathSteps_le (SPath.step dd.s₁ dd.H)).trans (redB_mono hw)
      have hlast : dd.H.last.length ≤ 2 * nr := ((length_last_le dd.H).trans (length_out_le dd.s₁)).trans hw
      have p1 : Mw ^ dd.w.length * Mr ≤ Mw ^ (2 * nr) * Mr :=
        Nat.mul_le_mul_right Mr (Nat.pow_le_pow_right hM hw)
      have p2 : Mw ^ dd.H.last.length ≤ Mw ^ (2 * nr) := Nat.pow_le_pow_right hM hlast
      have q1 := Nat.mul_le_mul s1 p1
      have q2 := Nat.mul_le_mul s2 p1
      omega
    · exact absurd h List.not_mem_nil
  · simp only [ansMaps, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    split at h
    · rename_i hzi
      rcases hA (T.eZ ⟨zi, hzi⟩) with ⟨hA', hv'⟩ | ⟨hA', hv'⟩
      · have hB' := leavesLe_tensor hA' (leavesLe_flatPv T.gc.ltr hU hL (T.inp.v (T.eZ ⟨zi, hzi⟩)))
        have := memMapsG_leaves hA' hB' _ _ _ μ h
        have p : Mw ^ (T.inp.v (T.eZ ⟨zi, hzi⟩)).length ≤ Mw ^ S := Nat.pow_le_pow_right hM hv'
        omega
      · have hB' := leavesLe_tensor hA' (leavesLe_flatPv T.gc.ltr hU hL (T.inp.v (T.eZ ⟨zi, hzi⟩)))
        have := memMapsG_leaves hA' hB' _ _ _ μ h
        rw [hv', pow_zero] at this
        omega
    · exact absurd h List.not_mem_nil


include hU hL in
/-- **The wraps of the generators are maps between words of at most `Mw mg` leaves** when the listed generators
have at most `mg` leaves in their two words (Table 44.lengths, second row). -/
theorem letMapsGen_leaves {mg : ℕ} (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) :
    ∀ μ ∈ T.letMapsGen, wleaves μ.1 + wleaves μ.2.1 ≤ Mw * mg := by
  intro μ h
  simp only [letMapsGen, letMapsGenAt, List.mem_flatMap] at h
  obtain ⟨a, -, g, hg, h⟩ := h
  have h1 := leavesLe_wp (T.gc.ltr a).W (T.gc.ltr a).hW (hU a) (hL a) (rnest (leaves g.1))
  have h2 := leavesLe_wp (T.gc.ltr a).W (T.gc.ltr a).hW (hU a) (hL a) (rnest (leaves g.2.1))
  rw [show rnest (leaves g.1) = nest g.1 from rfl, wleaves_nest] at h1
  rw [show rnest (leaves g.2.1) = nest g.2.1 from rfl, wleaves_nest] at h2
  have := memMapsG_leaves h1 h2 _ _ _ μ h
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  have hm := hGs g₀ hg₀
  have hmul := Nat.mul_le_mul_left Mw hm
  simp only [Nat.mul_add] at hmul
  exact this.trans hmul

end GradTab

end Leaves


/-! ### The memberships of the grading part read the membership maps by their place -/

section Read

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))
local notation "GL" => gl (extR G R D z O) (extD G R D z O)

include hN in
/-- **The memberships of a grading letter other than the conjugates of the generators read its membership maps
without the generators.** -/
theorem rd_letMemsFix (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) {li : ℕ}
    (hli : li < T.lets.length) :
    ∀ m ∈ letMems (ltabOf (SS) (GP)) ((GP).lets.getD li default) (GP).wraps li (objCodes (SS)) [],
      ∃ μ ∈ T.letMapsFixAt T.lets[li], Rd m μ.2.2 := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have hV := H.tab
  have hu := GoodOb.unit (N := nO (SS) (GP)) hV.unit
  have hlo := T.letOf_gpart hz F.k N₀ ms T.lets[li]
  have hidx : letIdx (GP).lets (FactorsC.cl T.gc.Φ T.lets[li]) = li := by
    rw [T.letIdx_gpart hz F.k N₀ ms]; exact T.lets_nodup.idxOf_getElem li hli
  have hs := H.s T.lets[li]
  have hsb := H.sb T.lets[li]
  have hcode := H.code T.lets[li]
  have hcup := H.cup T.lets[li]
  have hcup_r := H.cupR T.lets[li]
  have hU := HA.unit T.lets[li]
  have hL := HA.letter T.lets[li]
  have hWp := fun l hl => GradAll.LetAll.allRd_wpj H HA T.lets[li] l hl
  rw [hlo] at hs hsb hcode hcup hcup_r hU hL hWp
  rw [hidx] at hU hL hWp
  have gs := H.good_s T.lets[li]
  have gsb := H.good_sb T.lets[li]
  have gw : ∀ W : Word (Bool ⊕ κ), GoodOb (extData G R D hz O).flatCat (nO (SS) (GP)) (real GL W) :=
    fun W => H.word.good_real hV.unit W
  have hdims : (SS).dims.length = (bimDims G R D z).length := by
    show s₀.dims.length = _; rw [hF.dims]
  rw [T.lets_getD hz F.k N₀ ms hli]
  intro m hm
  simp only [letMems, List.mem_append, List.mem_flatMap, List.flatMap_nil, List.not_mem_nil, or_false] at hm
  rcases hm with ((hm | hm) | ⟨c, hc, hm⟩) | hm
  · have hf := rd_rhoT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup hu
    rw [ol_unit_zero hV] at hf
    obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hU hU (fun _ => gw _) (fun _ => gw _)) hU hf m hm
    exact ⟨μ, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hμ)), h⟩
  · have hf := rd_ellT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup hu
    rw [ol_unit_zero hV] at hf
    obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hU hU (fun _ => gw _) (fun _ => gw _)) hU hf m hm
    exact ⟨μ, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hμ)), h⟩
  · have ht : (objCodes (SS)).tail = (List.range (SS).dims.length).map Nat.succ := by
      simp [objCodes, List.range_succ_eq_map]
    rw [ht] at hc
    obtain ⟨j, hj, hjc⟩ := List.mem_map.1 hc
    rw [List.mem_range] at hj
    obtain ⟨x, -, hxc⟩ := exists_objLetter G R D z (c := c) (by omega) (by omega)
    subst hxc
    have hlx : (extData G R D hz O).flatCat.ol (real GL (.letter x)) = [lcode (bimE G R D z) x + 1] :=
      ol_extGl_letter (O := O) hz x
    have gx := gw (.letter x)
    rcases hm with hm | hm
    · have hf := rd_rhoT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup gx
      rw [hlx] at hf
      obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV (hL x) hU (fun _ => gw _) (fun _ => gw _))
        (hL x) hf m hm
      refine ⟨μ, List.mem_append_left _ (List.mem_append_right _ ?_), h⟩
      exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 (Finset.mem_univ x), List.mem_append_left _ hμ⟩
    · have hf := rd_ellT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup gx
      rw [hlx] at hf
      obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hU (hL x) (fun _ => gw _) (fun _ => gw _))
        (hL x) hf m hm
      refine ⟨μ, List.mem_append_left _ (List.mem_append_right _ ?_), h⟩
      exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 (Finset.mem_univ x), List.mem_append_right _ hμ⟩
  · have hf := Reads.tcomp hcup_r (Reads.twl' hV gs hs (Reads.tlam_i' hV gsb hsb) (hu.tensor gsb))
    obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz
      (GradAll.AllRd.unit (G := listedGens (extGens G R D z O Gs)) hV) hU hf m hm
    exact ⟨μ, List.mem_append_right _ hμ, h⟩

include hN in
/-- **The conjugates of the generators by a grading letter read the wraps of the listed generators.** -/
theorem rd_letMemsGen (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) {li : ℕ}
    (hli : li < T.lets.length) :
    ∀ m ∈ (SS).catGens.flatMap (fun e => memsOf (wpj (ltabOf (SS) (GP)) ((GP).lets.getD li default) (GP).wraps li e.1)
        (wpj (ltabOf (SS) (GP)) ((GP).lets.getD li default) (GP).wraps li e.2.1)
        (fmT (ltabOf (SS) (GP)) ((GP).lets.getD li default) (LTab.tslot e.1 e.2.1 e.2.2))),
      ∃ μ ∈ T.letMapsGenAt T.lets[li], Rd m μ.2.2 := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have hV := H.tab
  have hu := GoodOb.unit (N := nO (SS) (GP)) hV.unit
  have hlo := T.letOf_gpart hz F.k N₀ ms T.lets[li]
  have hidx : letIdx (GP).lets (FactorsC.cl T.gc.Φ T.lets[li]) = li := by
    rw [T.letIdx_gpart hz F.k N₀ ms]; exact T.lets_nodup.idxOf_getElem li hli
  have hs := H.s T.lets[li]
  have hsb := H.sb T.lets[li]
  have hcode := H.code T.lets[li]
  have hcup := H.cup T.lets[li]
  have hcup_r := H.cupR T.lets[li]
  have hU := HA.unit T.lets[li]
  have hL := HA.letter T.lets[li]
  have hWp := fun l hl => GradAll.LetAll.allRd_wpj H HA T.lets[li] l hl
  rw [hlo] at hs hsb hcode hcup hcup_r hU hL hWp
  rw [hidx] at hU hL hWp
  have gs := H.good_s T.lets[li]
  have gsb := H.good_sb T.lets[li]
  have gw : ∀ W : Word (Bool ⊕ κ), GoodOb (extData G R D hz O).flatCat (nO (SS) (GP)) (real GL W) :=
    fun W => H.word.good_real hV.unit W
  have hdims : (SS).dims.length = (bimDims G R D z).length := by
    show s₀.dims.length = _; rw [hF.dims]
  rw [T.lets_getD hz F.k N₀ ms hli]
  intro m hm
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hlen : (SS).catGens.length = (extGens G R D z O Gs).length := by
    rw [length_extGens]
    show s₀.catGens.length = Gs.length
    simpa using congrArg List.length hF.cat
  have hi' : i < (extGens G R D z O Gs).length := by rw [← hlen]; exact hi
  have hiG : i < Gs.length := by rwa [length_extGens] at hi'
  obtain ⟨-, hrd⟩ := genRead_ext O hz hF (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex i hi'
  rw [wfId_map, List.getD_eq_getElem _ _ hi] at hrd
  have e : (extGens G R D z O Gs)[i] =
      ⟨Gs[i].1, Gs[i].2.1, extCast G R D z O ((extΦ G R D z O).map Gs[i].2.2)⟩ := List.getElem_map _
  have hcodes : (SS).catGens[i].1 = (leaves (extGens G R D z O Gs)[i].1).map
        (optCode fun x => lcode (bimE G R D z) x + 1) ∧
      (SS).catGens[i].2.1 = (leaves (extGens G R D z O Gs)[i].2.1).map
        (optCode fun x => lcode (bimE G R D z) x + 1) := by
    have h1 := congrArg (fun l => l[i]?) hF.cat
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < s₀.catGens.length from hi),
      List.getElem?_eq_getElem hiG, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    rw [e]
    exact ⟨h1.1, h1.2⟩
  rw [hcodes.1, hcodes.2] at hm hrd
  have hX := hWp _ (leaves_ne (extGens G R D z O Gs)[i].1)
  have hY := hWp _ (leaves_ne (extGens G R D z O Gs)[i].2.1)
  have hFf := rd_fmT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hrd (gw _)
  have trF : ∀ {P Q : BalObj (extA G R D z O)} {t : P ⟶ Q}, (extData G R D hz O).flatCat.Triv t →
      (extData G R D hz O).flatCat.Triv ((T.gc.ltr T.lets[li]).g.Fm t) := fun h =>
    triv_whiskerLeft _ (triv_whiskerRight h _)
  have hφ := Reads.triv_comp (Reads.comp_triv hFf (trF (GradRd.triv_toNest _ GL _)))
    (trF (FlatCat.triv_inv (toNest GL _) (GradRd.triv_toNest _ GL _)))
  obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz hX hY hφ m hm
  exact ⟨μ, List.mem_flatMap.2 ⟨_, List.getElem_mem hi', hμ⟩, h⟩

theorem memListFix_of_wrap {μ : MemMap G R D z O} (h : μ ∈ T.wrapBlocks) : μ ∈ T.memListFix :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)))))

theorem memListFix_of_rule {μ : MemMap G R D z O} (h : μ ∈ T.ruleBlocks) : μ ∈ T.memListFix :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h)))))

theorem memListFix_of_ans {μ : MemMap G R D z O} (h : μ ∈ T.ansBlocks) : μ ∈ T.memListFix :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h))))

theorem memListFix_of_let {μ : MemMap G R D z O} (h : μ ∈ T.letMapsFix) : μ ∈ T.memListFix :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem memListFix_of_n {μ : MemMap G R D z O} (h : μ ∈ T.nMaps) : μ ∈ T.memListFix :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem memListFix_of_ovl {μ : MemMap G R D z O} (h : μ ∈ T.ovlMaps) : μ ∈ T.memListFix :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem memListFix_of_ansMaps {μ : MemMap G R D z O} (h : μ ∈ T.ansMaps) : μ ∈ T.memListFix :=
  List.mem_append_right _ h

include hN in
/-- **Every membership of the grading part without further tensors reads a membership map without further
tensors** (the memberships of the grading letters other than the conjugates of the generators, the blocks of the
presentations, the checks of the rules, the overlaps and the input letters). -/
theorem rd_fixMems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ m ∈ SymPlGH.Paper.PrintedRows.fixMems (SS) (GP), ∃ μ ∈ T.memListFix, Rd m μ.2.2 := by
  intro m hm
  simp only [SymPlGH.Paper.PrintedRows.fixMems, List.mem_append, List.mem_flatMap, List.mem_range] at hm
  rcases hm with ((((⟨li, hli, hm | ⟨w, hw, hm⟩⟩ | ⟨r, hr, hm⟩) | ⟨r, hr, hm⟩) | ⟨o, ho, hm⟩) | ⟨a, ha, hm⟩)
  · rw [T.lets_gpartOf hz F.k N₀ ms, List.length_map] at hli
    obtain ⟨μ, hμ, h⟩ := T.rd_letMemsFix hz sc hN ex ms hF hk hT hli m hm
    exact ⟨μ, T.memListFix_of_let (List.mem_flatMap.2 ⟨_, List.getElem_mem hli, hμ⟩), h⟩
  · split_ifs at hm with hwl
    · obtain ⟨μ, hμ, h⟩ := T.rd_wrapMems hz sc hN ex ms hw hwl m hm
      exact ⟨μ, T.memListFix_of_wrap hμ, h⟩
    · simp at hm
  · obtain ⟨μ, hμ, h⟩ := T.rd_ruleMems hz sc hN ex ms hr m hm
    exact ⟨μ, T.memListFix_of_rule hμ, h⟩
  · obtain ⟨μ, hμ, h⟩ := T.rd_ruleNMems hz sc hN ex ms hF hk hT hr m hm
    exact ⟨μ, T.memListFix_of_n hμ, h⟩
  · obtain ⟨μ, hμ, h⟩ := T.rd_ovlMem hz sc hN ex ms hF hk hT ho m hm
    exact ⟨μ, T.memListFix_of_ovl hμ, h⟩
  · unfold ansMems at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨μ, hμ, h⟩ := T.rd_ansBlocks hz sc hN ex ms ha m hm
      exact ⟨μ, T.memListFix_of_ans hμ, h⟩
    · obtain ⟨μ, hμ, h⟩ := T.rd_ansProj hz sc hN ex ms hF hk hT ha m hm
      exact ⟨μ, T.memListFix_of_ansMaps hμ, h⟩

include hN in
/-- **Every conjugate of a generator by a grading letter reads a wrap of a listed generator.** -/
theorem rd_genMems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ m ∈ SymPlGH.Paper.PrintedRows.genMems (SS) (GP), ∃ μ ∈ T.letMapsGen, Rd m μ.2.2 := by
  intro m hm
  simp only [SymPlGH.Paper.PrintedRows.genMems, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨li, hli, hm⟩ := hm
  rw [T.lets_gpartOf hz F.k N₀ ms, List.length_map] at hli
  obtain ⟨μ, hμ, h⟩ := T.rd_letMemsGen hz sc hN ex ms hF hk hT hli m (List.mem_flatMap.2 hm)
  exact ⟨μ, List.mem_flatMap.2 ⟨_, List.getElem_mem hli, hμ⟩, h⟩

/-- **The letters of a membership are the leaves of the words of the map it reads.** -/
theorem memWiresOf_of_rd {m : List ℕ × List ℕ × List MTok} {μ : MemMap G R D z O} (h : Rd m μ.2.2) :
    SymPlGH.Paper.PrintedRows.memWiresOf m = wleaves μ.1 + wleaves μ.2.1 := by
  unfold SymPlGH.Paper.PrintedRows.memWiresOf
  rw [h.1, h.2.1, GradTab.ol_extData_len hz, GradTab.ol_extData_len hz]

include hN in
/-- **The plain wires of the memberships of the grading part at a completion, from the leaves of the membership
maps** (Table 44.lengths; Table 45.bounds, row 24b): when the membership maps without further tensors have at most
`fixB` leaves in their two words, the wraps of the generators at most `genB`, and the memberships of the answer tests
of the decoding read maps of a list `Ld` of maps of at most `fixB` leaves. -/
theorem memRows_of_lists (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    {fixB genB : ℕ} (hfix : ∀ μ ∈ T.memListFix, wleaves μ.1 + wleaves μ.2.1 ≤ fixB)
    (hgen : ∀ μ ∈ T.letMapsGen, wleaves μ.1 + wleaves μ.2.1 ≤ genB) {lay : Cols.ColsLayout}
    {Ld : List (MemMap G R D z O)} (hdec : ∀ t ∈ ansTestsAll (SS) (GP) lay, ∀ m ∈ t.1, ∃ μ ∈ Ld, Rd m μ.2.2)
    (hLd : ∀ μ ∈ Ld, wleaves μ.1 + wleaves μ.2.1 ≤ fixB) :
    SymPlGH.Paper.PrintedRows.MemRows fixB genB (SS) (GP) lay where
  fix_le m hm := by
    obtain ⟨μ, hμ, h⟩ := T.rd_fixMems hz sc hN ex ms hF hk hT m hm
    rw [T.memWiresOf_of_rd hz sc ex h]
    exact hfix μ hμ
  dec_le m hm := by
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨μ, hμ, h⟩ := hdec t ht m hm
    rw [T.memWiresOf_of_rd hz sc ex h]
    exact hLd μ hμ
  gen_le m hm := by
    obtain ⟨μ, hμ, h⟩ := T.rd_genMems hz sc hN ex ms hF hk hT m hm
    rw [T.memWiresOf_of_rd hz sc ex h]
    exact hgen μ hμ

include hN in
/-- **The plain wires of the memberships of the grading part at a completion** (Table 44.lengths; Table
45.bounds, row 24b): with wraps of at most `Mw` leaves, objects of the rules and of the input letters of at most
`Mr`, rules of at most `nr` letters on the left, input strings of at most `S` letters and listed generators of
at most `mg` leaves in all, a membership without further tensors has at most `memD0P Mw Mr nr S 0` plain wires
in its two strings and the conjugate of a generator at most `Mw mg`; the memberships of the answer tests of the
decoding read maps of a list `Ld` of maps of at most `fixB` leaves. -/
theorem memRows_gpartOf (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    {Mw Mr nr S mg fixB genB : ℕ} (hM : 1 ≤ Mw)
    (hU : ∀ a, LeavesLe Mw (T.gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((T.gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe Mr (T.gc.Rs.B r h))
    (hA : ∀ i, (LeavesLe Mr (T.inp.A i) ∧ (T.inp.v i).length ≤ S) ∨ (LeavesLe 1 (T.inp.A i) ∧ (T.inp.v i).length = 0))
    (hnr : ∀ r : Rule T.gc.Φ.n, r.Legal T.gc.Φ → (r.lhs T.gc.Φ).length ≤ nr)
    (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg)
    (hfix : memD0P Mw Mr nr S 0 ≤ fixB) (hgen : Mw * mg ≤ genB) {lay : Cols.ColsLayout}
    {Ld : List (MemMap G R D z O)} (hdec : ∀ t ∈ ansTestsAll (SS) (GP) lay, ∀ m ∈ t.1, ∃ μ ∈ Ld, Rd m μ.2.2)
    (hLd : ∀ μ ∈ Ld, wleaves μ.1 + wleaves μ.2.1 ≤ fixB) :
    SymPlGH.Paper.PrintedRows.MemRows fixB genB (SS) (GP) lay :=
  T.memRows_of_lists hz sc hN ex ms hF hk hT
    (fun μ hμ => (T.memListFix_leaves hM hU hL hB hA hnr μ hμ).trans hfix)
    (fun μ hμ => (T.letMapsGen_leaves hU hL hGs μ hμ).trans hgen) hdec hLd

include hN in
/-- **The memberships of a completion are within the leaves of the membership maps** (`MemQ`), at a list `gens` of
original generators whose answer tests read the decoding maps of the table. -/
theorem memQ_of_reads (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) (hci : T.CutIns)
    (gens : List (OrigGen G R D z O)) {lay : Cols.ColsLayout}
    (hdec : ∀ t ∈ ansTestsAll (SS) (GP) lay, ∀ m ∈ t.1, ∃ μ ∈ T.decMaps hci gens, Rd m μ.2.2) :
    T.MemQ hz hci gens F.k N₀ ms (SS) lay :=
  fun _ _ hfix hgen hLd => T.memRows_of_lists hz sc hN ex ms hF hk hT hfix hgen hdec hLd

end GradTab

end Read

end SymPlGH.Decision.Compile.Bal.OddCol
