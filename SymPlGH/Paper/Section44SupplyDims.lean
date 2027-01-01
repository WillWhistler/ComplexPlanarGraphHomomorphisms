module

public import SymPlGH.Paper.Section44WrapDims
public import SymPlGH.Paper.Section44GradingPartRows
public import SymPlGH.Decision.Compile.Bal.OddCol.GradLet
public import SymPlGH.Decision.Compile.Bal.OddCol.GradMap

/-!
# The recorded dimensions of the conjugates of a graded table (Theorem 44.4, (PC6), (SH2), (VB2))

At the completion of a graded table the conjugate `F_s(A)` presented by a wrap is an object `X` of the balanced data
with outer letters. Its recorded dimension is the dimension `card X.bo.bim.ι` of `X`, at a slot holding the flat
matrix of the balanced embedding of `X` (`dimV`): an isometry whose range projection is the matrix that the projection
token form of the conjugate pushes at the matrices of the completion (`ModelTab.proj`). When the presentations of the
table have at most the square of the dimension of their object terms (the thinning of Section 41.4, (VB2)), these are
the data of the recorded dimensions (`WrapDimData`) of the grading part (`wrapDimData_gpart`).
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
open SymPlGH.Paper.PrintedRows

universe u v

/-- **The slot of the recorded dimension of an object** of balanced data: the flat matrix of its balanced embedding,
of size `flatN × dim`, without literal. -/
def dimSlot (Db : BalData) (X : BalObj Db.A) : DSlot :=
  (flatN Db X, Fintype.card X.bo.bim.ι, none, dimV Db X)

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- The grading letters with their places and the object codes, in the order of the wraps of the grading part. -/
def wrapPairs : List ((GLetter T.gc.Φ.n × ℕ) × ℕ) :=
  T.lets.zipIdx.flatMap fun p => (List.range ((bimDims G R D z).length + 1)).map fun c => (p, c)

/-- **The slots of the recorded dimensions of the conjugates** of the grading part, in the order of its wraps. -/
def dimSlots : List DSlot :=
  T.wrapPairs.map fun pc => dimSlot (extData G R D hz O) (T.wrapObj pc.1.1 pc.2).X

/-- The wraps of the grading part along the letters with their places and the object codes. -/
theorem wraps_eq_map (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).wraps = T.wrapPairs.map fun pc => (pc.1.2, pc.2,
      presSums (Db := extData G R D hz O) (T.wrapObj pc.1.1 pc.2) (fun q => T.idx k N₀ (.wrapJ pc.1.1 pc.2 q))) := by
  rw [T.wraps_gpartOf hz k N₀ ms, wrapPairs, List.map_flatMap]
  simp only [List.map_map]
  rfl

/-- One slot of a recorded dimension for each wrap. -/
theorem length_dimSlots (k N₀ : ℕ) (ms : List MemC) :
    (T.dimSlots hz).length = (T.gpartOf hz k N₀ ms).wraps.length := by
  rw [T.wraps_eq_map hz k N₀ ms, dimSlots, List.length_map, List.length_map]

/-- A member of the list of letters with places and object codes: the place is that of the letter, and the code is an
object code. -/
theorem mem_wrapPairs {pc : (GLetter T.gc.Φ.n × ℕ) × ℕ} (h : pc ∈ T.wrapPairs) :
    pc.1.2 = T.lets.idxOf pc.1.1 ∧ pc.2 ≤ (bimDims G R D z).length := by
  obtain ⟨p, hp, hpc⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpc
  refine ⟨?_, by simpa [Nat.lt_succ_iff] using hc⟩
  rw [List.mem_zipIdx_iff_getElem?] at hp
  obtain ⟨p1, p2⟩ := p
  simp only at hp ⊢
  obtain ⟨hlt2, he⟩ := List.getElem?_eq_some_iff.1 hp
  rw [← he, T.lets_nodup.idxOf_getElem]

variable (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))

set_option maxHeartbeats 1600000 in
/-- **The data of the recorded dimensions of the conjugates at the completion of a graded table**: at the slots
`dimSlots`, from the model of the letter table at the completion, when the presentations of the wraps have at most the
square of the dimension of their object terms. -/
theorem wrapDimData_gpart
    (hV : ModelTab (extData G R D hz O).flatCat ((SS).mat (AA)) (SS).rows (SS).cols
      (ltabOf (SS) (T.gpartOf hz F.k N₀ ms)) (nO (SS) (T.gpartOf hz F.k N₀ ms)))
    (hc : ∀ a, T.cS a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cSb a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (hT : (bimDims G R D z).length ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (hcW : ∀ a c, c ≤ (bimDims G R D z).length →
      Fintype.card (T.wrapObj a c).ι ≤ max 1 (Fintype.card (T.wrapObj a c).X.bo.bim.ι ^ 2))
    (hk : F.k ≤ (SS).kdim) (hlen : (SS).dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ (SS).dim i) :
    WrapDimData (SS) (AA) (T.gpartOf hz F.k N₀ ms) (T.dimSlots hz) := by
  refine ⟨T.length_dimSlots hz F.k N₀ ms, fun i hi => ?_⟩
  have hiw := hi
  rw [T.wraps_eq_map hz F.k N₀ ms, List.length_map] at hiw
  set pc := T.wrapPairs[i]'hiw with hpc
  have hmem : pc ∈ T.wrapPairs := List.getElem_mem hiw
  obtain ⟨hidx, hcle⟩ := T.mem_wrapPairs hmem
  have hv : (T.dimSlots hz).getD i (0, 0, none, 0) = dimSlot (extData G R D hz O) (T.wrapObj pc.1.1 pc.2).X := by
    rw [dimSlots, List.getD_eq_getElem _ _ (by simpa using hiw), List.getElem_map]
  have hw : (T.gpartOf hz F.k N₀ ms).wraps.getD i default = (pc.1.2, pc.2,
      presSums (Db := extData G R D hz O) (T.wrapObj pc.1.1 pc.2) (fun q => T.idx F.k N₀ (.wrapJ pc.1.1 pc.2 q))) := by
    rw [List.getD_eq_getElem _ _ hi]
    simp only [T.wraps_eq_map hz F.k N₀ ms, List.getElem_map]
    rfl
  -- the letter list of the conjugate is the letter list of the presented wrap
  have hget : (T.gpartOf hz F.k N₀ ms).lets.getD pc.1.2 ((0, false), (0, 0), (0, 0, 0), 0) =
      T.letEntry F.k N₀ pc.1.1 := by
    have hlt := List.idxOf_lt_length_of_mem (T.mem_lets pc.1.1)
    rw [hidx, T.lets_gpartOf hz F.k N₀ ms, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
      List.getElem_idxOf]
  have hol := T.ol_wrapObj hz pc.1.1 F.k N₀ hcle
  have hlets : wrapLets (T.gpartOf hz F.k N₀ ms) ((T.gpartOf hz F.k N₀ ms).wraps.getD i default) =
      (extData G R D hz O).flatCat.ol (T.wrapObj pc.1.1 pc.2).X := by
    rw [hw, hol]
    unfold wrapLets
    rw [hget]
  have hgood : GoodOb (extData G R D hz O).flatCat (nO (SS) (T.gpartOf hz F.k N₀ ms)) (T.wrapObj pc.1.1 pc.2).X := by
    refine GoodOb.of_ol hol (by simp [wrapL]) fun x hx => ?_
    simp only [wrapL, letEntry, Graded.lS, Graded.lSb, List.mem_append, List.mem_singleton] at hx
    rcases hx with (rfl | rfl) | rfl
    · exact (hc pc.1.1).1
    · exact hcle.trans hT
    · exact (hc pc.1.1).2
  rw [hv, hw]
  refine ⟨rfl, boxed_dimV _ _, dimV_adj_mul _ _, ?_, ?_, ?_⟩
  · have hp := hV.proj _ hgood
    rw [hw] at hlets
    show Pushes _ _ _ ((ltabOf (SS) (T.gpartOf hz F.k N₀ ms)).fPT
      (wrapLets (T.gpartOf hz F.k N₀ ms) (pc.1.2, pc.2, _))) _
    rw [hlets, dimSlot, dimV_mul_adj]
    exact hp
  · show vb2Slots (Fintype.card (T.wrapObj pc.1.1 pc.2).X.bo.bim.ι)
      (presSums (Db := extData G R D hz O) (T.wrapObj pc.1.1 pc.2) _).length
    rw [length_presSums]
    exact vb2Slots_of_le (hcW pc.1.1 pc.2 hcle) le_rfl
  · show Fintype.card (T.wrapObj pc.1.1 pc.2).X.bo.bim.ι ≤ wrapSize (SS) (T.gpartOf hz F.k N₀ ms) (pc.1.2, pc.2, _)
    refine (card_bo_le (extData G R D hz O) (T.wrapObj pc.1.1 pc.2).X).trans ?_
    rw [hol]
    have hcd : (extData G R D hz O).dimU pc.2 ≤ (SS).cdim pc.2 := by
      have := T.dimU_le_letterSize hz F.k N₀ ms (SS) hk hlen hdim pc.2
      unfold letterSize at this
      have hcl : pc.2 ≤ (SS).dims.length := by omega
      simpa only [hcl, ↓reduceIte] using this
    have hx := T.dimU_le_letterSize hz F.k N₀ ms (SS) hk hlen hdim (Graded.lS (T.letEntry F.k N₀ pc.1.1))
    have hy := T.dimU_le_letterSize hz F.k N₀ ms (SS) hk hlen hdim (Graded.lSb (T.letEntry F.k N₀ pc.1.1))
    unfold wrapSize
    rw [hget, mul_assoc]
    calc ((wrapL (T.letEntry F.k N₀ pc.1.1) [pc.2]).map (extData G R D hz O).dimU).prod
        = (extData G R D hz O).dimU (Graded.lS (T.letEntry F.k N₀ pc.1.1)) * ((extData G R D hz O).dimU pc.2 *
            (extData G R D hz O).dimU (Graded.lSb (T.letEntry F.k N₀ pc.1.1))) := by
          simp only [wrapL, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one]
      _ ≤ _ := Nat.mul_le_mul hx (Nat.mul_le_mul hcd hy)

end GradTab

end Tab

/-! ### At the completion of a skeleton -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

include hN in
/-- **The data of the recorded dimensions at the completion of a skeleton** by a graded table that fits it, when its
presented wraps have at most the square of the dimension of their object terms. -/
theorem wrapDimData_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    (hcW : ∀ a c, c ≤ (bimDims G R D z).length →
      Fintype.card (T.wrapObj a c).ι ≤ max 1 (Fintype.card (T.wrapObj a c).X.bo.bim.ι ^ 2)) :
    WrapDimData (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))) (T.gpartOf hz F.k N₀ ms)
      (T.dimSlots hz) := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  refine T.wrapDimData_gpart hz sc s₀ A₀ ex ms (T.modelTab_gpart hz sc hN ex ms hF hk) (fun a => ?_) ?_ hcW
    (le_of_eq hF.kdim.symm) (by show s₀.dims.length = _; rw [hF.dims])
    (fun i _ => by show _ ≤ s₀.dims.getD i 0; rw [hF.dims])
  · rw [hO]; exact hT.s a
  · rw [hO]; omega

/-- **The slots of the recorded dimensions are no larger than slots of the completion**: the number of columns of a
slot is at most its number of rows, which is the number of columns of the first presenting map of its wrap. -/
theorem dimSlots_le (hT : T.Fits) :
    ∀ v ∈ T.dimSlots hz, v.2.1 ≤ v.1 ∧ ∃ h ∈ padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc), v.1 ≤ h.2.1 := by
  intro v hv
  obtain ⟨pc, hpc, rfl⟩ := List.mem_map.1 hv
  obtain ⟨-, hcle⟩ := T.mem_wrapPairs hpc
  have h0 := T.card_wrapObj_pos hT pc.1.1 pc.2
  refine ⟨card_bo_le (extData G R D hz O) (T.wrapObj pc.1.1 pc.2).X, T.slotOf hz (.wrapJ pc.1.1 pc.2 0), ?_, ?_⟩
  · unfold padSlots GradTab.gtlOf
    simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inr (List.mem_map_of_mem (T.mem_items_wrapJ pc.1.1 hcle h0))))
  · rw [T.slotOf_wrapJ hz pc.1.1 h0]
    exact le_rfl

end GradTab

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
