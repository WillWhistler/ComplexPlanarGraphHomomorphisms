module

public import SymPlGH.Paper.Section44WithinVB1Cut
public import SymPlGH.Decision.Compile.Bal.OddCol.SumSupply

/-!
# Rule (VB1) at the completion of the cut table: the matrices

Section 41.4, (VB1), on the matrices of the completion of the proof of Theorem 44.4: the slots of the plain calculus,
the columns and the decoding fill the slots below `N₀`, followed by the basis of the reference, the actions on the
outer letters and one slot for each listed map of the grading part (`vb1Q_mats_len`).

* `length_items_eq_gSlotCount`: the listed maps of a graded table are as many as the slots of its grading part.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.PrintedRows SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The slots of the skeleton -/

/-- The number of the matrices of a shape is at most its index bound. -/
theorem mats_length_le_of_tyMax {s : Shape} {B : ℕ} (h : tyMax Bal.Prog.shapeT (Shape.strip s) ≤ B) :
    s.mats.length ≤ B := by
  simp only [Shape.strip, tyMax, max_le_iff, List.length_map] at h
  exact h.2.2.1.1

/-- The rows and columns of every matrix of a shape are at most its index bound. -/
theorem mats_entry_le_of_tyMax {s : Shape} {B : ℕ} (h : tyMax Bal.Prog.shapeT (Shape.strip s) ≤ B)
    {m : ℕ × ℕ × Option (List (List NumC))} (hm : m ∈ s.mats) : m.1 ≤ B ∧ m.2.1 ≤ B := by
  simp only [Shape.strip, tyMax, max_le_iff] at h
  have h2 := (le_foldr_max (List.mem_map.2 ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, rfl⟩)).trans h.2.2.1.2
  simp only [max_le_iff] at h2
  exact ⟨h2.1, h2.2.1⟩

section TabSlots

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- A sum over an indexed list of a function of the entries is the sum over the list. -/
theorem sum_map_zipIdx_fst {α : Type*} (h : α → ℕ) : ∀ (l : List α) (n : ℕ),
    ((l.zipIdx n).map fun p => h p.1).sum = (l.map h).sum
  | [], _ => rfl
  | a :: l, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_map_zipIdx_fst h l (n + 1), List.map_cons,
      List.sum_cons]

/-- A sum over a flat map is the sum of the sums over the pieces. -/
theorem sum_map_flatMap' {α β : Type*} (f : α → List β) (h : β → ℕ) : ∀ l : List α,
    ((l.flatMap f).map h).sum = (l.map fun a => ((f a).map h).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap' f h l, List.map_cons, List.sum_cons]

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- **The listed maps of a graded table are as many as the slots of its grading part.** -/
theorem length_items_eq_gSlotCount (k N₀ : ℕ) (ms : List MemC) :
    T.items.length = gSlotCount (T.gpartOf hz k N₀ ms) := by
  simp [items, gSlotCount, gpartOf, GPart.lets, GPart.wraps, GPart.rules, GPart.ans, GPart.brg, letItems,
    ruleItems, ansItems, presC, presSums, List.length_flatMap,
    Function.comp_def, List.sum_map_add]
  rw [sum_map_flatMap']
  simp only [List.map_map, Function.comp_def, List.length_map, List.length_range]
  rw [sum_map_zipIdx_fst (fun a => ((List.range ((bimDims G R D z).length + 1)).map fun c =>
    Fintype.card (T.wrapObj a c).ι).sum)]
  omega

end GradTab

end TabSlots

section Completion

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
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []

/-- **The number of the matrices of the completion** (Section 41.4, (VB1)): the slots below `N₀`, the basis of the
reference, the actions on the outer letters and one slot for each listed map of the grading part. -/
theorem vb1Q_mats_len (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) :
    (s₀.extend (TL) (EX)).mats.length ≤ N₀ + (s₀.extend (TL) (EX)).kdim +
      2 * (s₀.extend (TL) (EX)).kdim * (GP).outer.length + gSlotCount (GP) := by
  have e1 : (s₀.extend (TL) (EX)).mats.length = s₀.mats.length + (TL).length := by
    show (s₀.mats ++ (TL).map DSlot.entry).length = _
    rw [List.length_append, List.length_map]
  have e2 : (TL).length = ((CP) ++ (DP)).length + (N₀ - s₀.mats.length - ((CP) ++ (DP)).length) +
      (GradTab.gtlOf T hz F.k []).length := by
    unfold tlOf padSlots
    simp only [List.length_append, List.length_replicate]
  have e3 : (GradTab.gtlOf T hz F.k []).length = F.k + (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od UB))).length * (2 * F.k) + T.items.length := by
    rw [GradTab.length_gtlOf]
    simp [GradTab.offS, GradTab.offI]
  have e4 : (s₀.extend (TL) (EX)).kdim = F.k := hF.kdim
  have e5 : (GP).outer.length = (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od UB))).length := by
    simp [GradTab.gpartOf, GPart.outer, outerEntries]
  rw [e1, e2, e3, e4, e5, ← T.length_items_eq_gSlotCount hz F.k N₀ []]
  have : (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length *
      (2 * F.k) = 2 * F.k * (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od UB))).length := Nat.mul_comm _ _
  omega

/-- **The literal entries of the appended slots**: none, or a unit column of the reference. -/
theorem lit_tlOf : ∀ h ∈ (TL), h.2.2.1 = none ∨ ∃ i < F.k, h.2.2.1 = some (unitCol F.k i) := by
  have hbas : ∀ (k : ℕ), ∀ h ∈ basisSlots k, ∃ i < k, h.2.2.1 = some (unitCol k i) := by
    intro k h hh
    simp only [basisSlots, List.mem_map, List.mem_range] at hh
    obtain ⟨i, hi, rfl⟩ := hh
    exact ⟨i, hi, rfl⟩
  intro h hh
  have hh' : h ∈ ((CP) ++ (DP)) ++ List.replicate (N₀ - s₀.mats.length - ((CP) ++ (DP)).length) DSlot.empty ++
      (GradTab.gtlOf T hz F.k []) := hh
  rcases List.mem_append.1 hh' with hh' | hh'
  · rcases List.mem_append.1 hh' with hh' | hh'
    · rcases List.mem_append.1 hh' with hh' | hh'
      · rcases colTl_lit (CarrierLetters.flatTab RT (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz)
            I.D I.Gw hO2 rfl rfl) hk) s₀.kdim (s₀.trL A₀) h hh' with hb | hn
        · rw [hF.kdim] at hb
          exact Or.inr (hbas F.k h hb)
        · exact Or.inl hn
      · exact Or.inl (T.decTl_slot hz hci hF hk _ _ _ _ _ _ h hh').1
    · rw [List.eq_of_mem_replicate hh']
      exact Or.inl rfl
  · rcases T.gtlOf_lit hz F.k [] h hh' with hb | hn
    · exact Or.inr (hbas F.k h hb)
    · exact Or.inl hn

/-- **The entries of the matrices of the completion** (Section 41.4, (VB1)): of size at most `Sz`, literal only at a
unit column of the reference or at a literal state of the palette. -/
theorem vb1Q_mats_entries {Sz : ℕ} {lits : List (List (List NumC))} (hSz0 : bnd prm.skel ≤ Sz)
    (hSzT : ∀ h ∈ (TL), h.1 ≤ Sz ∧ h.2.1 ≤ Sz) (hlits : ∀ p ∈ oddPal I.cc, p.2.2 ∈ lits) :
    ∀ m ∈ (s₀.extend (TL) (EX)).mats, m.1 ≤ Sz ∧ m.2.1 ≤ Sz ∧
      (m.2.2 = none ∨ (∃ i < (s₀.extend (TL) (EX)).kdim, m.2.2 = some (unitCol (s₀.extend (TL) (EX)).kdim i)) ∨
        ∃ lit ∈ lits, m.2.2 = some lit) := by
  have e4 : (s₀.extend (TL) (EX)).kdim = F.k := hF.kdim
  rw [e4]
  intro m hm
  have hm' : m ∈ s₀.mats ++ (TL).map DSlot.entry := hm
  rcases List.mem_append.1 hm' with hm' | hm'
  · obtain ⟨h1, h2⟩ := mats_entry_le_of_tyMax hF.bound hm'
    refine ⟨h1.trans hSz0, h2.trans hSz0, ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm'
    have hget : s₀.mats.getD n (0, 0, none) = s₀.mats[n] := List.getD_eq_getElem _ _ hn
    by_cases hd : n < (oddDecl I.cc I.iota).length
    · have hh := (hF.head n hd).1
      rw [hget] at hh
      rw [hh]
      have hmem : (oddDecl I.cc I.iota)[n] ∈ oddDecl I.cc I.iota := List.getElem_mem hd
      rcases List.mem_append.1 hmem with hp | hp
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hp
        right; right
        refine ⟨p.1.2.2, hlits p.1 (List.fst_mem_of_mem_zipIdx hp), ?_⟩
        rw [← hpe]
        rfl
      · obtain ⟨i, -, hie⟩ := List.mem_map.1 hp
        left
        rw [← hie]
        rfl
    · have hl := hF.lits n (Nat.le_of_not_lt hd)
      unfold Shape.litOf at hl
      rw [hget] at hl
      exact Or.inl hl
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hm'
    refine ⟨(hSzT h hh).1, (hSzT h hh).2, ?_⟩
    rcases lit_tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF h hh with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
