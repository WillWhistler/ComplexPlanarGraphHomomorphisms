module

public import SymPlGH.Paper.Section44WithinVB1Cut
public import SymPlGH.Decision.Compile.Bal.OddCol.SumSlots
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeGP
public import SymPlGH.Decision.Compile.Bal.OddCol.CutIns
public import SymPlGH.Decision.Compile.Bal.OddCol.GradRdInst

/-!
# Rule (VB1) at the completion of the cut table: the grading part

Section 41.4, (VB1), on the grading part of the completion of the proof of Theorem 44.4 (`VB1Cut`): the memberships
are added by the completion; the grading letters, rules and wraps are those of the factors and objects; a grading
letter for each sign of each factor, the basis of the reference, a wrap for each grading letter and object, a rule for
each listed rule; the answers are the cut letters of the bridges, each a cut word of at most four letters; the wires
`D` and `A_C` are single wires; each outer letter has `kdim` slots of each action; and the slots named by the grading
part are slots of the shape.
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
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.PrintedRows

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section PresSlots

variable {Db : BalData} {L : Type} {Lf : L → BalObj Db.A} {W : WordCat Lf (BalObj.monoidalDagger Db.A)}

/-- The slot of every listed summand of a presented object is the slot of one of its summands. -/
theorem mem_presSums_snd {P : PObj W} {idx : ℕ → ℕ} {sm : SumC} (h : sm ∈ presSums P idx) :
    ∃ q < Fintype.card P.ι, sm.2 = idx q := by
  unfold presSums at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
  exact ⟨q, List.mem_range.1 hq, rfl⟩

end PresSlots

section TabSlots

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- The slot of every listed map lies below the scalars of the witnesses. -/
theorem idx_lt_offS (k N₀ : ℕ) {it : GItem T.gc.Φ.n} (h : it ∈ T.items) :
    T.idx k N₀ it < N₀ + offS (O := O) T k := by
  have := List.idxOf_lt_length_of_mem h
  unfold idx offS
  omega

/-- **The input letters of a graded table whose input letters are its cut letters** are three for each ordered pair
of bridge indices: the cut letters of the two legs and of the unit. -/
theorem nZ_eq_of_cutIns (hci : T.CutIns) : T.nZ = 3 * T.nI ^ 2 := by
  have hI : Finite T.br.I := Finite.of_equiv _ T.eI
  have h1 : Nat.card (Fin T.nZ) = Nat.card (Cut.CL T.br) := Nat.card_congr (T.eZ.trans hci.ιc.symm)
  have h2 : Nat.card T.br.I = T.nI := by rw [← Nat.card_congr T.eI, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  rw [h1]
  show Nat.card (((Bool ⊕ Empty) × T.br.I × T.br.I) ⊕ (T.br.I × T.br.I)) = _
  simp only [Nat.card_sum, Nat.card_prod, h2, Nat.card_eq_fintype_card (α := Bool),
    Nat.card_eq_fintype_card (α := Empty), Fintype.card_bool, Fintype.card_empty]
  ring


variable (hz : 𝟙 z = 0)

/-- **The input object of an answer entry is a cut word of at most four letters** when the input letters are the
cut letters of the bridges. -/
theorem ans_fst_length_le (hci : T.CutIns) (N₀ : ℕ) (ms : List MemC) :
    ∀ a ∈ (T.gpartOf hz F.k N₀ ms).ans, a.1.length ≤ 4 := by
  intro a ha
  rw [ans_gpartOf] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  show (ansEntry T hz F.k N₀ zi).1.length ≤ 4
  simp only [ansEntry, hzi', ↓reduceDIte]
  obtain ⟨t, ht⟩ : ∃ t, hci.ιc t = T.eZ ⟨zi, hzi'⟩ := ⟨hci.ιc.symm (T.eZ ⟨zi, hzi'⟩), hci.ιc.apply_symm_apply _⟩
  rw [← ht, hci.hZ t, T.ol_Lc_gpart hz ms (N₀ := N₀) t]
  rcases t with ⟨b, i, k⟩ | ⟨i, k⟩
  · simp [GradRd.cutCodesB, loC, rlC]
  · simp [GradRd.cutCodesB, loC, rlC]

/-- **The slots named by the grading part of a graded table**: the slots of its listed maps, the slot `0` of the
bridges, the basis slots after `N₀` and the action slots of the outer letters. -/
theorem mem_gSlots_gpartOf (k N₀ : ℕ) (ms : List MemC) : ∀ j ∈ gSlots (T.gpartOf hz k N₀ ms),
    (∃ it ∈ T.items, j = T.idx k N₀ it) ∨ j = 0 ∨ (∃ i < k, j = N₀ + i) ∨
      ∃ m' < O.length, ∃ i < k, j = N₀ + k + m' * (2 * k) + 2 * i ∨ j = N₀ + k + m' * (2 * k) + 2 * i + 1 := by
  intro j hj
  simp only [gSlots, List.mem_append] at hj
  rcases hj with (((((hj | hj) | hj) | hj) | hj) | hj) | hj
  · obtain ⟨ℓ, hℓ, hj⟩ := List.mem_flatMap.1 hj
    rw [lets_gpartOf] at hℓ
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hℓ
    simp only [letEntry, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, T.mem_items_cup a, rfl⟩
    · exact Or.inl ⟨_, T.mem_items_lam a, rfl⟩
    · exact Or.inl ⟨_, T.mem_items_lamI a, rfl⟩
    · exact Or.inl ⟨_, T.mem_items_cupR a, rfl⟩
  · obtain ⟨wr, hwr, hj⟩ := List.mem_flatMap.1 hj
    rw [wraps_gpartOf] at hwr
    obtain ⟨p, -, hpw⟩ := List.mem_flatMap.1 hwr
    obtain ⟨c', hc, rfl⟩ := List.mem_map.1 hpw
    have hj' : j ∈ (presSums (Db := extData G R D hz O) (T.wrapObj p.1 c')
        (fun q => T.idx k N₀ (.wrapJ p.1 c' q))).map Prod.snd := hj
    obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨q, hq, e⟩ := mem_presSums_snd hsm
    exact Or.inl ⟨_, T.mem_items_wrapJ p.1 (Nat.lt_succ_iff.1 (List.mem_range.1 hc)) hq, e⟩
  · obtain ⟨r, hr, hj⟩ := List.mem_flatMap.1 hj
    rw [rules_gpartOf] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    rcases List.mem_append.1 hj with hj | hj
    · have hj' : j ∈ (presSums (Db := extData G R D hz O) (T.ruleB x)
          (fun q => T.idx k N₀ (.ruleJ x q))).map Prod.snd := hj
      obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 hj'
      obtain ⟨q, hq, e⟩ := mem_presSums_snd hsm
      exact Or.inl ⟨_, T.mem_items_ruleJ hx hq, e⟩
    · simp only [ruleEntry, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact Or.inl ⟨_, T.mem_items_ruleR hx, rfl⟩
      · exact Or.inl ⟨_, T.mem_items_ruleK hx, rfl⟩
      · exact Or.inl ⟨_, T.mem_items_ruleKI hx, rfl⟩
  · obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 hj
    rw [ans_gpartOf] at ha
    obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
    have hzi' : zi < T.nZ := List.mem_range.1 hzi
    rcases List.mem_append.1 hj with hj | hj
    · have hj' : j ∈ (presSums (Db := extData G R D hz O) (T.ansA zi)
          (fun q => T.idx k N₀ (.ansJ zi q))).map Prod.snd := hj
      obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 hj'
      obtain ⟨q, hq, e⟩ := mem_presSums_snd hsm
      exact Or.inl ⟨_, T.mem_items_ansJ hzi' hq, e⟩
    · simp only [ansEntry, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact Or.inl ⟨_, T.mem_items_ansE hzi', rfl⟩
      · exact Or.inl ⟨_, T.mem_items_ansC hzi', rfl⟩
      · exact Or.inl ⟨_, T.mem_items_ansCI hzi', rfl⟩
  · obtain ⟨b, hb, hj⟩ := List.mem_flatMap.1 hj
    rw [brg_gpartOf] at hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    simp only [brgEntry, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨_, T.mem_items_brgA (List.mem_range.1 hi), rfl⟩
  · rw [basis_gpartOf] at hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact Or.inr (Or.inr (Or.inl ⟨i, List.mem_range.1 hi, rfl⟩))
  · obtain ⟨o, ho, hj⟩ := List.mem_flatMap.1 hj
    rw [outer_gpartOf, outerEntries] at ho
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 ho
    refine Or.inr (Or.inr (Or.inr ⟨m', List.mem_range.1 hm', ?_⟩))
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exact ⟨i, List.mem_range.1 hi, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exact ⟨i, List.mem_range.1 hi, Or.inr rfl⟩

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

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []

/-- The completion has the letters of the table. -/
theorem dims_length_completion :
    (s₀.extend (TL) (EX)).dims.length = (bimDims (tcSymReal Od G₀ e) R D z).length := by
  show s₀.dims.length = _
  rw [hF.dims]

/-- **The number of the matrices of the completion**: the slots below `N₀`, then the slots of the graded table. -/
theorem mats_length_completion (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) :
    (s₀.extend (TL) (EX)).mats.length = N₀ + GradTab.offS T F.k := by
  have e1 : (s₀.extend (TL) (EX)).mats.length = s₀.mats.length + (TL).length := by
    show (s₀.mats ++ (TL).map DSlot.entry).length = _
    rw [List.length_append, List.length_map]
  have e2 : (TL).length = ((CP) ++ (DP)).length + (N₀ - s₀.mats.length - ((CP) ++ (DP)).length) +
      (GradTab.gtlOf T hz F.k []).length := by
    unfold tlOf padSlots
    simp only [List.length_append, List.length_replicate]
  have e3 : (GradTab.gtlOf T hz F.k []).length = GradTab.offS T F.k := by
    rw [GradTab.length_gtlOf]
    simp
  rw [e1, e2, e3]
  omega

/-- (VB1) The completion adds the membership lists. -/
theorem vb1Q_mems_nil : (GP).mems = [] := rfl

/-- (VB1) **The grading letters, rules and wraps are those of the factors and objects.** -/
theorem vb1Q_gKeys : (∀ ℓ ∈ (GP).lets, ℓ.1 ∈ allLets (GP).fac) ∧ (∀ r ∈ (GP).rules, r.1 ∈ allRules (GP).fac) ∧
    ∀ wr ∈ (GP).wraps, wr.1 < (GP).lets.length ∧ wr.2.1 ≤ (s₀.extend (TL) (EX)).dims.length := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [GradTab.lets_gpartOf] at hℓ
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hℓ
    show FactorsC.cl T.gc.Φ a ∈ allLets T.fac
    simp only [allLets, FactorsC.cl, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨a.1.val, by rw [FactorsC.length_fac]; exact a.1.isLt, ?_⟩
    cases a.2 <;> simp
  · intro r hr
    rw [GradTab.rules_gpartOf] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact hx
  · intro wr hwr
    rw [GradTab.wraps_gpartOf] at hwr
    obtain ⟨p, hp, hpw⟩ := List.mem_flatMap.1 hwr
    obtain ⟨c', hc, rfl⟩ := List.mem_map.1 hpw
    refine ⟨?_, ?_⟩
    · rw [GradTab.lets_gpartOf, List.length_map]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      rw [List.length_zipIdx] at hi
      simpa [List.getElem_zipIdx] using hi
    · rw [dims_length_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF]
      exact Nat.lt_succ_iff.1 (List.mem_range.1 hc)

/-- (VB1) A grading letter for each sign of each factor. -/
theorem vb1Q_lets : (GP).lets.length ≤ 2 * (GP).fac.length := by
  rw [GradTab.lets_gpartOf, List.length_map, GradTab.length_lets]
  rfl

/-- (VB1) The basis of the reference. -/
theorem vb1Q_basis : (GP).basis.length = (s₀.extend (TL) (EX)).kdim := by
  rw [GradTab.basis_gpartOf, List.length_map, List.length_range]
  exact hF.kdim.symm

/-- (VB1) A wrap for each grading letter and object. -/
theorem vb1Q_wraps : (GP).wraps.length ≤ (GP).lets.length * ((s₀.extend (TL) (EX)).dims.length + 1) := by
  rw [dims_length_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF, GradTab.wraps_gpartOf,
    GradTab.lets_gpartOf, List.length_map,
    length_flatMap_eqLen _ (c := (bimDims (tcSymReal Od G₀ e) R D z).length + 1) (fun _ => by simp),
    List.length_zipIdx]

/-- (VB1) A rule for each listed rule. -/
theorem vb1Q_rules : (GP).rules.length ≤ (allRules (GP).fac).length := by
  rw [GradTab.rules_gpartOf, List.length_map]
  rfl

include hci in
/-- (VB1) **The answers**: three for each ordered pair of components; the input object a cut word of at most four
letters; one label exponent for each factor at most. -/
theorem vb1Q_ans (hexp : ∀ y, (T.exps y).length ≤ T.fac.length) :
    (GP).ans.length ≤ 3 * (GP).brg.length ^ 2 ∧ ∀ a ∈ (GP).ans, a.1.length ≤ 4 ∧ a.2.1.length ≤ (GP).fac.length := by
  refine ⟨?_, ?_⟩
  · rw [GradTab.ans_gpartOf, List.length_map, List.length_range, GradTab.length_brg_gpartOf,
      T.nZ_eq_of_cutIns hci]
  · intro a ha
    refine ⟨T.ans_fst_length_le hz hci N₀ [] a ha, ?_⟩
    rw [GradTab.ans_gpartOf] at ha
    obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
    have hzi' : zi < T.nZ := List.mem_range.1 hzi
    show (GradTab.ansEntry T hz F.k N₀ zi).2.1.length ≤ T.fac.length
    simp only [GradTab.ansEntry, hzi', ↓reduceDIte]
    exact hexp _

/-- (VB1) **The wire `D` of a relation is a single wire**, when the objects `B_r` of the rules are single letters. -/
theorem vb1Q_presLen_rules
    (hBX : ∀ x h, ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.gc.Rs.B x h).X).length = 1) :
    ∀ r ∈ (GP).rules, r.2.1.1.length = 1 := by
  intro r hr
  rw [GradTab.rules_gpartOf] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  show ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.ruleB x).X).length = 1
  unfold GradTab.ruleB
  simp only [hx, ↓reduceDIte]
  exact hBX _ _

/-- The letter list of the object `A_Z` of an answer entry is that of an input letter. -/
theorem ans_obj_completion : ∀ a ∈ (GP).ans, ∃ y : T.inp.ι,
    a.2.2.1.1 = (extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.inp.A y).X := by
  intro a ha
  rw [GradTab.ans_gpartOf] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  refine ⟨T.eZ ⟨zi, hzi'⟩, ?_⟩
  show (extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.ansA zi).X = _
  unfold GradTab.ansA
  simp only [hzi', ↓reduceDIte]

/-- (VB1) **The wire `A_C` of a carried wire is at most a single wire**, when the objects `A_Z` of the input letters
are. -/
theorem vb1Q_presLen_ans_le
    (hAX : ∀ y, ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.inp.A y).X).length ≤ 1) :
    ∀ a ∈ (GP).ans, a.2.2.1.1.length ≤ 1 := by
  intro a ha
  obtain ⟨y, hy⟩ := ans_obj_completion Od G₀ e R D z Gs gc inp I UB hz T N₀ a ha
  rw [hy]
  exact hAX y

/-- (VB1) **The wire `D` of a relation is a single wire and the wire `A_C` of a carried wire is at most a single
wire**, when the objects `B_r` of the rules are single letters and the objects `A_Z` of the input letters at most
single letters. -/
theorem vb1Q_presLen
    (hBX : ∀ x h, ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.gc.Rs.B x h).X).length = 1)
    (hAX : ∀ y, ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.inp.A y).X).length ≤ 1) :
    (∀ r ∈ (GP).rules, r.2.1.1.length = 1) ∧ ∀ a ∈ (GP).ans, a.2.2.1.1.length ≤ 1 :=
  ⟨vb1Q_presLen_rules Od G₀ e R D z Gs gc inp I UB hz T N₀ hBX,
    vb1Q_presLen_ans_le Od G₀ e R D z Gs gc inp I UB hz T N₀ hAX⟩

/-- (VB1) Each outer letter has `kdim` slots of each action. -/
theorem vb1Q_outerSlots :
    ∀ o ∈ (GP).outer, o.2.1.length = (s₀.extend (TL) (EX)).kdim ∧ o.2.2.length = (s₀.extend (TL) (EX)).kdim := by
  intro o ho
  rw [GradTab.outer_gpartOf, outerEntries] at ho
  obtain ⟨m', -, rfl⟩ := List.mem_map.1 ho
  have e1 : (s₀.extend (TL) (EX)).kdim = F.k := hF.kdim
  rw [e1]
  simp

/-- (VB1) **The slots named by the grading part are slots of the shape.** -/
theorem vb1Q_gSlots_lt (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) :
    ∀ j ∈ gSlots (GP), j < (s₀.extend (TL) (EX)).mats.length := by
  rw [mats_length_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN]
  have hit : ∀ it ∈ T.items, T.idx F.k N₀ it < N₀ + GradTab.offS T F.k := fun it h => T.idx_lt_offS F.k N₀ h
  have hoff : F.k + (OO).length * (2 * F.k) ≤ GradTab.offS T F.k := by
    simp only [GradTab.offS, GradTab.offI]
    omega
  intro j hj
  rcases T.mem_gSlots_gpartOf hz F.k N₀ [] j hj with ⟨it, hit', rfl⟩ | rfl | ⟨i, hi, rfl⟩ | ⟨m', hm, i, hi, h⟩
  · exact hit _ hit'
  · omega
  · omega
  · have hle : m' * (2 * F.k) + 2 * F.k ≤ (OO).length * (2 * F.k) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
    rcases h with rfl | rfl <;> omega

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
