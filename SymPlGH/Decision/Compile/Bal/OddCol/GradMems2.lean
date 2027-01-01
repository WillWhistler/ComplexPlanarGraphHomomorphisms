module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradMems
public import SymPlGH.Decision.Compile.Bal.Graded.OvlDec

/-!
# The memberships of the rules, the overlaps and the input letters at a completion

Section 44 (the check, which belongs to `T` for `A` the unit and each generating letter of `T`), Lemma 44.1
(the overlap tests) and Section 44 (checking the projections), completeness direction. At a completion whose
appended slots after `N₀` are those of a graded table, every membership of the checks, of the listed critical
overlaps and of the projection checks of the input letters reads an explicit map between two words of the alphabet,
fixed by the table before the shape (`nMaps`, `ovlMaps`, `ansMaps`): the blocks of `N_r(X)` between the presented
wraps through the strings and `B_r` (`rd_ruleNMems`), of the bent map of `M^† L` between the presentations of the
objects of the two complete reductions of an overlap (`rd_ovlMem`), and of the bent range projection of `e_Z`
(`rd_ansProj`). With the memberships of the grading letters and the blocks of the presentations, every membership of
the grading part reads a listed map (`memList`; `rd_reqMems`, `rd_ansMems`).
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

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

variable (G R D z) in
/-- **The word of the object of a code** of the shape: the empty word at `0`, the letter of the code otherwise. -/
def codeWord (c : ℕ) : Word (Bool ⊕ κ) := leafO (GradTab.objLetter (bimE G R D z) c)

/-- The letter list of the realized word of a code is that code. -/
theorem ol_codeWord (hz : 𝟙 z = 0) {c : ℕ} (hc : c ≤ (bimDims G R D z).length) :
    (extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O)) (codeWord G R D z c)) = [c] := by
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · rfl
  · obtain ⟨x, hx, hxc⟩ := exists_objLetter G R D z (c := c) (by omega) hc
    unfold codeWord
    rw [hx, ← hxc]
    exact ol_extGl_letter hz x

namespace GradTab

variable (T : GradTab G R D z O Gs)

local notation "GL" => gl (extR G R D z O) (extD G R D z O)
local notation "TT" => genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))
local notation "dB" => BalObj.monoidalDagger (extA G R D z O)

/-- **The membership maps of the check of a legal rule** at the object of a code: the blocks of `N_r(X)` between
the presented wraps of `X` through the two strings with `B_r`. -/
def nMapsAt (x : Rule T.gc.Φ.n) (h : x.Legal T.gc.Φ) (c : ℕ) : List (MemMap G R D z O) :=
  memMaps (A := (flatW T.gc.ltr (x.lhs T.gc.Φ) (PObj.ofWord TT (codeWord G R D z c))).obj.tensor (T.gc.Rs.B x h))
    (B := (T.gc.Rs.B x h).tensor (flatW T.gc.ltr x.rhs (PObj.ofWord TT (codeWord G R D z c))).obj)
    (fun p => GradAll.fwS T.gc.ltr (PObj.ofWord TT (codeWord G R D z c)) (fun _ => 1) (x.lhs T.gc.Φ) p.1 *
      Real.sqrt ((T.gc.Rs.B x h).w p.2))
    (fun p => Real.sqrt ((T.gc.Rs.B x h).w p.1) *
      GradAll.fwS T.gc.ltr (PObj.ofWord TT (codeWord G R D z c)) (fun _ => 1) x.rhs p.2)
    ((T.gc.Rs.rd x h).N (real GL (codeWord G R D z c)))

/-- The membership maps of the checks of the listed rule codes at the codes of the shape. -/
def nMaps : List (MemMap G R D z O) :=
  (allRules T.fac).flatMap fun y => if hy : y ∈ allRules T.fac then
    (List.range ((bimDims G R D z).length + 1)).flatMap (T.nMapsAt (T.rule hy) (T.rule_legal hy)) else []

/-- **The membership maps of a listed critical overlap**: the blocks of the bent map of `M^† L` between the
presentations of the objects of the two complete reductions. -/
def ovlMapsOf (dd : OvlDec T.gc.Φ) : List (MemMap G R D z O) :=
  memMaps (A := (GradRd.flatPath T.gc.Rs (SPath.step dd.s₂ dd.J)).obj)
    (B := (GradRd.flatPath T.gc.Rs (SPath.step dd.s₁ dd.H)).obj.tensor (GradRd.flatPv T.gc.ltr dd.H.last).obj)
    (GradAll.pathS T.gc.Rs (SPath.step dd.s₂ dd.J))
    (fun p => GradAll.pathS T.gc.Rs (SPath.step dd.s₁ dd.H) p.1 * GradAll.pvS T.gc.ltr dd.H.last p.2)
    ((Spaces.Graded.strS T.gc.ltr dd.H.last).bend
      ((dB).adjoint ((SPath.step dd.s₂ dd.J).mapTo T.gc.Rs dd.hJ) ≫ (SPath.step dd.s₁ dd.H).mapTo T.gc.Rs rfl))

open Classical in
/-- The membership maps of the listed critical overlaps. -/
def ovlMaps : List (MemMap G R D z O) :=
  (overlaps T.fac).flatMap fun o => if h : ∃ dd : OvlDec T.gc.Φ, dd.Fits o then T.ovlMapsOf (Classical.choose h)
    else []

/-- **The membership maps of the projection check of an input letter** (Section 44): the blocks of the bent range
projection of `e_Z` between `A_Z` and `A_Z` with the presentation of `V V̄`. -/
def ansMapsAt (i : T.inp.ι) : List (MemMap G R D z O) :=
  memMaps (A := T.inp.A i) (B := (T.inp.A i).tensor (GradRd.flatPv T.gc.ltr (T.inp.v i)).obj)
    (fun u => Real.sqrt ((T.inp.A i).w u))
    (fun p => Real.sqrt ((T.inp.A i).w p.1) * GradAll.pvS T.gc.ltr (T.inp.v i) p.2)
    ((Spaces.Graded.strS T.gc.ltr (T.inp.v i)).bend ((dB).adjoint (T.inp.e i) ≫ T.inp.e i))

/-- The membership maps of the projection checks of the input letters. -/
def ansMaps : List (MemMap G R D z O) :=
  (List.range T.nZ).flatMap fun zi => if h : zi < T.nZ then T.ansMapsAt (T.eZ ⟨zi, h⟩) else []

/-- **The membership maps of the graded table**: every membership of its grading part reads one of these. -/
def memList : List (MemMap G R D z O) :=
  T.wrapBlocks ++ T.ruleBlocks ++ T.ansBlocks ++ T.letMaps ++ T.nMaps ++ T.ovlMaps ++ T.ansMaps

end GradTab

end Table

/-! ### The readings at a completion -/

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
local notation "TT" => genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))

include hN in
/-- **The memberships of the checks read listed maps.** -/
theorem rd_ruleNMems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) {r : RulC}
    (hr : r ∈ (GP).rules) :
    ∀ m ∈ ruleNMems (ltabOf (SS) (GP)) (GP).lets (GP).wraps (objCodes (SS)) (GP).fac r,
      ∃ μ ∈ T.nMaps, Rd m μ.2.2 := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have HB := T.rule_all hz sc s₀ A₀ hN ex ms
  have hV := H.tab
  have gw : ∀ W : Word (Bool ⊕ κ), GoodOb (extData G R D hz O).flatCat (nO (SS) (GP)) (real GL W) :=
    fun W => H.word.good_real hV.unit W
  rw [T.rules_gpartOf hz F.k N₀ ms] at hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  set x := T.rule hy with hxdef
  have hx : x.Legal T.gc.Φ := T.rule_legal hy
  have hcx : FactorsC.cr T.gc.Φ x = y := T.cr_rule hy
  intro m hm
  unfold ruleNMems at hm
  simp only [List.mem_flatMap] at hm
  obtain ⟨a, ha, hm⟩ := hm
  have ha' : a ≤ (bimDims G R D z).length := by
    have h1 : a < (SS).dims.length + 1 := List.mem_range.1 ha
    have : (SS).dims.length = (bimDims G R D z).length := by
      show s₀.dims.length = _; rw [hF.dims]
    omega
  have hl : rLhs (GP).fac (T.ruleEntry hz F.k N₀ y).1 = (x.lhs T.gc.Φ).map (FactorsC.cl T.gc.Φ) := by
    show rLhs (FactorsC.fac T.gc.Φ) y = _
    rw [← hcx]; exact FactorsC.rLhs_cr _ _
  have hrr : rRhs (T.ruleEntry hz F.k N₀ y).1 = x.rhs.map (FactorsC.cl T.gc.Φ) := by
    show rRhs y = _
    rw [← hcx]; exact FactorsC.rRhs_cr _ _
  have hol := ol_codeWord (O := O) hz ha'
  have gZ := gw (codeWord G R D z a)
  have hZ : GradAll.AllRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      [(ltabOf (SS) (GP)).tid [a]] (PObj.ofWord TT (codeWord G R D z a)) fun _ => 1 := by
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact ⟨(), by simpa using Reads.tid' hV gZ hol⟩
  have hWl := GradAll.LetAll.allRd_wrS H HA (PObj.ofWord TT (codeWord G R D z a)) gZ hZ (x.lhs T.gc.Φ)
  have hWr := GradAll.LetAll.allRd_wrS H HA (PObj.ofWord TT (codeWord G R D z a)) gZ hZ x.rhs
  have hB := HB x hx
  rw [hcx, T.ruleOf_gpart hz F.k N₀ ms hy] at hB
  have hn := HR.rd_nT H x hx gZ hol
  rw [hcx, T.ruleOf_gpart hz F.k N₀ ms hy] at hn
  have hl2 : rLhs (GP).fac y = (x.lhs T.gc.Φ).map (FactorsC.cl T.gc.Φ) := hl
  have hrr2 : rRhs y = x.rhs.map (FactorsC.cl T.gc.Φ) := hrr
  rw [hl, hrr] at hm
  rw [hl2, hrr2] at hn
  obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hWl hB (fun _ => gw _) (fun _ => gw _))
    (GradAll.AllRd.pairs hV hB hWr (fun _ => gw _) (fun _ => gw _)) hn m hm
  refine ⟨μ, List.mem_flatMap.2 ⟨y, hy, ?_⟩, h⟩
  simp only [hy, ↓reduceDIte]
  exact List.mem_flatMap.2 ⟨a, List.mem_range.2 (by omega), hμ⟩

include hN in
/-- **The memberships of the listed critical overlaps read listed maps** (Lemma 44.1). -/
theorem rd_ovlMem (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)} (ho : o ∈ overlaps (GP).fac) :
    ∀ m ∈ ovlMem (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac o, ∃ μ ∈ T.ovlMaps, Rd m μ.2.2 := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have HB := T.rule_all hz sc s₀ A₀ hN ex ms
  have hV := H.tab
  have gw : ∀ W : Word (Bool ⊕ κ), GoodOb (extData G R D hz O).flatCat (nO (SS) (GP)) (real GL W) :=
    fun W => H.word.good_real hV.unit W
  have hex := exists_ovlDec T.gc.Φ ho
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec hex
  set dd := Classical.choose hex
  have h2' : (overlapPaths (GP).fac o).1.1 = codesOf (SPath.step dd.s₁ dd.H) := h2
  have h3' : (overlapPaths (GP).fac o).2.1 = codesOf (SPath.step dd.s₂ dd.J) := h3
  have h4' : (overlapPaths (GP).fac o).1.2 = dd.H.last.map (FactorsC.cl T.gc.Φ) := h4
  intro m hm
  unfold ovlMem at hm
  simp only [] at hm
  rw [h2', h3', h4', h1] at hm
  have hM := GradAll.RuleAll.allRd_path H HA HR HB (SPath.step dd.s₂ dd.J)
  have hL := GradAll.RuleAll.allRd_path H HA HR HB (SPath.step dd.s₁ dd.H)
  have hP := GradAll.LetAll.allRd_pvT H HA dd.H.last
  obtain ⟨L1, -, -⟩ := HR.rd_pathT H (SPath.step dd.s₁ dd.H)
  obtain ⟨M1, -, M3⟩ := HR.rd_pathT H (SPath.step dd.s₂ dd.J)
  have gA := HR.good_obj H (SPath.step dd.s₂ dd.J)
  have gB := HR.good_obj H (SPath.step dd.s₁ dd.H)
  have hf := Reads.tcomp (Reads.tadj (GradRd.RuleRd.rd_mapTo (SPath.step dd.s₂ dd.J) dd.hJ M1))
    (GradRd.RuleRd.rd_mapTo (SPath.step dd.s₁ dd.H) rfl L1)
  have hb := H.rd_bendT dd.H.last gA gB M3.symm hf
  obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz hM (GradAll.AllRd.pairs hV hL hP (fun _ => gw _) (fun _ => gw _)) hb m hm
  refine ⟨μ, List.mem_flatMap.2 ⟨o, ho, ?_⟩, h⟩
  simp only [hex, ↓reduceDIte]
  exact hμ

include hN in
/-- **The memberships of the projection check of an input letter read listed maps** (Section 44). -/
theorem rd_ansProj (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) {a : AnsC}
    (ha : a ∈ (GP).ans) :
    ∀ m ∈ memsOf (presJ a.2.2.1) (pairsT (ltabOf (SS) (GP)) (presJ a.2.2.1)
        (pvT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (ansStr (GP).fac a.2.1)))
      (bendT (ltabOf (SS) (GP)) (strandOf (ltabOf (SS) (GP)) (GP).lets (ansStr (GP).fac a.2.1)) a.2.2.1.1
        (tcomp (tadj (ansE (ltabOf (SS) (GP)) (GP).lets (GP).fac a)) (ansE (ltabOf (SS) (GP)) (GP).lets (GP).fac a))),
      ∃ μ ∈ T.ansMaps, Rd m μ.2.2 := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have hV := H.tab
  have gw : ∀ W : Word (Bool ⊕ κ), GoodOb (extData G R D hz O).flatCat (nO (SS) (GP)) (real GL W) :=
    fun W => H.word.good_real hV.unit W
  rw [T.ans_gpartOf hz F.k N₀ ms] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  set i := T.eZ ⟨zi, hzi'⟩ with hidef
  have hval : (T.eZ.symm i).val = zi := by simp [hidef]
  have hA := T.in_all hz sc s₀ A₀ hN ex ms i
  rw [hval, T.entOf_gpart hz F.k N₀ ms hzi'] at hA
  have he := HI.e_rd i
  rw [hval, T.entOf_gpart hz F.k N₀ ms hzi'] at he
  have hstr : ansStr (GP).fac (T.ansEntry hz F.k N₀ zi).2.1 = (T.inp.v i).map (FactorsC.cl T.gc.Φ) := by
    simp only [ansEntry, hzi', ↓reduceDIte]
    exact (T.hv i).symm
  have hAol : (extData G R D hz O).flatCat.ol (T.inp.A i).X = (T.ansEntry hz F.k N₀ zi).2.2.1.1 := by
    show _ = (extData G R D hz O).flatCat.ol (T.ansA zi).X
    rw [T.ansA_of hzi']
  have gA := HI.A_good i
  have hP := GradAll.LetAll.allRd_pvT H HA (T.inp.v i)
  intro m hm
  rw [hstr] at hm
  have hb := H.rd_bendT (T.inp.v i) gA gA hAol (Reads.tcomp (Reads.tadj he) he)
  obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz hA (GradAll.AllRd.pairs hV hA hP (fun _ => gw _) (fun _ => gw _)) hb m hm
  refine ⟨μ, List.mem_flatMap.2 ⟨zi, hzi, ?_⟩, h⟩
  simp only [hzi', ↓reduceDIte]
  exact hμ

include hN in
/-- **Every membership required by the grading part reads a listed map.** -/
theorem rd_reqMems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ m ∈ reqMems (SS) (GP), ∃ μ ∈ T.memList, Rd m μ.2.2 := by
  intro m hm
  simp only [reqMems, List.mem_append, List.mem_flatMap, List.mem_range] at hm
  rcases hm with (((⟨li, hli, hm⟩ | ⟨r, hr, hm⟩) | ⟨r, hr, hm⟩) | ⟨o, ho, hm⟩)
  · rw [T.lets_gpartOf hz F.k N₀ ms, List.length_map] at hli
    rcases hm with hm | ⟨w, hw, hm⟩
    · obtain ⟨μ, hμ, h⟩ := T.rd_letMems hz sc hN ex ms hF hk hT hli m hm
      refine ⟨μ, ?_, h⟩
      unfold memList
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, List.getElem_mem hli, hμ⟩))))
    · split_ifs at hm with hwl
      · obtain ⟨μ, hμ, h⟩ := T.rd_wrapMems hz sc hN ex ms hw hwl m hm
        refine ⟨μ, ?_, h⟩
        unfold memList
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hμ)))))
      · simp at hm
  · obtain ⟨μ, hμ, h⟩ := T.rd_ruleMems hz sc hN ex ms hr m hm
    refine ⟨μ, ?_, h⟩
    unfold memList
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hμ)))))
  · obtain ⟨μ, hμ, h⟩ := T.rd_ruleNMems hz sc hN ex ms hF hk hT hr m hm
    refine ⟨μ, ?_, h⟩
    unfold memList
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hμ))
  · obtain ⟨μ, hμ, h⟩ := T.rd_ovlMem hz sc hN ex ms hF hk hT ho m hm
    refine ⟨μ, ?_, h⟩
    unfold memList
    exact List.mem_append_left _ (List.mem_append_right _ hμ)

include hN in
/-- **Every membership of the input letters reads a listed map.** -/
theorem rd_ansMems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) {a : AnsC}
    (ha : a ∈ (GP).ans) :
    ∀ m ∈ ansMems (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).fac a, ∃ μ ∈ T.memList, Rd m μ.2.2 := by
  intro m hm
  unfold ansMems at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨μ, hμ, h⟩ := T.rd_ansBlocks hz sc hN ex ms ha m hm
    refine ⟨μ, ?_, h⟩
    unfold memList
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hμ))))
  · obtain ⟨μ, hμ, h⟩ := T.rd_ansProj hz sc hN ex ms hF hk hT ha m hm
    refine ⟨μ, ?_, h⟩
    unfold memList
    exact List.mem_append_right _ hμ

end GradTab

end Read

end SymPlGH.Decision.Compile.Bal.OddCol
