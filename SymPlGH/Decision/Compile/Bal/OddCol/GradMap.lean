module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradRdInst
public import SymPlGH.Decision.Compile.Bal.Graded.OuterIdsHold

/-!
# The identities of the grading part of a graded table hold at a completion

Section 43 (maps are intertwiners; on **every** supplied bimodule the two units,
`L_aL_b=L_{ab}`, `R_aR_b=R_{ba}`, `L_aR_b=R_bL_a` and both star identities are checked on the basis), Section 44,
completeness direction. At a completion whose appended slots after `N₀` are those of a graded table
whose codes fit the letter
table:

* the map tests of the listed maps of the grading part hold (`idOK_slotsG`): the two cups of every grading letter, the
  summands of the presented wraps and of the objects `B_r`, and the isometries `R`;
* the words of the grading part pass (`wordsOK_gpart`);
* the identities of the rules (`idOK_ruleIds`: `B_r` presented, `R R^† = κ_r`, `κ_r κ_r⁻¹ = 1`), of the input
  letters (`idOK_ansIds`: `A_Z` presented, `e_Z e_Z^† = c_Z`, `c_Z c_Z⁻¹ = 1` and the map tests of the summands of `A_Z`
  and of `e_Z`) and of the outer letters (`idOK_outerIds`) hold, and so do all identities required by the grading part
  (`idOK_reqIds`).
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

section Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- Every wrapped object of a fitting table has at least one summand. -/
theorem card_wrapObj_pos (hT : T.Fits) (a : GLetter T.gc.Φ.n) (c : ℕ) : 0 < Fintype.card (T.wrapObj a c).ι := by
  unfold wrapObj
  split
  · exact Fintype.card_pos_iff.2 (hT.unitNe a)
  · exact Fintype.card_pos_iff.2 (hT.letterNe a _)

/-- The object of a listed rule is the object `B_r` of the corresponding legal rule. -/
theorem ruleB_of {y : RuleC} (hy : y ∈ allRules T.fac) : T.ruleB y = T.gc.Rs.B (T.rule hy) (T.rule_legal hy) := by
  unfold ruleB; simp only [hy, ↓reduceDIte]

/-- The scalar of a listed rule is the scalar `κ` of the corresponding legal rule. -/
theorem ruleK_of {y : RuleC} (hy : y ∈ allRules T.fac) : T.ruleK y = T.gc.Rs.κ (T.rule hy) (T.rule_legal hy) := by
  unfold ruleK; simp only [hy, ↓reduceDIte]

/-- The object `A` of the input letter numbered `zi` is the object `A` of the corresponding input. -/
theorem ansA_of {zi : ℕ} (h : zi < T.nZ) : T.ansA zi = T.inp.A (T.eZ ⟨zi, h⟩) := by
  unfold ansA; simp only [h, ↓reduceDIte]

/-- The scalar of an answer is the scalar of the corresponding input letter. -/
theorem ansC_of {zi : ℕ} (h : zi < T.nZ) : T.ansC zi = T.inp.c (T.eZ ⟨zi, h⟩) := by
  unfold ansC; simp only [h, ↓reduceDIte]

/-- The `li`-th letter entry of the grading part of the table is the entry of the `li`-th letter of
    the table. -/
theorem lets_getD (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC) {li : ℕ} (hli : li < T.lets.length) :
    (T.gpartOf hz k N₀ ms).lets.getD li default = T.letEntry k N₀ T.lets[li] := by
  rw [T.lets_gpartOf hz k N₀ ms, List.getD_eq_getElem _ _ (by simpa using hli), List.getElem_map]

/-- The wrap entries of a grading letter: the entry of the object code `c` is the presentation of its wrap. -/
theorem mem_wraps_gpart (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC) {w : WrapC}
    (hw : w ∈ (T.gpartOf hz k N₀ ms).wraps) :
    ∃ li, ∃ hli : li < T.lets.length, ∃ c ≤ (bimDims G R D z).length, w = (li, c,
      presSums (Db := extData G R D hz O) (T.wrapObj T.lets[li] c) (fun q => T.idx k N₀ (.wrapJ T.lets[li] c q))) := by
  rw [T.wraps_gpartOf hz k N₀ ms] at hw
  obtain ⟨p, hp, hwp⟩ := List.mem_flatMap.1 hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hwp
  rw [List.mem_zipIdx_iff_getElem?] at hp
  have hli : p.2 < T.lets.length := by
    by_contra h'
    rw [List.getElem?_eq_none (by omega)] at hp
    exact absurd hp (by simp)
  have hp1 : p.1 = T.lets[p.2] := by
    rw [List.getElem?_eq_getElem hli] at hp
    exact (Option.some_inj.1 hp).symm
  refine ⟨p.2, hli, c, by simpa [Nat.lt_succ_iff] using hc, ?_⟩
  rw [← hp1]

/-- Every summand listed by `presSums` comes from a summand of the presented object. -/
theorem mem_presSums {Db : BalData} {L : Type} {Lf : L → BalObj Db.A} {T' : WordCat Lf (BalObj.monoidalDagger Db.A)}
    (P : PObj T') (idx : ℕ → ℕ) {x : List ℕ × ℕ} (hx : x ∈ presSums (Db := Db) P idx) :
    ∃ q, ∃ hq : q < Fintype.card P.ι, x = (Db.flatCat.ol (real Lf (P.P (presNum (Db := Db) P ⟨q, hq⟩))), idx q) := by
  simp only [presSums, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q, hq, by simp [hq]⟩

variable (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))
local notation "Gd" => GoodOb (BalData.flatCat (extData G R D hz O)) (nO (SS) (GP))

include hN in
/-- **A listed slot reading a map between objects read by letters of the table passes its map test.** -/
theorem idOK_rdIds_of (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
    {X Y : BalObj (extA G R D z O)} {φ : X ⟶ Y} {lX lY : List ℕ} {k : ℕ} (hX : Gd X) (hY : Gd Y)
    (h : Rd (LTab.tslot lX lY k) φ) : ∀ e ∈ rdIds (ltabOf (SS) (GP)) lX lY k, (SS).IdOK (AA) e := by
  have hB := T.balFacts_gpart hz sc hN ex ms hF hk
  have hns := T.nsym_completion hz sc s₀ A₀ hN ex hF
  exact idOK_rdIds (hB.outerModel hns) (T.modelTab_gpart hz sc hN ex ms hF hk) (hB.tab_facts hns) hX hY
    h.1.symm h.2.1.symm h

include hN in
/-- The presented wrap of a grading letter at a code of the shape is read by letters of the table. -/
theorem good_wrapObj (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hT : T.Fits) (a : GLetter T.gc.Φ.n) {c : ℕ}
    (hc : c ≤ (bimDims G R D z).length) : Gd (T.wrapObj a c).X := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  refine GoodOb.of_ol (T.ol_wrapObj hz a F.k N₀ hc) (by simp [wrapL]) fun x hx => ?_
  rw [hO]
  simp only [wrapL, letEntry, lS, lSb, List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | rfl) | rfl
  · exact (hT.s a).1
  · omega
  · exact (hT.s a).2

include hN in
/-- **The map tests of the listed maps of the grading part hold** (Section 43, intertwiners). -/
theorem idOK_slotsG (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ x ∈ slotsG (SS) (GP), ∀ e ∈ rdIds (ltabOf (SS) (GP)) x.1 x.2.1 x.2.2, (SS).IdOK (AA) e := by
  have hV := T.modelTab_gpart hz sc hN ex ms hF hk
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have gu : Gd (𝟙_ (BalObj (extA G R D z O))) := GoodOb.unit hV.unit
  have gw : ∀ W : Word (Bool ⊕ κ), Gd (real (gl (extR G R D z O) (extD G R D z O)) W) :=
    fun W => H.word.good_real hV.unit W
  intro x hx
  simp only [slotsG, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ⟨li, hli, hx⟩ | ⟨r, hr, hx⟩
  · rw [T.lets_gpartOf hz F.k N₀ ms, List.length_map] at hli
    rw [T.lets_getD hz F.k N₀ ms hli] at hx
    rcases hx with (rfl | rfl) | ⟨w, hw, hx⟩
    · exact T.idOK_rdIds_of hz sc hN ex ms hF hk gu ((H.good_sb _).tensor (H.good_s _))
        (T.rd_cupT hz sc s₀ A₀ hN ex T.lets[li])
    · exact T.idOK_rdIds_of hz sc hN ex ms hF hk gu ((H.good_s _).tensor (H.good_sb _))
        (T.rd_cupRT hz sc s₀ A₀ hN ex T.lets[li])
    · split_ifs at hx with hwl
      · obtain ⟨li', hli', c, hc, rfl⟩ := T.mem_wraps_gpart hz F.k N₀ ms hw
        simp only at hwl
        subst hwl
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := mem_presSums (Db := extData G R D hz O) (T.wrapObj T.lets[li'] c) _ hy
        have h := T.reads_wrapJ hz sc s₀ A₀ hN ex T.lets[li'] hc q hq
        rw [T.ol_wrapObj hz T.lets[li'] F.k N₀ hc] at h
        exact T.idOK_rdIds_of hz sc hN ex ms hF hk (T.good_wrapObj hz sc hN ex ms hF hT _ hc) (gw _) h
      · simp at hx
  · rw [T.rules_gpartOf hz F.k N₀ ms] at hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    have gB : Gd (T.ruleB y).X := by rw [T.ruleB_of hy]; exact HR.B_good _ _
    rcases hx with hx | rfl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_presSums (Db := extData G R D hz O) (T.ruleB y) _ hp
      exact T.idOK_rdIds_of hz sc hN ex ms hF hk gB (gw _) (T.reads_ruleJ hz sc s₀ A₀ hN ex hy q hq)
    · have hR := HR.R_rd (T.rule hy) (T.rule_legal hy)
      rw [T.cr_rule hy, T.ruleOf_gpart hz F.k N₀ ms hy] at hR
      obtain ⟨-, -, gl1, -, -, -⟩ := H.rd_strand ((T.rule hy).lhs T.gc.Φ)
      obtain ⟨-, -, gr1, -, -, -⟩ := H.rd_strand (T.rule hy).rhs
      exact T.idOK_rdIds_of hz sc hN ex ms hF hk gl1 ((HR.B_good _ _).tensor gr1) hR

include hN in
/-- **The words of the grading part pass** (`wordsOK`): the presentations have summands on nonempty words, and the
letters of the objects `B_r` are codes of the letter table. -/
theorem wordsOK_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hT : T.Fits) :
    wordsOK (SS) (GP) = true := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  have hcat := T.catNonempty_completion hz sc s₀ A₀ hN ex hF
  unfold wordsOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcat ⊢
  refine ⟨⟨⟨T.nsym_completion hz sc s₀ A₀ hN ex hF, fun w hw => ?_⟩, fun r hr => ?_⟩, hcat⟩
  · obtain ⟨li, hli, c, hc, rfl⟩ := T.mem_wraps_gpart hz F.k N₀ ms hw
    refine ⟨by simpa [presSums] using T.card_wrapObj_pos hT _ c, fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_presSums (Db := extData G R D hz O) (T.wrapObj T.lets[li] c) _ hx
    exact List.length_pos_of_ne_nil (wflatU_ne_nil _)
  · rw [T.rules_gpartOf hz F.k N₀ ms] at hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    have hcard : 0 < Fintype.card (T.ruleB y).ι := by
      rw [T.ruleB_of hy]; exact Fintype.card_pos_iff.2 (hT.BNe _ _)
    refine ⟨⟨⟨List.length_pos_of_ne_nil (wflatU_ne_nil _), by simpa [ruleEntry, presC, presSums] using hcard⟩,
      fun x hx => ?_⟩, fun c hc => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := mem_presSums (Db := extData G R D hz O) (T.ruleB y) _ hx
      exact List.length_pos_of_ne_nil (wflatU_ne_nil _)
    · rw [hO]
      have hc' : c ∈ wflatU (T.ruleB y).X.word := hc
      rw [T.ruleB_of hy] at hc'
      exact hT.B _ _ c hc'

include hN in
/-- **The identities of the rules hold** (Section 44): `B_r` presented, `R R^† = κ_r` and `κ_r κ_r⁻¹ = 1`. -/
theorem idOK_ruleIds (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ r ∈ (GP).rules, ∀ e ∈ ruleIds (ltabOf (SS) (GP)) (GP).lets (GP).fac r, (SS).IdOK (AA) e := by
  have hV := T.modelTab_gpart hz sc hN ex ms hF hk
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  intro r hr e he
  rw [T.rules_gpartOf hz F.k N₀ ms] at hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  have gB : Gd (T.ruleB y).X := by rw [T.ruleB_of hy]; exact HR.B_good _ _
  have hκ : 0 < T.ruleK y := by rw [T.ruleK_of hy]; exact T.gc.Rs.κ_pos _ _
  simp only [ruleIds, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · have hcard : 0 < Fintype.card (T.ruleB y).ι := by
      rw [T.ruleB_of hy]; exact Fintype.card_pos_iff.2 (hT.BNe _ _)
    exact idOK_sumId hV (T.ruleB y) gB hcard _ (T.reads_ruleJ hz sc s₀ A₀ hN ex hy)
  · have hR := HR.R_rd (T.rule hy) (T.rule_legal hy)
    rw [T.cr_rule hy, T.ruleOf_gpart hz F.k N₀ ms hy] at hR
    obtain ⟨-, -, gl1, -, -, -⟩ := H.rd_strand ((T.rule hy).lhs T.gc.Φ)
    obtain ⟨l1, l2, l3⟩ := T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ruleK hy) rfl
    have h1 := Reads.tcomp hR (Reads.tadj hR)
    have h2 := Reads.tsmul (c := (T.ruleK y : ℂ)) l1 l2 (by rw [l3]; rfl) (Reads.tid' hV gl1 hR.1.symm)
    refine idOK_teq h1 h2 ?_
    rw [T.ruleK_of hy]
    exact T.gc.Rs.R_iso _ _
  · exact idOK_invId (by exact_mod_cast hκ.ne')
      (T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ruleK hy) rfl)
      (T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ruleKI hy) rfl)

include hN in
/-- **The identities of the input letters hold** (Section 44): `A_Z` presented, `e_Z e_Z^† = c_Z`, `c_Z c_Z⁻¹ = 1`,
and the map tests of the summands of `A_Z` and of `e_Z`. -/
theorem idOK_ansIds (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ a ∈ (GP).ans, ∀ e ∈ ansIds (ltabOf (SS) (GP)) (GP).lets (GP).fac a, (SS).IdOK (AA) e := by
  have hV := T.modelTab_gpart hz sc hN ex ms hF hk
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have gw : ∀ W : Word (Bool ⊕ κ), Gd (real (gl (extR G R D z O) (extD G R D z O)) W) :=
    fun W => H.word.good_real hV.unit W
  intro a ha e he
  rw [T.ans_gpartOf hz F.k N₀ ms] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  have hval : (T.eZ.symm (T.eZ ⟨zi, hzi'⟩)).val = zi := by simp
  have he_rd := HI.e_rd (T.eZ ⟨zi, hzi'⟩)
  rw [hval, T.entOf_gpart hz F.k N₀ ms hzi'] at he_rd
  have gA : Gd (T.ansA zi).X := by rw [T.ansA_of hzi']; exact HI.A_good _
  have gZ : Gd (T.inp.Z (T.eZ ⟨zi, hzi'⟩)) := HI.Z_good _
  have hc : 0 < T.ansC zi := by rw [T.ansC_of hzi']; exact T.inp.c_pos _
  simp only [ansIds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with ((rfl | rfl | rfl) | ⟨x, hx, he⟩) | he
  · have hcard : 0 < Fintype.card (T.ansA zi).ι := by
      rw [T.ansA_of hzi']; exact Fintype.card_pos_iff.2 (hT.ANe _)
    exact idOK_sumId hV (T.ansA zi) gA hcard _ (T.reads_ansJ hz sc s₀ A₀ hN ex hzi')
  · obtain ⟨l1, l2, l3⟩ := T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ansC hzi') rfl
    have h1 := Reads.tcomp he_rd (Reads.tadj he_rd)
    have h2 := Reads.tsmul (c := (T.ansC zi : ℂ)) l1 l2 (by rw [l3]; rfl) (Reads.tid' hV gZ he_rd.1.symm)
    refine idOK_teq h1 h2 ?_
    rw [T.ansC_of hzi']
    exact T.inp.e_iso _
  · exact idOK_invId (by exact_mod_cast hc.ne')
      (T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ansC hzi') rfl)
      (T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ansCI hzi') rfl)
  · obtain ⟨q, hq, rfl⟩ := mem_presSums (Db := extData G R D hz O) (T.ansA zi) _ hx
    exact T.idOK_rdIds_of hz sc hN ex ms hF hk gA (gw _) (T.reads_ansJ hz sc s₀ A₀ hN ex hzi' q hq) e he
  · obtain ⟨-, -, gv, -, -, -⟩ := H.rd_strand (T.inp.v (T.eZ ⟨zi, hzi'⟩))
    exact T.idOK_rdIds_of hz sc hN ex ms hF hk gZ ((HI.A_good _).tensor gv) he_rd e he

include hN in
/-- **The action identities of the outer letters hold** (Section 43): the outer letters are bimodules of the balanced
data. -/
theorem idOK_outerIds (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) :
    ∀ e ∈ (List.range (GP).outer.length).flatMap (fun m => outerIds (ltabOf (SS) (GP)) ((SS).dims.length + 1 + m)),
      (SS).IdOK (AA) e := by
  have hB := T.balFacts_gpart hz sc hN ex ms hF hk
  have hk' : 0 < (SS).kdim := by rw [show (SS).kdim = F.k from hF.kdim]; exact hk
  exact outerIdsAll_of_letterChecks (outerSizes_of_balFacts hB) (T.basisCols_gpart hz sc hN ex ms hF) hk'
    (actSizes_of_balFacts hB) fun m _ => Shape.letterChecks_of hB.actionChecks _

include hN in
/-- **The identities required by the grading part hold**: those of the grading letters and their wraps, of the outer
letters and of the rules. -/
theorem idOK_reqIds (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    ∀ e ∈ reqIds (SS) (GP), (SS).IdOK (AA) e := by
  have hV := T.modelTab_gpart hz sc hN ex ms hF hk
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  have hc : ∀ a, T.cS a + 1 ≤ nO (SS) (GP) ∧ T.cSb a + 1 ≤ nO (SS) (GP) := fun a => by rw [hO]; exact hT.s a
  have hTn : (bimDims G R D z).length ≤ nO (SS) (GP) := by rw [hO]; omega
  intro e he
  simp only [reqIds, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with (⟨li, hli, he⟩ | he) | ⟨r, hr, he⟩
  · rw [T.lets_gpartOf hz F.k N₀ ms, List.length_map] at hli
    rw [T.lets_getD hz F.k N₀ ms hli] at he
    rcases he with he | ⟨w, hw, he⟩
    · exact T.idOK_letIds hz sc s₀ A₀ hN ex ms hV hc _ e he
    · split_ifs at he with hwl
      · refine T.idOK_wrapIds hz sc s₀ A₀ hN ex ms hV hc hTn (fun a c => T.card_wrapObj_pos hT a c) _ w hw ?_ e he
        rw [hwl, T.lets_nodup.idxOf_getElem]
      · simp at he
  · obtain ⟨m, hm, he⟩ := he
    exact T.idOK_outerIds hz sc hN ex ms hF hk e (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, he⟩)
  · exact T.idOK_ruleIds hz sc hN ex ms hF hk hT r hr e he

end GradTab

end Map

end SymPlGH.Decision.Compile.Bal.OddCol
