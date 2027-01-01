module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradAllInst
public import SymPlGH.Decision.Compile.Bal.OddCol.GradWit

/-!
# The memberships of the grading letters and the blocks of the presentations at a completion

Section 43 (a range is given by an isometry `j` into a sum of words, and `jj^*` is checked in the indicated
space) and Section 44 (membership of `ρ_A = q_{A,1}`, `ℓ_A = q_{1,A}` on this list; the wraps of the
generating arrows and the second cup), completeness direction. At a completion whose appended slots after `N₀` are
those of a graded table, every membership of the grading part reads an explicit map between two words of the
alphabet, fixed by the table before the shape:

* the maps of the blocks of a map between two presented objects, over all pairs of summands (`memMaps`), and of the
  range projection of a presented object (`blockMaps`);
* the memberships of the blocks of the presented wraps, of the objects `B_r` and of the objects `A_Z` read blocks of
  their presentations (`rd_wrapMems`, `rd_ruleMems`, `rd_ansBlocks`);
* the memberships of a grading letter (`rd_letMems`) read the blocks of its outside actions at the unit and at the
  letters, of the wraps of the listed generators moved to right-nested words, and of its second cup (`letMapsAt`).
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

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

local notation "TT" => genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))

/-- **The blocks of a map between two presented objects** as membership maps, over all pairs of summands. -/
def memMaps {A B : PObj TT} (cA : A.ι → ℝ) (cB : B.ι → ℝ) (φ : A.X ⟶ B.X) : List (MemMap G R D z O) :=
  (Finset.univ : Finset (A.ι × B.ι)).toList.map fun p => ⟨A.P p.1, B.P p.2, GradAll.memMap cA cB φ p.1 p.2⟩

/-- The membership map of `φ` at the summands `qa`, `qb` lies in the list of membership maps. -/
theorem mem_memMaps {A B : PObj TT} (cA : A.ι → ℝ) (cB : B.ι → ℝ) (φ : A.X ⟶ B.X) (qa : A.ι) (qb : B.ι) :
    (⟨A.P qa, B.P qb, GradAll.memMap cA cB φ qa qb⟩ : MemMap G R D z O) ∈ memMaps cA cB φ :=
  List.mem_map.2 ⟨(qa, qb), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩

/-- **The blocks of the range projection of a presented object** as membership maps. -/
def blockMaps {P : PObj TT} (c : P.ι → ℝ) : List (MemMap G R D z O) :=
  (Finset.univ : Finset (P.ι × P.ι)).toList.map fun p => ⟨P.P p.1, P.P p.2, GradAll.blockMap c p.1 p.2⟩

/-- Every block map of a presented object is a listed block map. -/
theorem mem_blockMaps {P : PObj TT} (c : P.ι → ℝ) (qa qb : P.ι) :
    (⟨P.P qa, P.P qb, GradAll.blockMap c qa qb⟩ : MemMap G R D z O) ∈ blockMaps c :=
  List.mem_map.2 ⟨(qa, qb), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩

variable (hz : 𝟙 z = 0) {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- Every membership of a map read in two lists of forms reads one of its listed blocks. -/
theorem rd_memsOf_maps {A B : PObj TT} {LA LB : List TM} {cA : A.ι → ℝ} {cB : B.ι → ℝ}
    (hA : GradAll.AllRd (extData G R D hz O).flatCat mat rows cols LA A cA)
    (hB : GradAll.AllRd (extData G R D hz O).flatCat mat rows cols LB B cB) {f : TM} {φ : A.X ⟶ B.X}
    (hf : Reads (extData G R D hz O).flatCat mat rows cols f φ) :
    ∀ m ∈ memsOf LA LB f, ∃ μ ∈ memMaps cA cB φ, Reads (extData G R D hz O).flatCat mat rows cols m μ.2.2 := by
  intro m hm
  obtain ⟨qa, qb, h⟩ := GradAll.rd_memsOf hA hB hf m hm
  exact ⟨_, mem_memMaps cA cB φ qa qb, h⟩

/-- Every membership of a block of a range projection reads one of its listed blocks. -/
theorem rd_blockMems_maps {P : PObj TT} {L : List TM} {c : P.ι → ℝ}
    (hP : GradAll.AllRd (extData G R D hz O).flatCat mat rows cols L P c) :
    ∀ m ∈ blockMems L, ∃ μ ∈ blockMaps c, Reads (extData G R D hz O).flatCat mat rows cols m μ.2.2 := by
  intro m hm
  obtain ⟨qa, qb, h⟩ := GradAll.rd_blockMems hP m hm
  exact ⟨_, mem_blockMaps c qa qb, h⟩

end Lists

/-! ### The membership maps of a graded table -/

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

local notation "GL" => gl (extR G R D z O) (extD G R D z O)

/-- **The blocks of the presented wraps** of the grading letters at the codes of the shape. -/
def wrapBlocks : List (MemMap G R D z O) :=
  T.lets.flatMap fun a => (List.range ((bimDims G R D z).length + 1)).flatMap fun c =>
    blockMaps fun u => Real.sqrt ((T.wrapObj a c).w u)

/-- **The blocks of the objects `B_r`** of the listed rule codes. -/
def ruleBlocks : List (MemMap G R D z O) :=
  (allRules T.fac).flatMap fun x => blockMaps fun u => Real.sqrt ((T.ruleB x).w u)

/-- **The blocks of the objects `A_Z`** of the input letters. -/
def ansBlocks : List (MemMap G R D z O) :=
  (List.range T.nZ).flatMap fun zi => blockMaps fun u => Real.sqrt ((T.ansA zi).w u)

/-- **The membership maps of a grading letter** (Section 44): the blocks of the outside actions at the unit and at
the letters, of the wraps of the listed generators between the presented wraps of the right-nested words, and of the
second cup. -/
def letMapsAt (a : GLetter T.gc.Φ.n) : List (MemMap G R D z O) :=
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
    (extGens G R D z O Gs).flatMap (fun g =>
      memMaps (A := ((T.gc.ltr a).W.wp (T.gc.ltr a).hW (rnest (leaves g.1))).1.obj)
        (B := ((T.gc.ltr a).W.wp (T.gc.ltr a).hW (rnest (leaves g.2.1))).1.obj)
        (GradAll.wpS (T.gc.ltr a).W (T.gc.ltr a).hW (leaves g.1))
        (GradAll.wpS (T.gc.ltr a).W (T.gc.ltr a).hW (leaves g.2.1))
        ((T.gc.ltr a).g.Fm (toNest GL g.1).inv ≫ (T.gc.ltr a).g.Fm g.2.2 ≫
          (T.gc.ltr a).g.Fm (toNest GL g.2.1).hom)) ++
    memMaps (A := PObj.ofWord _ .empty) (B := (T.gc.ltr a).W.unit.obj) (fun _ => 1)
      (fun u => Real.sqrt ((T.gc.ltr a).W.unit.w u))
      ((T.gc.ltr a).cupR ≫ (T.gc.ltr a).g.s ◁ (λ_ (T.gc.ltr a).g.sb).inv)

/-- The membership maps of all grading letters. -/
def letMaps : List (MemMap G R D z O) := T.lets.flatMap T.letMapsAt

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

include hN in
/-- **The memberships of the blocks of the presented wraps read listed blocks.** -/
theorem rd_wrapMems {w : WrapC} (hw : w ∈ (GP).wraps) {li : ℕ} (hwl : w.1 = li) :
    ∀ m ∈ wrapMems ((GP).lets.getD li default) w, ∃ μ ∈ T.wrapBlocks, Rd m μ.2.2 := by
  obtain ⟨li', hli', c, hc, rfl⟩ := T.mem_wraps_gpart hz F.k N₀ ms hw
  simp only at hwl
  subst hwl
  rw [T.lets_getD hz F.k N₀ ms hli']
  intro m hm
  unfold wrapMems at hm
  simp only at hm
  rw [← T.ol_wrapObj hz T.lets[li'] F.k N₀ hc] at hm
  have hA := allRd_presJs (Db := extData G R D hz O) (T.wrapObj T.lets[li'] c) _
    (T.reads_wrapJ hz sc s₀ A₀ hN ex T.lets[li'] hc)
  obtain ⟨μ, hμ, h⟩ := rd_blockMems_maps hz hA m hm
  refine ⟨μ, ?_, h⟩
  exact List.mem_flatMap.2 ⟨_, List.getElem_mem hli', List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega), hμ⟩⟩

include hN in
/-- **The memberships of the blocks of the objects `B_r` read listed blocks.** -/
theorem rd_ruleMems {r : RulC} (hr : r ∈ (GP).rules) : ∀ m ∈ ruleMems r, ∃ μ ∈ T.ruleBlocks, Rd m μ.2.2 := by
  rw [T.rules_gpartOf hz F.k N₀ ms] at hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  intro m hm
  have hA := allRd_presJs (Db := extData G R D hz O) (T.ruleB y) _ (T.reads_ruleJ hz sc s₀ A₀ hN ex hy)
  obtain ⟨μ, hμ, h⟩ := rd_blockMems_maps hz hA m hm
  exact ⟨μ, List.mem_flatMap.2 ⟨y, hy, hμ⟩, h⟩

include hN in
/-- **The memberships of the blocks of the objects `A_Z` read listed blocks.** -/
theorem rd_ansBlocks {a : AnsC} (ha : a ∈ (GP).ans) :
    ∀ m ∈ blockMems (presJ a.2.2.1), ∃ μ ∈ T.ansBlocks, Rd m μ.2.2 := by
  rw [T.ans_gpartOf hz F.k N₀ ms] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  intro m hm
  have hA := allRd_presJs (Db := extData G R D hz O) (T.ansA zi) _ (T.reads_ansJ hz sc s₀ A₀ hN ex hzi')
  obtain ⟨μ, hμ, h⟩ := rd_blockMems_maps hz hA m hm
  exact ⟨μ, List.mem_flatMap.2 ⟨zi, hzi, hμ⟩, h⟩

include hN in
/-- **The memberships of a grading letter read its listed membership maps** (Section 44). -/
theorem rd_letMems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) {li : ℕ}
    (hli : li < T.lets.length) :
    ∀ m ∈ letMems (ltabOf (SS) (GP)) ((GP).lets.getD li default) (GP).wraps li (objCodes (SS)) (SS).catGens,
      ∃ μ ∈ T.letMapsAt T.lets[li], Rd m μ.2.2 := by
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
  simp only [letMems, List.mem_append, List.mem_flatMap] at hm
  rcases hm with (((hm | hm) | ⟨c, hc, hm⟩) | ⟨e, he, hm⟩) | hm
  · have hf := rd_rhoT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup hu
    rw [ol_unit_zero hV] at hf
    obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hU hU (fun _ => gw _) (fun _ => gw _)) hU hf m hm
    exact ⟨μ, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hμ))), h⟩
  · have hf := rd_ellT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup hu
    rw [ol_unit_zero hV] at hf
    obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hU hU (fun _ => gw _) (fun _ => gw _)) hU hf m hm
    exact ⟨μ, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hμ))), h⟩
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
      refine ⟨μ, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), h⟩
      exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 (Finset.mem_univ x), List.mem_append_left _ hμ⟩
    · have hf := rd_ellT hV _ (T.gc.ltr T.lets[li]).g hs hsb hcode hcup gx
      rw [hlx] at hf
      obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz (GradAll.AllRd.pairs hV hU (hL x) (fun _ => gw _) (fun _ => gw _))
        (hL x) hf m hm
      refine ⟨μ, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), h⟩
      exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 (Finset.mem_univ x), List.mem_append_right _ hμ⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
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
    refine ⟨μ, List.mem_append_left _ (List.mem_append_right _ ?_), h⟩
    exact List.mem_flatMap.2 ⟨_, List.getElem_mem hi', hμ⟩
  · have hf := Reads.tcomp hcup_r (Reads.twl' hV gs hs (Reads.tlam_i' hV gsb hsb) (hu.tensor gsb))
    obtain ⟨μ, hμ, h⟩ := rd_memsOf_maps hz
      (GradAll.AllRd.unit (G := listedGens (extGens G R D z O Gs)) hV) hU hf m hm
    exact ⟨μ, List.mem_append_right _ hμ, h⟩

end GradTab

end Read

end SymPlGH.Decision.Compile.Bal.OddCol
