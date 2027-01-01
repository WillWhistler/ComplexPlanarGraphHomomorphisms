module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradChk
public import SymPlGH.Decision.Compile.Bal.Graded.GradReadsIn
public import SymPlGH.Decision.Compile.Bal.Graded.BrComb

/-!
# The graded data of a graded table read at a completion

Section 44, completeness direction. At a completion whose appended slots after `N₀` are
those of a graded table whose codes fit the letter table (`GradTab.Fits`), the graded data of the table are read by the
entries of its grading part:

* the letters of the alphabet as single codes (`wordRd`);
* the grading letters (`let_rd`): their objects by the codes of their entries, their cups by the cup slots, and every
  summand of their presented wraps, up to the positive scalar `√w`, by a presenting form of the wrap entry;
* the rules (`rule_rd`): the objects `B_r` with the letter lists of their entries (`ruleOf_gpart`, `ruleB_eq`), every
  summand up to `√w`, and the isometries `R` by their slots;
* the input letters (`in_rd`): their objects, the objects `A_Z` with every summand up to `√w`, the strings of their
  labels and the embeddings `e_Z` by their slots;
* the bridges (`brg_rd`): the carriers `W`, `Wᵛ` of the original problem as the first two outer letters, the objects
  `D_i`, `D'_i` by the codes of their entries and the isometries `a_i` by their slots.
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

section Entries

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The codes of a graded table fit the letter table** of its grading part with the outer letters `O`: the
grading letters, the objects `B_r`, the input objects and the objects `A_Z` are words of the letters of the shape
and of the outer letters, the bridges are such letters, and the carriers of the original problem are the first two
outer letters; every presented object has a summand, and there is a bridge. -/
structure GradTab.Fits (T : GradTab G R D z O Gs) : Prop where
  s : ∀ a, T.cS a + 1 ≤ (bimDims G R D z).length + O.length ∧ T.cSb a + 1 ≤ (bimDims G R D z).length + O.length
  B : ∀ x h, ∀ c ∈ wflatU (T.gc.Rs.B x h).X.word, c ≤ (bimDims G R D z).length + O.length
  Z : ∀ i, ∀ c ∈ wflatU (T.inp.Z i).word, c ≤ (bimDims G R D z).length + O.length
  A : ∀ i, ∀ c ∈ wflatU (T.inp.A i).X.word, c ≤ (bimDims G R D z).length + O.length
  D : ∀ i, T.cD i + 1 ≤ (bimDims G R D z).length + O.length ∧ T.cD' i + 1 ≤ (bimDims G R D z).length + O.length
  two : 2 ≤ O.length
  unitNe : ∀ a, Nonempty (T.gc.ltr a).W.unit.ι
  letterNe : ∀ a x, Nonempty ((T.gc.ltr a).W.letter x).ι
  BNe : ∀ x h, Nonempty (T.gc.Rs.B x h).ι
  ANe : ∀ i, Nonempty (T.inp.A i).ι
  nI : 0 < T.nI

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- The slot of a rule inclusion item is the slot of the weighted inclusion of that summand. -/
theorem slotOf_ruleJ {x : RuleC} {q : ℕ} (hq : q < Fintype.card (T.ruleB x).ι) :
    T.slotOf hz (.ruleJ x q) = mapSlot (extData G R D hz O) (presWj (Db := extData G R D hz O) (T.ruleB x)
      (presNum (Db := extData G R D hz O) (T.ruleB x) ⟨q, hq⟩)) := by
  simp [slotOf, presSlot, hq]

/-- The slot of an answer inclusion item is the slot of the weighted inclusion of that summand. -/
theorem slotOf_ansJ {zi q : ℕ} (hq : q < Fintype.card (T.ansA zi).ι) :
    T.slotOf hz (.ansJ zi q) = mapSlot (extData G R D hz O) (presWj (Db := extData G R D hz O) (T.ansA zi)
      (presNum (Db := extData G R D hz O) (T.ansA zi) ⟨q, hq⟩)) := by
  simp [slotOf, presSlot, hq]

/-- The slot of a rule map item is the slot of the map of the legal rule. -/
theorem slotOf_ruleR {x : RuleC} (hx : x ∈ allRules T.fac) :
    T.slotOf hz (.ruleR x) = mapSlot (extData G R D hz O) (T.gc.Rs.R (T.rule hx) (T.rule_legal hx)) := by
  simp [slotOf, hx]

/-- The slot of an answer map item is the slot of the map of the input letter. -/
theorem slotOf_ansE {zi : ℕ} (hzi : zi < T.nZ) :
    T.slotOf hz (.ansE zi) = mapSlot (extData G R D hz O) (T.inp.e (T.eZ ⟨zi, hzi⟩)) := by
  simp [slotOf, hzi]

/-- **The entry of a rule code** in the grading part: the code, the presentation of `B_r` with its summand slots,
and the slots of `R`, `κ_r` and `κ_r⁻¹`. -/
def ruleEntry (k N₀ : ℕ) (x : RuleC) : RulC :=
  (x, presC (Db := extData G R D hz O) (T.ruleB x) (fun q => T.idx k N₀ (.ruleJ x q)), T.idx k N₀ (.ruleR x),
    T.idx k N₀ (.ruleK x), T.idx k N₀ (.ruleKI x))

/-- The rule entries of the grading part of the table are the entries of the enumerated rules. -/
theorem rules_gpartOf (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).rules = (allRules T.fac).map (T.ruleEntry hz k N₀) := rfl

/-- **The entry of a listed rule code is found by its code.** -/
theorem ruleOf_gpart (k N₀ : ℕ) (ms : List MemC) {x : RuleC} (hx : x ∈ allRules T.fac) :
    ruleOf (T.gpartOf hz k N₀ ms).rules x = T.ruleEntry hz k N₀ x := by
  unfold ruleOf
  rw [rules_gpartOf]
  have h : ((allRules T.fac).map (T.ruleEntry hz k N₀)).find? (fun y => decide (y.1 = x)) =
      some (T.ruleEntry hz k N₀ x) := by
    refine find?_of_unique (List.mem_map.2 ⟨x, hx, rfl⟩) (by simp [ruleEntry]) ?_
    intro y hy hp
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy
    simp only [ruleEntry] at hp
    rw [of_decide_eq_true hp]
  rw [h]
  rfl

/-- **The object `B_r` of the code of a legal rule** is the object of the rule. -/
theorem ruleB_eq {x : Rule T.gc.Φ.n} (h : x.Legal T.gc.Φ) :
    T.ruleB (FactorsC.cr T.gc.Φ x) = T.gc.Rs.B x h := by
  have hx := FactorsC.cr_mem_allRules T.gc.Φ h
  have e : T.rule hx = x := cr_injective T.gc.Φ (T.cr_rule hx)
  have key : ∀ (y : Rule T.gc.Φ.n) (hy : y.Legal T.gc.Φ), y = x → T.gc.Rs.B y hy = T.gc.Rs.B x h := by
    rintro y hy rfl; rfl
  unfold ruleB
  simp only [hx, ↓reduceDIte]
  exact key _ _ e

/-- **The entry of the input letter number `zi`** in the grading part: the letter list of its object, the
exponents of its label, the presentation of `A_Z` with its summand slots, and the slots of `e_Z`, `c_Z` and
`c_Z⁻¹`. -/
def ansEntry (k N₀ zi : ℕ) : AnsC :=
  (if h : zi < T.nZ then (extData G R D hz O).flatCat.ol (T.inp.Z (T.eZ ⟨zi, h⟩)) else [],
    if h : zi < T.nZ then T.exps (T.eZ ⟨zi, h⟩) else [],
    presC (Db := extData G R D hz O) (T.ansA zi) (fun q => T.idx k N₀ (.ansJ zi q)),
    T.idx k N₀ (.ansE zi), T.idx k N₀ (.ansC zi), T.idx k N₀ (.ansCI zi))

/-- The input entries of the grading part of the table are the entries of the input letters
    numbered below `nZ`. -/
theorem ans_gpartOf (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).ans = (List.range T.nZ).map (T.ansEntry hz k N₀) := rfl

/-- Looking up input `zi` in the grading part of the table gives its input entry. -/
theorem entOf_gpart (k N₀ : ℕ) (ms : List MemC) {zi : ℕ} (h : zi < T.nZ) :
    entOf (T.gpartOf hz k N₀ ms).ans zi = T.ansEntry hz k N₀ zi := by
  rw [ans_gpartOf]
  unfold entOf
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

/-- The enumeration of the input letters composed with its inverse is the identity. -/
theorem eZ_val (i : T.inp.ι) : T.eZ ⟨(T.eZ.symm i).val, (T.eZ.symm i).isLt⟩ = i := by simp

/-- The object `A_Z` of the number of an input letter is its object. -/
theorem ansA_eq (i : T.inp.ι) : T.ansA (T.eZ.symm i).val = T.inp.A i := by
  unfold ansA
  simp only [(T.eZ.symm i).isLt, ↓reduceDIte, T.eZ_val]

/-- Renumbering a bridge index and numbering it back gives it again. -/
theorem eI_val (i : T.br.I) : T.eI ⟨(T.eI.symm i).val, (T.eI.symm i).isLt⟩ = i := by simp

end GradTab

end Entries

/-! ### The listed maps at a completion -/

section Read

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot}
  {N₀ : ℕ} (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok))
include hN

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

/-- **The summand slots of an object `B_r` read its weighted presenting maps.** -/
theorem reads_ruleJ {x : RuleC} (hx : x ∈ allRules T.fac) (q : ℕ) (hq : q < Fintype.card (T.ruleB x).ι) :
    Rd (LTab.tslot ((extData G R D hz O).flatCat.ol (T.ruleB x).X)
      ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
        ((T.ruleB x).P (presNum (Db := extData G R D hz O) (T.ruleB x) ⟨q, hq⟩))))
        (T.idx F.k N₀ (.ruleJ x q)))
      (presWj (Db := extData G R D hz O) (T.ruleB x) (presNum (Db := extData G R D hz O) (T.ruleB x) ⟨q, hq⟩)) :=
  T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ruleJ hx hq) _ (T.slotOf_ruleJ hz hq)

/-- **The summand slots of an object `A_Z` read its weighted presenting maps.** -/
theorem reads_ansJ {zi : ℕ} (hzi : zi < T.nZ) (q : ℕ) (hq : q < Fintype.card (T.ansA zi).ι) :
    Rd (LTab.tslot ((extData G R D hz O).flatCat.ol (T.ansA zi).X)
      ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
        ((T.ansA zi).P (presNum (Db := extData G R D hz O) (T.ansA zi) ⟨q, hq⟩))))
        (T.idx F.k N₀ (.ansJ zi q)))
      (presWj (Db := extData G R D hz O) (T.ansA zi) (presNum (Db := extData G R D hz O) (T.ansA zi) ⟨q, hq⟩)) :=
  T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ansJ hzi hq) _ (T.slotOf_ansJ hz hq)

end GradTab

end Read

/-! ### The bundles of readings at a completion -/

section Bundles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

variable (G R D z) in
/-- **The codes of the carriers** of the original problem: `W`, `Wᵛ` are the first two outer letters. -/
def carrierCode : Bool ⊕ Empty → ℕ
  | .inl b => (bimDims G R D z).length + 1 + b.toNat
  | .inr e => e.elim

variable (O) in
/-- **The letters of the alphabet are read as single codes** at a letter table whose codes include the letters of
the shape. -/
theorem wordRd_ext (hz : 𝟙 z = 0) {s : Shape} {g : GPart} (hd : (bimDims G R D z).length ≤ nO s g) :
    GradRd.WordRd (extData G R D hz O).flatCat (nO s g) (extR G R D z O) (extD G R D z O)
      (fun x => lcode (bimE G R D z) x + 1) :=
  ⟨fun x => ol_extGl_letter hz x,
    fun x => le_trans (gcodes_le_bimDims G R D (.letter x) _ (by simp [gcodes, leaves])) hd⟩

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms

include hN in
/-- **The grading letters of the table are read** by the letter and wrap entries of the grading part. -/
theorem let_rd (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    GradRd.LetRd GradRd.posSub (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS))
      (Shape.cols (SS)) (ltabOf (SS) (GP)) (nO (SS) (GP)) (fun x => lcode (bimE G R D z) x + 1) (GP).lets
      (GP).wraps T.gc.ltr := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  refine ⟨T.modelTab_gpart hz sc hN ex ms hF hk, wordRd_ext O hz (by rw [hO]; omega), fun a => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_, fun a => ?_, fun a u => ?_, fun a x u => ?_⟩
  · rw [T.letOf_gpart hz F.k N₀ ms a]; exact T.ol_s hz a F.k N₀
  · rw [T.letOf_gpart hz F.k N₀ ms a]; exact T.ol_sb hz a F.k N₀
  · rw [T.letOf_gpart hz F.k N₀ ms a, hO]; exact hT.s a
  · rw [T.letOf_gpart hz F.k N₀ ms a]; exact T.rd_cupT hz sc s₀ A₀ hN ex a
  · rw [T.letOf_gpart hz F.k N₀ ms a]; exact T.rd_cupRT hz sc s₀ A₀ hN ex a
  · obtain ⟨t, ht, c, hc, h⟩ := T.rdS_wrap hz sc s₀ A₀ hN ex ms a (c := 0) (Nat.zero_le _) u
    exact ⟨t, ht, c, GradRd.mem_posSub.2 hc, h⟩
  · have hc : lcode (bimE G R D z) x + 1 ≤ (bimDims G R D z).length :=
      gcodes_le_bimDims G R D (.letter x) _ (by simp [gcodes, leaves])
    have key : ∀ (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
        (_ : T.wrapObj a (lcode (bimE G R D z) x + 1) = P) (u : P.ι),
        GradRd.RdIn GradRd.posSub (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS))
          (Shape.cols (SS)) (jW (letOf (GP).lets (FactorsC.cl T.gc.Φ a)) (GP).wraps
            (letIdx (GP).lets (FactorsC.cl T.gc.Φ a)) (lcode (bimE G R D z) x + 1)) (P.j u) := by
      intro P hP u
      subst hP
      obtain ⟨t, ht, c, hc', h⟩ := T.rdS_wrap hz sc s₀ A₀ hN ex ms a hc u
      exact ⟨t, ht, c, GradRd.mem_posSub.2 hc', h⟩
    exact key _ (T.wrapObj_of a (objLetter_lcode _ x)) u

include hN in
/-- **The rules of the table are read** by the rule entries of the grading part. -/
theorem rule_rd (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hT : T.Fits) {S : Submonoid ℝ}
    (H : GradRd.LetRd S (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (ltabOf (SS) (GP)) (nO (SS) (GP)) (fun x => lcode (bimE G R D z) x + 1) (GP).lets (GP).wraps T.gc.ltr) :
    GradRd.RuleRd GradRd.posSub (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS))
      (Shape.cols (SS)) (ltabOf (SS) (GP)) (nO (SS) (GP)) (GP).lets (GP).fac (GP).rules T.gc.Rs := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  refine ⟨rfl, fun x h => ?_, fun x h => ?_, fun x h u => ?_, fun x h => ?_⟩
  · rw [T.ruleOf_gpart hz F.k N₀ ms (FactorsC.cr_mem_allRules T.gc.Φ h)]
    show (extData G R D hz O).flatCat.ol (T.gc.Rs.B x h).X = (extData G R D hz O).flatCat.ol (T.ruleB _).X
    rw [T.ruleB_eq h]
  · exact GoodOb.of_ol rfl (wflatU_ne_nil _) fun c hc => by rw [hO]; exact hT.B x h c hc
  · have hx := FactorsC.cr_mem_allRules T.gc.Φ h
    rw [T.ruleOf_gpart hz F.k N₀ ms hx]
    have key : ∀ (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
        (_ : T.ruleB (FactorsC.cr T.gc.Φ x) = P) (u : P.ι),
        GradRd.RdIn GradRd.posSub (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS))
          (Shape.cols (SS)) (presJ (T.ruleEntry hz F.k N₀ (FactorsC.cr T.gc.Φ x)).2.1) (P.j u) := by
      intro P hP u
      subst hP
      obtain ⟨t, ht, c, hc, hr⟩ := rdS_pres (Db := extData G R D hz O) (T.ruleB (FactorsC.cr T.gc.Φ x))
        (fun q => T.idx F.k N₀ (.ruleJ (FactorsC.cr T.gc.Φ x) q)) (T.reads_ruleJ hz sc s₀ A₀ hN ex hx) u
      exact ⟨t, ht, c, GradRd.mem_posSub.2 hc, hr⟩
    exact key _ (T.ruleB_eq h) u
  · have hx := FactorsC.cr_mem_allRules T.gc.Φ h
    rw [T.ruleOf_gpart hz F.k N₀ ms hx]
    have hr := T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ruleR hx) _ (T.slotOf_ruleR hz hx)
    have key : ∀ (y : Rule T.gc.Φ.n) (hy : y.Legal T.gc.Φ), y = x →
        Reads (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
          (LTab.tslot (wflatU (Spaces.Graded.strS T.gc.ltr (y.lhs T.gc.Φ)).V.word)
            (wflatU ((T.gc.Rs.B y hy).X ⊗ (Spaces.Graded.strS T.gc.ltr y.rhs).V).word)
            (T.idx F.k N₀ (.ruleR (FactorsC.cr T.gc.Φ x)))) (T.gc.Rs.R y hy) →
        Reads (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
          (LTab.tslot (wflatU (Spaces.Graded.strS T.gc.ltr (x.lhs T.gc.Φ)).V.word)
            (wflatU ((T.gc.Rs.B x h).X ⊗ (Spaces.Graded.strS T.gc.ltr x.rhs).V).word)
            (T.idx F.k N₀ (.ruleR (FactorsC.cr T.gc.Φ x)))) (T.gc.Rs.R x h) := by
      rintro y hy rfl hr; exact hr
    have hR := key _ _ (cr_injective T.gc.Φ (T.cr_rule hx)) hr
    obtain ⟨hl, -⟩ := H.rd_strand (x.lhs T.gc.Φ)
    obtain ⟨hr1, -⟩ := H.rd_strand x.rhs
    have e1 : wflatU (Spaces.Graded.strS T.gc.ltr (x.lhs T.gc.Φ)).V.word =
        (strandOf (ltabOf (SS) (GP)) (GP).lets (rLhs (GP).fac (FactorsC.cr T.gc.Φ x))).1 := by
      rw [show (GP).fac = FactorsC.fac T.gc.Φ from rfl, FactorsC.rLhs_cr]; exact hl
    have e2 : wflatU ((T.gc.Rs.B x h).X ⊗ (Spaces.Graded.strS T.gc.ltr x.rhs).V).word =
        (extData G R D hz O).flatCat.ol (T.ruleB (FactorsC.cr T.gc.Φ x)).X ++
          (strandOf (ltabOf (SS) (GP)) (GP).lets (rRhs (FactorsC.cr T.gc.Φ x))).1 := by
      rw [T.ruleB_eq h, FactorsC.rRhs_cr, ← hr1]; rfl
    rw [e1, e2] at hR
    exact hR

include hN in
/-- **The input letters of the table are read** by the answer entries of the grading part. -/
theorem in_rd (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hT : T.Fits) {S : Submonoid ℝ}
    (H : GradRd.LetRd S (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (ltabOf (SS) (GP)) (nO (SS) (GP)) (fun x => lcode (bimE G R D z) x + 1) (GP).lets (GP).wraps T.gc.ltr) :
    GradRd.InRd GradRd.posSub (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS))
      (Shape.cols (SS)) (ltabOf (SS) (GP)) (nO (SS) (GP)) (GP).lets (GP).fac (GP).ans T.inp
      (fun i => (T.eZ.symm i).val) := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i u => ?_, fun i => ?_, fun i => ?_⟩
  · rw [T.entOf_gpart hz F.k N₀ ms (T.eZ.symm i).isLt]
    simp only [ansEntry, (T.eZ.symm i).isLt, ↓reduceDIte, T.eZ_val]
  · exact GoodOb.of_ol rfl (wflatU_ne_nil _) fun c hc => by rw [hO]; exact hT.Z i c hc
  · rw [T.entOf_gpart hz F.k N₀ ms (T.eZ.symm i).isLt]
    show (extData G R D hz O).flatCat.ol (T.inp.A i).X = (extData G R D hz O).flatCat.ol (T.ansA _).X
    rw [T.ansA_eq i]
  · exact GoodOb.of_ol rfl (wflatU_ne_nil _) fun c hc => by rw [hO]; exact hT.A i c hc
  · rw [T.entOf_gpart hz F.k N₀ ms (T.eZ.symm i).isLt]
    have key : ∀ (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
        (_ : T.ansA (T.eZ.symm i).val = P) (u : P.ι),
        GradRd.RdIn GradRd.posSub (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS))
          (Shape.cols (SS)) (presJ (T.ansEntry hz F.k N₀ (T.eZ.symm i).val).2.2.1) (P.j u) := by
      intro P hP u
      subst hP
      obtain ⟨t, ht, c, hc, hr⟩ := rdS_pres (Db := extData G R D hz O) (T.ansA (T.eZ.symm i).val)
        (fun q => T.idx F.k N₀ (.ansJ (T.eZ.symm i).val q))
        (T.reads_ansJ hz sc s₀ A₀ hN ex (T.eZ.symm i).isLt) u
      exact ⟨t, ht, c, GradRd.mem_posSub.2 hc, hr⟩
    exact key _ (T.ansA_eq i) u
  · rw [T.entOf_gpart hz F.k N₀ ms (T.eZ.symm i).isLt]
    simp only [ansEntry, (T.eZ.symm i).isLt, ↓reduceDIte, T.eZ_val]
    exact T.hv i
  · rw [T.entOf_gpart hz F.k N₀ ms (T.eZ.symm i).isLt]
    have hr := T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_ansE (T.eZ.symm i).isLt) _
      (T.slotOf_ansE hz (T.eZ.symm i).isLt)
    rw [T.eZ_val] at hr
    obtain ⟨hv1, -⟩ := H.rd_strand (T.inp.v i)
    have e1 : wflatU (T.inp.Z i).word = (T.ansEntry hz F.k N₀ (T.eZ.symm i).val).1 := by
      simp only [ansEntry, (T.eZ.symm i).isLt, ↓reduceDIte, T.eZ_val]; rfl
    have e2 : wflatU ((T.inp.A i).X ⊗ (Spaces.Graded.strS T.gc.ltr (T.inp.v i)).V).word =
        (T.ansEntry hz F.k N₀ (T.eZ.symm i).val).2.2.1.1 ++ (strandOf (ltabOf (SS) (GP)) (GP).lets
          (ansStr (GP).fac (T.ansEntry hz F.k N₀ (T.eZ.symm i).val).2.1)).1 := by
      have hv := T.hv i
      simp only [ansEntry, (T.eZ.symm i).isLt, ↓reduceDIte, T.eZ_val]
      rw [show (GP).fac = FactorsC.fac T.gc.Φ from rfl, ← hv, ← hv1, T.ansA_eq i]; rfl
    rw [e1, e2] at hr
    exact hr

include hN in
/-- **The bridges of the table are read** by the bridge entries of the grading part, the carriers of the original
problem at their codes. -/
theorem brg_rd (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) :
    GradRd.BrgRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (ltabOf (SS) (GP)) (nO (SS) (GP)) (GP).brg T.br (carrierCode G R D z) (fun i => (T.eI.symm i).val) := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  have hb : ∀ i : T.br.I, (GP).brg.getD (T.eI.symm i).val default = T.brgEntry F.k N₀ (T.eI.symm i).val :=
    fun i => T.brg_getD hz F.k N₀ ms (T.eI.symm i).isLt
  refine ⟨T.modelTab_gpart hz sc hN ex ms hF hk, fun x => ?_, fun x => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · rcases x with b | e
    · show wflatU (Word.letter ((bimDims G R D z).length + b.toNat)) = _
      simp only [wflatU_letter, carrierCode]
      congr 1
      omega
    · exact e.elim
  · rcases x with b | e
    · rw [hO]
      have h1 := Bool.toNat_le b
      have h2 := hT.two
      show (bimDims G R D z).length + 1 + b.toNat ≤ _
      omega
    · exact e.elim
  · unfold dC; rw [hb i]; simp only [brgEntry, (T.eI.symm i).isLt, ↓reduceDIte, T.eI_val]; exact T.ol_Db hz i
  · unfold dPC; rw [hb i]; simp only [brgEntry, (T.eI.symm i).isLt, ↓reduceDIte, T.eI_val]; exact T.ol_Db' hz i
  · unfold dC; rw [hb i, hO]; simp only [brgEntry, (T.eI.symm i).isLt, ↓reduceDIte, T.eI_val]; exact (hT.D i).1
  · unfold dPC; rw [hb i, hO]; simp only [brgEntry, (T.eI.symm i).isLt, ↓reduceDIte, T.eI_val]; exact (hT.D i).2
  · rw [hb i]
    have h := T.rd_brgA hz sc s₀ A₀ hN ex (T.eI.symm i).isLt
    rw [T.eI_val] at h
    exact h

end GradTab

end Bundles

end SymPlGH.Decision.Compile.Bal.OddCol
