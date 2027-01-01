module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradIds

/-!
# The grading letters of a graded table at a completion

Section 44, completeness direction. At a completion whose appended slots after `N₀` are those of
a graded table, with the letter table of its grading part, for every grading letter of the table:

* its entry in the grading part is found by its code (`letOf_gpart`, `letIdx_gpart`); its objects are read with the
  codes of the entry, its two cups by their slots and its scalar `λ_s` with its inverse by their scalar slots
  (`ol_s`, `ol_sb`, `rd_cupT`, `rd_cupRT`, `scalar_lam`, `scalar_lamI`);
* the identities of the grading letter hold (`idOK_letIds`): the norm of the cup `d_s d_s^† = λ_s`, the inverse
  scalar, and both snakes.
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

section Let

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- **The entry of a grading letter** in the grading part: its code, the codes of `s` and `s̄`, the slots of `d_s`,
`λ_s` and `λ_s⁻¹`, and the slot of `c_s`. -/
def letEntry (k N₀ : ℕ) (a : GLetter T.gc.Φ.n) : GLetC :=
  (FactorsC.cl T.gc.Φ a, (T.cS a + 1, T.cSb a + 1), (T.idx k N₀ (.cup a), T.idx k N₀ (.lam a), T.idx k N₀ (.lamI a)),
    T.idx k N₀ (.cupR a))

/-- The letter entries of the grading part of the table are the entries of the letters of the
    table. -/
theorem lets_gpartOf (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).lets = T.lets.map (T.letEntry k N₀) := rfl

/-- The letters of the table are distinct. -/
theorem lets_nodup : T.lets.Nodup := by
  unfold lets
  refine List.nodup_flatMap.2 ⟨fun i _ => by simp, ?_⟩
  refine (List.nodup_finRange _).pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun, List.Disjoint, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl) (h | h) <;> simp_all [Prod.ext_iff]

/-- **The entry of a grading letter is found by its code.** -/
theorem letIdx_gpart (k N₀ : ℕ) (ms : List MemC) (a : GLetter T.gc.Φ.n) :
    letIdx (T.gpartOf hz k N₀ ms).lets (FactorsC.cl T.gc.Φ a) = T.lets.idxOf a := by
  rw [lets_gpartOf]
  unfold letIdx
  have key : ∀ (l : List (GLetter T.gc.Φ.n)), a ∈ l →
      (l.map (T.letEntry k N₀)).findIdx (fun ℓ => decide (ℓ.1 = FactorsC.cl T.gc.Φ a)) = l.idxOf a := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons b l ih =>
      rw [List.map_cons, List.findIdx_cons, List.idxOf_cons]
      by_cases hb : b = a
      · subst hb; simp [letEntry]
      · have hne : (T.letEntry k N₀ b).1 ≠ FactorsC.cl T.gc.Φ a := fun h =>
          hb (FactorsC.cl_injective T.gc.Φ h)
        have hba : (b == a) = false := by simpa using hb
        simp only [hne, decide_false, hba, Bool.false_eq_true, ↓reduceIte]
        rw [ih ((List.mem_cons.1 hl).resolve_left (Ne.symm hb))]
  exact key T.lets (T.mem_lets a)

/-- Looking up the code of a graded letter in the grading part of the table gives its letter entry. -/
theorem letOf_gpart (k N₀ : ℕ) (ms : List MemC) (a : GLetter T.gc.Φ.n) :
    letOf (T.gpartOf hz k N₀ ms).lets (FactorsC.cl T.gc.Φ a) = T.letEntry k N₀ a := by
  unfold letOf
  rw [T.letIdx_gpart hz k N₀ ms a, lets_gpartOf]
  have hlt := List.idxOf_lt_length_of_mem (T.mem_lets a)
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]

/-- The grading letter object of `a` has the one-letter list of its code. -/
theorem ol_s (a : GLetter T.gc.Φ.n) (k N₀ : ℕ) :
    (extData G R D hz O).flatCat.ol (T.gc.ltr a).g.s = [lS (T.letEntry k N₀ a)] := by
  rw [T.hS a]; rfl

/-- The conjugate grading letter object of `a` has the one-letter list of its code. -/
theorem ol_sb (a : GLetter T.gc.Φ.n) (k N₀ : ℕ) :
    (extData G R D hz O).flatCat.ol (T.gc.ltr a).g.sb = [lSb (T.letEntry k N₀ a)] := by
  rw [T.hSb a]; rfl

/-- The unit of the extended data has letter list `[0]`. -/
theorem ol_unit : (extData G R D hz O).flatCat.ol (𝟙_ (BalObj (extA G R D z O))) = [0] := rfl

variable (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
include hN

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

/-- The cup of the graded letter `a` is read by its listed form. -/
theorem rd_cupT (a : GLetter T.gc.Φ.n) : Rd (cupT (T.letEntry F.k N₀ a)) (T.gc.ltr a).g.cup := by
  have h : Rd (LTab.tslot ((extData G R D hz O).flatCat.ol (𝟙_ (BalObj (extA G R D z O))))
      ((extData G R D hz O).flatCat.ol ((T.gc.ltr a).g.sb ⊗ (T.gc.ltr a).g.s)) (T.idx F.k N₀ (.cup a)))
      (T.gc.ltr a).g.cup :=
    T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_cup a) _ rfl
  rw [(extData G R D hz O).flatCat.ol_tensor, T.ol_sb hz a F.k N₀, T.ol_s hz a F.k N₀, ol_unit (O := O) hz] at h
  exact h

/-- The reversed cup of the graded letter `a` is read by its listed form. -/
theorem rd_cupRT (a : GLetter T.gc.Φ.n) : Rd (cupRT (T.letEntry F.k N₀ a)) (T.gc.ltr a).cupR := by
  have h : Rd (LTab.tslot ((extData G R D hz O).flatCat.ol (𝟙_ (BalObj (extA G R D z O))))
      ((extData G R D hz O).flatCat.ol ((T.gc.ltr a).g.s ⊗ (T.gc.ltr a).g.sb)) (T.idx F.k N₀ (.cupR a)))
      (T.gc.ltr a).cupR :=
    T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_cupR a) _ rfl
  rw [(extData G R D hz O).flatCat.ol_tensor, T.ol_sb hz a F.k N₀, T.ol_s hz a F.k N₀, ol_unit (O := O) hz] at h
  exact h

/-- The scalar slot of a grading letter is the `1 × 1` matrix of its cup scalar `λ`. -/
theorem scalar_lam (a : GLetter T.gc.Φ.n) :
    (SS).rows (T.letEntry F.k N₀ a).2.2.1.2.1 = 1 ∧ (SS).cols (T.letEntry F.k N₀ a).2.2.1.2.1 = 1 ∧
      (SS).mat (AA) (T.letEntry F.k N₀ a).2.2.1.2.1 = single ((T.gc.ltr a).g.lam : ℂ) :=
  T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_lam a) rfl

/-- The inverse scalar slot of a grading letter is the `1 × 1` matrix of `λ⁻¹`. -/
theorem scalar_lamI (a : GLetter T.gc.Φ.n) :
    (SS).rows (T.letEntry F.k N₀ a).2.2.1.2.2 = 1 ∧ (SS).cols (T.letEntry F.k N₀ a).2.2.1.2.2 = 1 ∧
      (SS).mat (AA) (T.letEntry F.k N₀ a).2.2.1.2.2 = single (((T.gc.ltr a).g.lam : ℂ))⁻¹ :=
  T.scalar_item hz F.k sc s₀ A₀ hN ex (T.mem_items_lamI a) rfl

/-- The codes of the letters of the table are at most the number of letters of the letter table. -/
theorem nO_gpart (hF : s₀.dims.length = (bimDims G R D z).length) :
    nO (SS) (T.gpartOf hz F.k N₀ ms) = (bimDims G R D z).length + O.length := by
  show s₀.dims.length + (outerEntries _ _ O.length _ _).length = _
  rw [hF, outerEntries, List.length_map, List.length_range]

/-- When the letter codes are within range, the grading letter object of `a` is good. -/
theorem good_s
    (hc : ∀ a, T.cS a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cSb a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (a : GLetter T.gc.Φ.n) :
    GoodOb (extData G R D hz O).flatCat (nO (SS) (T.gpartOf hz F.k N₀ ms)) (T.gc.ltr a).g.s :=
  GoodOb.of_ol (T.ol_s hz a F.k N₀) (by simp) (by simpa [letEntry, lS] using (hc a).1)

/-- When the letter codes are within range, the conjugate grading letter object of `a` is good. -/
theorem good_sb
    (hc : ∀ a, T.cS a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cSb a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (a : GLetter T.gc.Φ.n) :
    GoodOb (extData G R D hz O).flatCat (nO (SS) (T.gpartOf hz F.k N₀ ms)) (T.gc.ltr a).g.sb :=
  GoodOb.of_ol (T.ol_sb hz a F.k N₀) (by simp) (by simpa [letEntry, lSb] using (hc a).2)

/-- **The identities of a grading letter hold** (Section 44): the norm of the cup, the inverse scalar and both
snakes, at the entry of the letter. -/
theorem idOK_letIds (hV : ModelTab (extData G R D hz O).flatCat ((SS).mat (AA)) (SS).rows (SS).cols
      (ltabOf (SS) (T.gpartOf hz F.k N₀ ms)) (nO (SS) (T.gpartOf hz F.k N₀ ms)))
    (hc : ∀ a, T.cS a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cSb a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (a : GLetter T.gc.Φ.n) :
    ∀ e ∈ letIds (ltabOf (SS) (T.gpartOf hz F.k N₀ ms)) (T.letEntry F.k N₀ a), (SS).IdOK (AA) e := by
  have gs := T.good_s hz sc s₀ hN ex ms hc a
  have gsb := T.good_sb hz sc s₀ hN ex ms hc a
  have gu := GoodOb.unit (N := nO (SS) (T.gpartOf hz F.k N₀ ms)) hV.unit
  have hs := T.ol_s hz a F.k N₀
  have hsb := T.ol_sb hz a F.k N₀
  have hcup := T.rd_cupT hz sc s₀ A₀ hN ex a
  have hcup_r := T.rd_cupRT hz sc s₀ A₀ hN ex a
  obtain ⟨l1, l2, l3⟩ := T.scalar_lam hz sc s₀ A₀ hN ex a
  have hlam : ((T.gc.ltr a).g.lam : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (T.gc.ltr a).g.lam_pos)
  intro e he
  simp only [letIds, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · -- the norm of the cup
    have h1 := Reads.tcomp hcup (Reads.tadj hcup)
    have h2 := Reads.tsmul (c := ((T.gc.ltr a).g.lam : ℂ)) l1 l2 (by rw [l3]; rfl)
      (Reads.tid' hV gu (ol_unit (O := O) hz))
    exact idOK_teq h1 h2 (T.gc.ltr a).g.cup_iso
  · exact idOK_invId hlam (T.scalar_lam hz sc s₀ A₀ hN ex a) (T.scalar_lamI hz sc s₀ A₀ hN ex a)
  · -- the first snake
    have k1 := Reads.tlam_i' hV gs hs
    have k2 := Reads.twr' hV hcup_r (gs.tensor gsb) gs hs
    have k3 := Reads.tassoc' hV gs gsb gs hs hsb hs
    have k4 := Reads.twl' hV gs hs (Reads.tadj hcup) gu
    have k5 := Reads.trho' hV gs hs
    have h := Reads.tcomp (Reads.tcomp (Reads.tcomp (Reads.tcomp k1 k2) k3) k4) k5
    refine idOK_teq h (Reads.tid' hV gs hs) ?_
    simp only [Category.assoc]
    exact (T.gc.ltr a).snake
  · -- the second snake
    have k1 := Reads.trho_i' hV gsb hsb
    have k2 := Reads.twl' hV gsb hsb hcup_r (gs.tensor gsb)
    have k3 := Reads.tassoc_i' hV gsb gs gsb hsb hs hsb
    have k4 := Reads.twr' hV (Reads.tadj hcup) gu gsb hsb
    have k5 := Reads.tlam' hV gsb hsb
    have h := Reads.tcomp (Reads.tcomp (Reads.tcomp (Reads.tcomp k1 k2) k3) k4) k5
    refine idOK_teq h (Reads.tid' hV gsb hsb) ?_
    simp only [Category.assoc]
    exact (T.gc.ltr a).snake2

end GradTab

end Let

/-! ### The presented wraps -/

/-- If `x` is the only member of `l` satisfying `p`, then `l.find? p` returns `x`. -/
theorem find?_of_unique {α : Type*} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ l → p x = true → (∀ y ∈ l, p y = true → y = x) → l.find? p = some x
  | [], hx, _, _ => absurd hx (List.not_mem_nil)
  | b :: l, hx, hp, hu => by
    by_cases hb : p b = true
    · rw [List.find?_cons_of_pos hb, hu b (List.mem_cons_self ..) hb]
    · rw [List.find?_cons_of_neg hb]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd hp hb
      · exact find?_of_unique hx' hp fun y hy => hu y (List.mem_cons_of_mem _ hy)

section Wrap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- The letter of the object code `lcode e x + 1` is `x`. -/
theorem objLetter_lcode {n : ℕ} (e : κ ≃ Fin n) (x : Bool ⊕ κ) :
    GradTab.objLetter e (lcode e x + 1) = some x := by
  simp [GradTab.objLetter, ldec_lcode]

variable (G R D z) in
/-- Every nonzero code up to the number of corner letters is the object code of a letter. -/
theorem exists_objLetter {c : ℕ} (h1 : c ≠ 0) (h2 : c ≤ (bimDims G R D z).length) :
    ∃ x, GradTab.objLetter (bimE G R D z) c = some x ∧ lcode (bimE G R D z) x + 1 = c := by
  obtain ⟨g, rfl⟩ : ∃ g, c = g + 1 := ⟨c - 1, by omega⟩
  by_cases h0 : g = 0
  · subst h0; exact ⟨.inl false, rfl, rfl⟩
  by_cases h1' : g = 1
  · subst h1'; exact ⟨.inl true, rfl, rfl⟩
  have hlt : g - 2 < (bimDims G R D z).length - 2 := by omega
  refine ⟨.inr ((bimE G R D z).symm ⟨g - 2, hlt⟩), ?_, ?_⟩
  · simp [GradTab.objLetter, ldec, h0, h1', hlt]
  · simp only [lcode, Equiv.apply_symm_apply]; omega

/-- The realized letter `x` in the extended data has the one-letter list of its object code. -/
theorem ol_extGl_letter (hz : 𝟙 z = 0) (x : Bool ⊕ κ) :
    (extData G R D hz O).flatCat.ol (gl (extR G R D z O) (extD G R D z O) x) = [lcode (bimE G R D z) x + 1] := by
  cases x <;> rfl

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- The wrapped object at code zero is the wrap of the unit. -/
theorem wrapObj_zero (a : GLetter T.gc.Φ.n) : T.wrapObj a 0 = (T.gc.ltr a).W.unit.obj := rfl

/-- The wrap object of `a` at the object code of `x` is the wrap of the letter `x`. -/
theorem wrapObj_of (a : GLetter T.gc.Φ.n) {c : ℕ} {x : Bool ⊕ κ} (h : objLetter (bimE G R D z) c = some x) :
    T.wrapObj a c = ((T.gc.ltr a).W.letter x).obj := by
  unfold wrapObj; rw [h]

/-- **The letter list of a presented wrap** at an object code is the wrap of the code. -/
theorem ol_wrapObj (a : GLetter T.gc.Φ.n) (k N₀ : ℕ) {c : ℕ} (hc : c ≤ (bimDims G R D z).length) :
    (extData G R D hz O).flatCat.ol (T.wrapObj a c).X = wrapL (T.letEntry k N₀ a) [c] := by
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · rw [T.wrapObj_zero a]
    show (extData G R D hz O).flatCat.ol ((T.gc.ltr a).g.s ⊗ (𝟙_ _ ⊗ (T.gc.ltr a).g.sb)) = _
    rw [(extData G R D hz O).flatCat.ol_tensor, (extData G R D hz O).flatCat.ol_tensor, T.ol_s hz a k N₀,
      T.ol_sb hz a k N₀, ol_unit (O := O) hz]
    simp [wrapL]
  · obtain ⟨x, hx, hxc⟩ := exists_objLetter G R D z (by omega) hc
    rw [T.wrapObj_of a hx]
    show (extData G R D hz O).flatCat.ol ((T.gc.ltr a).g.s ⊗
      (gl (extR G R D z O) (extD G R D z O) x ⊗ (T.gc.ltr a).g.sb)) = _
    rw [(extData G R D hz O).flatCat.ol_tensor, (extData G R D hz O).flatCat.ol_tensor, T.ol_s hz a k N₀,
      T.ol_sb hz a k N₀, ol_extGl_letter hz x, hxc]
    simp [wrapL]

/-- The wrap entries of the grading part: for every grading letter and object code, the presentation of the wrap. -/
theorem wraps_gpartOf (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).wraps =
      T.lets.zipIdx.flatMap (fun p => (List.range ((bimDims G R D z).length + 1)).map
        fun c => (p.2, c, presSums (Db := extData G R D hz O) (T.wrapObj p.1 c)
          (fun q => T.idx k N₀ (.wrapJ p.1 c q)))) :=
  rfl

/-- **The wrap entry of a grading letter at an object code is found.** -/
theorem findWrap_gpart (k N₀ : ℕ) (ms : List MemC) (a : GLetter T.gc.Φ.n) {c : ℕ}
    (hc : c ≤ (bimDims G R D z).length) :
    findWrap (T.gpartOf hz k N₀ ms).wraps (T.lets.idxOf a) c =
      some (T.lets.idxOf a, c,
        presSums (Db := extData G R D hz O) (T.wrapObj a c) (fun q => T.idx k N₀ (.wrapJ a c q))) := by
  have hlt := List.idxOf_lt_length_of_mem (T.mem_lets a)
  unfold findWrap
  rw [T.wraps_gpartOf hz k N₀ ms]
  refine find?_of_unique ?_ (by simp) ?_
  · refine List.mem_flatMap.2 ⟨(a, T.lets.idxOf a), ?_, List.mem_map.2 ⟨c, List.mem_range.2 (by omega), rfl⟩⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hlt]
  · intro y hy hp
    obtain ⟨p, hpm, hyp⟩ := List.mem_flatMap.1 hy
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hyp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, rfl⟩ := hp
    rw [List.mem_zipIdx_iff_getElem?] at hpm
    have hp1 : p.1 = a := by
      rw [h1, List.getElem?_eq_getElem hlt, List.getElem_idxOf] at hpm
      exact (Option.some_inj.1 hpm).symm
    obtain ⟨p1, p2⟩ := p
    simp only at h1 hp1
    subst h1 hp1
    rfl

/-- The slot of a wrap inclusion item is the slot of the weighted inclusion of that summand. -/
theorem slotOf_wrapJ (a : GLetter T.gc.Φ.n) {c q : ℕ} (hq : q < Fintype.card (T.wrapObj a c).ι) :
    T.slotOf hz (.wrapJ a c q) = mapSlot (extData G R D hz O) (presWj (Db := extData G R D hz O) (T.wrapObj a c)
      (presNum (Db := extData G R D hz O) (T.wrapObj a c) ⟨q, hq⟩)) := by
  simp [slotOf, presSlot, hq]

variable (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
include hN

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

/-- **The summand slots of a presented wrap read its weighted presenting maps.** -/
theorem reads_wrapJ (a : GLetter T.gc.Φ.n) {c : ℕ} (hc : c ≤ (bimDims G R D z).length) (q : ℕ)
    (hq : q < Fintype.card (T.wrapObj a c).ι) :
    Rd (LTab.tslot ((extData G R D hz O).flatCat.ol (T.wrapObj a c).X)
      ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
        ((T.wrapObj a c).P (presNum (Db := extData G R D hz O) (T.wrapObj a c) ⟨q, hq⟩))))
        (T.idx F.k N₀ (.wrapJ a c q)))
      (presWj (Db := extData G R D hz O) (T.wrapObj a c)
        (presNum (Db := extData G R D hz O) (T.wrapObj a c) ⟨q, hq⟩)) :=
  T.reads_item hz F.k sc s₀ A₀ hN ex (T.mem_items_wrapJ a hc hq) _ (T.slotOf_wrapJ hz a hq)

/-- **Every summand of a presented wrap is read up to a positive scalar** by a presenting form of the wrap entry of
the grading letter at the object code. -/
theorem rdS_wrap (a : GLetter T.gc.Φ.n) {c : ℕ} (hc : c ≤ (bimDims G R D z).length) (u : (T.wrapObj a c).ι) :
    ∃ t ∈ jW (letOf (T.gpartOf hz F.k N₀ ms).lets (FactorsC.cl T.gc.Φ a)) (T.gpartOf hz F.k N₀ ms).wraps
        (letIdx (T.gpartOf hz F.k N₀ ms).lets (FactorsC.cl T.gc.Φ a)) c,
      ∃ c' : ℝ, 0 < c' ∧ Rd t ((c' : ℂ) • (T.wrapObj a c).j u) := by
  rw [T.letOf_gpart hz F.k N₀ ms a, T.letIdx_gpart hz F.k N₀ ms a]
  unfold jW
  rw [T.findWrap_gpart hz F.k N₀ ms a hc]
  simp only [Option.elim]
  rw [← T.ol_wrapObj hz a F.k N₀ hc]
  exact rdS_pres (Db := extData G R D hz O) (T.wrapObj a c) _ (T.reads_wrapJ hz sc s₀ A₀ hN ex a hc) u

/-- **The identities `Σ_i j_i j_i^† = 1` of the wrap entries of a grading letter hold.** -/
theorem idOK_wrapIds (hV : ModelTab (extData G R D hz O).flatCat ((SS).mat (AA)) (SS).rows (SS).cols
      (ltabOf (SS) (T.gpartOf hz F.k N₀ ms)) (nO (SS) (T.gpartOf hz F.k N₀ ms)))
    (hc : ∀ a, T.cS a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cSb a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (hT : (bimDims G R D z).length ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (hne : ∀ a c, 0 < Fintype.card (T.wrapObj a c).ι) (a : GLetter T.gc.Φ.n) :
    ∀ w ∈ (T.gpartOf hz F.k N₀ ms).wraps, w.1 = T.lets.idxOf a →
      ∀ e ∈ wrapIds (ltabOf (SS) (T.gpartOf hz F.k N₀ ms)) (T.letEntry F.k N₀ a) w, (SS).IdOK (AA) e := by
  intro w hw hli e he
  rw [T.wraps_gpartOf hz F.k N₀ ms] at hw
  obtain ⟨p, hpm, hwp⟩ := List.mem_flatMap.1 hw
  obtain ⟨c, hcr, rfl⟩ := List.mem_map.1 hwp
  have hc' : c ≤ (bimDims G R D z).length := by simpa [Nat.lt_succ_iff] using hcr
  rw [List.mem_zipIdx_iff_getElem?] at hpm
  have hlt := List.idxOf_lt_length_of_mem (T.mem_lets a)
  simp only at hli
  have hp1 : p.1 = a := by
    rw [hli, List.getElem?_eq_getElem hlt, List.getElem_idxOf] at hpm
    exact (Option.some_inj.1 hpm).symm
  obtain ⟨p1, p2⟩ := p
  simp only at hli hp1
  subst hli hp1
  simp only [wrapIds, List.mem_singleton] at he
  subst he
  have hol := T.ol_wrapObj hz p1 F.k N₀ hc'
  have hgood : GoodOb (extData G R D hz O).flatCat (nO (SS) (T.gpartOf hz F.k N₀ ms)) (T.wrapObj p1 c).X := by
    refine GoodOb.of_ol hol (by simp [wrapL]) fun x hx => ?_
    simp only [wrapL, letEntry, lS, lSb, List.mem_append, List.mem_singleton] at hx
    rcases hx with (rfl | rfl) | rfl
    · exact (hc p1).1
    · exact hc'.trans hT
    · exact (hc p1).2
  have h := idOK_sumId hV (T.wrapObj p1 c) hgood (hne p1 c) (fun q => T.idx F.k N₀ (.wrapJ p1 c q))
    (T.reads_wrapJ hz sc s₀ A₀ hN ex p1 hc')
  rw [hol] at h
  exact h

end GradTab

end Wrap

end SymPlGH.Decision.Compile.Bal.OddCol
