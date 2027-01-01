module

public import SymPlGH.Decision.Even.CertMore
public import SymPlGH.Even.Direct.HostChain

/-!
# The laws of the table read from the roles of a passing certificate

See Section 42. At matrices of the augmented shape with its
literals, if the roles are well formed and the identities of Theorem 42.1 for them hold, the data read from the
roles satisfy the laws of the replay table: the passages of both strands are magic arrays with the mate law,
`H` is Hadamard and the crossing at the source one is the crossing of `H`, every letter has its cube, the
coupons are natural for their strands, and the decoders have the own and opposite squares (`RoleLaws`,
`roleLaws_of`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ}

/-- Magic laws of every oriented letter give `MagicBlocks`. -/
theorem magicBlocks_of' {q : ℕ} {dim : ℕ → ℕ} {letters : List ℕ} {h : Blocks ℂ}
    (hm : ∀ x : Letter, x.1 ∈ letters → MagicAt q (dim x.1) (h x)) : MagicBlocks dim letters q h :=
  ⟨fun x hx => (hm x hx).idempotent, fun x hx => (hm x hx).selfAdjoint, fun x hx => (hm x hx).orthogonal,
    fun x hx => (hm x hx).rowOrthogonal, fun x hx => (hm x hx).column, fun x hx => (hm x hx).row⟩

/-- With literal entries, the `a`-th unit slot of length `P` is the unit column `a`. -/
theorem uq_unit (hl : (evenAug s lay).Lits L A) {a : ℕ} (ha : a < lay.P) :
    (evenAug s lay).rows (uq s lay a) = lay.P ∧ (evenAug s lay).cols (uq s lay a) = 1 ∧
      (evenAug s lay).mat A (uq s lay a) = unitCol lay.P a := by
  have g := evenAug_getD_unitP s lay ha
  exact ⟨by rw [Shape.rows, uq, g], by rw [Shape.cols, uq, g], mat_unitLit hl g⟩

/-- With literal entries, the `a`-th unit slot of length `P²` is the unit column `a`. -/
theorem uqq_unit (hl : (evenAug s lay).Lits L A) {a : ℕ} (ha : a < lay.P * lay.P) :
    (evenAug s lay).rows (uqq s lay a) = lay.P * lay.P ∧ (evenAug s lay).cols (uqq s lay a) = 1 ∧
      (evenAug s lay).mat A (uqq s lay a) = unitCol (lay.P * lay.P) a := by
  have g := evenAug_getD_unitPP s lay ha
  exact ⟨by rw [Shape.rows, uqq, g], by rw [Shape.cols, uqq, g], mat_unitLit hl g⟩

/-- A passing slot size test gives the slot its listed dimensions in the even augmentation. -/
theorem slotSize_aug {k r c : ℕ} (h : slotSizeB s k r c = true) :
    (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c := by
  simp only [slotSizeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(evenAug_rows_old s lay h.1.1).trans h.1.2, (evenAug_cols_old s lay h.1.1).trans h.2⟩

/-- With literal entries, a passing unit slot test makes the slot the unit column `a` of length
    `d`. -/
theorem unitSlot_aug (hl : (evenAug s lay).Lits L A) {k d a : ℕ} (h : unitSlotB s k d a = true) :
    (evenAug s lay).rows k = d ∧ (evenAug s lay).cols k = 1 ∧ (evenAug s lay).mat A k = unitCol d a := by
  simp only [unitSlotB, Bool.and_eq_true, decide_eq_true_eq] at h
  have g : (evenAug s lay).mats.getD k (0, 0, none) = (d, 1, some (unitLit d a)) := by
    rw [evenAug_getD_old s lay h.1, h.2]
  exact ⟨by rw [Shape.rows, g], by rw [Shape.cols, g], mat_unitLit hl g⟩

variable (s lay) (R : EvenRoles) (A)

/-- The blocks of the table for a strand, read from the roles. -/
abbrev passR (sh : Bool) : Blocks ℂ := hbOf (q := lay.P) R.dim (R.slot sh) ((evenAug s lay).mat A)

/-- The crossing at a source, read from the roles. -/
def sigmaR (src : ℕ) : ℕ → ℕ → ℕ → ℕ → ℂ := fun f c y x =>
  (evenAug s lay).mat A (R.crossSlot src) (f * lay.P + c) (y * lay.P + x)

/-- **The laws of the table read from the roles** (Theorem 42.1). -/
structure RoleLaws : Prop where
  magic : ∀ sh, MagicBlocks R.dim (List.range R.letters.length) lay.P (passR s lay A R sh)
  mate : ∀ sh, ∀ x : Letter, x.1 < R.letters.length → ∀ j i a b,
    passR s lay A R sh (x.1, !x.2) j i a b = passR s lay A R sh x i j b a
  hadamard : (hadOf lay.P ((evenAug s lay).mat A R.hslot)).IsHadamard
  cross : ∀ f c y x, f < lay.P → c < lay.P → y < lay.P → x < lay.P →
    sigmaR s lay A R 1 f c y x = crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x
  cube : ∀ x < R.letters.length, LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) (x, false)
    (sigmaR s lay A R (R.letter x).2.2.2.2.2.1) (sigmaR s lay A R (R.letter x).2.2.2.2.2.2)
  natural : ∀ c ∈ R.coupons, ∀ sh, (if sh then c.2.2.2.2 else c.2.2.2.1) = true →
    IsNaturalState R.dim lay.P (passR s lay A R sh) c.2.1
      (fun y => (evenAug s lay).mat A c.2.2.1 (flatOf (dimsOf R.dim c.2.1) y) 0)
  own : ∀ D ∈ R.decoders, ∀ i j, i < lay.P → j < lay.P → ∀ z, Valid R.dim D.2.2.1 z →
    sumOver R.dim D.2.2.1 (fun z' => (evenAug s lay).mat A D.2.2.2 j (flatOf (dimsOf R.dim D.2.2.1) z') *
      wordBlock lay.P (passR s lay A R D.2.1) D.2.2.1 j i z' z) =
    if i = j then (evenAug s lay).mat A D.2.2.2 i (flatOf (dimsOf R.dim D.2.2.1) z) else 0
  oppR : ∀ D ∈ R.decoders, D.2.1 = true → ∀ x f c, x < lay.P → f < lay.P → c < lay.P →
    ∀ w, Valid R.dim D.2.2.1 w →
      ∑ y : Fin lay.P, star (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) x y c f) *
          (evenAug s lay).mat A D.2.2.2 y (flatOf (dimsOf R.dim D.2.2.1) w) =
        sumOver R.dim D.2.2.1 (fun w' => (evenAug s lay).mat A D.2.2.2 c (flatOf (dimsOf R.dim D.2.2.1) w') *
          wordBlock lay.P (passR s lay A R false) D.2.2.1 f x w' w)
  oppL : ∀ D ∈ R.decoders, D.2.1 = false → ∀ y f c, y < lay.P → f < lay.P → c < lay.P →
    ∀ z, Valid R.dim D.2.2.1 z →
      ∑ x : Fin lay.P, crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x *
          (evenAug s lay).mat A D.2.2.2 x (flatOf (dimsOf R.dim D.2.2.1) z) =
        sumOver R.dim D.2.2.1 (fun z' => (evenAug s lay).mat A D.2.2.2 f (flatOf (dimsOf R.dim D.2.2.1) z') *
          wordBlock lay.P (passR s lay A R true) D.2.2.1 c y z' z)

variable {s lay R A}

/-- The identities of every listed decoder are role identities. -/
theorem mem_roleIds_decoder {D : RoleDecoder} (hD : D ∈ R.decoders) {i : List MTok × List MTok}
    (hi : i ∈ ownIds (q := lay.P) (u := uq s lay) (lettersOf R.dim (R.slot D.2.1) D.2.2.1) D.2.2.2 ++
      if D.2.1 then oppIdsR lay.P (uq s lay) (uqq s lay) (R.crossSlot 1) D.2.2.2
        (lettersOf R.dim (R.slot false) D.2.2.1)
      else oppIdsL lay.P (uq s lay) (uqq s lay) (R.crossSlot 1) D.2.2.2 (lettersOf R.dim (R.slot true) D.2.2.1)) :
    i ∈ roleIds s lay R := by
  simp only [roleIds]
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨D, hD, hi⟩)

/-- The identities of every listed letter role are role identities. -/
theorem mem_roleIds_letter {e : RoleLetter} (he : e ∈ R.letters) {i : List MTok × List MTok}
    (hi : i ∈ magicIds e.1 e.2.1 lay.P (uq s lay) ++ magicIds e.1 e.2.2.1 lay.P (uq s lay) ++
      magicIds e.1 e.2.2.2.1 lay.P (uq s lay) ++ magicIds e.1 e.2.2.2.2.1 lay.P (uq s lay) ++
      mateIds e.1 e.2.1 e.2.2.1 lay.P (uq s lay) (R.unitSlots e.1) ++
      mateIds e.1 e.2.2.2.1 e.2.2.2.2.1 lay.P (uq s lay) (R.unitSlots e.1) ++
      cubeIds e.1 lay.P (uq s lay) (uqq s lay) e.2.1 e.2.2.2.1 (R.crossSlot e.2.2.2.2.2.1)
        (R.crossSlot e.2.2.2.2.2.2)) : i ∈ roleIds s lay R := by
  simp only [roleIds]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨e, he, hi⟩))))

/-- The Hadamard identities are role identities. -/
theorem mem_roleIds_had {i : List MTok × List MTok} (hi : i ∈ hadIds lay.P R.hslot (uq s lay)) :
    i ∈ roleIds s lay R := by
  simp only [roleIds]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hi)))

/-- The crossing identities are role identities. -/
theorem mem_roleIds_cross {i : List MTok × List MTok}
    (hi : i ∈ crossIds lay.P R.hslot (R.crossSlot 1) (uq s lay) (uqq s lay)) : i ∈ roleIds s lay R := by
  simp only [roleIds]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hi))

/-- The naturality identities of every listed coupon are role identities. -/
theorem mem_roleIds_coupon {c : RoleCoupon} (hc : c ∈ R.coupons) {i : List MTok × List MTok}
    (hi : i ∈ (if c.2.2.2.1 then natIds (q := lay.P) (u := uq s lay) (lettersOf R.dim (R.slot false) c.2.1) c.2.2.1
      else []) ++ (if c.2.2.2.2 then natIds (q := lay.P) (u := uq s lay) (lettersOf R.dim (R.slot true) c.2.1)
        c.2.2.1 else [])) : i ∈ roleIds s lay R := by
  simp only [roleIds]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hi⟩))

/-- The letter of role `x` is the `x`-th listed letter. -/
theorem letter_eq {x : ℕ} (hx : x < R.letters.length) : R.letter x = R.letters[x] := by
  simp [EvenRoles.letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]

/-- **The laws of the table from the identities of Theorem 42.1.** -/
theorem roleLaws_of (hl : (evenAug s lay).Lits L A) (hok : rolesOK s lay R = true)
    (h : ∀ e ∈ roleIds s lay R, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    RoleLaws s lay A R := by
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hP, hlet⟩, hH⟩, hS1⟩, hcoup⟩, hdec⟩ := hok
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  -- the data of a letter
  have L0 : ∀ x < R.letters.length, ∃ e ∈ R.letters, R.letter x = e := fun x hx =>
    ⟨R.letters[x], List.getElem_mem hx, letter_eq hx⟩
  have sizes : ∀ e ∈ R.letters, ∀ k ∈ [e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1],
      (evenAug s lay).rows k = e.1 * lay.P ∧ (evenAug s lay).cols k = lay.P * e.1 := by
    intro e he k hk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hlet e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    exacts [slotSize_aug h1, slotSize_aug h2, slotSize_aug h3, slotSize_aug h4]
  have units : ∀ e ∈ R.letters, ∀ a < e.1, (evenAug s lay).rows (R.unitSlots e.1 a) = e.1 ∧
      (evenAug s lay).cols (R.unitSlots e.1 a) = 1 ∧ (evenAug s lay).mat A (R.unitSlots e.1 a) = unitCol e.1 a := by
    intro e he a ha
    obtain ⟨⟨⟨-, hw⟩, -⟩, -⟩ := hlet e he
    exact unitSlot_aug hl (hw a (List.mem_range.2 ha))
  have magicE : ∀ e ∈ R.letters, ∀ k ∈ [e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1],
      MagicAt lay.P e.1 (passBlock ((evenAug s lay).mat A k) lay.P e.1) := by
    intro e he k hk
    refine magicAt_of_ids hu (sizes e he k hk) fun i hi => h i (mem_roleIds_letter he ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [List.mem_append]
    rcases hk with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
  have mateE : ∀ e ∈ R.letters, (∀ j i a b, passBlock ((evenAug s lay).mat A e.2.2.1) lay.P e.1 j i a b =
        passBlock ((evenAug s lay).mat A e.2.1) lay.P e.1 i j b a) ∧
      (∀ j i a b, passBlock ((evenAug s lay).mat A e.2.2.2.2.1) lay.P e.1 j i a b =
        passBlock ((evenAug s lay).mat A e.2.2.2.1) lay.P e.1 i j b a) := by
    intro e he
    constructor
    · refine mate_of_ids hu (units e he) (sizes e he _ (by simp)) (sizes e he _ (by simp))
        fun i hi => h i (mem_roleIds_letter he ?_)
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hi))
    · refine mate_of_ids hu (units e he) (sizes e he _ (by simp)) (sizes e he _ (by simp))
        fun i hi => h i (mem_roleIds_letter he ?_)
      simp only [List.mem_append]; exact Or.inl (Or.inr hi)
  have slotSizes : ∀ (W : List (ℕ × Bool)), (∀ a ∈ W, a.1 < R.letters.length) → ∀ sh, ∀ a ∈ W,
      (evenAug s lay).rows (R.slot sh a) = R.dim a.1 * lay.P ∧
        (evenAug s lay).cols (R.slot sh a) = lay.P * R.dim a.1 := by
    intro W hW sh a ha
    obtain ⟨e, he, hxe⟩ := L0 a.1 (hW a ha)
    have hd : R.dim a.1 = e.1 := by simp [EvenRoles.dim, hxe]
    rw [hd]
    obtain ⟨an, ab⟩ := a
    cases sh <;> cases ab <;> simp only [EvenRoles.slot, hxe] <;> exact sizes e he _ (by simp)
  have hcrossAll := fun f c y x (hf : f < lay.P) (hc : c < lay.P) (hy : y < lay.P) (hx : x < lay.P) =>
    cross_of_ids hP hu hv (slotSize_aug hH) (slotSize_aug hS1) (fun e he => h e (mem_roleIds_cross he))
      f c y x hf hc hy hx
  refine ⟨fun sh => magicBlocks_of' fun x hx => ?_, fun sh x hx j i a b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he, hxe⟩ := L0 x.1 (List.mem_range.1 hx)
    have hd : R.dim x.1 = e.1 := by simp [EvenRoles.dim, hxe]
    obtain ⟨xn, xb⟩ := x
    simp only [hbOf, hd]
    cases sh <;> cases xb <;> simp only [EvenRoles.slot, hxe] <;> exact magicE e he _ (by simp)
  · obtain ⟨e, he, hxe⟩ := L0 x.1 hx
    have hd : R.dim x.1 = e.1 := by simp [EvenRoles.dim, hxe]
    obtain ⟨xn, xb⟩ := x
    simp only [hbOf, hd, EvenRoles.slot, hxe] at *
    cases sh <;> cases xb
    · exact (mateE e he).1 j i a b
    · exact ((mateE e he).1 i j b a).symm
    · exact (mateE e he).2 j i a b
    · exact ((mateE e he).2 i j b a).symm
  · exact hadamard_of_ids hP hu (slotSize_aug hH) fun e he => h e (mem_roleIds_had he)
  · intro f c y x hf hc hy hx
    exact cross_of_ids hP hu hv (slotSize_aug hH) (slotSize_aug hS1) (fun e he => h e (mem_roleIds_cross he))
      f c y x hf hc hy hx
  · intro x hx
    obtain ⟨e, he, hxe⟩ := L0 x hx
    subst hxe
    obtain ⟨⟨⟨-, -⟩, hSa⟩, hSb⟩ := hlet _ he
    intro y x' k l i j hi hj
    have := cube_of_ids (d := (R.letter x).1) hP hu hv (L := (R.letter x).2.1) (R := (R.letter x).2.2.2.1)
      (sizes _ he _ (by simp)) (sizes _ he _ (by simp)) (slotSize_aug hSa) (slotSize_aug hSb)
      (fun i hi => h i (mem_roleIds_letter he (by simp only [List.mem_append]; exact Or.inr hi)))
      y x' k l i j hi hj
    exact this
  · intro c hc sh hsh
    obtain ⟨hc1, hc2⟩ := hcoup c hc
    have hl' : ∀ a ∈ c.2.1, (evenAug s lay).rows (R.slot sh a) = R.dim a.1 * lay.P ∧
        (evenAug s lay).cols (R.slot sh a) = lay.P * R.dim a.1 := by
      intro a ha
      obtain ⟨e, he, hxe⟩ := L0 a.1 (hc2 a ha)
      have hd : R.dim a.1 = e.1 := by simp [EvenRoles.dim, hxe]
      rw [hd]
      obtain ⟨an, ab⟩ := a
      cases sh <;> cases ab <;> simp only [EvenRoles.slot, hxe] <;> exact sizes e he _ (by simp)
    refine natural_of_ids R.dim (R.slot sh) hP hu c.2.1 hl' (slotSize_aug hc1) fun i hi => h i
      (mem_roleIds_coupon hc ?_)
    cases sh
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsh
      simp only [hsh, ↓reduceIte, List.mem_append]
      exact Or.inl hi
    · simp only [↓reduceIte] at hsh
      simp only [hsh, ↓reduceIte, List.mem_append]
      exact Or.inr hi
  · intro D hD i j hi hj z hz
    obtain ⟨hD1, hD2⟩ := hdec D hD
    exact ownSquare_of_ids R.dim (R.slot D.2.1) hP hu D.2.2.1 (slotSizes _ hD2 _) (slotSize_aug hD1)
      (fun e he => h e (mem_roleIds_decoder hD (List.mem_append_left _ he))) i j hi hj z hz
  · intro D hD hs x f c hx hf hc w hw
    obtain ⟨hD1, hD2⟩ := hdec D hD
    exact oppR_of_ids hP hu hv (slotSize_aug hS1) hcrossAll R.dim (R.slot false) D.2.2.1 (slotSizes _ hD2 _)
      (slotSize_aug hD1) (fun e he => h e (mem_roleIds_decoder hD (List.mem_append_right _ (by
        simp only [hs, ↓reduceIte]; exact he)))) x f c hx hf hc w hw
  · intro D hD hs y f c hy hf hc z hz
    obtain ⟨hD1, hD2⟩ := hdec D hD
    exact oppL_of_ids hP hu hv (slotSize_aug hS1) hcrossAll R.dim (R.slot true) D.2.2.1 (slotSizes _ hD2 _)
      (slotSize_aug hD1) (fun e he => h e (mem_roleIds_decoder hD (List.mem_append_right _ (by
        simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact he)))) y f c hy hf hc z hz

end SymPlGH.Decision.Even.Cert
