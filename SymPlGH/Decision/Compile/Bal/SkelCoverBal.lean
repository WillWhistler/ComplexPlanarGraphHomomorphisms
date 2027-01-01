module

public import SymPlGH.Decision.Compile.Bal.SkelBal
public import SymPlGH.Decision.Compile.Bal.Graded.SupplyT
public import SymPlGH.Decision.Spaces.Graded.GenNSharp

/-!
# The generators of the plain calculus of a balanced skeleton are generators of the whole category

Section 44.2 with Sections 43 and 44 (Theorem 44.4, completeness direction). The skeleton of sharp data read in the
balanced word category lists, slot by slot, the readings of the swaps, the passages, the blocks of the
decompositions, the maps `b` and the symmetric generators, and separately the readings of the generators of the whole
category. When the generators of the whole category contain the generators of the sharp data as maps between words
(`sharpList`), every generator of the plain calculus of the declared skeleton has a generator of the whole category
with the same flat codes, whose slot has the same sizes and the same matrix (`declShape_skelCover`): both slots hold
the flat reading of the image of one map of `C`, between words with these codes.

* `ol_real_wmap`: the letter list of the image of a word is its flat code list;
* `slotOf_on`, `slotOf_map`: the slot of the image of a map of `C` between words;
* `sharpItem_slot`: every generator of the plain calculus holds the slot of a member of `sharpList`;
* `catGen_slot`: every generator of the whole category holds the slot of its map.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

universe u v

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Graded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))

local notation "BD" => balData A₀ dims hcard

/-- **The letter list of the image of a word is its flat code list.** -/
theorem ol_real_wmap : ∀ W : Word (Bool ⊕ κ),
    (BD).flatCat.ol (real (gl (shR A₀ (n := dims.length - 2)) (shD A₀)) (wmap (Sum.map boolFin e) W)) = gcodes e W
  | .empty => rfl
  | .letter (.inl a) => by cases a <;> rfl
  | .letter (.inr _) => rfl
  | .tensor X Y => by
    rw [show gcodes e (.tensor X Y) = gcodes e X ++ gcodes e Y by simp only [gcodes, leaves, List.map_append],
      ← ol_real_wmap X, ← ol_real_wmap Y]
    exact (BD).flatCat.ol_tensor _ _

/-- **The slot of the image of a map of `C` between words**: the sizes of the flat code lists of the words and the
flat reading of the image under `Φ`. -/
theorem slotOf_map {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    slotOf dims hcard ((balΨ dims e A₀ Φ).map f) =
      (szL (BD).dimU (gcodes e Y), szL (BD).dimU (gcodes e X), (BD).flatCat.read (Φ.map f)) := by
  show (szL (BD).dimU ((BD).flatCat.ol _), szL (BD).dimU ((BD).flatCat.ol _), (BD).flatCat.read _) = _
  refine Prod.ext (congrArg (szL (BD).dimU) (ol_real_wmap dims e A₀ hcard Y))
    (Prod.ext (congrArg (szL (BD).dimU) (ol_real_wmap dims e A₀ hcard X)) ?_)
  exact (BD).flatCat.read_eqToHom (real_balW A₀ e _).symm (real_balW A₀ e _) (Φ.map f)

/-- **The slot of the image of a map between readings of words.** -/
theorem slotOf_on {X Y : Word (Bool ⊕ κ)} {A B : C} {A' B' : BalObj A₀} (hA : real (gl R D) X = A)
    (hB : real (gl R D) Y = B) (hA' : real (gl (shR A₀ (n := dims.length - 2)) (shD A₀))
      (wmap (Sum.map boolFin e) X) = A')
    (hB' : real (gl (shR A₀ (n := dims.length - 2)) (shD A₀)) (wmap (Sum.map boolFin e) Y) = B')
    (f : A ⟶ B) :
    slotOf dims hcard ((balΨ dims e A₀ Φ).on hA hB hA' hB' f) =
      (szL (BD).dimU (gcodes e Y), szL (BD).dimU (gcodes e X),
        (BD).flatCat.read (Φ.map (eqToHom hA ≫ f ≫ eqToHom hB.symm))) := by
  subst hA' hB'
  show (szL (BD).dimU ((BD).flatCat.ol _), szL (BD).dimU ((BD).flatCat.ol _), (BD).flatCat.read _) = _
  refine Prod.ext (congrArg (szL (BD).dimU) (ol_real_wmap dims e A₀ hcard Y))
    (Prod.ext (congrArg (szL (BD).dimU) (ol_real_wmap dims e A₀ hcard X)) ?_)
  exact read_on dims e A₀ hcard Φ hA hB rfl rfl f

variable (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The slot triple of a map of `C` between words. -/
abbrev sharpGenSlot (g : Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) : Slot :=
  (szL (BD).dimU (gcodes e g.2.1), szL (BD).dimU (gcodes e g.1), (BD).flatCat.read (Φ.map g.2.2))

/-- The flat code of a remainder word is the code of its remainder in the skeleton. -/
theorem gcodes_remW (i : Option κ) : gcodes e (remW Bool i) = [(SK).shape.rcode (i.map e)] := by
  cases i with
  | none => rfl
  | some l => rfl

/-- The code of a remainder decoded from a code at most the number of remainders. -/
theorem ocode_odec {c : ℕ} (hc : c < (SK).shape.nrem + 1) : (SK).shape.ocode ((SK).shape.odec c) = c := by
  unfold Shape.odec
  split_ifs with h0 h1
  · subst h0; rfl
  · show c - 1 + 1 = c; omega
  · omega

/-- **Every generator of the whole category of the skeleton holds the slot of its map.** -/
theorem catGen_slot {g : Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y} (hg : g ∈ G) :
    ∃ c ∈ (SK).shape.catGens, c.1 = gcodes e g.1 ∧ c.2.1 = gcodes e g.2.1 ∧
      (SK).slots[c.2.2]? = some (Skel.unk (sharpGenSlot dims e A₀ hcard Φ g)) := by
  have hm : (gcodes e g.1, gcodes e g.2.1, slotOf dims hcard ((balΨ dims e A₀ Φ).map (X := nest g.1)
      (Y := nest g.2.1) ((toNest (gl R D) g.1).inv ≫ g.2.2 ≫ (toNest (gl R D) g.2.1).hom))) ∈ (SK).cg :=
    List.mem_map.2 ⟨g, hg, rfl⟩
  obtain ⟨c, hc, h1, h2, h3⟩ := Skel.exists_catGen hm
  refine ⟨c, hc, h1, h2, ?_⟩
  rw [h3]
  refine congrArg (fun t => some (Skel.unk t)) ?_
  show (szL (BD).dimU ((BD).flatCat.ol _), szL (BD).dimU ((BD).flatCat.ol _), (BD).flatCat.read _) = _
  refine Prod.ext (congrArg (szL (BD).dimU) ((ol_real_wmap dims e A₀ hcard (nest g.2.1)).trans (gcodes_nest e _)))
    (Prod.ext (congrArg (szL (BD).dimU) ((ol_real_wmap dims e A₀ hcard (nest g.1)).trans (gcodes_nest e _))) ?_)
  exact (read_conj_toNest (balΨ dims e A₀ Φ) (BD).flatCat g.2.2).trans
    ((BD).flatCat.read_eqToHom (real_balW A₀ e _).symm (real_balW A₀ e _) _)

/-- **Every generator of the plain calculus of the skeleton holds the slot of a generator of the sharp data**, between
words with its flat codes, after the constant slots. -/
theorem sharpItem_slot (lκ : List κ) (lidx : ∀ i j : Option κ, List (bs.idx i j)) (hκ : ∀ l, l ∈ lκ)
    (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j) :
    ∀ x ∈ (SK).shape.sharpItems, ∃ g ∈ sharpList (centralPassages R Z) E bs sg [true, false] lκ lidx,
      x.1 = gcodes e g.1 ∧ x.2.1 = gcodes e g.2.1 ∧ consts.length ≤ x.2.2 ∧
      (SK).slots[x.2.2]? = some (Skel.unk (sharpGenSlot dims e A₀ hcard Φ g)) := by
  classical
  have hU := balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  have hB : ∀ b : Bool, b ∈ [true, false] := fun b => by cases b <;> simp
  have hbool : ∀ a < 2, ∃ a₀ : Bool, a = a₀.toNat := fun a ha =>
    ⟨decide (a = 1), by interval_cases a <;> rfl⟩
  intro x hx
  simp only [Shape.sharpItems, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  rcases hx with (((⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, l, hl, rfl⟩) | ⟨c, hc, l, hl, y, hy, rfl⟩) |
    ⟨b, hb, hx⟩) | ⟨y, hy, rfl⟩
  · -- the swaps
    obtain ⟨a₀, rfl⟩ := hbool a ha
    obtain ⟨b₀, rfl⟩ := hbool b hb
    refine ⟨⟨.tensor (.letter (.inl a₀)) (.letter (.inl b₀)), .tensor (.letter (.inl b₀)) (.letter (.inl a₀)),
      (centralPassages R Z).swap a₀ b₀⟩, ?_, by cases a₀ <;> cases b₀ <;> rfl, by cases a₀ <;> cases b₀ <;> rfl,
      (hU.swap _ _ ha hb).1, ?_⟩
    · simp only [sharpList, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a₀, hB a₀, b₀, hB b₀, rfl⟩)))
    · have h := slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (boolFin a₀) (boolFin b₀)
      rw [balP, LetterPassages.swap_mapR] at h
      exact h.trans (congrArg (fun t => some (Skel.unk t)) (slotOf_map dims e A₀ hcard Φ _))
  · -- the passages
    obtain ⟨a₀, rfl⟩ := hbool a ha
    have hl' : l < dims.length - 2 := hl
    have he : e (e.symm ⟨l, hl'⟩) = ⟨l, hl'⟩ := e.apply_symm_apply _
    refine ⟨⟨.tensor (.letter (.inl a₀)) (.letter (.inr (e.symm ⟨l, hl'⟩))),
      .tensor (.letter (.inr (e.symm ⟨l, hl'⟩))) (.letter (.inl a₀)),
      (centralPassages R Z).remPass a₀ (e.symm ⟨l, hl'⟩)⟩, ?_, ?_, ?_, (hU.pass _ _ ha hl).1, ?_⟩
    · simp only [sharpList, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a₀, hB a₀, _, hκ _, rfl⟩)))
    · show [a₀.toNat + 1, 2 + l + 1] = _
      cases a₀ <;> simp [gcodes, leaves, lcode]
    · show [2 + l + 1, a₀.toNat + 1] = _
      cases a₀ <;> simp [gcodes, leaves, lcode]
    · have h := slot_remPass dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (boolFin a₀) (e (e.symm ⟨l, hl'⟩))
      rw [balP, LetterPassages.remPass_mapR] at h
      have h' := h.trans (congrArg (fun t => some (Skel.unk t)) (slotOf_map dims e A₀ hcard Φ _))
      rw [he] at h'
      exact h'
  · -- the blocks
    have hc' : c < (SK).shape.nrem + 1 := hc
    have hl' : l < dims.length - 2 := hl
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Option κ, (SK).shape.odec c = i₀.map e :=
      ⟨((SK).shape.odec c).map e.symm, (map_symm_option e _).symm⟩
    have hoc : (SK).shape.ocode (i₀.map e) = c := hi₀ ▸ ocode_odec dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hc'
    have he : e (e.symm ⟨l, hl'⟩) = ⟨l, hl'⟩ := e.apply_symm_apply _
    have hrel := blocks_rel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (i₀.map e) (e (e.symm ⟨l, hl'⟩))
    have hval : (e (e.symm ⟨l, hl'⟩)).val = l := by rw [he]
    rw [hoc, hval] at hrel
    obtain ⟨z, hz, h1, h2, h3⟩ := exists_of_forall₂_right hrel y hy
    rw [balE] at hz
    erw [Decompositions.blocks_mapR] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    refine ⟨⟨.tensor (remW Bool i₀) (.letter (.inr (e.symm ⟨l, hl'⟩))), .tensor (remW Bool w.1) (symW κ w.2.1),
      eqToHom (real_remLetter i₀ (e.symm ⟨l, hl'⟩)) ≫ w.2.2 ≫ eqToHom (real_normW R D w.1 w.2.1).symm⟩, ?_, ?_, ?_,
      (hU.eall _ (Shape.mem_eall _ hy)).1, ?_⟩
    · simp only [sharpList, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨i₀, mem_optList hκ i₀, _, hκ _, w, hw, rfl⟩))
    · show [(SK).shape.rcode ((SK).shape.odec c), 2 + l + 1] = _
      rw [show gcodes e (.tensor (remW Bool i₀) (.letter (.inr (e.symm ⟨l, hl'⟩)))) =
          gcodes e (remW Bool i₀) ++ [2 + (e (e.symm ⟨l, hl'⟩)).val + 1] by
          simp only [gcodes, leaves, List.map_append]; rfl,
        gcodes_remW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, hi₀, he]
      rfl
    · have hod : (SK).shape.odec (fcode (w.1.map e)) = w.1.map e :=
        odec_fcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (w.1.map e)
      have hcs : (SK).shape.canonS (encW (wN (wmap boolFin w.2.1))) = wmap boolFin w.2.1 :=
        (SK).shape.canonS_encW _
      dsimp only
      rw [h1, h2, gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
      dsimp only [RelabelFunctor.blockR]
      rw [hod, hcs]
      rfl
    · rw [h3]
      exact congrArg (fun t => some (Skel.unk t)) (slotOf_on dims e A₀ hcard Φ _ _ _ _ _)
  · -- the maps `b`
    split_ifs at hx with hok
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨b', hb', e1, e2, e3, hslot⟩ := Skel.bmap_mem hb
      simp only [balSkel, List.mem_flatMap, List.mem_map] at hb'
      obtain ⟨i₀, -, j₀, -, x₀, -, rfl⟩ := hb'
      dsimp only at e1 e2 e3 hslot
      have hi : (SK).shape.odec b.1 = i₀.map e := by
        rw [e1, ← ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, ocode_eq_fcode, odec_fcode]
        rfl
      have hj : (SK).shape.odec b.2.1 = j₀.map e := by
        rw [e2, ← ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, ocode_eq_fcode, odec_fcode]
        rfl
      refine ⟨⟨.tensor (remW Bool i₀) (symW κ (bs.word x₀)), remW Bool j₀,
        eqToHom (real_normW R D i₀ (bs.word x₀)) ≫ bs.map x₀ ≫ eqToHom (real_remW R D j₀).symm⟩, ?_, ?_, ?_,
        (hU.bmap b hb).1, ?_⟩
      · simp only [sharpList, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inl (Or.inr ⟨i₀, mem_optList hκ i₀, j₀, mem_optList hκ j₀, x₀, hidx _ _ x₀, rfl⟩)
      · dsimp only
        rw [hi, e3, canonS_toNat, gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
        rfl
      · dsimp only
        rw [hj, gcodes_remW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
        rfl
      · rw [hslot]
        exact congrArg (fun t => some (Skel.unk t)) (slotOf_on dims e A₀ hcard Φ _ _ _ _ _)
    · exact absurd hx (List.not_mem_nil)
  · -- the symmetric generators
    obtain ⟨y', hy', e1, e2, hslot⟩ := Skel.symGen_mem hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy'
    dsimp only at e1 e2 hslot
    refine ⟨⟨symW κ g.1, symW κ g.2.1, eqToHom (real_symW R D g.1) ≫ g.2.2 ≫ eqToHom (real_symW R D g.2.1).symm⟩,
      ?_, ?_, ?_, (hU.sym y hy).1, ?_⟩
    · simp only [sharpList, List.mem_append, List.mem_map]
      exact Or.inr ⟨g, hg, rfl⟩
    · dsimp only
      rw [e1, canonS_toNat, gcodes_symW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
      rfl
    · dsimp only
      rw [e2, canonS_toNat, gcodes_symW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
      rfl
    · rw [hslot]
      exact congrArg (fun t => some (Skel.unk t)) (slotOf_on dims e A₀ hcard Φ _ _ _ _ _)

variable (hs : List DSlot) (qs : List (List ℕ × List ℕ × List (List ℕ)))

local notation "S₀" => declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs
local notation "A₁" => declA dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs

/-- **The generators of the plain calculus of the declared skeleton are read by generators of the whole category**
(Section 44.2), when the generators of the whole category contain the generators of the sharp data. -/
theorem declShape_skelCover (hlen : consts.length = hs.length) (lκ : List κ)
    (lidx : ∀ i j : Option κ, List (bs.idx i j)) (hκ : ∀ l, l ∈ lκ) (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j)
    (hG : ∀ g ∈ sharpList (centralPassages R Z) E bs sg [true, false] lκ lidx, g ∈ G) :
    SkelCover (S₀) (A₁) := by
  intro x hx
  have h1 : ∀ c, (S₀).rcode ((S₀).odec c) = (SK).shape.rcode ((SK).shape.odec c) := by
    intro c
    have hn : (S₀).nrem = (SK).shape.nrem := rfl
    unfold Shape.odec Shape.rcode
    split_ifs <;> first | rfl | omega
  have hsi : (S₀).sharpItems = (SK).shape.sharpItems := by
    unfold Shape.sharpItems
    simp only [h1]
    rfl
  rw [hsi] at hx
  have hU := balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  obtain ⟨g, hg, hx1, hx2, hxc, hxs⟩ :=
    sharpItem_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra lκ lidx hκ hidx x hx
  obtain ⟨c, hc, hc1, hc2, hcs⟩ := catGen_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (hG g hg)
  have hxl := Skel.lt_of_slots hxs
  have hcl := Skel.lt_of_slots hcs
  have hcc := (hU.cat c hc).1
  have hagx := agreeAt_decl dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen ⟨hxc, hxl⟩
  have hagc := agreeAt_decl dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen ⟨hcc, hcl⟩
  obtain ⟨rx, cx, -, mx⟩ := Skel.slot_at hxs
  obtain ⟨rc, cc, -, mc⟩ := Skel.slot_at hcs
  have hlm := length_declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs hlen
  refine ⟨c, hc, hc1.trans hx1.symm, hc2.trans hx2.symm, ?_, ?_, ?_, ?_, ?_⟩
  · show c.2.2 < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length
    rw [hlm]; exact hcl
  · show x.2.2 < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length
    rw [hlm]; exact hxl
  · rw [Shape.rows_withME hagx, Shape.rows_withME hagc, Shape.rows_withQueries, Shape.rows_withQueries, rx, rc]
  · rw [Shape.cols_withME hagx, Shape.cols_withME hagc, Shape.cols_withQueries, Shape.cols_withQueries, cx, cc]
  · rw [Shape.mat_withME hagx, Shape.mat_withME hagc, Shape.mat_withQueries, Shape.mat_withQueries]
    simp only [Shape.mat, rx, rc, cx, cc, mx, mc]

end SymPlGH.Decision.Compile.Bal
