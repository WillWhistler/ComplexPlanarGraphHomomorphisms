module

public import SymPlGH.Decision.Compile.Bal.BalSharp
public import SymPlGH.Decision.Compile.Bal.ActionComplete

/-!
# Sharp data read in the balanced word category pass the listed checks

Section 43 and Theorem 45.2, completeness direction. The balanced word category
of the bimodules `A₀` is a model of the shape of the data (`balM`): its letter sizes, reference
dimension and action slots are those listed (`actL_eq`, `actR_eq`). The images of the sharp data
along the reading `balΨ`, with the generators read from the shape, are data of the word lemma in the
model (`balDt`) read from the shape (`balDt_matches`), all map tests pass (`bal_slots`), the symmetric
maps they generate are the images of the sharp symmetric maps (`sym_eq`), so they pass the checks of
the word lemma (`balDt_appendChecks`) and the generators of the whole category pass the slide and
context tests (`balDt_catTests`). With a spanning query list the listed checks follow
(`exists_balShapeData_queries`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "BD" => balData A₀ dims hcard

/-- The matrix of a slot holding the reading of a map is that reading. -/
theorem mat_of_slot {n : ℕ} {X Y : BalObj A₀} (f : X ⟶ Y)
    (h : (SK).slots[n]? = some (Skel.unk (slotOf dims hcard f))) :
    (SK).shape.mat (SK).mats n = (BD).flatCat.read f := by
  obtain ⟨hr, hc, -, hm⟩ := Skel.slot_at h
  rw [Shape.mat, hr, hc, hm]
  exact fbox_of_boxed ((BD).flatCat.boxed f)

/-- The left action on a single letter is boxed at the dimension of the letter. -/
theorem boxed_fL (c i : ℕ) : Boxed ((BD).dimU c) ((BD).dimU c) ((BD).fL [c] i) := by
  show Boxed _ _ ((BD).flatL (leafW c) i)
  unfold BalData.flatL
  split
  · have h := boxed_matE ((BD).bnum (leafW c)) ((BD).bnum (leafW c))
      (BalObj.bL (BD).A (leafW c) ((BD).F.b ⟨i, by assumption⟩))
    have hs : szL (BD).dimU (wflatU (leafW c)) = (BD).dimU c := by rw [wflatU_leafW, BalData.szL_single]
    intro a b hab
    exact h a b (by rw [hs]; exact hab)
  · exact fun _ _ _ => rfl

/-- The right action on a single letter is boxed at the dimension of the letter. -/
theorem boxed_fR (c i : ℕ) : Boxed ((BD).dimU c) ((BD).dimU c) ((BD).fR [c] i) := by
  show Boxed _ _ ((BD).flatR (leafW c) i)
  unfold BalData.flatR
  split
  · have h := boxed_matE ((BD).bnum (leafW c)) ((BD).bnum (leafW c))
      (BalObj.bR (BD).A (leafW c) (MulOpposite.op ((BD).F.b ⟨i, by assumption⟩)))
    have hs : szL (BD).dimU (wflatU (leafW c)) = (BD).dimU c := by rw [wflatU_leafW, BalData.szL_single]
    intro a b hab
    exact h a b (by rw [hs]; exact hab)
  · exact fun _ _ _ => rfl

/-- The letter dimensions of the shape of the skeleton are those of the balanced data. -/
theorem cdim_eq (c : ℕ) : (SK).shape.cdim c = (BD).dimU c := by
  cases c <;> rfl

/-- A flat matrix boxed at size `0 × 0` equals the `0 × 0` box of every flat matrix. -/
theorem fbox_zero_of_boxed {A : FM} (h : Boxed 0 0 A) (B : FM) : A = fbox 0 0 B := by
  funext i j
  simp only [fbox, Nat.not_lt_zero, and_false, ite_false]
  exact h i j (by simp)

/-- Letters beyond the listed ones have dimension zero. -/
theorem dimU_of_le {c : ℕ} (hc : ¬ c < dims.length + 1) : (BD).dimU c = 0 := by
  cases c with
  | zero => omega
  | succ g =>
    show dims.getD g 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

/-- The left action of reference coordinate `i` on letter `c` is the boxed matrix of the
    corresponding action slot of the shape. -/
theorem actL_eq (c i : ℕ) (hi : i < (SK).shape.kdim) :
    (BD).fL [c] i = fbox ((SK).shape.cdim c) ((SK).shape.cdim c) ((SK).shape.mat (SK).mats ((SK).shape.actLIdx c i)) := by
  rw [cdim_eq]
  by_cases hc : c < dims.length + 1
  · have hc' : c < (SK).al.length := by simp [balSkel, hc]
    have hi' : i < ((SK).al[c]'hc').length := by simpa [balSkel] using (show i < F.k from hi)
    have hs := Skel.slots_actLIdx hc' hi'
    have hent : ((SK).al[c]'hc')[i]'hi' = ((BD).dimU c, (BD).dimU c, (BD).fL [c] i) := by
      simp [balSkel]
    rw [hent] at hs
    obtain ⟨hr, hcl, -, hm⟩ := Skel.slot_at hs
    rw [Shape.mat, hr, hcl, hm]
    simp only [Skel.unk]
    rw [fbox_of_boxed (boxed_fL dims A₀ hcard c i), fbox_of_boxed (boxed_fL dims A₀ hcard c i)]
  · have h0 := dimU_of_le dims A₀ hcard hc
    have hb := boxed_fL dims A₀ hcard c i
    rw [h0] at hb ⊢
    exact fbox_zero_of_boxed hb _

/-- The right action of reference coordinate `i` on letter `c` is the boxed matrix of the
    corresponding action slot of the shape. -/
theorem actR_eq (c i : ℕ) (hi : i < (SK).shape.kdim) :
    (BD).fR [c] i = fbox ((SK).shape.cdim c) ((SK).shape.cdim c) ((SK).shape.mat (SK).mats ((SK).shape.actRIdx c i)) := by
  rw [cdim_eq]
  by_cases hc : c < dims.length + 1
  · have hc' : c < (SK).ar.length := by simp [balSkel, hc]
    have hi' : i < ((SK).ar[c]'hc').length := by simpa [balSkel] using (show i < F.k from hi)
    have hs := Skel.slots_actRIdx hc' hi'
    have hent : ((SK).ar[c]'hc')[i]'hi' = ((BD).dimU c, (BD).dimU c, (BD).fR [c] i) := by
      simp [balSkel]
    rw [hent] at hs
    obtain ⟨hr, hcl, -, hm⟩ := Skel.slot_at hs
    rw [Shape.mat, hr, hcl, hm]
    simp only [Skel.unk]
    rw [fbox_of_boxed (boxed_fR dims A₀ hcard c i), fbox_of_boxed (boxed_fR dims A₀ hcard c i)]
  · have h0 := dimU_of_le dims A₀ hcard hc
    have hb := boxed_fR dims A₀ hcard c i
    rw [h0] at hb ⊢
    exact fbox_zero_of_boxed hb _

/-- **The balanced word category as a model of the shape of the data.** -/
def balM : Model (SK).shape (SK).mats :=
  (BD).model rfl (fun _ => rfl) (actL_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    (actR_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)

local notation "M" => balM dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The images of the passages. -/
abbrev balP : LetterPassages (Fin (dims.length - 2)) (Fin 2) (shR A₀) (shD A₀) :=
  (centralPassages R Z).mapR (balΨ dims e A₀ Φ)

/-- The images of the maps `b`. -/
abbrev balBs : RemainderMaps (Fin (dims.length - 2)) (Fin 2) (shR A₀) (shD A₀) :=
  bs.mapR (balΨ dims e A₀ Φ)

/-- The images of the decompositions. -/
abbrev balE : Decompositions (Fin (dims.length - 2)) (Fin 2) (shR A₀) (shD A₀) :=
  E.mapR (balΨ dims e A₀ Φ)

/-- **The data of the shape in the model**: the images of the sharp data, and the listed generators
read from the shape. -/
def balDt : (M).WData where
  P := balP dims e A₀ Φ Z
  bs := balBs dims e A₀ Φ bs
  E := balE dims e A₀ Φ E
  gens U V := {f | ∃ g ∈ (SK).shape.allSym, U = (SK).shape.canonS g.1 ∧ V = (SK).shape.canonS g.2.1 ∧
    (M).r.read f = (SK).shape.mat (SK).mats g.2.2}
  G X Y := {f | ∃ g ∈ (SK).shape.catGens, X = (SK).shape.canonG g.1 ∧ Y = (SK).shape.canonG g.2.1 ∧
    (M).r.read f = (SK).shape.mat (SK).mats g.2.2}

local notation "Dt" => balDt dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "MS" => mat_of_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The swap slot of the shape at `(a, b)` holds the matrix of the swap of the balanced data. -/
theorem slot_swap (a b : Fin 2) : (SK).slots[(SK).shape.swapIdx a b]? =
    some (Skel.unk (slotOf dims hcard ((balP dims e A₀ Φ Z).swap a b))) := by
  have ha : a.val < (SK).sw.length := by have := a.isLt; simp [balSkel]; omega
  have hb : b.val < ((SK).sw[a.val]'ha).length := by have := b.isLt; simp [balSkel]; omega
  have h := Skel.slots_swapIdx ha hb
  have key : ∀ a₁ b₁ : Fin 2, a₁ = a → b₁ = b → slotOf dims hcard ((balP dims e A₀ Φ Z).swap a₁ b₁) =
      slotOf dims hcard ((balP dims e A₀ Φ Z).swap a b) := by
    intro a₁ b₁ h₁ h₂; subst h₁ h₂; rfl
  have hent : ((SK).sw[a.val]'ha)[b.val]'hb = slotOf dims hcard ((balP dims e A₀ Φ Z).swap a b) := by
    simp only [balSkel, List.getElem_map]
    exact key _ _ (Fin.ext (by simp)) (Fin.ext (by simp))
  rw [hent] at h
  exact h

/-- The slot at the passage index of a remainder letter holds the slot of the corresponding passage
    map. -/
theorem slot_remPass (a : Fin 2) (l : Fin (dims.length - 2)) : (SK).slots[(SK).shape.passIdx a l]? =
    some (Skel.unk (slotOf dims hcard ((balP dims e A₀ Φ Z).remPass a l))) := by
  have ha : a.val < (SK).rp.length := by have := a.isLt; simp [balSkel]; omega
  have hl : l.val < ((SK).rp[a.val]'ha).length := by have := l.isLt; simp [balSkel]
  have h := Skel.slots_passIdx ha hl
  have key : ∀ (a₁ : Fin 2) (l₁ : Fin (dims.length - 2)), a₁ = a → l₁ = l →
      slotOf dims hcard ((balP dims e A₀ Φ Z).remPass a₁ l₁) =
        slotOf dims hcard ((balP dims e A₀ Φ Z).remPass a l) := by
    intro a₁ l₁ h₁ h₂; subst h₁ h₂; rfl
  have hent : ((SK).rp[a.val]'ha)[l.val]'hl = slotOf dims hcard ((balP dims e A₀ Φ Z).remPass a l) := by
    simp only [balSkel, List.getElem_map]
    exact key _ _ (Fin.ext (by simp)) (Fin.ext (by simp))
  rw [hent] at h
  exact h

/-- The row of the block list stored in the skeleton is the encoded block list of the balanced
    data. -/
theorem eb_row (c : ℕ) (hc : c < (SK).eb.length) (l : Fin (dims.length - 2))
    (hl : l.val < ((SK).eb[c]'hc).length) :
    ((SK).eb[c]'hc)[l.val]'hl = ((balE dims e A₀ Φ E).blocks (fdec (dims.length - 2) c) l).map
      fun x => (fcode x.1, encW (wN x.2.1), slotOf dims hcard x.2.2) := by
  have key : ∀ (c₁ : ℕ) (h₁ : c₁ = c) (l₁ : Fin (dims.length - 2)) (h₂ : l₁ = l),
      ((balE dims e A₀ Φ E).blocks (fdec (dims.length - 2) c₁) l₁).map
        (fun x => (fcode x.1, encW (wN x.2.1), slotOf dims hcard x.2.2)) =
      ((balE dims e A₀ Φ E).blocks (fdec (dims.length - 2) c) l).map
        (fun x => (fcode x.1, encW (wN x.2.1), slotOf dims hcard x.2.2)) := by
    intro c₁ h₁ l₁ h₂; subst h₁ h₂; rfl
  simp only [balSkel, List.getElem_map]
  exact key _ (List.getElem_range _) _ (Fin.ext (by simp))

/-- The block lists of the balanced data correspond entry by entry to the block lists of the
    skeleton shape. -/
theorem blocks_rel (i : Option (SK).shape.Rem) (l : (SK).shape.Rem) :
    List.Forall₂ (fun x y => y.1 = fcode x.1 ∧ y.2.1 = encW (wN x.2.1) ∧
      (SK).slots[y.2.2]? = some (Skel.unk (slotOf dims hcard x.2.2)))
      ((balE dims e A₀ Φ E).blocks i l) ((SK).shape.eblk ((SK).shape.ocode i) l.val) := by
  have hlen : (SK).eb.length = dims.length - 1 := by simp [balSkel]
  have hc : (SK).shape.ocode i < (SK).eb.length := by
    rw [hlen, ocode_eq_fcode]
    have h1 := fcode_le i
    have h2 := l.isLt
    have hn : (SK).shape.nrem = dims.length - 2 := rfl
    omega
  have hl : l.val < ((SK).eb[(SK).shape.ocode i]'hc).length := by
    have := l.isLt; simp [balSkel]; exact this
  have key := Skel.forall₂_eblk hc hl
  rw [eb_row dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ hc l hl, ocode_eq_fcode] at key
  erw [fdec_fcode] at key
  rw [List.forall₂_map_left_iff, ← ocode_eq_fcode] at key
  exact key

/-- **The data are read from the shape.** -/
theorem balDt_matches : (Dt).Matches where
  swap a b := (MS _ (slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra a b)).symm
  remPass a l := (MS _ (slot_remPass dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra a l)).symm
  bs_to {i j} x := by
    obtain ⟨⟨i₀, j₀, x₀⟩, hi, hj⟩ := x
    subst hi hj
    have hbm : (rcode e i₀, rcode e j₀, encW (wmap Bool.toNat (bs.word x₀)),
        slotOf dims hcard ((balΨ dims e A₀ Φ).bmapR rfl rfl (bs.map x₀))) ∈ (SK).bm := by
      simp only [balSkel, List.mem_flatMap, List.mem_map]
      exact ⟨i₀, mem_remIdx e i₀, j₀, mem_remIdx e j₀, x₀, @mem_enumOf _ (hbs i₀ j₀) x₀, rfl⟩
    obtain ⟨c, hc, h1, h2, h3, hslot⟩ := Skel.exists_bmapIdx hbm
    refine ⟨c, hc, h1.trans (ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra i₀).symm,
      h2.trans (ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra j₀).symm, ?_, ?_⟩
    · rw [h3]; exact (canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _).symm
    · exact (MS _ hslot).symm
  bs_from b hb i j h1 h2 := by
    obtain ⟨b', hb', e1, e2, e3, hslot⟩ := Skel.bmap_mem hb
    simp only [balSkel, List.mem_flatMap, List.mem_map] at hb'
    obtain ⟨i₀, -, j₀, -, x₀, -, rfl⟩ := hb'
    have hi : i = i₀.map e := ocode_injective dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
      (h1.symm.trans (e1.trans (ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra i₀).symm))
    have hj : j = j₀.map e := ocode_injective dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
      (h2.symm.trans (e2.trans (ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra j₀).symm))
    subst hi hj
    refine ⟨⟨⟨i₀, j₀, x₀⟩, rfl, rfl⟩, ?_, (MS _ hslot).symm⟩
    rw [e3]; exact (canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _).symm
  blocks i l := (blocks_rel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra i l).imp
    fun x y h => ⟨by rw [h.1]; exact (odec_fcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra x.1).symm,
      by rw [h.2.1]; exact ((SK).shape.canonS_encW x.2.1).symm, (MS _ h.2.2).symm⟩
  gens _ _ _ := Iff.rfl
  G _ _ _ := Iff.rfl

/-- A slot holding the slot of a morphism between the given objects satisfies the slot check. -/
theorem slotOK_of {n : ℕ} {X Y X' Y' : BalObj A₀} (f : X' ⟶ Y') (hX : X' = X) (hY : Y' = Y)
    (h : (SK).slots[n]? = some (Skel.unk (slotOf dims hcard f))) : (M).SlotOK X Y n := by
  subst hX hY
  obtain ⟨hr, hc, -, -⟩ := Skel.slot_at h
  exact ⟨hr, hc, f, (MS f h).symm⟩

/-- If two lists are related entrywise, every member of the second is related to some member of the
    first. -/
theorem exists_of_forall₂_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (b : β) (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b :=
  exists_of_forall₂ h.flip b hb

/-- **The map tests of the shape pass in the model.** -/
theorem bal_slots : (M).SlotsRead where
  swap a b := slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ rfl rfl (slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra a b)
  remPass a l := slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ rfl rfl (slot_remPass dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra a l)
  bmap b hb i j h1 h2 := by
    obtain ⟨b', hb', e1, e2, e3, hslot⟩ := Skel.bmap_mem hb
    simp only [balSkel, List.mem_flatMap, List.mem_map] at hb'
    obtain ⟨i₀, -, j₀, -, x₀, -, rfl⟩ := hb'
    have hi : i = i₀.map e := ocode_injective dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
      (h1.symm.trans (e1.trans (ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra i₀).symm))
    have hj : j = j₀.map e := ocode_injective dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
      (h2.symm.trans (e2.trans (ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra j₀).symm))
    subst hi hj
    refine slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ ?_ rfl hslot
    rw [e3, canonS_toNat]
    try rfl
  block i l x hx := by
    obtain ⟨y, -, h1, h2, h3⟩ := exists_of_forall₂_right (blocks_rel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra i l) x hx
    refine slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra y.2.2 rfl ?_ h3
    rw [h1, h2]
    exact (congrArg₂ (fun i U => normal (M).R (M).D i U) (odec_fcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra y.1)
      ((SK).shape.canonS_encW y.2.1)).symm
  symGen g hg := by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨y, hy, h1, h2, hslot⟩ := Skel.symGen_mem hg
      obtain ⟨⟨U₀, V₀, f₀⟩, -, rfl⟩ := List.mem_map.1 hy
      refine slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ ?_ ?_ hslot
      · rw [h1, canonS_toNat]; try rfl
      · rw [h2, canonS_toNat]; try rfl
    · simp only [Shape.swapGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      refine slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ ?_ ?_
        (slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra ⟨a, ha⟩ ⟨b, hb⟩)
      · exact congrArg (real (M).D) (Model.canonS_pair (s := (SK).shape) ⟨a, ha⟩ ⟨b, hb⟩).symm
      · exact congrArg (real (M).D) (Model.canonS_pair (s := (SK).shape) ⟨b, hb⟩ ⟨a, ha⟩).symm
  catGen g hg := by
    obtain ⟨y, hy, h1, h2, hslot⟩ := Skel.catGen_mem hg
    obtain ⟨⟨X₀, Y₀, g₀⟩, -, rfl⟩ := List.mem_map.1 hy
    refine slotOK_of dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ ?_ ?_ hslot
    · rw [h1, canonG_gcodes]; try rfl
    · rw [h2, canonG_gcodes]; try rfl

/-- The images of the sharp symmetric maps. -/
abbrev balS : SymmetricSpaces (shD A₀) (BalObj.monoidalDagger A₀) :=
  (fullSpaces D d).mapR (balΨ dims e A₀ Φ)

/-- Two symmetric spaces on the same letters agree once their families of spaces agree. -/
theorem symmetricSpaces_eq {Λ : Type} {X : Λ → BalObj A₀} {𝒮 𝒯 : SymmetricSpaces X (BalObj.monoidalDagger A₀)}
    (h : 𝒮.S = 𝒯.S) : 𝒮 = 𝒯 := by
  obtain ⟨S, _, _, _, _, _, _, _⟩ := 𝒮
  obtain ⟨T, _, _, _, _, _, _, _⟩ := 𝒯
  subst h
  rfl
/-- The listed generators are images of sharp symmetric maps. -/
theorem gens_sub (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens sg))
    (U V : Word (SK).shape.Sym) (f : real (M).D U ⟶ real (M).D V) (hf : f ∈ (Dt).gens U V) :
    f ∈ (balS dims e A₀ Φ).S U V := by
  obtain ⟨g, hg, hU, hV, hr⟩ := hf
  subst hU hV
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨y, hy, h1, h2, hslot⟩ := Skel.symGen_mem hg
    obtain ⟨⟨U₀, V₀, f₀⟩, -, rfl⟩ := List.mem_map.1 hy
    have e1 : (SK).shape.canonS g.1 = wmap boolFin U₀ := by
      rw [h1]; exact canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra U₀
    have e2 : (SK).shape.canonS g.2.1 = wmap boolFin V₀ := by
      rw [h2]; exact canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra V₀
    have hm := MS _ hslot
    revert f hr
    rw [e1, e2]
    intro f hr
    have hf : f = (balΨ dims e A₀ Φ).symR (U := U₀) (V := V₀) rfl rfl f₀ :=
      (M).r.read_injective (hr.trans hm)
    rw [hf]
    exact SymmetricSpaces.mem_mapR_S.2 ⟨f₀, Submodule.mem_top, rfl⟩
  · simp only [Shape.swapGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have hm := MS _ (slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra ⟨a, ha⟩ ⟨b, hb⟩)
    revert f hr
    rw [Model.canonS_pair (s := (SK).shape) ⟨a, ha⟩ ⟨b, hb⟩, Model.canonS_pair (s := (SK).shape) ⟨b, hb⟩ ⟨a, ha⟩]
    intro f hr
    have hf : f = (balP dims e A₀ Φ Z).swap ⟨a, ha⟩ ⟨b, hb⟩ := (M).r.read_injective (hr.trans hm)
    rw [hf]
    exact (h.mapR (Φ := balΨ dims e A₀ Φ)).swap_mem _ _

/-- **The symmetric maps of the data are the images of the sharp symmetric maps.** -/
theorem sym_eq (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens sg)) :
    (Dt).sym = balS dims e A₀ Φ := by
  refine symmetricSpaces_eq A₀ (funext fun U => funext fun V => le_antisymm ?_ ?_)
  · exact @genS_le (M).C (M).cat (M).mon (M).preadd (M).lin (M).mpre (M).mlin _ (M).D (M).d (Dt).gens _ (fun U V f hf => gens_sub dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h U V f hf) U V
  · intro f hf
    refine (h.mapR (Φ := balΨ dims e A₀ Φ)).generated (genS (M).d (Dt).gens) ?_
      (genSpaces (M).d (Dt).gens).id_mem (genSpaces (M).d (Dt).gens).comp_mem
      (genSpaces (M).d (Dt).gens).tensor_mem (genSpaces (M).d (Dt).gens).adjoint_mem
      (genSpaces (M).d (Dt).gens).assoc_mem (genSpaces (M).d (Dt).gens).leftUnitor_mem
      (genSpaces (M).d (Dt).gens).rightUnitor_mem U V hf
    rintro U' V' _ ⟨U₀, V₀, rfl, rfl, f₀, hf₀, rfl⟩
    refine gen_mem_genSpaces _ _ ?_
    have hy : (encW (wmap Bool.toNat U₀), encW (wmap Bool.toNat V₀),
        slotOf dims hcard ((balΨ dims e A₀ Φ).symR (U := U₀) (V := V₀) rfl rfl f₀)) ∈ (SK).sy :=
      List.mem_map.2 ⟨⟨U₀, V₀, f₀⟩, hf₀, rfl⟩
    obtain ⟨c, hc, h1, h2, hslot⟩ := Skel.exists_symGen hy
    refine ⟨c, List.mem_append_left _ hc, ?_, ?_, (MS _ hslot).symm⟩
    · rw [h1]; exact (canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra U₀).symm
    · rw [h2]; exact (canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra V₀).symm

set_option maxHeartbeats 2000000 in
/-- **The data pass the checks of the word lemma.** -/
theorem balDt_appendChecks (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens sg)) :
    AppendChecks (Dt).sym (Dt).bs (Dt).P (Dt).E (Dt).gens := by
  have ch' := h.mapR (Φ := balΨ dims e A₀ Φ)
  have hg0 : (Dt).sym.GeneratedBy (Dt).gens := genSpaces_generatedBy _ _
  rw [sym_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h] at hg0
  have key : AppendChecks (balS dims e A₀ Φ) (Dt).bs (Dt).P (Dt).E (Dt).gens := by
    refine ⟨?_, ?_, ?_, hg0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ch'.unitary
    · exact ch'.isometric
    · exact ch'.swap_mem
    · exact ch'.pairs
    · exact ch'.adjoints
    · exact ch'.remainder
    · exact ch'.range
    · exact ch'.pfx
    · exact ch'.slides
    · exact fun l U V g hg => qmap_mem ch' (gens_sub dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h U V g hg) l
  rw [sym_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h]
  exact key

/-- **The generators of the whole category pass the slide and context tests.** -/
theorem balDt_catTests (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens sg))
    (hH : ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤)
    (X Y : Word ((SK).shape.Sym ⊕ (SK).shape.Rem)) (g : real (gl (M).R (M).D) X ⟶ real (gl (M).R (M).D) Y)
    (hg : g ∈ (Dt).G X Y) :
    (∀ a, SlideWord (Dt).P (.letter a) g) ∧ ContextTest (Dt).sym (Dt).bs (Dt).P (Dt).E g := by
  obtain ⟨c, hc, hX, hY, hr⟩ := hg
  subst hX hY
  obtain ⟨y, hy, h1, h2, hslot⟩ := Skel.catGen_mem hc
  obtain ⟨⟨X₀, Y₀, g₀⟩, -, rfl⟩ := List.mem_map.1 hy
  have hm := MS _ hslot
  revert g hr
  rw [h1, h2, canonG_gcodes, canonG_gcodes]
  intro g hr
  let g₁ := (toNest (gl R D) X₀).inv ≫ g₀ ≫ (toNest (gl R D) Y₀).hom
  have hg : g = (balΨ dims e A₀ Φ).map (X := nest X₀) (Y := nest Y₀) g₁ :=
    (M).r.read_injective (hr.trans hm)
  subst hg
  rw [sym_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h]
  refine ⟨fun a => ?_, ContextTest.mapR (Φ := balΨ dims e A₀ Φ) (P := centralPassages R Z)
    (sharp_catChecks Z bs E hH g₁).2⟩
  have hs := SlideWord.mapR (Φ := balΨ dims e A₀ Φ) (P := centralPassages R Z)
    (sharp_slideWord Z g₁ (boolFin.symm a))
  simp only [wmap] at hs
  have ha : (boolFin (boolFin.symm a) : Fin 2) = a := boolFin.apply_symm_apply a
  exact ha ▸ hs


/-- The matrix of the slot of a map is boxed at the slot's dimensions. -/
theorem boxed_slotOf {X Y : BalObj A₀} (f : X ⟶ Y) :
    Boxed (slotOf dims hcard f).1 (slotOf dims hcard f).2.1 (slotOf dims hcard f).2.2 :=
  (BD).flatCat.boxed f

/-- Every slot of the skeleton is boxed to its stated size. -/
theorem slots_boxed : ∀ t ∈ (SK).slots, Boxed t.1 t.2.1 t.2.2.2 := by
  intro t ht
  unfold Skel.slots at ht
  simp only [List.mem_append] at ht
  rcases ht with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.1 h
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, -, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨j, -, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
    obtain ⟨R', hR, rfl⟩ := List.mem_map.1 hl
    obtain ⟨row, hrow, hu⟩ := List.mem_flatten.1 hu
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hR
    obtain ⟨l', -, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_slotOf dims A₀ hcard _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_fL dims A₀ hcard c i
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    exact boxed_fR dims A₀ hcard c i

/-- Every matrix of the skeleton is boxed at the dimensions listed in the shape. -/
theorem mats_boxed (n : ℕ) : Boxed ((SK).shape.rows n) ((SK).shape.cols n) ((SK).mats n) := by
  rcases h : (SK).slots[n]? with _ | t
  · have hm : (SK).mats n = 0 := by
      simp only [Skel.mats, List.getD_eq_getElem?_getD, h, Option.getD_none]
    rw [hm]; exact fun _ _ _ => rfl
  · obtain ⟨hr, hc, -, hm⟩ := Skel.slot_at h
    rw [hr, hc, hm]
    exact slots_boxed dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra t (List.mem_of_getElem? h)

include hbs in
/-- **Sharp data read in the balanced word category give a passing shape at a spanning query list**
(Section 43 and Theorem 45.2): for some query list `qs` the shape of the data
with the queries `qs` has matrices fitting their boxes, and the balanced word category is a model of it
in which the data read from the shape pass the listed checks, its action slots pass the action checks
(`Shape.actionChecks_of_balData`); its letters have the sizes `dims`, its reference the dimension
`F.k`; its first slots hold the readings of the images of `consts` with the literal entries `lit`,
and the readings of the images of the maps `G` are generators of its whole category. -/
theorem exists_balShapeData_queries (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens sg))
    (hH : ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤) :
    ∃ qs : List (List ℕ × List ℕ × List (List ℕ)),
      (∀ k, Boxed (((SK).shape.withQueries qs).rows k) (((SK).shape.withQueries qs).cols k) ((SK).mats k)) ∧
      ((SK).shape.withQueries qs).ActionChecks (SK).mats ∧
      (∃ (Mo : Model ((SK).shape.withQueries qs) (SK).mats) (Da : Mo.WData), Da.Matches ∧ Mo.ListedChecksAt Da) ∧
      ((SK).shape.withQueries qs).dims = dims ∧ ((SK).shape.withQueries qs).kdim = F.k ∧
      ((SK).shape.withQueries qs).nsym = 2 ∧ ((SK).shape.withQueries qs).extra = extra ∧
      (∀ n (hn : n < consts.length), ((SK).shape.withQueries qs).litOf n = lit n ∧
        (SK).mats n = (balData A₀ dims hcard).flatCat.read (Φ.map consts[n].2.2)) ∧
      (∀ k, consts.length ≤ k → ((SK).shape.withQueries qs).litOf k = none) ∧
      (∀ g ∈ G, ∃ c ∈ ((SK).shape.withQueries qs).catGens, c.1 = gcodes e g.1 ∧ c.2.1 = gcodes e g.2.1 ∧
        (SK).mats c.2.2 = (balData A₀ dims hcard).flatCat.read (Φ.map g.2.2)) := by
  obtain ⟨qs, hq⟩ := (M).exists_listedChecks (Dt)
    (bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    (balDt_matches dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    (balDt_appendChecks dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h)
    (balDt_catTests dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h hH)
  have hA : ((SK).shape.withQueries qs).ActionChecks (SK).mats :=
    Shape.actionChecks_of_balData (BD) rfl (fun _ => rfl)
      (actL_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
      (actR_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
  refine ⟨qs, mats_boxed dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, hA,
    ⟨(M).withQ qs, (Dt).withQ qs, (balDt_matches dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQ qs,
      hq⟩, rfl, rfl, rfl, rfl, ?_, fun k hk => Skel.litOf_of_le (by simpa [balSkel] using hk), ?_⟩
  · intro n hn
    have h1 := Skel.slots_cst (SK) (show n < (SK).cst.length by simpa [balSkel] using hn)
    have h2 : (SK).cst[n]? = some ((slotOf dims hcard (Φ.map consts[n].2.2)).1,
        (slotOf dims hcard (Φ.map consts[n].2.2)).2.1, lit n, (slotOf dims hcard (Φ.map consts[n].2.2)).2.2) := by
      simp [balSkel, hn]
    obtain ⟨-, -, hl, hm⟩ := Skel.slot_at (h1.trans h2)
    exact ⟨hl, hm⟩
  · intro g hg
    have hmem : (gcodes e g.1, gcodes e g.2.1,
        slotOf dims hcard ((balΨ dims e A₀ Φ).map (X := nest g.1) (Y := nest g.2.1)
          ((toNest (gl R D) g.1).inv ≫ g.2.2 ≫ (toNest (gl R D) g.2.1).hom))) ∈ (SK).cg :=
      List.mem_map.2 ⟨g, hg, rfl⟩
    obtain ⟨c, hc, h1, h2, hslot⟩ := Skel.exists_catGen hmem
    obtain ⟨-, -, -, hm⟩ := Skel.slot_at hslot
    refine ⟨c, hc, h1, h2, hm.trans ?_⟩
    exact (read_conj_toNest (balΨ dims e A₀ Φ) (BD).flatCat g.2.2).trans ((BD).flatCat.read_eqToHom _ _ _)

end SymPlGH.Decision.Compile.Bal
