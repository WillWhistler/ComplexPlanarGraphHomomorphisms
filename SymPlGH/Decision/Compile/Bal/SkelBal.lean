module

public import SymPlGH.Decision.Compile.Bal.SkelCorner
public import SymPlGH.Decision.Bounded.BalShapeUniv
public import SymPlGH.Decision.Compile.Bal.RowsSpan
public import SymPlGH.Decision.Compile.Bal.EncInv

/-!
# The balanced skeleton with declared slots

Theorem 45.2 with Section 43, completeness direction. The shape of sharp
data read in the balanced word category lists its constant slots first. The data, the actions and the checks
of the symmetry read only the slots after them (`Skel.used_ok`, `balSkel_usedOK`), so the constant slots may be
replaced by any declared slots `hs` (`declShape`, with the matrices `declA`): the balanced word category stays
a model of the shape with the same data, and of every extension of it by further slots and identities, with
the matrices of the extension (`Shape.extendA`) agreeing with those of the balanced shape at the slots it
reads (`agreeAt_extend`). The model and its data are the same at every extension, so the tokens of the encoding
block at a given index read the encoding at that index in the balanced word category at every extension with the
same literal basis columns (`declEnc_idx`, `declEnc_fixed`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

universe u v

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Fibres

/-! ### The slots read by the data -/

/-- The used-slot condition `UsedOK` is monotone in the predicate. -/
theorem Shape.UsedOK.mono {s : Shape} {P Q : ℕ → Prop} (h : s.UsedOK P) (hPQ : ∀ k, P k → Q k) :
    s.UsedOK Q where
  swap a b ha hb := hPQ _ (h.swap a b ha hb)
  pass a l ha hl := hPQ _ (h.pass a l ha hl)
  bmap b hb := hPQ _ (h.bmap b hb)
  eall x hx := hPQ _ (h.eall x hx)
  sym g hg := hPQ _ (h.sym g hg)
  cat c hc := hPQ _ (h.cat c hc)
  actL c hc i hi := hPQ _ (h.actL c hc i hi)
  actR c hc i hi := hPQ _ (h.actR c hc i hi)

/-- Changing the queries of a shape keeps its used-slot condition. -/
theorem Shape.UsedOK.withQueries {s : Shape} {P : ℕ → Prop} (h : s.UsedOK P)
    (qs : List (List ℕ × List ℕ × List (List ℕ))) : (s.withQueries qs).UsedOK P where
  swap := h.swap
  pass := h.pass
  bmap := h.bmap
  eall := h.eall
  sym := h.sym
  cat := h.cat
  actL := h.actL
  actR := h.actR

namespace Skel

/-- A slot read at an index lies within the slots. -/
theorem lt_of_slots {k : Skel} {n : ℕ} {t : ℕ × ℕ × Option (List (List NumC)) × FM}
    (h : k.slots[n]? = some t) : n < k.slots.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- **The data of a skeleton read only the slots after its constant slots**, when its swaps, passages and
actions are listed in full. -/
theorem used_ok (k : Skel) (hsw : ∀ a < k.nsym, ∃ ha : a < k.sw.length, k.nsym ≤ (k.sw[a]'ha).length)
    (hrp : ∀ a < k.nsym, ∃ ha : a < k.rp.length, k.dims.length - k.nsym ≤ (k.rp[a]'ha).length)
    (hal : ∀ c ≤ k.dims.length, ∃ hc : c < k.al.length, k.kdim ≤ (k.al[c]'hc).length)
    (har : ∀ c ≤ k.dims.length, ∃ hc : c < k.ar.length, k.kdim ≤ (k.ar[c]'hc).length) :
    k.shape.UsedOK (fun j => k.cst.length ≤ j ∧ j < k.slots.length) where
  swap a b ha hb := by
    obtain ⟨ha', hl⟩ := hsw a ha
    have hb' : b < (k.sw[a]'ha').length := lt_of_lt_of_le hb hl
    exact ⟨(numLL_entry (n := k.o₁) ha' hb').1, lt_of_slots (slots_swapIdx ha' hb')⟩
  pass a l ha hl := by
    obtain ⟨ha', hl'⟩ := hrp a ha
    have hl'' : l < (k.rp[a]'ha').length := lt_of_lt_of_le hl hl'
    have h₁ := (numLL_entry (n := k.o₂) ha' hl'').1
    have e : k.o₁ ≤ k.o₂ := Nat.le_add_right _ _
    exact ⟨le_trans e h₁, lt_of_slots (slots_passIdx ha' hl'')⟩
  bmap b hb := by
    obtain ⟨⟨b', j⟩, hj, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h₁, h₂⟩ := mem_numFrom hj
    have h := slots_bm h₂
    rw [Nat.add_sub_cancel' h₁] at h
    have e : k.o₁ ≤ k.o₃ := by unfold o₃ o₂; omega
    exact ⟨le_trans e h₁, lt_of_slots h⟩
  eall x hx := by
    obtain ⟨R, hR, hxR⟩ := List.mem_flatten.1 hx
    obtain ⟨E', hE', hRE⟩ := List.mem_flatten.1 hR
    obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.1 hE'
    obtain ⟨R₀, hR₀, rfl⟩ := List.mem_map.1 hRE
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxR
    obtain ⟨h₁, h₂⟩ := mem_numLLL hE₀ hR₀ hy
    have h := slots_eb h₂
    rw [Nat.add_sub_cancel' h₁] at h
    have e : k.o₁ ≤ k.o₄ := by unfold o₄ o₃ o₂; omega
    exact ⟨le_trans e h₁, lt_of_slots h⟩
  sym g hg := by
    obtain ⟨⟨g', j⟩, hj, rfl⟩ := List.mem_map.1 hg
    obtain ⟨h₁, h₂⟩ := mem_numFrom hj
    have h := slots_sy h₂
    rw [Nat.add_sub_cancel' h₁] at h
    have e : k.o₁ ≤ k.o₅ := by unfold o₅ o₄ o₃ o₂; omega
    exact ⟨le_trans e h₁, lt_of_slots h⟩
  cat g hg := by
    obtain ⟨⟨g', j⟩, hj, rfl⟩ := List.mem_map.1 hg
    obtain ⟨h₁, h₂⟩ := mem_numFrom hj
    have h := slots_cg h₂
    rw [Nat.add_sub_cancel' h₁] at h
    have e : k.o₁ ≤ k.o₆ := by unfold o₆ o₅ o₄ o₃ o₂; omega
    exact ⟨le_trans e h₁, lt_of_slots h⟩
  actL c hc i hi := by
    obtain ⟨hc', hl⟩ := hal c hc
    have hi' : i < (k.al[c]'hc').length := lt_of_lt_of_le hi hl
    have h₁ := (numLL_entry (n := k.o₇) hc' hi').1
    have e : k.o₁ ≤ k.o₇ := by unfold o₇ o₆ o₅ o₄ o₃ o₂; omega
    exact ⟨le_trans e h₁, lt_of_slots (slots_actLIdx hc' hi')⟩
  actR c hc i hi := by
    obtain ⟨hc', hl⟩ := har c hc
    have hi' : i < (k.ar[c]'hc').length := lt_of_lt_of_le hi hl
    have h₁ := (numLL_entry (n := k.o₈) hc' hi').1
    have e : k.o₁ ≤ k.o₈ := by unfold o₈ o₇ o₆ o₅ o₄ o₃ o₂; omega
    exact ⟨le_trans e h₁, lt_of_slots (slots_actRIdx hc' hi')⟩

end Skel

/-! ### Replacing the constant slots -/

/-- Reading the numbering of a list at `j` gives entry `j` with number `n + j`. -/
theorem numFrom_getElem? {α : Type} : ∀ (n : ℕ) (l : List α) (j : ℕ),
    (numFrom n l)[j]? = l[j]?.map fun a => (a, n + j)
  | _, [], _ => rfl
  | n, a :: l, 0 => by simp [numFrom]
  | n, a :: l, j + 1 => by
    simp only [numFrom, List.getElem?_cons_succ]
    rw [numFrom_getElem? (n + 1) l j]
    congr 2
    funext x
    congr 1
    omega

/-- The leaves of a nonempty right-nested word are its list. -/
theorem leaves_rnest {α : Type} : ∀ l : List (Option α), l ≠ [] → leaves (rnest l) = l
  | [], h => absurd rfl h
  | [x], _ => by cases x <;> rfl
  | x :: y :: l, _ => by
    show leaves (leafO x) ++ leaves (rnest (y :: l)) = x :: y :: l
    rw [leaves_rnest (y :: l) (List.cons_ne_nil _ _)]
    cases x <;> rfl

/-- Nesting a word does not change its code list. -/
theorem gcodes_nest {κ : Type} {n : ℕ} (e : κ ≃ Fin n) (Y : Word (Bool ⊕ κ)) : gcodes e (nest Y) = gcodes e Y := by
  unfold gcodes nest
  rw [leaves_rnest _ (leaves_ne Y)]

/-- The entries of a list with its first entries replaced, at the positions after them. -/
theorem getD_replace {α : Type*} (h l t : List α) (d : α) {k : ℕ} (hk : h.length ≤ k) (hk' : k < l.length) :
    ((h ++ l.drop h.length) ++ t).getD k d = l.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_append, List.length_drop]; omega),
    List.getElem?_append_right hk, List.getElem?_drop, Nat.add_sub_cancel' hk]

/-- Past the length of `h`, reading `h ++ l.drop h.length` is reading `l`. -/
theorem getD_replace' {α : Type*} (h l : List α) (d : α) {k : ℕ} (hk : h.length ≤ k) :
    (h ++ l.drop h.length).getD k d = l.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk,
    List.getElem?_drop, Nat.add_sub_cancel' hk]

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
local notation "Mb" => balM dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "Dtb" => balDt dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- **The data of the balanced shape read only the slots after the constant slots.** -/
theorem balSkel_usedOK : (SK).shape.UsedOK (fun j => consts.length ≤ j ∧ j < (SK).slots.length) := by
  refine (Skel.used_ok (SK) ?_ ?_ ?_ ?_).mono fun j hj => ⟨?_, hj.2⟩
  · intro a ha
    have ha' : a < 2 := ha
    exact ⟨by simp [balSkel]; omega, by simp [balSkel]⟩
  · intro a ha
    have ha' : a < 2 := ha
    exact ⟨by simp [balSkel]; omega, by simp [balSkel]⟩
  · intro c hc
    have hc' : c ≤ dims.length := hc
    exact ⟨by simp [balSkel]; omega, by simp [balSkel]⟩
  · intro c hc
    have hc' : c ≤ dims.length := hc
    exact ⟨by simp [balSkel]; omega, by simp [balSkel]⟩
  · have h := hj.1
    simpa [balSkel] using h

/-- The constants are at most as many as the slots. -/
theorem length_cst_le_slots : consts.length ≤ (SK).slots.length := by
  simp [Skel.slots, balSkel]

variable (hs : List DSlot) (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- The matrix entries of the balanced shape with the declared slots `hs` in place of its first slots. -/
abbrev declMats : List (ℕ × ℕ × Option (List (List NumC))) :=
  hs.map DSlot.entry ++ (SK).shape.mats.drop (hs.map DSlot.entry).length

/-- **The balanced shape with the declared slots**, the queries `qs` and no further identities. -/
abbrev declShape : Shape :=
  ((SK).shape.withQueries qs).withME (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs) []

/-- The matrices of the declared slots, then those of the balanced shape. -/
def declA : ℕ → FM := fun k => if k < hs.length then (hs.getD k (0, 0, none, 0)).2.2.2 else (SK).mats k

local notation "S₀" => declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs
local notation "A₁" => declA dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs

/-- The skeleton shape has one matrix per slot. -/
theorem length_shape_mats : (SK).shape.mats.length = (SK).slots.length := List.length_map _

/-- The declared matrices of the balanced skeleton are as many as its slots. -/
theorem length_declMats (hlen : consts.length = hs.length) :
    (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length = (SK).slots.length := by
  have h1 := length_cst_le_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  simp only [List.length_append, List.length_map, List.length_drop, length_shape_mats]
  omega

/-- **The matrices of an extension of the declared shape agree with those of the balanced shape at every
slot after the declared ones.** -/
theorem agreeAt_extend (hlen : consts.length = hs.length) (tl : List DSlot) (qs' : List (List ℕ × List ℕ × List (List ℕ)))
    {k : ℕ} (hk : consts.length ≤ k ∧ k < (SK).slots.length) :
    ((SK).shape.withQueries qs').AgreeAt (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++
      tl.map DSlot.entry) (SK).mats ((S₀).extendA (A₁) tl) k := by
  have hl : (hs.map DSlot.entry).length ≤ k := by rw [List.length_map]; omega
  have hk' : k < (SK).shape.mats.length := by rw [length_shape_mats]; exact hk.2
  have e1 := getD_replace (hs.map DSlot.entry) (SK).shape.mats (tl.map DSlot.entry) (0, 0, none) hl hk'
  have hA : (S₀).extendA (A₁) tl k = (SK).mats k := by
    have h1 : k < (S₀).mats.length := by
      show k < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length
      rw [length_declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs hlen]; exact hk.2
    have h2 : ¬ k < hs.length := by omega
    simp only [Shape.extendA, h1, ite_true, declA, h2, ite_false]
  refine ⟨?_, ?_, hA⟩
  · rw [e1]; rfl
  · rw [e1]; rfl

/-- The matrices of the declared shape agree with those of the balanced shape after the declared slots. -/
theorem agreeAt_decl (hlen : consts.length = hs.length) {k : ℕ} (hk : consts.length ≤ k ∧ k < (SK).slots.length) :
    ((SK).shape.withQueries qs).AgreeAt (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs)
      (SK).mats (A₁) k := by
  have hl : (hs.map DSlot.entry).length ≤ k := by rw [List.length_map]; omega
  have e1 := getD_replace' (hs.map DSlot.entry) (SK).shape.mats (0, 0, none) hl
  have h2 : ¬ k < hs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; rfl
  · rw [e1]; rfl
  · simp only [declA, h2, ite_false]

/-- **The matrices of an extension of the declared shape fit their boxes.** -/
theorem boxed_extend (hlen : consts.length = hs.length) (hhs : ∀ x ∈ hs, Boxed x.1 x.2.1 x.2.2.2)
    (tl : List DSlot) (htl : ∀ x ∈ tl, Boxed x.1 x.2.1 x.2.2.2) (s : Shape) (ext : List (List MTok × List MTok))
    (k : ℕ) :
    Boxed ((s.withME (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry) ext).rows k)
      ((s.withME (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry) ext).cols k)
      ((S₀).extendA (A₁) tl k) := by
  have hL := length_declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs hlen
  have hcs := length_cst_le_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  show Boxed ((declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry).getD k
      (0, 0, none)).1 ((declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++
        tl.map DSlot.entry).getD k (0, 0, none)).2.1 ((S₀).extendA (A₁) tl k)
  by_cases hk1 : k < hs.length
  · have hl : k < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length := by omega
    have e1 : (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry).getD k
        (0, 0, none) = (hs[k]'hk1).entry := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl,
        List.getElem?_append_left (by simpa using hk1), List.getElem?_map, List.getElem?_eq_getElem hk1]
      rfl
    have hA : (S₀).extendA (A₁) tl k = (hs[k]'hk1).2.2.2 := by
      have hl' : k < (S₀).mats.length := hl
      simp only [Shape.extendA, declA]
      rw [ite_of hl', ite_of hk1, List.getD_eq_getElem _ _ hk1]
    rw [e1, hA]
    exact hhs _ (List.getElem_mem hk1)
  · by_cases hk2 : k < (SK).slots.length
    · have hag := agreeAt_extend dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen tl [] ⟨by omega, hk2⟩
      obtain ⟨h1, h2, h3⟩ := hag
      rw [h1, h2, h3]
      exact mats_boxed dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra k
    · have hl : (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length ≤ k := by omega
      have e1 : (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry).getD k
          (0, 0, none) = (tl.map DSlot.entry).getD (k - (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G
            lit extra hs).length) (0, 0, none) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hl]
      have hA : (S₀).extendA (A₁) tl k = (tl.getD (k - (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G
          lit extra hs).length) (0, 0, none, 0)).2.2.2 := by
        have hl' : ¬ k < (S₀).mats.length := by
          show ¬ k < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length; omega
        simp only [Shape.extendA]
        rw [ite_of_not hl']
        rfl
      rw [e1, hA]
      rcases lt_or_ge (k - (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length)
        tl.length with hj | hj
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
          List.getD_eq_getElem _ _ hj]
        exact htl _ (List.getElem_mem hj)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hj,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
        exact fun _ _ _ => rfl

/-- The action slots of the balanced shape have the sizes of their letters. -/
theorem balSkel_actSz (c : ℕ) (hc : c ≤ dims.length) : RowsEnc.ActSz (SK).shape c := by
  intro i hi
  have hiF : i < F.k := hi
  have hc' : c < (SK).al.length := by simp [balSkel]; omega
  have hi' : i < ((SK).al[c]'hc').length := by simpa [balSkel] using hiF
  have hcR : c < (SK).ar.length := by simp [balSkel]; omega
  have hiR : i < ((SK).ar[c]'hcR).length := by simpa [balSkel] using hiF
  have hsL := Skel.slots_actLIdx hc' hi'
  have hsR := Skel.slots_actRIdx hcR hiR
  have eL : ((SK).al[c]'hc')[i]'hi' = ((BD).dimU c, (BD).dimU c, (BD).fL [c] i) := by simp [balSkel]
  have eR : ((SK).ar[c]'hcR)[i]'hiR = ((BD).dimU c, (BD).dimU c, (BD).fR [c] i) := by simp [balSkel]
  rw [eL] at hsL
  rw [eR] at hsR
  obtain ⟨hr, hcl, -, -⟩ := Skel.slot_at hsL
  obtain ⟨hr', hcl', -, -⟩ := Skel.slot_at hsR
  rw [cdim_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c]
  exact ⟨hr, hcl, hr', hcl'⟩

/-- The sizes of the action slots transfer along an agreement at the used slots. -/
theorem Shape.actSz_withME {s : Shape} {m : List (ℕ × ℕ × Option (List (List NumC)))}
    {ex : List (List MTok × List MTok)} {A A' : ℕ → FM} (hu : s.UsedOK (s.AgreeAt m A A')) {c : ℕ}
    (hc : c ≤ s.dims.length) (h : RowsEnc.ActSz s c) : RowsEnc.ActSz (s.withME m ex) c := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  exact ⟨(Shape.rows_withME (hu.actL c hc i hi)).trans h1, (Shape.cols_withME (hu.actL c hc i hi)).trans h2,
    (Shape.rows_withME (hu.actR c hc i hi)).trans h3, (Shape.cols_withME (hu.actR c hc i hi)).trans h4⟩

variable (𝒮 : SymmetricSpaces D d) (tl : List DSlot) (ext : List (List MTok × List MTok))

local notation "Te" => Shape.withME (Shape.withQueries (Skel.shape (SK)) qs)
  (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ List.map DSlot.entry tl) ext
local notation "Tq" => Shape.withME (Shape.withQueries (Skel.shape (SK))
  (Model.univQs (Shape.withQueries (Skel.shape (SK)) qs)))
  (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ List.map DSlot.entry tl) ext

/-- The extension of the declared shape is the balanced shape with the declared and appended slots. -/
theorem declShape_extend : (S₀).extend tl ext = Te := rfl

/-- The completion of the extension by its universal diagram lists. -/
theorem declShape_extend_fillUniv : ((S₀).extend tl ext).fillUniv = Tq := by
  rw [declShape_extend, Shape.fillUniv_withME]
  rfl

include hbs in
/-- **The balanced word category is a model of every extension of the declared shape** (Theorem 45.2
with Section 43): for
sharp data passing the checks of the word lemma with symmetric spaces `𝒮`, the
completion of the declared shape with further slots `tl` and identities `ext` by its universal diagram lists
has matrices in their boxes, passes the action checks and the checks of the symmetry, and the balanced
word category is a model of it in which the images of the data pass the listed checks; every listed term
of every tested space reads a map of `C` (`PhiRd`). -/
theorem declModel {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)} (hcups : sg = cupsList r s ++ sg₀)
    (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (eb Lb : ℕ) (heb : 1 ≤ eb) (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    (hG : ∀ g ∈ G, eb * (wlen g.1 + wlen g.2.1) ≤ Lb) (hcov : (Mb).Covers (Dtb) qs)
    (hlen : consts.length = hs.length) (hhs : ∀ x ∈ hs, Boxed x.1 x.2.1 x.2.2.2)
    (htl : ∀ x ∈ tl, Boxed x.1 x.2.1 x.2.2.2) :
    (∀ k, Boxed ((Tq).rows k) ((Tq).cols k) ((S₀).extendA (A₁) tl k)) ∧
      (Tq).ActionChecks ((S₀).extendA (A₁) tl) ∧ (Tq).SymChecks ((S₀).extendA (A₁) tl) ∧
      ∃ (Mo : Model (Tq) ((S₀).extendA (A₁) tl)) (Da : Mo.WData), Da.Matches ∧ Mo.ListedChecksAt Da ∧
        ∀ (i j : Option (Tq).Rem) (U V : Word (Tq).Sym), ∀ f ∈ Mo.hterms i j U V,
          PhiRd dims e A₀ hcard Φ ((Tq).rl i ++ (Tq).sl U) ((Tq).rl j ++ (Tq).sl V) (Mo.r.read f) := by
  have hD := balDt_matches dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  have hS := bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  have hA : ∀ qs, ((SK).shape.withQueries qs).ActionChecks (SK).mats := fun qs =>
    Shape.actionChecks_of_balData (BD) rfl (fun _ => rfl)
      (actL_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
      (actR_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
  have hsym := fun qs =>
    balShape_symChecks_cups dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hcups hc hx qs
  obtain ⟨hok0, hsym0⟩ := hsym qs
  have hL := Model.listedChecksAt_covers (Mb) hcov hD hS hsym0 hok0 (hA _)
    (balDt_appendChecksB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg)
    (balDt_catTestsB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg eb Lb heb hE hH hG)
  have hL' : ((Mb).withQ (Model.univQs ((SK).shape.withQueries qs))).ListedChecksAt
      ((Dtb).withQ (Model.univQs ((SK).shape.withQueries qs))) := Model.ListedChecksAt.withQ_withQ qs _ hL
  have hu : ((SK).shape.withQueries (Model.univQs ((SK).shape.withQueries qs))).UsedOK
      (((SK).shape.withQueries (Model.univQs ((SK).shape.withQueries qs))).AgreeAt
        (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry) (SK).mats
        ((S₀).extendA (A₁) tl)) :=
    ((balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQueries _).mono
      fun k hk => agreeAt_extend dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen tl _ hk
  refine ⟨boxed_extend dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen hhs tl htl
    ((SK).shape.withQueries (Model.univQs ((SK).shape.withQueries qs))) ext, ?_, ?_, ?_⟩
  · refine Shape.actionChecks_of_balData (BD) rfl (fun _ => rfl) (fun c i hi => ?_) (fun c i hi => ?_)
    · exact (actL_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c i hi).trans
        (Shape.fbox_act_withME (e := ext) hu c i hi).1.symm
    · exact (actR_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c i hi).trans
        (Shape.fbox_act_withME (e := ext) hu c i hi).2.symm
  · have hsF := hsym (Model.univQs ((SK).shape.withQueries qs))
    exact Shape.SymChecks.withME hsF.2 hsF.1 ((Mb).withQ _) (hS.withQ _) hu
  · refine ⟨((Mb).withQ _).withME ext hu, ((Dtb).withQ _).withME ext hu, (hD.withQ _).withME ext hu,
      hL'.withME ext hu, ?_⟩
    refine Model.hterms_withME_of (P := PhiRd dims e A₀ hcard Φ) ext hu fun i j U V f hf => ?_
    rw [Shape.rl_withQueries, Shape.rl_withQueries, Shape.sl_withQueries, Shape.sl_withQueries, Model.read_withQ]
    exact hterms_phiRd dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg _ i j U V f hf

/-- The encodings of the general word of codes `cs` in the balanced word category with the data of the balanced
shape. -/
def declEncs (cs : List ℕ) :
    List (Block ((Mb).withQ qs).R ((Mb).withQ qs).D
      (real (gl ((Mb).withQ qs).R ((Mb).withQ qs).D) (((SK).shape.withQueries qs).canonG cs))) :=
  encodings ((Dtb).withQ qs).P ((Dtb).withQ qs).E (((SK).shape.withQueries qs).canonG cs)

local notation "LE" => declEncs dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra qs

include hbs in
/-- **The block of the encoding at index `i` reads the encoding at index `i`** (Lemma 43.2): at an
extension of the declared shape with literal basis columns `bas`, the tokens of the block at index `i` of the
encoding of the general word of codes `cs` evaluate to the flat reading of the encoding at index `i` in the balanced
word category, which reads a map of `C` between words with the codes of the general word and of the block. -/
theorem declEnc_idx (hdl : 2 ≤ dims.length) (hlen : consts.length = hs.length) (bas : List ℕ) (hk : 0 < F.k)
    (hb : RowsEnc.BasisOK (s := Te) (A := (S₀).extendA (A₁) tl) bas) (cs : List ℕ) :
    (LE cs).length = (encBlocks (S₀) bas cs).length ∧
      ∀ (i : ℕ) (h₁ : i < (LE cs).length) (h₂ : i < (encBlocks (S₀) bas cs).length),
        PhiRd dims e A₀ hcard Φ ((S₀).gl' ((S₀).canonG cs))
            (blkNl (S₀) ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).1 ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.1)
            (((Mb).withQ qs).r.read ((LE cs).get ⟨i, h₁⟩).2.2) ∧
          RowsTok.Ev ((Te).mat ((S₀).extendA (A₁) tl)) (Te).rows (Te).cols ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.2
            ((S₀).csz (blkNl (S₀) ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).1 ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.1),
              (S₀).csz ((S₀).gl' ((S₀).canonG cs)), ((Mb).withQ qs).r.read ((LE cs).get ⟨i, h₁⟩).2.2) := by
  have hD := balDt_matches dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  have hS := bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
  have hu : ((SK).shape.withQueries qs).UsedOK (((SK).shape.withQueries qs).AgreeAt
      (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs ++ tl.map DSlot.entry) (SK).mats
      ((S₀).extendA (A₁) tl)) :=
    ((balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQueries qs).mono
      fun k hk => agreeAt_extend dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen tl qs hk
  have hD' := (hD.withQ qs).withME ext hu
  have hS' := (hS.withQ qs).withME ext hu
  have hA : RowsRd.ActAll (Te) := fun c hc =>
    Shape.actSz_withME (ex := ext) hu hc (balSkel_actSz dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c hc)
  have hR := forall₂_encodings_withME (RowsRd.encodings_rd (s := Te) hk hb hA hdl hD' hS' cs)
  rw [show encBlocks (Te) bas cs = encBlocks (S₀) bas cs from Shape.encBlocks_extend (S₀) bas tl ext cs] at hR
  obtain ⟨hl, hget⟩ := List.forall₂_iff_get.1 hR
  refine ⟨hl, fun i h₁ h₂ => ?_⟩
  have hmem := List.get_mem (encodings ((Dtb).withQ qs).P ((Dtb).withQ qs).E
    (((SK).shape.withQueries qs).canonG cs)) ⟨i, h₁⟩
  obtain ⟨h1, h2, h3⟩ := hget i h₁ h₂
  generalize hp : (encodings ((Dtb).withQ qs).P ((Dtb).withQ qs).E
    (((SK).shape.withQueries qs).canonG cs)).get ⟨i, h₁⟩ = p at hmem h1 h2 h3
  -- everything in the balanced word category of the balanced shape
  have eT : ((Mb).withQ qs).r.osz (real (gl ((Mb).withQ qs).R ((Mb).withQ qs).D)
      (((SK).shape.withQueries qs).canonG cs)) = (S₀).csz ((S₀).gl' ((S₀).canonG cs)) := by
    show szL ((Mb).withQ qs).r.dim (((Mb).withQ qs).r.ol _) = _
    rw [((Mb).withQ qs).ol_greal, ← RowsRd.csz_eq ((Mb).withQ qs) _ (Shape.inner_gl _), Shape.csz_withME,
      Shape.gl'_withME, Shape.canonG_withME]
  have eN : ((Mb).withQ qs).r.osz (normal ((Mb).withQ qs).R ((Mb).withQ qs).D p.1 p.2.1) =
      (S₀).csz (blkNl (S₀) ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).1 ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.1) := by
    show szL ((Mb).withQ qs).r.dim (((Mb).withQ qs).r.ol _) = _
    rw [((Mb).withQ qs).ol_normal, ← RowsRd.csz_eq ((Mb).withQ qs) _
      (Shape.inner_append.2 ⟨Shape.inner_rl _, Shape.inner_sl _⟩), h2, h1, blkNl, Shape.csz_withME,
      Shape.rl_withME, Shape.odec_withME, Shape.sl_withME, Shape.canonS_withME]
  have key := Model.encodings_withQ_of qs (M := Mb) (Dt := Dtb)
    (encodings_phiRd dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra) _ p hmem
  rw [eT, eN] at h3
  subst hp
  refine ⟨?_, h3⟩
  rw [blkNl, Shape.gl'_withME, Shape.canonG_withME, Shape.rl_withME, Shape.odec_withME, Shape.sl_withME,
    Shape.canonS_withME, ← h1, ← h2]
  exact key

include hbs in
/-- **The encoding blocks of the declared shape read fixed maps of `C`** (Lemma 43.2): when some
extension has literal basis columns `bas`, the tokens of every block of the encoding of the general word of codes
`cs` evaluate, at every extension with these basis columns, to the flat reading of one map of `C` between words
with the codes of the general word and of the block, with their sizes. The model and its data are the same at
every extension, so the encoding read at the index of the block is the same map. -/
theorem declEnc_fixed (hdl : 2 ≤ dims.length) (hlen : consts.length = hs.length) (bas : List ℕ) (hk : 0 < F.k)
    (tl₀ : List DSlot) (ext₀ : List (List MTok × List MTok))
    (hb₀ : RowsEnc.BasisOK (s := (S₀).extend tl₀ ext₀) (A := (S₀).extendA (A₁) tl₀) bas) (cs : List ℕ) :
    ∀ q ∈ encBlocks (S₀) bas cs, ∃ Mt,
      PhiRd dims e A₀ hcard Φ ((S₀).gl' ((S₀).canonG cs)) (blkNl (S₀) q.1 q.2.1) Mt ∧
      ∀ (tl' : List DSlot) (ext' : List (List MTok × List MTok)),
        RowsEnc.BasisOK (s := (S₀).extend tl' ext') (A := (S₀).extendA (A₁) tl') bas →
        RowsTok.Ev (((S₀).extend tl' ext').mat ((S₀).extendA (A₁) tl')) ((S₀).extend tl' ext').rows
          ((S₀).extend tl' ext').cols q.2.2
          ((S₀).csz (blkNl (S₀) q.1 q.2.1), (S₀).csz ((S₀).gl' ((S₀).canonG cs)), Mt) := by
  -- at every extension with these basis columns, the block at index `i` reads the encoding at index `i`
  have hat : ∀ (tl' : List DSlot) (ext' : List (List MTok × List MTok)),
      RowsEnc.BasisOK (s := (S₀).extend tl' ext') (A := (S₀).extendA (A₁) tl') bas →
      (LE cs).length = (encBlocks (S₀) bas cs).length ∧
      ∀ (i : ℕ) (h₁ : i < (LE cs).length) (h₂ : i < (encBlocks (S₀) bas cs).length),
        PhiRd dims e A₀ hcard Φ ((S₀).gl' ((S₀).canonG cs))
            (blkNl (S₀) ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).1 ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.1)
            (((Mb).withQ qs).r.read ((LE cs).get ⟨i, h₁⟩).2.2) ∧
          RowsTok.Ev (((S₀).extend tl' ext').mat ((S₀).extendA (A₁) tl')) ((S₀).extend tl' ext').rows
            ((S₀).extend tl' ext').cols ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.2
            ((S₀).csz (blkNl (S₀) ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).1 ((encBlocks (S₀) bas cs).get ⟨i, h₂⟩).2.1),
              (S₀).csz ((S₀).gl' ((S₀).canonG cs)), ((Mb).withQ qs).r.read ((LE cs).get ⟨i, h₁⟩).2.2) := by
    intro tl' ext' hb
    exact declEnc_idx dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs tl' ext' hdl hlen bas hk hb cs
  intro q hq
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 hq
  have hi' : i < (LE cs).length := (hat tl₀ ext₀ hb₀).1 ▸ hi
  exact ⟨((Mb).withQ qs).r.read ((LE cs).get ⟨i, hi'⟩).2.2, ((hat tl₀ ext₀ hb₀).2 i hi' hi).1,
    fun tl' ext' hb => ((hat tl' ext' hb).2 i hi' hi).2⟩

/-! ### The facts of the declared shape -/

/-- The declared slots come first, with their matrices. -/
theorem declShape_head (n : ℕ) (hn : n < hs.length) :
    (S₀).mats.getD n (0, 0, none) = (hs[n]'hn).entry ∧ (A₁) n = (hs[n]'hn).2.2.2 := by
  refine ⟨?_, ?_⟩
  · show (hs.map DSlot.entry ++ (SK).shape.mats.drop (hs.map DSlot.entry).length).getD n (0, 0, none) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hn), List.getElem?_map,
      List.getElem?_eq_getElem hn]
    rfl
  · simp only [declA]
    rw [ite_of hn, List.getD_eq_getElem _ _ hn]

/-- No other slot of the declared shape has literal entries. -/
theorem declShape_lits (hlen : consts.length = hs.length) (k : ℕ) (hk : hs.length ≤ k) : (S₀).litOf k = none := by
  show ((declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).getD k (0, 0, none)).2.2 = none
  rw [getD_replace' (hs.map DSlot.entry) (SK).shape.mats (0, 0, none) (by simpa using hk)]
  exact Skel.litOf_of_le (by simp [balSkel]; omega)

/-- The generators of the whole category of the declared shape are the codes of `G`, in order. -/
theorem declShape_cat : (S₀).catGens.map (fun c => (c.1, c.2.1)) =
    G.map fun g => (gcodes e g.1, gcodes e g.2.1) := by
  show ((numFrom (SK).o₆ (SK).cg).map (fun g => (g.1.1, g.1.2.1, g.2))).map (fun c => (c.1, c.2.1)) = _
  rw [List.map_map, show ((fun c : List ℕ × List ℕ × ℕ => (c.1, c.2.1)) ∘
      fun g : (List ℕ × List ℕ × Slot) × ℕ => (g.1.1, g.1.2.1, g.2)) =
      (fun x : List ℕ × List ℕ × Slot => (x.1, x.2.1)) ∘ Prod.fst from rfl, ← List.map_map, map_fst_numFrom]
  simp [balSkel]

/-- The slot of the generator `j` of the whole category. -/
theorem declShape_catGen (j : ℕ) (hj : j < G.length) :
    (S₀).catGens.getD j ([], [], 0) = (gcodes e (G[j]'hj).1, gcodes e (G[j]'hj).2.1, (SK).o₆ + j) := by
  show ((numFrom (SK).o₆ (SK).cg).map (fun g => (g.1.1, g.1.2.1, g.2))).getD j ([], [], 0) = _
  have hcg : (SK).cg[j]? = some (gcodes e (G[j]'hj).1, gcodes e (G[j]'hj).2.1,
      slotOf dims hcard ((balΨ dims e A₀ Φ).map (X := nest (G[j]'hj).1) (Y := nest (G[j]'hj).2.1)
        ((toNest (gl R D) (G[j]'hj).1).inv ≫ (G[j]'hj).2.2 ≫ (toNest (gl R D) (G[j]'hj).2.1).hom))) := by
    simp [balSkel, hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, numFrom_getElem?, hcg]
  rfl

/-- **The slots of the generators of the whole category hold the readings of `G`**, with the sizes of their
words. -/
theorem declShape_catRead (hlen : consts.length = hs.length) (j : ℕ) (hj : j < G.length) :
    ((S₀).catGens.getD j ([], [], 0)).2.2 < (S₀).mats.length ∧
    (S₀).rows ((S₀).catGens.getD j ([], [], 0)).2.2 = (S₀).csz (gcodes e (G[j]'hj).2.1) ∧
    (S₀).cols ((S₀).catGens.getD j ([], [], 0)).2.2 = (S₀).csz (gcodes e (G[j]'hj).1) ∧
    (S₀).mat (A₁) ((S₀).catGens.getD j ([], [], 0)).2.2 = (BD).flatCat.read (Φ.map (G[j]'hj).2.2) := by
  rw [declShape_catGen dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs j hj]
  have hcg : (SK).cg[j]? = some (gcodes e (G[j]'hj).1, gcodes e (G[j]'hj).2.1,
      slotOf dims hcard ((balΨ dims e A₀ Φ).map (X := nest (G[j]'hj).1) (Y := nest (G[j]'hj).2.1)
        ((toNest (gl R D) (G[j]'hj).1).inv ≫ (G[j]'hj).2.2 ≫ (toNest (gl R D) (G[j]'hj).2.1).hom))) := by
    simp [balSkel, hj]
  have hslot := Skel.slots_cg hcg
  have hlt := Skel.lt_of_slots hslot
  have hge : consts.length ≤ (SK).o₆ + j := by
    have : (SK).o₁ ≤ (SK).o₆ := by unfold Skel.o₆ Skel.o₅ Skel.o₄ Skel.o₃ Skel.o₂; omega
    have e1 : (SK).o₁ = consts.length := by simp [Skel.o₁, balSkel]
    omega
  have hag := agreeAt_decl dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen ⟨hge, hlt⟩
  have hc : (gcodes e (G[j]'hj).1, gcodes e (G[j]'hj).2.1, (SK).o₆ + j) ∈ (SK).shape.catGens := by
    have hn := numFrom_getElem? (SK).o₆ (SK).cg j
    rw [hcg] at hn
    exact List.mem_map.2 ⟨_, List.mem_of_getElem? hn, rfl⟩
  have hsz := (bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).catGen _ hc
  obtain ⟨hr, hcl, -⟩ := hsz
  have eY : (SK).shape.gl' ((SK).shape.canonG (gcodes e (G[j]'hj).2.1)) = gcodes e (G[j]'hj).2.1 := by
    rw [canonG_gcodes]
    exact (gcodes_wmap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _).symm.trans (gcodes_nest e _)
  have eX : (SK).shape.gl' ((SK).shape.canonG (gcodes e (G[j]'hj).1)) = gcodes e (G[j]'hj).1 := by
    rw [canonG_gcodes]
    exact (gcodes_wmap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _).symm.trans (gcodes_nest e _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (SK).o₆ + j < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length
    rw [length_declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs hlen]; exact hlt
  · rw [Shape.rows_withME hag, Shape.rows_withQueries, hr, (Mb).ol_greal, ← RowsRd.csz_eq (Mb) _ (Shape.inner_gl _),
      eY]
    rfl
  · rw [Shape.cols_withME hag, Shape.cols_withQueries, hcl, (Mb).ol_greal, ← RowsRd.csz_eq (Mb) _ (Shape.inner_gl _),
      eX]
    rfl
  · rw [Shape.mat_withME hag, Shape.mat_withQueries, mat_of_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _ hslot]
    exact (read_conj_toNest (balΨ dims e A₀ Φ) (BD).flatCat (G[j]'hj).2.2).trans
      ((BD).flatCat.read_eqToHom _ _ _)

/-- The matrix of an action slot of the balanced shape is the flat action. -/
theorem balSkel_matL (c : ℕ) (hc : c ≤ dims.length) (i : ℕ) (hi : i < F.k) :
    (SK).shape.mat (SK).mats ((SK).shape.actLIdx c i) = (BD).fL [c] i := by
  obtain ⟨hr, hcl, -, -⟩ := balSkel_actSz dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c hc i hi
  rw [actL_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c i hi]
  have hb := boxed_fbox ((SK).shape.rows ((SK).shape.actLIdx c i)) ((SK).shape.cols ((SK).shape.actLIdx c i))
    ((SK).mats ((SK).shape.actLIdx c i))
  rw [hr, hcl] at hb
  rw [Shape.mat, hr, hcl]
  exact (fbox_of_boxed hb).symm

/-- The stored right action matrices of the balanced skeleton are the flat right actions. -/
theorem balSkel_matR (c : ℕ) (hc : c ≤ dims.length) (i : ℕ) (hi : i < F.k) :
    (SK).shape.mat (SK).mats ((SK).shape.actRIdx c i) = (BD).fR [c] i := by
  obtain ⟨-, -, hr, hcl⟩ := balSkel_actSz dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c hc i hi
  rw [actR_eq dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c i hi]
  have hb := boxed_fbox ((SK).shape.rows ((SK).shape.actRIdx c i)) ((SK).shape.cols ((SK).shape.actRIdx c i))
    ((SK).mats ((SK).shape.actRIdx c i))
  rw [hr, hcl] at hb
  rw [Shape.mat, hr, hcl]
  exact (fbox_of_boxed hb).symm

/-- **The action slots of the declared shape hold the flat actions of the reference.** -/
theorem declShape_act (hlen : consts.length = hs.length) (c : ℕ) (hc : c ≤ dims.length) (i : ℕ) (hi : i < F.k) :
    ((S₀).actLIdx c i < (S₀).mats.length ∧ (S₀).mat (A₁) ((S₀).actLIdx c i) = (BD).fL [c] i) ∧
    ((S₀).actRIdx c i < (S₀).mats.length ∧ (S₀).mat (A₁) ((S₀).actRIdx c i) = (BD).fR [c] i) := by
  have hL := (balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).actL c hc i hi
  have hR := (balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).actR c hc i hi
  have hm := length_declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs hlen
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (SK).shape.actLIdx c i < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length
    rw [hm]; exact hL.2
  · rw [Shape.actLIdx_withME, Shape.actLIdx_withQueries,
      Shape.mat_withME (agreeAt_decl dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen hL),
      Shape.mat_withQueries]
    exact balSkel_matL dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c hc i hi
  · show (SK).shape.actRIdx c i < (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length
    rw [hm]; exact hR.2
  · rw [Shape.actRIdx_withME, Shape.actRIdx_withQueries,
      Shape.mat_withME (agreeAt_decl dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen hR),
      Shape.mat_withQueries]
    exact balSkel_matR dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c hc i hi

/-- The action slots of the declared shape have the sizes of their letters. -/
theorem declShape_actSz (hlen : consts.length = hs.length) (c : ℕ) (hc : c ≤ dims.length) :
    RowsEnc.ActSz (S₀) c :=
  Shape.actSz_withME (((balSkel_usedOK dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQueries qs).mono
    fun _ hk => agreeAt_decl dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs hlen hk) hc
    (Shape.actSz_withQueries _ qs (balSkel_actSz dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra c hc))

end SymPlGH.Decision.Compile.Bal
