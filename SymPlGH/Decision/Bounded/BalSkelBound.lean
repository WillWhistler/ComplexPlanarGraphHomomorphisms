module

public import SymPlGH.Decision.Bounded.QueryCover
public import SymPlGH.Decision.Compile.Bal.BalSharp

/-!
# The numbers of the shape of sharp data

Theorems 43.9 and 45.2. The shape `balSkel` of sharp data read in the balanced word
category has every number and list length at most `B` (`balSkel_withinB`) as soon as `B` bounds: the
letter sizes and the reference dimension raised to the largest number `Lw` of leaves of a word of the data,
the number of letters, the number of slots computed from the numbers of maps `b`, of blocks, of symmetric
generators, of listed constants and generators, and twice `Lw`. A slot of a map between balanced words
has sizes the products of the letter sizes over the leaves of its words (`slotOf_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Bounded

universe u v

/-! ### Words and their tokens -/

/-- The letter list of a word has one entry per leaf. -/
theorem length_wflatU : ∀ W : Word ℕ, (wflatU W).length = nlv W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp [wflatU, length_wflatU U, length_wflatU V]

/-- If every letter dimension is at most `Dm`, the size of a list of letters is at most `Dm` to the
    power of its length. -/
theorem szL_le_pow (dim : ℕ → ℕ) {Dm : ℕ} (h : ∀ c, dim c ≤ Dm) : ∀ l : List ℕ, szL dim l ≤ Dm ^ l.length
  | [] => by simp [szL]
  | c :: l => by
    have := szL_le_pow dim h l
    simp only [szL, List.map_cons, List.prod_cons, List.length_cons] at this ⊢
    rw [pow_succ']
    exact Nat.mul_le_mul (h c) this

/-- The code of a word has `2 nlv - 1` tokens. -/
theorem length_encW : ∀ W : Word ℕ, (encW W).length + 1 = 2 * nlv W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by
    have := length_encW U; have := length_encW V
    simp only [encW, List.length_append, List.length_singleton, nlv_tensor]; omega

/-- If all letters of a word are at most `N`, all tokens of its code are at most `N + 2`. -/
theorem encW_le {N : ℕ} : ∀ W : Word ℕ, (∀ c ∈ wflatU W, c ≤ N) → ∀ t ∈ encW W, t ≤ N + 2
  | .empty, _, t, ht => by simp [encW] at ht; omega
  | .letter c, h, t, ht => by
    simp only [encW, List.mem_singleton] at ht
    have := h (c + 1) (by simp [wflatU]); omega
  | .tensor U V, h, t, ht => by
    simp only [encW, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | ht
    · exact encW_le U (fun c hc => h c (by simp [wflatU, hc])) t ht
    · exact encW_le V (fun c hc => h c (by simp [wflatU, hc])) t ht
    · omega

/-- Renaming letters keeps the leaf count. -/
theorem nlv_wmap {α β : Type} (f : α → β) : ∀ W : Word α, nlv (wmap f W) = nlv W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp only [wmap, nlv_tensor, nlv_wmap f U, nlv_wmap f V]

/-- If `f a + 1 ≤ N` for all `a`, every code in the letter list of a renamed word is at most `N`. -/
theorem wflatU_wmap_le {α : Type} (f : α → ℕ) {N : ℕ} (hf : ∀ a, f a + 1 ≤ N) :
    ∀ W : Word α, ∀ c ∈ wflatU (wmap f W), c ≤ N
  | .empty, c, hc => by simp [wflatU] at hc; omega
  | .letter a, c, hc => by simp [wflatU] at hc; have := hf a; omega
  | .tensor U V, c, hc => by
    simp only [wflatU, List.mem_append] at hc
    rcases hc with hc | hc
    · exact wflatU_wmap_le f hf U c hc
    · exact wflatU_wmap_le f hf V c hc

/-- The leaf count of a word is the length of its list of leaves. -/
theorem nlv_eq_length_leaves {α : Type} (W : Word α) : nlv W = (leaves W).length := rfl

/-! ### Balanced words -/

section Bal

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)

/-- If each letter realizes as a one-leaf word, the realization of every word has its leaf count. -/
theorem nlv_real_word {L : Type} (W : L → BalObj A₀) (hW : ∀ l, nlv (W l).word = 1) :
    ∀ X : Word L, nlv (real W X).word = nlv X
  | .empty => rfl
  | .letter l => hW l
  | .tensor X Y => by
    show nlv (Word.tensor (real W X).word (real W Y).word) = _
    rw [nlv_tensor, nlv_tensor, nlv_real_word W hW X, nlv_real_word W hW Y]

/-- Every realized letter of the sharp data is a one-leaf word. -/
theorem nlv_gl {n : ℕ} : ∀ l : Fin 2 ⊕ Fin n, nlv (gl (shR A₀) (shD A₀) l).word = 1
  | .inl _ => rfl
  | .inr _ => rfl

/-- Every realized symmetric letter is a one-leaf word. -/
theorem nlv_shD (a : Fin 2) : nlv (shD A₀ a).word = 1 := rfl

/-- The leaf count of a tensor of balanced objects is the sum of the leaf counts. -/
theorem nlv_tens (X Y : BalObj A₀) : nlv (X ⊗ Y).word = nlv X.word + nlv Y.word := nlv_tensor X.word Y.word

/-- Every realized remainder letter is a one-leaf word. -/
theorem nlv_shR {n : ℕ} (l : Fin n) : nlv (shR A₀ l).word = 1 := rfl

/-- Every realized optional remainder is a one-leaf word. -/
theorem nlv_rem {n : ℕ} : ∀ i : Option (Fin n), nlv (rem (shR A₀) i).word = 1
  | none => rfl
  | some _ => rfl

/-- Every balanced letter is a one-leaf word. -/
theorem nlv_balW {κ : Type} {n : ℕ} (e : κ ≃ Fin n) (l : Bool ⊕ κ) : nlv (balW A₀ e l).word = 1 := rfl

end Bal

/-! ### Slot sizes -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)

/-- **The sizes of a slot** are at most the bound of the letter sizes raised to the numbers of leaves. -/
theorem slotOf_le {Dm : ℕ} (hDm : ∀ c, (balData A₀ dims hcard).dimU c ≤ Dm) {X Y : BalObj A₀} (f : X ⟶ Y) :
    (slotOf dims hcard f).1 ≤ Dm ^ nlv Y.word ∧ (slotOf dims hcard f).2.1 ≤ Dm ^ nlv X.word := by
  refine ⟨?_, ?_⟩
  · show szL (balData A₀ dims hcard).dimU (wflatU Y.word) ≤ _
    rw [← length_wflatU]; exact szL_le_pow _ hDm _
  · show szL (balData A₀ dims hcard).dimU (wflatU X.word) ≤ _
    rw [← length_wflatU]; exact szL_le_pow _ hDm _

/-- Coding letters keeps the leaf count. -/
theorem nlv_wN {n : ℕ} : ∀ U : Word (Fin n), nlv (wN U) = nlv U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp only [wN, nlv_tensor, nlv_wN U, nlv_wN V]

/-- Every code in the letter list of a coded word over `Fin n` is at most `n`. -/
theorem wflatU_wN_le {n : ℕ} : ∀ U : Word (Fin n), ∀ c ∈ wflatU (wN U), c ≤ n
  | .empty, c, hc => by simp [wN] at hc; omega
  | .letter a, c, hc => by simp [wN] at hc; have := a.isLt; omega
  | .tensor U V, c, hc => by
    simp only [wN, wflatU, List.mem_append] at hc
    rcases hc with hc | hc
    · exact wflatU_wN_le U c hc
    · exact wflatU_wN_le V c hc

/-- Tokens of a word with letter codes below `N`: at most `2 Lw` of them, each at most `N + 2`. -/
theorem tokLe_encW {W : Word ℕ} {N Lw B : ℕ} (hW : ∀ c ∈ wflatU W, c ≤ N) (hL : nlv W ≤ Lw)
    (hB : 2 * Lw ≤ B) (hN : N + 2 ≤ B) : TokLe B (encW W) := by
  refine ⟨?_, fun t ht => (encW_le W hW t ht).trans hN⟩
  have := length_encW W; omega

/-- The code of a Boolean word with at most `Lw` leaves has its tokens bounded by `B` when `2 Lw +
    4 ≤ B`. -/
theorem tokLe_bool {U : Word Bool} {Lw B : ℕ} (hL : nlv U ≤ Lw) (hB : 2 * Lw + 4 ≤ B) :
    TokLe B (encW (wmap Bool.toNat U)) :=
  tokLe_encW (wflatU_wmap_le _ (N := 2) (fun a => by cases a <;> decide) U)
    ((nlv_wmap _ U).trans_le hL) (by omega) (by omega)

/-- The code of a word over `Fin n` with at most `Lw` leaves has its tokens bounded by `B` when `2
    Lw ≤ B` and `n + 2 ≤ B`. -/
theorem tokLe_wN {n : ℕ} {U : Word (Fin n)} {Lw B : ℕ} (hL : nlv U ≤ Lw) (hB : 2 * Lw ≤ B)
    (hn : n + 2 ≤ B) : TokLe B (encW (wN U)) :=
  tokLe_encW (wflatU_wN_le U) (by rw [nlv_wN]; exact hL) hB hn

variable (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The enumeration of a finite type has its cardinality as length. -/
theorem length_enumOf (α : Type) [Finite α] : (enumOf α).length = Nat.card α := by
  let _ := Fintype.ofFinite α
  unfold enumOf
  rw [Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]

/-- If each `f a` for `a ∈ l` has length at most `M`, then `l.flatMap f` has length at most
    `l.length * M`. -/
theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) {M : ℕ} (h : ∀ a ∈ l, (f a).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ M fun x hx => ?_).trans (by simp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact h a ha

/-- If every member of a list of lists has length at most `M`, the flattening has length at most
    `L.length * M`. -/
theorem length_flatten_le {α : Type*} (L : List (List α)) {M : ℕ} (h : ∀ l ∈ L, l.length ≤ M) :
    L.flatten.length ≤ L.length * M := by
  rw [← List.flatMap_id']
  exact length_flatMap_le L id h

/-- There are `n + 1` optional remainder indices. -/
theorem length_remIdx {n : ℕ} (e' : κ ≃ Fin n) : (remIdx e').length = n + 1 := by
  simp [remIdx]

/-- **The number of slots of the shape.** -/
theorem balSkel_nslots_le {Nb Ne : ℕ} (hbsn : ∀ i j, Nat.card (bs.idx i j) ≤ Nb)
    (hEn : ∀ i l, (E.blocks i l).length ≤ Ne) :
    (SK).slots.length ≤ consts.length + 4 + 2 * dims.length + (dims.length + 1) * ((dims.length + 1) * Nb) +
      dims.length * (dims.length * Ne) + sg.length + G.length + 2 * ((dims.length + 1) * F.k) := by
  have hcst : (SK).cst.length = consts.length := by simp [balSkel]
  have hsw : (SK).sw.flatten.length = 4 := by
    simp [balSkel, Function.comp_def, List.map_const']
  have hrp : (SK).rp.flatten.length ≤ 2 * dims.length := by
    refine (length_flatten_le _ (M := dims.length) fun l hl => ?_).trans ?_
    · simp only [balSkel, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨a, rfl⟩ := hl
      simp
    · simp [balSkel]
  have hbm : (SK).bm.length ≤ (dims.length + 1) * ((dims.length + 1) * Nb) := by
    simp only [balSkel]
    refine (length_flatMap_le _ _ (M := (dims.length + 1) * Nb) fun i _ => ?_).trans ?_
    · refine (length_flatMap_le _ _ (M := Nb) fun j _ => ?_).trans ?_
      · rw [List.length_map, @length_enumOf _ (hbs i j)]; exact hbsn i j
      · rw [length_remIdx]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [length_remIdx]; exact Nat.mul_le_mul_right _ (by omega)
  have heb : ((SK).eb.map List.flatten).flatten.length ≤ dims.length * (dims.length * Ne) := by
    refine (length_flatten_le _ (M := dims.length * Ne) fun l hl => ?_).trans ?_
    · simp only [balSkel, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hl
      obtain ⟨c, -, rfl⟩ := hl
      refine (length_flatten_le _ (M := Ne) fun r hr => ?_).trans ?_
      · simp only [List.mem_map, List.mem_finRange, true_and] at hr
        obtain ⟨l, rfl⟩ := hr
        rw [List.length_map]
        simp only [Decompositions.mapR, List.length_map]
        exact hEn _ _
      · simp only [List.length_map, List.length_finRange]; exact Nat.mul_le_mul_right _ (by omega)
    · simp only [balSkel, List.length_map, List.length_range]; exact Nat.mul_le_mul_right _ (by omega)
  have hsy : (SK).sy.length = sg.length := by simp [balSkel]
  have hcg : (SK).cg.length = G.length := by simp [balSkel]
  have hal : (SK).al.flatten.length ≤ (dims.length + 1) * F.k :=
    (length_flatten_le _ (M := F.k) fun l hl => by
      simp only [balSkel, List.mem_map, List.mem_range] at hl
      obtain ⟨c, -, rfl⟩ := hl; simp).trans (by simp [balSkel])
  have har : (SK).ar.flatten.length ≤ (dims.length + 1) * F.k :=
    (length_flatten_le _ (M := F.k) fun l hl => by
      simp only [balSkel, List.mem_map, List.mem_range] at hl
      obtain ⟨c, -, rfl⟩ := hl; simp).trans (by simp [balSkel])
  simp only [Skel.slots, List.length_append, List.length_map]
  omega

/-- Nesting a word adds at most one leaf. -/
theorem nlv_nest_le {α : Type} (W : Word α) : nlv (nest W) ≤ nlv W + 1 :=
  (nlv_rnest_le _).trans (le_of_eq rfl)

/-- **The sizes of the slots of the shape.** -/
theorem balSkel_sizes_le {Dm Lw : ℕ} (hDm : ∀ c, (balData A₀ dims hcard).dimU c ≤ Dm) (hDm1 : 1 ≤ Dm)
    (hLw : 2 ≤ Lw) (hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ Lw)
    (hEw : ∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 + 1 ≤ Lw)
    (hsgw : ∀ g ∈ sg, nlv g.1 ≤ Lw ∧ nlv g.2.1 ≤ Lw)
    (hcw : ∀ g ∈ consts ++ G, nlv g.1 + 1 ≤ Lw ∧ nlv g.2.1 + 1 ≤ Lw) :
    ∀ t ∈ (SK).slots, t.1 ≤ Dm ^ Lw ∧ t.2.1 ≤ Dm ^ Lw := by
  have hp : ∀ {a : ℕ}, a ≤ Lw → Dm ^ a ≤ Dm ^ Lw := fun h => Nat.pow_le_pow_right hDm1 h
  have hsl : ∀ {X Y : BalObj A₀} (f : X ⟶ Y), nlv X.word ≤ Lw → nlv Y.word ≤ Lw →
      (slotOf dims hcard f).1 ≤ Dm ^ Lw ∧ (slotOf dims hcard f).2.1 ≤ Dm ^ Lw := fun f hX hY =>
    ⟨(slotOf_le dims A₀ hcard hDm f).1.trans (hp hY), (slotOf_le dims A₀ hcard hDm f).2.trans (hp hX)⟩
  have hrw := nlv_real_word A₀ (gl (shR A₀ (n := dims.length - 2)) (shD A₀)) (nlv_gl A₀)
  have hrD := nlv_real_word A₀ (shD A₀) (nlv_shD A₀)
  have hrB := nlv_real_word A₀ (balW A₀ e) (nlv_balW A₀ e)
  intro t ht
  simp only [Skel.slots, List.mem_append, List.mem_map, List.mem_flatten] at ht
  rcases ht with ((((((((ht | ⟨x, ⟨r, hr, hx⟩, rfl⟩) | ⟨x, ⟨r, hr, hx⟩, rfl⟩) | ⟨b, hb, rfl⟩) |
    ⟨x, ⟨r, hr, hx⟩, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨x, ⟨r, hr, hx⟩, rfl⟩) |
    ⟨x, ⟨r, hr, hx⟩, rfl⟩)
  · -- constant slots
    simp only [balSkel, List.mem_mapIdx] at ht
    obtain ⟨n, hn, rfl⟩ := ht
    have hc := hcw consts[n] (List.mem_append_left _ (List.getElem_mem hn))
    exact hsl (Φ.map consts[n].2.2) ((hrB _).trans_le (by omega)) ((hrB _).trans_le (by omega))
  · -- swaps
    simp only [balSkel, List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨a, rfl⟩ := hr
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨b, rfl⟩ := hx
    exact hsl (((centralPassages R Z).mapR (balΨ dims e A₀ Φ)).swap a b)
      (by show nlv (shD A₀ a).word + nlv (shD A₀ b).word ≤ Lw; rw [nlv_shD, nlv_shD]; omega)
      (by show nlv (shD A₀ b).word + nlv (shD A₀ a).word ≤ Lw; rw [nlv_shD, nlv_shD]; omega)
  · -- passages
    simp only [balSkel, List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨a, rfl⟩ := hr
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨l, rfl⟩ := hx
    exact hsl (((centralPassages R Z).mapR (balΨ dims e A₀ Φ)).remPass a l)
      (by show nlv (shD A₀ a).word + nlv (shR A₀ l).word ≤ Lw; rw [nlv_shD, nlv_shR]; omega)
      (by show nlv (shR A₀ l).word + nlv (shD A₀ a).word ≤ Lw; rw [nlv_shD, nlv_shR]; omega)
  · -- the maps b
    simp only [balSkel, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨i, -, j, -, x, -, rfl⟩ := hb
    have hw := hbsw i j x
    simp only [Skel.unk]
    refine hsl _ ?_ ?_
    · erw [nlv_tens, nlv_rem, hrD, nlv_wmap]; omega
    · show nlv (rem (shR A₀) (j.map e)).word ≤ Lw
      rw [nlv_rem]; omega
  · -- the blocks
    simp only [balSkel, List.mem_map, List.mem_range] at hr
    obtain ⟨_, ⟨c, -, rfl⟩, rfl⟩ := hr
    simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨_, ⟨l, rfl⟩, hx⟩ := hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp only [Decompositions.mapR, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hw := hEw _ _ z hz
    simp only [Skel.unk]
    refine hsl _ ?_ ?_
    · erw [nlv_tens, nlv_rem, nlv_shR]; omega
    · erw [nlv_tens, nlv_rem, hrD, nlv_wmap]; omega
  · -- the symmetric generators
    simp only [balSkel, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    have hw := hsgw g hg
    simp only [Skel.unk]
    refine hsl _ ?_ ?_
    · show nlv (real (shD A₀) (wmap boolFin g.1)).word ≤ Lw
      rw [hrD, nlv_wmap]; exact hw.1
    · show nlv (real (shD A₀) (wmap boolFin g.2.1)).word ≤ Lw
      rw [hrD, nlv_wmap]; exact hw.2
  · -- the generators of the whole category
    simp only [balSkel, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    have hw := hcw g (List.mem_append_right _ hg)
    simp only [Skel.unk]
    refine hsl _ ?_ ?_
    · rw [hrw, nlv_wmap]; have := nlv_nest_le g.1; omega
    · rw [hrw, nlv_wmap]; have := nlv_nest_le g.2.1; omega
  · -- the left actions
    simp only [balSkel, List.mem_map, List.mem_range] at hr
    obtain ⟨c, -, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have := hDm c
    have h1 : Dm ≤ Dm ^ Lw := Nat.le_self_pow (by omega) Dm
    exact ⟨by simp only [Skel.unk]; omega, by simp only [Skel.unk]; omega⟩
  · -- the right actions
    simp only [balSkel, List.mem_map, List.mem_range] at hr
    obtain ⟨c, -, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have := hDm c
    have h1 : Dm ≤ Dm ^ Lw := Nat.le_self_pow (by omega) Dm
    exact ⟨by simp only [Skel.unk]; omega, by simp only [Skel.unk]; omega⟩

/-- Every remainder code is at most `n`. -/
theorem rcode_le' {n : ℕ} (e' : κ ≃ Fin n) : ∀ i : Option κ, rcode e' i ≤ n
  | none => Nat.zero_le _
  | some l => by simp only [rcode]; have := (e' l).isLt; omega

/-- Every letter code of a word is at most `n + 2`. -/
theorem gcodes_le {n : ℕ} (e' : κ ≃ Fin n) (X : Word (Bool ⊕ κ)) : ∀ c ∈ gcodes e' X, c ≤ n + 2 := by
  intro c hc
  simp only [gcodes, List.mem_map] at hc
  obtain ⟨o, -, rfl⟩ := hc
  rcases o with _ | (a | l)
  · exact Nat.zero_le _
  · cases a <;> simp [lcode]
  · simp only [Option.elim, lcode]; have := (e' l).isLt; omega

/-- The code list of a word has one entry per leaf. -/
theorem length_gcodes {n : ℕ} (e' : κ ≃ Fin n) (X : Word (Bool ⊕ κ)) : (gcodes e' X).length = nlv X := by
  simp [gcodes, nlv]

/-- **Every number of the shape of sharp data is at most `B`.** -/
theorem balSkel_withinB {Dm Lw Nb Ne B : ℕ} (hDm : ∀ c, (balData A₀ dims hcard).dimU c ≤ Dm)
    (hDm1 : 1 ≤ Dm) (hLw : 2 ≤ Lw) (hbsn : ∀ i j, Nat.card (bs.idx i j) ≤ Nb)
    (hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ Lw)
    (hEn : ∀ i l, (E.blocks i l).length ≤ Ne) (hEw : ∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 + 1 ≤ Lw)
    (hsgw : ∀ g ∈ sg, nlv g.1 ≤ Lw ∧ nlv g.2.1 ≤ Lw)
    (hcw : ∀ g ∈ consts ++ G, nlv g.1 + 1 ≤ Lw ∧ nlv g.2.1 + 1 ≤ Lw)
    (hB1 : Dm ^ Lw ≤ B) (hB2 : consts.length + 4 + 2 * dims.length +
      (dims.length + 1) * ((dims.length + 1) * Nb) + dims.length * (dims.length * Ne) + sg.length + G.length +
      2 * ((dims.length + 1) * F.k) ≤ B) (hB3 : 2 * Lw + 4 ≤ B) (hB4 : dims.length + 2 ≤ B)
    (hB5 : F.k ≤ B) (hB6 : Ne ≤ B) (hdB : ∀ x ∈ dims, x ≤ B) :
    (SK).WithinB B := by
  have hsz := balSkel_sizes_le dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hDm hDm1 hLw hbsw hEw
    hsgw hcw
  have hns := balSkel_nslots_le dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hbsn hEn
  refine ⟨⟨by simp only [balSkel]; omega, by simpa [balSkel] using hdB⟩, by simp only [balSkel]; omega,
    by simp only [balSkel]; exact hB5, hns.trans hB2,
    fun t ht => ⟨((hsz t ht).1).trans hB1, ((hsz t ht).2).trans hB1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- swaps
    refine ⟨by simp [balSkel]; omega, fun l hl => ?_⟩
    simp only [balSkel, List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨a, rfl⟩ := hl; simp; omega
  · -- passages
    refine ⟨by simp [balSkel]; omega, fun l hl => ?_⟩
    simp only [balSkel, List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨a, rfl⟩ := hl; simp; omega
  · -- left actions
    refine ⟨by simp [balSkel]; omega, fun l hl => ?_⟩
    simp only [balSkel, List.mem_map, List.mem_range] at hl
    obtain ⟨c, -, rfl⟩ := hl; simp; omega
  · -- right actions
    refine ⟨by simp [balSkel]; omega, fun l hl => ?_⟩
    simp only [balSkel, List.mem_map, List.mem_range] at hl
    obtain ⟨c, -, rfl⟩ := hl; simp; omega
  · -- the maps b
    intro b hb
    simp only [balSkel, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨i, -, j, -, x, -, rfl⟩ := hb
    have hw := hbsw i j x
    refine ⟨(rcode_le' e i).trans (by omega), (rcode_le' e j).trans (by omega), ?_⟩
    exact tokLe_bool (by omega) hB3
  · -- the blocks
    refine ⟨by simp [balSkel]; omega, fun r hr => ?_⟩
    simp only [balSkel, List.mem_map, List.mem_range] at hr
    obtain ⟨c, -, rfl⟩ := hr
    refine ⟨⟨by simp; omega, fun row hrow => ?_⟩, fun row hrow x hx => ?_⟩
    · simp only [List.mem_map, List.mem_finRange, true_and] at hrow
      obtain ⟨l, rfl⟩ := hrow
      simp only [List.length_map, Decompositions.mapR]
      exact (hEn _ _).trans hB6
    · simp only [List.mem_map, List.mem_finRange, true_and] at hrow
      obtain ⟨l, rfl⟩ := hrow
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simp only [Decompositions.mapR, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hw := hEw _ _ z hz
      refine ⟨(fcode_le _).trans (by omega), tokLe_wN (n := 2) (Lw := Lw) ?_ (by omega) (by omega)⟩
      show nlv (wmap boolFin z.2.1) ≤ Lw
      rw [nlv_wmap]; omega
  · -- symmetric generators
    intro g hg
    simp only [balSkel, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    have hw := hsgw g hg
    exact ⟨tokLe_bool hw.1 hB3, tokLe_bool hw.2 hB3⟩
  · -- generators of the whole category
    intro g hg
    simp only [balSkel, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    have hw := hcw g (List.mem_append_right _ hg)
    refine ⟨⟨by rw [length_gcodes]; omega, fun c hc => (gcodes_le e _ c hc).trans (by omega)⟩,
      ⟨by rw [length_gcodes]; omega, fun c hc => (gcodes_le e _ c hc).trans (by omega)⟩⟩

/-- **The literal entries of the shape** are those of the listed constants. -/
theorem balSkel_lits : ∀ t ∈ (SK).slots, ∀ l : List (List NumC), t.2.2.1 = some l → ∃ n, lit n = some l := by
  intro t ht
  simp only [Skel.slots, List.mem_append, List.mem_map, List.mem_flatten] at ht
  rcases ht with ((((((((ht | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨b, -, rfl⟩) |
    ⟨x, -, rfl⟩) | ⟨g, -, rfl⟩) | ⟨g, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
  · simp only [balSkel, List.mem_mapIdx] at ht
    obtain ⟨n, -, rfl⟩ := ht
    exact fun l hl => ⟨n, hl⟩
  all_goals simp [Skel.unk]

end SymPlGH.Decision.Compile.Bal
