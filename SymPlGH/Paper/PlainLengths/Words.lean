module

public import SymPlGH.Decision.Loops.Cut.SumParts
public import SymPlGH.Decision.Loops.Cut.GradingLetter

/-!
# Plain strings as words without an end marker

A plain string of wires `A₁ … A_p` is read as the right-nested word `A₁ ⊗ (A₂ ⊗ (⋯ ⊗ A_p))`, with no empty leaf at
its end (`plainW`); the empty string is the empty word. Its leaves are its wires (`wleaves_plainW`,
`wlen_plainW`), and the presented wrap of such a word by a grading letter is the product of the wraps of its wires,
`g A₁ … A_p g^∨ ↪ ∏ g Aᵢ g^∨`, with one factor for each wire. The word `listW` of a list carries an empty leaf at its
end, and the right unitor at that leaf is an isometry onto the plain word (`listToPlain`, `listToPlain_isometry`).

* `plainW`, `plainWords`: the plain word of a list of letters and the plain words of at most `L` letters;
* `sum_finrank_plainWords`: the plain words and the words `listW` of at most `L` letters give the same sum of the
  dimensions of the maps from an object into them;
* `RowIso.to_plain`: an isometric embedding into a sum of words `listW` is one into the plain words;
* `RowIso.exists_pres_plain_pad`: **a presentation with a summand by plain words of at most `n + 1` wires**, with at
  most `max 1 (Σ_P dim Hom(A, P))` summands over the words `listW` of at most `n + 1` letters;
* `GenAll.plain`: **bounded expressions of all maps between plain strings with at most `d₀` wires in all**, from
  bounded expressions of all maps between words of at most `d₀` leaves in all.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded

universe u v

/-! ### Plain words -/

section Words

variable {τ : Type}

/-- **The plain word of a list of letters**: nested to the right, without an empty leaf at its end. -/
def plainW : List τ → Word τ
  | [] => .empty
  | [x] => .letter x
  | x :: y :: w => .tensor (.letter x) (plainW (y :: w))

theorem plainW_cons {x : τ} {w : List τ} (hw : w ≠ []) : plainW (x :: w) = .tensor (.letter x) (plainW w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons y w => rfl

/-- The leaves of a plain word are its letters, the empty word having one leaf. -/
theorem wleaves_plainW : ∀ w : List τ, wleaves (plainW w) = max 1 w.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: w => by
    simp only [plainW, wleaves, wleaves_plainW (y :: w), List.length_cons]
    omega

/-- The plain wires of a plain word are its letters. -/
theorem wlen_plainW : ∀ w : List τ, Fibres.wlen (plainW w) = w.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: w => by
    simp only [plainW, Fibres.wlen, wlen_plainW (y :: w), List.length_cons]
    omega

theorem wleaves_plainW_le {w : List τ} {n : ℕ} (hn : 1 ≤ n) (hw : w.length ≤ n) : wleaves (plainW w) ≤ n := by
  rw [wleaves_plainW]; exact max_le hn hw

theorem plainW_injective : Function.Injective (plainW : List τ → Word τ)
  | [], [], _ => rfl
  | [], [_], h => by cases h
  | [], _ :: _ :: _, h => by cases h
  | [_], [], h => by cases h
  | [x], [y], h => by cases h; rfl
  | [_], _ :: _ :: _, h => by cases h
  | _ :: _ :: _, [], h => by cases h
  | _ :: _ :: _, [_], h => by cases h
  | x :: y :: w, x' :: y' :: w', h => by
    simp only [plainW, Word.tensor.injEq, Word.letter.injEq] at h
    rw [h.1, plainW_injective h.2]

theorem listW_injective : Function.Injective (listW : List τ → Word τ)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: w, x' :: w', h => by
    simp only [listW, Word.tensor.injEq, Word.letter.injEq] at h
    rw [h.1, listW_injective h.2]

/-- The plain words of the lists of at most `L` letters. -/
def plainWords [Finite τ] [DecidableEq τ] (L : ℕ) : Finset (Word τ) :=
  (List.finite_length_le τ L).toFinset.image plainW

theorem plainW_mem [Finite τ] [DecidableEq τ] {L : ℕ} {w : List τ} (hw : w.length ≤ L) :
    plainW w ∈ plainWords L :=
  Finset.mem_image.2 ⟨w, (Set.Finite.mem_toFinset _).2 hw, rfl⟩

theorem wleaves_of_mem_plainWords [Finite τ] [DecidableEq τ] {L : ℕ} (hL : 1 ≤ L) {P : Word τ}
    (hP : P ∈ plainWords L) : wleaves P ≤ L := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hP
  exact wleaves_plainW_le hL (by simpa using hw)

end Words

/-! ### The end marker removed by the right unitor -/

section Unitor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {τ : Type} (L : τ → C)

/-- **The word of a list onto its plain word**: the right unitor at the empty leaf at its end. -/
def listToPlain : ∀ w : List τ, real L (listW w) ⟶ real L (plainW w)
  | [] => 𝟙 _
  | [_] => (ρ_ _).hom
  | x :: y :: w => L x ◁ listToPlain (y :: w)

/-- The map onto the plain word is an isometry. -/
theorem listToPlain_isometry (d : MonoidalDagger C) :
    ∀ w : List τ, listToPlain L w ≫ d.adjoint (listToPlain L w) = 𝟙 _
  | [] => by
    change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.id_comp]
  | [x] => by
    change (ρ_ (L x)).hom ≫ d.adjoint (ρ_ (L x)).hom = 𝟙 (L x ⊗ 𝟙_ C)
    rw [d.adjoint_rightUnitor, Iso.hom_inv_id]
  | x :: y :: w => by
    change (L x ◁ listToPlain L (y :: w)) ≫ d.adjoint (L x ◁ listToPlain L (y :: w)) =
      𝟙 (L x ⊗ real L (listW (y :: w)))
    rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, listToPlain_isometry d (y :: w),
      MonoidalCategory.whiskerLeft_id]

/-- The map onto the plain word is a coisometry. -/
theorem listToPlain_coisometry (d : MonoidalDagger C) :
    ∀ w : List τ, d.adjoint (listToPlain L w) ≫ listToPlain L w = 𝟙 _
  | [] => by
    change d.adjoint (𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.id_comp]
  | [x] => by
    change d.adjoint (ρ_ (L x)).hom ≫ (ρ_ (L x)).hom = 𝟙 (L x)
    rw [d.adjoint_rightUnitor, Iso.inv_hom_id]
  | x :: y :: w => by
    change d.adjoint (L x ◁ listToPlain L (y :: w)) ≫ (L x ◁ listToPlain L (y :: w)) =
      𝟙 (L x ⊗ real L (plainW (y :: w)))
    rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, listToPlain_coisometry d (y :: w),
      MonoidalCategory.whiskerLeft_id]

/-- The maps from an object into the word of a list and into its plain word have the same dimension. -/
theorem finrank_plainW (d : MonoidalDagger C) {A : C} [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)]
    (w : List τ) :
    Module.finrank ℂ (A ⟶ real L (plainW w)) = Module.finrank ℂ (A ⟶ real L (listW w)) := by
  let e : (A ⟶ real L (listW w)) ≃ₗ[ℂ] (A ⟶ real L (plainW w)) :=
    { toFun := fun f => f ≫ listToPlain L w
      invFun := fun f => f ≫ d.adjoint (listToPlain L w)
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c f => Linear.smul_comp _ _ _ _ _ _
      left_inv := fun f => by
        simp only [Category.assoc, listToPlain_isometry L d w, Category.comp_id]
      right_inv := fun f => by
        simp only [Category.assoc, listToPlain_coisometry L d w, Category.comp_id] }
  exact e.finrank_eq.symm

/-- **The plain words and the words `listW` give the same dimension count.** -/
theorem sum_finrank_plainWords (d : MonoidalDagger C) [Finite τ] [DecidableEq τ] {A : C}
    [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)] (n : ℕ) :
    ∑ P ∈ plainWords (τ := τ) n, Module.finrank ℂ (A ⟶ real L P) =
      ∑ P ∈ listWords (τ := τ) n, Module.finrank ℂ (A ⟶ real L P) := by
  unfold plainWords listWords
  rw [Finset.sum_image (fun x _ y _ h => plainW_injective h),
    Finset.sum_image (fun x _ y _ h => listW_injective h)]
  exact Finset.sum_congr rfl fun w _ => finrank_plainW L d w

end Unitor

/-! ### Presentations by plain words -/

section Pres

variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {τ : Type} {L : τ → K}

/-- **An isometric embedding into words of lists is one into their plain words**: compose with the isometries
`listToPlain`. -/
theorem RowIso.to_plain {A : K} {ls : List (List τ)} (h : RowIso dK A (fun l => real L (listW l)) ls) :
    RowIso dK A (fun l => real L (plainW l)) ls := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, p.2 ≫ listToPlain L p.1⟩, ?_, ?_⟩
  · rw [List.map_map]; exact hf
  · rw [← hs]
    simp only [gram, List.map_map, Function.comp_def]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    rw [dK.adjoint_comp, Category.assoc, ← Category.assoc (listToPlain L p.1), listToPlain_isometry L dK,
      Category.id_comp]

/-- **A presentation by plain words of at most `n + 1` wires from a row of words of at most `n + 1` letters**: its
summands are at most `Σ_P dim Hom(A, P)` over the words `listW` of at most `n + 1` letters, when every map between two
plain words of at most `n + 1` letters lies in `T`. -/
theorem RowIso.exists_pres_plain [Fintype τ] [DecidableEq τ] (T : WordCat L dK) {A : K}
    [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)] {n : ℕ}
    (hT : ∀ P ∈ plainWords (τ := τ) (n + 1), ∀ Q ∈ plainWords (τ := τ) (n + 1), ∀ g : real L P ⟶ real L Q,
      g ∈ T.S P Q)
    {ls : List (List τ)} (hls : ∀ l ∈ ls, l.length ≤ n + 1) (h : RowIso dK A (fun l => real L (listW l)) ls) :
    ∃ p : Pres T A, Fintype.card p.ι ≤ ∑ P ∈ listWords (τ := τ) (n + 1), Module.finrank ℂ (A ⟶ real L P) ∧
      ∀ i, wleaves (p.P i) ≤ n + 1 := by
  obtain ⟨f, hf, hs⟩ := RowIso.to_plain h
  obtain ⟨p, hcard, hmem⟩ := SymPlGH.Decision.Spaces.Graded.exists_pres T (plainWords (τ := τ) (n + 1))
    (f.map fun q => (⟨plainW q.1, q.2⟩ : Σ P : Word τ, A ⟶ real L P))
    (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact plainW_mem (hls q'.1 (hf ▸ List.mem_map_of_mem hq')))
    (by rw [List.map_map]; exact hs) hT
  exact ⟨p, hcard.trans (sum_finrank_plainWords L dK (n + 1)).le,
    fun i => wleaves_of_mem_plainWords (by omega) (hmem i)⟩

/-- **A presentation with a summand by plain words of at most `n + 1` wires** (`RowIso.exists_pres_plain` followed by
`Pres.pad`): at most `max 1 (Σ_P dim Hom(A, P))` summands over the words `listW` of at most `n + 1` letters, each of
at most `n + 1` leaves. -/
theorem RowIso.exists_pres_plain_pad [Fintype τ] [DecidableEq τ] (T : WordCat L dK) {A : K}
    [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)] {n : ℕ}
    (hT : ∀ P ∈ plainWords (τ := τ) (n + 1), ∀ Q ∈ plainWords (τ := τ) (n + 1), ∀ g : real L P ⟶ real L Q,
      g ∈ T.S P Q)
    {ls : List (List τ)} (hls : ∀ l ∈ ls, l.length ≤ n + 1) (h : RowIso dK A (fun l => real L (listW l)) ls) :
    ∃ p : Pres T A, Fintype.card p.ι ≤ max 1 (∑ P ∈ listWords (τ := τ) (n + 1), Module.finrank ℂ (A ⟶ real L P)) ∧
      (∀ i, wleaves (p.P i) ≤ n + 1) ∧ Nonempty p.ι := by
  obtain ⟨p, hc, hl⟩ := RowIso.exists_pres_plain T hT hls h
  exact ⟨Pres.pad p, (Pres.pad_card p).trans (max_le_max le_rfl hc), Pres.pad_leaves p (by omega) hl,
    Pres.pad_nonempty p⟩

end Pres

/-! ### All maps between plain strings -/

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **Bounded expressions of all maps between plain strings of at most `d₀` wires in all**: the leaves of a plain
word are its wires, the empty string counted as one, so bounded expressions of all maps between words of at most
`d₀` leaves in all give them for every map between two plain strings of at most `d₀` wires in all. -/
theorem GenAll.plain {E₀ d₀ : ℕ} (hall : GenAll d R D G E₀ d₀) (l₁ l₂ : List (Λ ⊕ κ))
    (h : max 1 l₁.length + max 1 l₂.length ≤ d₀) (f : real (gl R D) (plainW l₁) ⟶ real (gl R D) (plainW l₂)) :
    GenN d R D G E₀ f :=
  hall _ _ (by rw [wleaves_plainW, wleaves_plainW]; exact h) f

/-- Every map between two plain words of at most `n` wires each lies in the generated category when all maps
between words of at most `d₀ ≥ 2 n` leaves in all have bounded expressions. -/
theorem GenAll.plainWords_mem [Fintype (Λ ⊕ κ)] [DecidableEq (Λ ⊕ κ)] {E₀ d₀ n : ℕ} (hall : GenAll d R D G E₀ d₀)
    (hn : 1 ≤ n) (hd : 2 * n ≤ d₀) :
    ∀ P ∈ plainWords (τ := Λ ⊕ κ) n, ∀ Q ∈ plainWords (τ := Λ ⊕ κ) n, ∀ g : real (gl R D) P ⟶ real (gl R D) Q,
      g ∈ (genWordCat d G).S P Q :=
  fun P hP Q hQ g => (hall P Q (by
    have := wleaves_of_mem_plainWords hn hP
    have := wleaves_of_mem_plainWords hn hQ
    omega) g).generated

end Plain

end SymPlGH.Decision.Loops.Cut
