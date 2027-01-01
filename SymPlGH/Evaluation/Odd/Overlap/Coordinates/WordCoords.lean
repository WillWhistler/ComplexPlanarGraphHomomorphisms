module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Monomial
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Coordinates of words of sites

See Section 15.

Fix coordinates `C t` of every site type. On a word `w` of sites:

* `wordCoord w a`, the concatenated coordinates `concatCoords` of a tuple of new basis indices,
  is injective with image the subgroup `wordH w` (`mem_wordH`), killed by `M/2`;
* the change of basis of a word is the Kronecker product `wordB w` of the site changes, unitary,
  and `basisChange` is its adjoint (`basisChange_eq`);
* a word monomial `WMon` is a matrix `X_{ab} = κ ζ^{L(coord b)}` when
  `coord a = coord b + s`; the Kronecker product of a site monomial and a word monomial is a word
  monomial (`wmon_cons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList)
open Structure

variable {M : ℕ}

/-! ## Concatenated coordinates -/

/-- The coordinates `x` of the first site followed by the coordinates `y` of the rest. -/
def joinG (r : ℕ) (x : Fin r → ZMod M) (y : ℕ → ZMod M) : ℕ → ZMod M :=
  fun i => if h : i < r then x ⟨i, h⟩ else y (i - r)

/-- The coordinates of the first site. -/
def headG (r : ℕ) (z : ℕ → ZMod M) : Fin r → ZMod M := fun i => z i

/-- The coordinates of the rest. -/
def tailG (r : ℕ) (z : ℕ → ZMod M) : ℕ → ZMod M := fun i => z (i + r)

/-- The head of a joined coordinate vector is its first part. -/
theorem headG_joinG (r : ℕ) (x : Fin r → ZMod M) (y : ℕ → ZMod M) : headG r (joinG r x y) = x := by
  funext i; simp [headG, joinG, i.isLt]

/-- The tail of a joined coordinate vector is its second part. -/
theorem tailG_joinG (r : ℕ) (x : Fin r → ZMod M) (y : ℕ → ZMod M) : tailG r (joinG r x y) = y := by
  funext i; simp [tailG, joinG]

/-- Joining coordinate vectors is additive. -/
theorem joinG_add (r : ℕ) (x x' : Fin r → ZMod M) (y y' : ℕ → ZMod M) :
    joinG r (x + x') (y + y') = joinG r x y + joinG r x' y' := by
  funext i
  simp only [joinG, Pi.add_apply]
  split_ifs <;> rfl

/-- Joining zero coordinate vectors gives zero. -/
theorem joinG_zero (r : ℕ) : joinG r (0 : Fin r → ZMod M) 0 = 0 := by
  funext i; simp only [joinG]; split_ifs <;> rfl

/-- Joining coordinates is injective. -/
theorem joinG_inj {r : ℕ} {x x' : Fin r → ZMod M} {y y' : ℕ → ZMod M}
    (h : joinG r x y = joinG r x' y') : x = x' ∧ y = y' := by
  constructor
  · rw [← headG_joinG r x y, h, headG_joinG]
  · rw [← tailG_joinG r x y, h, tailG_joinG]

/-- `joinG` as an additive map. -/
def joinHom (r : ℕ) : (Fin r → ZMod M) × (ℕ → ZMod M) →+ (ℕ → ZMod M) where
  toFun p := joinG r p.1 p.2
  map_zero' := joinG_zero r
  map_add' p q := joinG_add r p.1 q.1 p.2 q.2

/-- `headG` as an additive map. -/
def headHom (r : ℕ) : (ℕ → ZMod M) →+ (Fin r → ZMod M) where
  toFun := headG r
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `tailG` as an additive map. -/
def tailHom (r : ℕ) : (ℕ → ZMod M) →+ (ℕ → ZMod M) where
  toFun := tailG r
  map_zero' := rfl
  map_add' _ _ := rfl

/-! ## Words -/

variable {S : SiteAlphabet} {G : ∀ t, GroupBasis S t} [NeZero M]
  (C : ∀ t, SiteCoords (G t).u (sitePar S t) (G t).deg M)

/-- The coordinates of a basis index given as a natural number. -/
def coordN (t : Fin S.types) (n : ℕ) : Fin (C t).rank → ZMod M :=
  if h : n < S.spin t then (C t).coord ⟨n, h⟩ else 0

/-- The concatenated coordinates of a tuple of new basis indices. -/
def wordCoord (w : List (Fin S.types)) (a : SpinIdx S w) : ℕ → ZMod M :=
  concatCoords (fun t => (C t).rank) (coordN C) w (idxList a)

/-- The word coordinates of the empty word are zero. -/
theorem wordCoord_nil (a : SpinIdx S []) : wordCoord C [] a = 0 := rfl

/-- The word coordinates of `t :: w` join the site coordinates of the first letter with the word
    coordinates of `w`. -/
theorem wordCoord_cons (t : Fin S.types) (w : List (Fin S.types)) (a : SpinIdx S (t :: w)) :
    wordCoord C (t :: w) a = joinG (C t).rank ((C t).coord a.1) (wordCoord C w a.2) := by
  funext i
  simp [wordCoord, concatCoords, idxList, joinG, coordN, a.1.isLt]

/-- The coordinate group of a word. -/
def wordH : List (Fin S.types) → AddSubgroup (ℕ → ZMod M)
  | [] => ⊥
  | t :: w => ((C t).H.prod (wordH w)).map (joinHom (C t).rank)

/-- The coordinate group of a word is the image of its coordinate map. -/
theorem mem_wordH : ∀ (w : List (Fin S.types)) (z : ℕ → ZMod M),
    z ∈ wordH C w ↔ ∃ a, wordCoord C w a = z
  | [], z => by
    simp only [wordH, AddSubgroup.mem_bot]
    exact ⟨fun h => ⟨(), h ▸ rfl⟩, fun ⟨_, h⟩ => h.symm⟩
  | t :: w, z => by
    simp only [wordH, AddSubgroup.mem_map, AddSubgroup.mem_prod]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      obtain ⟨k, rfl⟩ := ((C t).mem_h x).mp hx
      obtain ⟨a', rfl⟩ := (mem_wordH w y).mp hy
      exact ⟨(k, a'), by rw [wordCoord_cons]; rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨((C t).coord a.1, wordCoord C w a.2), ⟨((C t).mem_h _).mpr ⟨a.1, rfl⟩,
        (mem_wordH w _).mpr ⟨a.2, rfl⟩⟩, ?_⟩
      rw [wordCoord_cons]; rfl

/-- The coordinate map of every word is injective. -/
theorem wordCoord_injective : ∀ (w : List (Fin S.types)), Function.Injective (wordCoord C w)
  | [], _, _, _ => rfl
  | t :: w, a, b, h => by
    rw [wordCoord_cons, wordCoord_cons] at h
    obtain ⟨h1, h2⟩ := joinG_inj h
    exact Prod.ext ((C t).inj h1) (wordCoord_injective w h2)

/-- Every element of the coordinate group of a word is killed by `M / 2`. -/
theorem half_wordH : ∀ (w : List (Fin S.types)), ∀ z ∈ wordH C w, (M / 2) • z = 0
  | [], z, hz => by rw [AddSubgroup.mem_bot.mp hz, smul_zero]
  | t :: w, z, hz => by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := AddSubgroup.mem_map.mp hz
    rw [← map_nsmul]
    simp only [Prod.smul_mk, (C t).half x hx, half_wordH w y hy]
    exact map_zero _

/-! ## The change of basis of a word -/

/-- The change of basis of a word: the Kronecker product of the site changes. -/
def wordB : (w : List (Fin S.types)) → Matrix (SpinIdx S w) (SpinIdx S w) ℂ
  | [] => 1
  | t :: w => (C t).mat ⊗ₖ wordB w

/-- The basis change of every word is an isometry. -/
theorem wordB_unitary : ∀ w : List (Fin S.types), (wordB C w)ᴴ * wordB C w = 1
  | [] => by simp [wordB]
  | t :: w => by
    change ((C t).mat ⊗ₖ wordB C w)ᴴ * ((C t).mat ⊗ₖ wordB C w) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, (C t).unitary, wordB_unitary w,
      one_kronecker_one]

/-- The basis change of a word is the adjoint of its basis matrix. -/
theorem basisChange_eq : ∀ (w : List (Fin S.types)) (v : SpinIdx S w → ℂ),
    basisChange (fun t => (C t).mat) w v = (wordB C w)ᴴ *ᵥ v
  | [], v => by
    funext b
    simp [basisChange, wordB]
  | t :: w, v => by
    funext ⟨b₁, b₂⟩
    simp only [basisChange]
    simp_rw [basisChange_eq w]
    change _ = (((C t).mat ⊗ₖ wordB C w)ᴴ *ᵥ v) (b₁, b₂)
    rw [conjTranspose_kronecker]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, conjTranspose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring

/-! ## Word monomials -/

open Classical in
/-- `X` is the word monomial with shift `s`, scalar `κ` and character `ζ^{L(·)}`. -/
def WMon (w : List (Fin S.types)) (X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) (s : ℕ → ZMod M)
    (κ : ℂ) (L : (ℕ → ZMod M) →+ ZMod M) : Prop :=
  ∀ a b, X a b = if wordCoord C w a = wordCoord C w b + s then κ * ex M (L (wordCoord C w b))
    else 0

/-- The identity is the word monomial of the empty word. -/
theorem wmon_nil : WMon C [] 1 0 1 0 := by
  intro a b
  simp [wordCoord_nil, ex_zero]

/-- The character of a word monomial after a site monomial. -/
def consForm (r : ℕ) (ℓ : Fin r → ZMod M) (L : (ℕ → ZMod M) →+ ZMod M) :
    (ℕ → ZMod M) →+ ZMod M :=
  (dotHom ℓ).comp (headHom r) + L.comp (tailHom r)

/-- The joined form evaluated on joined coordinates is the sum of the parts. -/
theorem consForm_joinG (r : ℕ) (ℓ : Fin r → ZMod M) (L : (ℕ → ZMod M) →+ ZMod M)
    (x : Fin r → ZMod M) (y : ℕ → ZMod M) :
    consForm r ℓ L (joinG r x y) = dotM ℓ x + L y := by
  simp only [consForm, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  change dotM ℓ (headG r (joinG r x y)) + L (tailG r (joinG r x y)) = _
  rw [headG_joinG, tailG_joinG]

open Classical in
/-- A site monomial tensored with a word monomial is a word monomial of the extended word. -/
theorem wmon_cons {t : Fin S.types} {w : List (Fin S.types)}
    {X : Matrix (Fin (S.spin t)) (Fin (S.spin t)) ℂ} {Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ}
    {s₁ : Fin (C t).rank → ZMod M} {κ₁ : ℂ} {ℓ₁ : Fin (C t).rank → ZMod M}
    {s₂ : ℕ → ZMod M} {κ₂ : ℂ} {L₂ : (ℕ → ZMod M) →+ ZMod M}
    (hX : SMon (C t) X s₁ κ₁ ℓ₁) (hY : WMon C w Y s₂ κ₂ L₂) :
    WMon C (t :: w) (X ⊗ₖ Y) (joinG (C t).rank s₁ s₂) (κ₁ * κ₂)
      (consForm (C t).rank ℓ₁ L₂) := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  rw [kronecker_apply, hX, hY]
  have e1 : wordCoord C (t :: w) (a, a') = joinG _ ((C t).coord a) (wordCoord C w a') :=
    wordCoord_cons C t w (a, a')
  have e2 : wordCoord C (t :: w) (b, b') = joinG _ ((C t).coord b) (wordCoord C w b') :=
    wordCoord_cons C t w (b, b')
  rw [e1, e2, ← joinG_add, consForm_joinG, ex_add]
  have iff : joinG (C t).rank ((C t).coord a) (wordCoord C w a') =
      joinG (C t).rank ((C t).coord b + s₁) (wordCoord C w b' + s₂) ↔
      (C t).coord a = (C t).coord b + s₁ ∧ wordCoord C w a' = wordCoord C w b' + s₂ :=
    ⟨fun h => joinG_inj h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  by_cases h1 : (C t).coord a = (C t).coord b + s₁ <;>
    by_cases h2 : wordCoord C w a' = wordCoord C w b' + s₂
  · rw [if_true_of h1, if_true_of h2, if_true_of (iff.mpr ⟨h1, h2⟩)]; ring
  · rw [if_true_of h1, if_false_of h2, if_false_of (fun h => h2 (iff.mp h).2), mul_zero]
  · rw [if_false_of h1, if_false_of (fun h => h1 (iff.mp h).1), zero_mul]
  · rw [if_false_of h1, if_false_of (fun h => h1 (iff.mp h).1), zero_mul]

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
