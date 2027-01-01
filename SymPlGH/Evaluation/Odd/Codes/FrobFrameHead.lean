module

public import SymPlGH.Evaluation.Odd.Codes.FrobSlotExchange
public import SymPlGH.Evaluation.Odd.Codes.FrobRegularFrame

/-!
# A word inside a longer word, with the regular unit on the other places (Sections 13 and 15)

Section 13 (the regular part `K = OA` consists of bijective lists; the regular lists of a frame are the
products of the regular lists of its sorts), Section 15 (the old codes with the lifted codes form
one family, with one regular restriction).

* `range_entry_append`, `regular_append_iff`: the entries of a point of an appended word are those of its two parts;
  when the two words share no letter, a point of the appended word is regular exactly when its two parts are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

section Words

variable {σ : Type} (X : σ → Type)

/-- **The entries of a point of an appended word** are those of its two parts. -/
theorem range_entry_append : ∀ (w w' : List σ) (z : wordOf X (w ++ w')),
    Set.range (entry X (w ++ w') z) =
      Set.range (entry X w (wordAppend X w w' z).1) ∪ Set.range (entry X w' (wordAppend X w w' z).2)
  | [], w', z => by
    have h0 : Set.range (entry X [] (wordAppend X [] w' z).1) = ∅ :=
      Set.range_eq_empty_iff.mpr ⟨fun p => p.elim0⟩
    rw [h0, Set.empty_union]
    rfl
  | c :: w, w', z => by
    obtain ⟨x, z'⟩ := z
    show Set.range (Fin.cons (⟨c, x⟩ : Σ s, X s) (entry X (w ++ w') z')) =
      Set.range (Fin.cons (⟨c, x⟩ : Σ s, X s) (entry X w (wordAppend X w w' z').1)) ∪
        Set.range (entry X w' (wordAppend X w w' z').2)
    rw [Fin.range_cons, Fin.range_cons, range_entry_append w w' z', Set.insert_union]

/-- The sort of every entry of a point is a letter of its word. -/
theorem entry_fst_mem (w : List σ) (z : wordOf X w) (p : Fin w.length) : (entry X w z p).1 ∈ w := by
  rw [entry_fst]
  exact List.get_mem w p

/-- **A point of an appended word is regular exactly when its two parts are**, when the two words share no letter. -/
theorem regular_append_iff : ∀ (w w' : List σ), (∀ s ∈ w, s ∉ w') → ∀ z : wordOf X (w ++ w'),
    Regular X (w ++ w') z ↔ Regular X w (wordAppend X w w' z).1 ∧ Regular X w' (wordAppend X w w' z).2
  | [], w', _, z => by
    have h0 : Regular X [] (wordAppend X [] w' z).1 := fun p => p.elim0
    exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
  | c :: w, w', hd, z => by
    obtain ⟨x, z'⟩ := z
    have hd' : ∀ s ∈ w, s ∉ w' := fun s hs => hd s (List.mem_cons_of_mem c hs)
    have hc : (⟨c, x⟩ : Σ s, X s) ∉ Set.range (entry X w' (wordAppend X w w' z').2) := by
      rintro ⟨p, hp⟩
      have h1 := entry_fst_mem X w' (wordAppend X w w' z').2 p
      rw [hp] at h1
      exact hd c List.mem_cons_self h1
    show Function.Injective (Fin.cons (⟨c, x⟩ : Σ s, X s) (entry X (w ++ w') z')) ↔
      Function.Injective (Fin.cons (⟨c, x⟩ : Σ s, X s) (entry X w (wordAppend X w w' z').1)) ∧
        Regular X w' (wordAppend X w w' z').2
    rw [Fin.cons_injective_iff, Fin.cons_injective_iff, range_entry_append X w w' z']
    change _ ∧ Regular X (w ++ w') z' ↔ _
    rw [regular_append_iff w w' hd' z', Set.mem_union, not_or]
    exact ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h4⟩, fun ⟨⟨h1, h3⟩, h4⟩ => ⟨⟨h1, hc⟩, h3, h4⟩⟩

end Words

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The head diagram** (Sections 13 and 15): the regular unit of a word `b` before the identity of a word `a`,
carried to a word `w` by a bijection of the places keeping the letters. -/
def headDiag (a b w : List σ) (π : Fin w.length ≃ Fin (b ++ a).length) (hπ : ∀ i, (b ++ a).get (π i) = w.get i) :
    (⟨a⟩ : F.Diag) ⟶ ⟨w⟩ :=
  ((F.wordUnit b ≫ F.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) ≫ F.permDiag w (b ++ a) π hπ

variable {F} (C : F.Coords)

namespace Coords

/-- The two parts of a point of the long word, read back along the bijection of the places. -/
abbrev headSplit (a b w : List σ) (π : Fin w.length ≃ Fin (b ++ a).length) (hπ : ∀ i, (b ++ a).get (π i) = w.get i)
    (y : wordOf C.X w) : wordOf C.X b × wordOf C.X a :=
  wordAppend C.X b a ((permEquiv C.X (b ++ a) w π hπ).symm y)

/-- **The head diagram reads as the indicator** of the points whose `b` part is regular and whose `a` part is the
given point. -/
theorem read_headDiag (a b w : List σ) (π : Fin w.length ≃ Fin (b ++ a).length)
    (hπ : ∀ i, (b ++ a).get (π i) = w.get i) :
    C.read a w (F.headDiag a b w π hπ) = Matrix.of fun y x =>
      if Regular C.X b (C.headSplit a b w π hπ y).1 ∧ (C.headSplit a b w π hπ y).2 = x then 1 else 0 := by
  have hU : ∀ (z : wordOf C.X b) (u : wordOf C.X []),
      C.read [] b (F.wordUnit b ≫ F.injProj b) z u = if Regular C.X b z then 1 else 0 := by
    intro z u
    cases u
    rw [read_regUnit, dInd, Matrix.diagonal_mul]
    simp [unitColumn]
  unfold headDiag
  rw [C.read_comp]
  show C.read (b ++ a) w (F.permDiag w (b ++ a) π hπ) *
    C.read ([] ++ a) (b ++ a) ((F.wordUnit b ≫ F.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) = _
  rw [read_permDiag, C.read_kron, C.read_id, SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul]
  ext y x
  have hx : (wordAppend C.X [] a x).2 = x := rfl
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, of_apply, hU]
  change (if Regular C.X b (C.headSplit a b w π hπ y).1 then (1 : ℂ) else 0) *
      (if (C.headSplit a b w π hπ y).2 = (wordAppend C.X [] a x).2 then 1 else 0) = _
  rw [hx]
  by_cases h1 : Regular C.X b (C.headSplit a b w π hπ y).1 <;>
    by_cases h2 : (C.headSplit a b w π hπ y).2 = x <;> simp [h1, h2]

variable {a b w : List σ} {π : Fin w.length ≃ Fin (b ++ a).length} {hπ : ∀ i, (b ++ a).get (π i) = w.get i}

/-- **A point of the long word is regular exactly when both of its parts are**, when the two words share no
letter. -/
theorem regular_headSplit (hd : ∀ s ∈ b, s ∉ a) (y : wordOf C.X w) :
    Regular C.X w y ↔
      Regular C.X b (C.headSplit a b w π hπ y).1 ∧ Regular C.X a (C.headSplit a b w π hπ y).2 := by
  have h := regular_permEquiv C.X (b ++ a) w π hπ ((permEquiv C.X (b ++ a) w π hπ).symm y)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact regular_append_iff C.X b a hd _

include C in
/-- **The head diagram passes the regular projections** (the regular points of the long word are the products of
those of its parts). -/
theorem headDiag_injProj (hd : ∀ s ∈ b, s ∉ a) :
    F.injProj a ≫ F.headDiag a b w π hπ = F.headDiag a b w π hπ ≫ F.injProj w := by
  apply C.read_injective
  rw [C.read_comp, C.read_comp, read_injProj, read_injProj, read_headDiag C]
  ext y x
  rw [dInd, dInd, Matrix.mul_diagonal, Matrix.diagonal_mul, of_apply]
  have key := regular_headSplit C hd (π := π) (hπ := hπ) y
  by_cases hw : Regular C.X w y
  · obtain ⟨hb, ha⟩ := key.mp hw
    rw [ite_eq_left hw]
    by_cases h2 : (C.headSplit a b w π hπ y).2 = x
    · subst h2
      simp [hb, ha]
    · simp [h2]
  · rw [ite_eq_right hw]
    by_cases h1 : Regular C.X b (C.headSplit a b w π hπ y).1
    · by_cases h2 : (C.headSplit a b w π hπ y).2 = x
      · subst h2
        have ha : ¬ Regular C.X a (C.headSplit a b w π hπ y).2 := fun ha => hw (key.mpr ⟨h1, ha⟩)
        simp [h1, ha]
      · simp [h2]
    · simp [h1]

include C in
/-- **The head diagram carries the regular unit of the short word to that of the long word.** -/
theorem regUnit_headDiag (hd : ∀ s ∈ b, s ∉ a) :
    (F.wordUnit a ≫ F.injProj a) ≫ F.headDiag a b w π hπ = F.wordUnit w ≫ F.injProj w := by
  have hU : ∀ (v : List σ) (z : wordOf C.X v) (u : wordOf C.X []),
      C.read [] v (F.wordUnit v ≫ F.injProj v) z u = if Regular C.X v z then 1 else 0 := by
    intro v z u
    cases u
    rw [read_regUnit, dInd, Matrix.diagonal_mul]
    simp [unitColumn]
  apply C.read_injective
  rw [C.read_comp, read_headDiag C]
  ext y u
  rw [Matrix.mul_apply, hU w y u]
  simp only [hU, of_apply]
  rw [Finset.sum_eq_single (C.headSplit a b w π hπ y).2]
  · have key := regular_headSplit C hd (π := π) (hπ := hπ) y
    by_cases hw : Regular C.X w y
    · obtain ⟨hb, ha⟩ := key.mp hw
      simp [hw, hb, ha]
    · rw [ite_eq_right hw]
      by_cases h1 : Regular C.X b (C.headSplit a b w π hπ y).1
      · have ha : ¬ Regular C.X a (C.headSplit a b w π hπ y).2 := fun ha => hw (key.mpr ⟨h1, ha⟩)
        simp [ha]
      · simp [h1]
  · intro x _ hx
    rw [ite_eq_right (fun h => hx h.2.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

include C in
/-- **The head diagram is multiplicative for the slotwise products.** -/
theorem headDiag_mul :
    (F.headDiag a b w π hπ ⊗ₘ F.headDiag a b w π hπ) ≫ F.wordMul w = F.wordMul a ≫ F.headDiag a b w π hπ := by
  apply C.read_injective
  rw [C.read_comp, C.read_comp]
  show C.read (w ++ w) w (F.wordMul w) *
      C.read (a ++ a) (w ++ w) (F.headDiag a b w π hπ ⊗ₘ F.headDiag a b w π hπ) =
    C.read a w (F.headDiag a b w π hπ) * C.read (a ++ a) a (F.wordMul a)
  rw [C.read_kron, read_wordMul, read_wordMul, read_headDiag C]
  ext y xx
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, Equiv.apply_symm_apply, id, kroneckerMap_apply, of_apply, copyProduct]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single y, Finset.sum_eq_single (wordAppend C.X a a xx).1]
  · by_cases h12 : (wordAppend C.X a a xx).2 = (wordAppend C.X a a xx).1
    · rw [h12]
      by_cases hc : Regular C.X b (C.headSplit a b w π hπ y).1 ∧
          (C.headSplit a b w π hπ y).2 = (wordAppend C.X a a xx).1 <;> simp [hc]
    · by_cases hc : Regular C.X b (C.headSplit a b w π hπ y).1
      · by_cases d1 : (C.headSplit a b w π hπ y).2 = (wordAppend C.X a a xx).1
        · have h21 : ¬ (wordAppend C.X a a xx).1 = (wordAppend C.X a a xx).2 := fun h => h12 h.symm
          simpa [hc, d1, h21] using h12
        · simp [hc, d1, h12]
      · simp [hc, h12]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro z2 _ hz2
    simp [hz2]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro z1 _ hz1
    simp [hz1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The head diagram is an isometry up to the number of the regular points of the other word.** -/
theorem headDiag_iso :
    F.headDiag a b w π hπ ≫ (Diag.monoidalDagger F).adjoint (F.headDiag a b w π hπ) =
      (Fintype.card {u // Regular C.X b u} : ℂ) • 𝟙 (⟨a⟩ : F.Diag) := by
  apply C.read_injective
  rw [C.read_comp, C.read_adjoint, map_smul, C.read_id, read_headDiag]
  ext x x'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, of_apply]
  let e : wordOf C.X w ≃ wordOf C.X b × wordOf C.X a :=
    (permEquiv C.X (b ++ a) w π hπ).symm.trans (wordAppend C.X b a)
  have he : ∀ y, C.headSplit a b w π hπ y = e y := fun _ => rfl
  simp only [he]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases hxx : x = x'
  · subst hxx
    have hin : ∀ z1 : wordOf C.X b, (∑ z2 : wordOf C.X a,
        star (if Regular C.X b z1 ∧ z2 = x then (1 : ℂ) else 0) * (if Regular C.X b z1 ∧ z2 = x then 1 else 0)) =
          if Regular C.X b z1 then 1 else 0 := by
      intro z1
      rw [Finset.sum_eq_single x]
      · by_cases h1 : Regular C.X b z1 <;> simp [h1]
      · intro z2 _ hz
        simp [hz]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hin, ite_true, Finset.sum_boole, Fintype.card_subtype, smul_eq_mul, mul_one]
  · have h0 : ∀ (z1 : wordOf C.X b) (z2 : wordOf C.X a),
        star (if Regular C.X b z1 ∧ z2 = x then (1 : ℂ) else 0) * (if Regular C.X b z1 ∧ z2 = x' then 1 else 0) =
          0 := by
      intro z1 z2
      by_cases h2 : z2 = x
      · have h3 : z2 ≠ x' := fun h => hxx (h2.symm.trans h)
        simp [h3]
      · simp [h2]
    rw [Finset.sum_eq_zero fun z1 _ => Finset.sum_eq_zero fun z2 _ => h0 z1 z2]
    simp [hxx]

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
