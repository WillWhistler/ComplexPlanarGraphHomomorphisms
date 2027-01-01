module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameHead
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierCable
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Frames.CompressedPassage
public import SymPlGH.Evaluation.Odd.Fine.SlotSwapSector

/-!
# The frame of a family of COPY codes as code diagrams (Section 13)

Section 13 (the frame of COPY codes on the slots of given sorts: its product, its unit and its passage
through a carrier as the cable of the code passages; a family of COPY codes with magic crossings is a family of
codes), Lemma 13.19 (new codes beside the old ones).

For a family `F` of COPY codes, a family `G` of codes with mixed crossings `M`, and sorts `s : Fin N → σ` of `N` slots,
the word of the old letters of the sorts (`oldWord`) has as points in the codes of `F.toFrob.sum G M` the tuples of the
frame of `F` (`tupWord`). In these coordinates:

* `mat_wordUnit`: the units of the letters are the unit of the frame, the constant vector;
* `mat_crossBack`: the crossing of a letter back over the word is the cabled crossing of the codes;
* `mat_wordMul`: the slotwise product of the code diagrams is the frame product;
* `tmat_slotTestOld`: the slot test of the first letter against a later one, read on the tuples (`tmat`), is the pair
  test of the two slots of the frame, by induction on the later slot through the exchange of the first two slots;
* `tmat_injProj`: the regular projection of the code diagrams is the regular projection of the frame (Section 13, by
  the splitting of the first letter off by the slot tests on both sides);
* `cable_oldWord`: the cable of a carrier of the sum passing the old letters as a carrier of the frame is the
  passage of the frame through the carrier (Section 13).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened FrobCodeFamily
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace CopyFrame

/-- **The word of the sorts of the slots**, letter by letter. -/
def sortWord {α : Type} : ∀ {N : ℕ}, (Fin N → α) → List α
  | 0, _ => []
  | _ + 1, s => s 0 :: sortWord (fun i => s i.succ)

/-- The word of a sort assignment on `N` slots has length `N`. -/
theorem sortWord_length {α : Type} : ∀ {N : ℕ} (s : Fin N → α), (sortWord s).length = N
  | 0, _ => rfl
  | _ + 1, s => by simp [sortWord, sortWord_length (fun i => s i.succ)]

section Slots

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ)

/-- **The regular projection of a word splits off its first letter by the slot tests** (Section 13, inclusion and
exclusion at a regular tail): `Preg (c :: w) = (1 − ∑ⱼ E₀ⱼ) (1 ⊗ Preg w)`, the slot tests `E₀ⱼ` of the first letter
against the later ones being orthogonal on the regular points of the tail. -/
theorem injProj_cons (c : ρ) (w : List ρ) :
    Φ.injProj (c :: w) = (𝟙 _ - ∑ j, Φ.slotTest c w j) ≫ Φ.onRest c (Φ.injProj w) := by
  obtain ⟨C⟩ := Φ.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, Coords.read_onRest, Coords.read_injProj, Coords.read_injProj, map_sub, C.read_id, map_sum,
    wordKron_one_dInd]
  simp_rw [Coords.read_slotTest]
  have h1 : (1 : Matrix (wordOf C.X (c :: w)) (wordOf C.X (c :: w)) ℂ) -
      ∑ j, dInd (fun u : wordOf C.X (c :: w) => (⟨c, u.1⟩ : Σ s, C.X s) = entry C.X w u.2 j) =
      diagonal fun u => 1 - ∑ j, if (⟨c, u.1⟩ : Σ s, C.X s) = entry C.X w u.2 j then 1 else 0 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [dInd, Matrix.sum_apply]
    · simp [dInd, Matrix.sum_apply, huv]
  rw [h1, dInd, dInd, diagonal_mul_diagonal]
  congr 1
  funext u
  show (if Regular C.X (c :: w) u then (1 : ℂ) else 0) =
    (if Regular C.X w u.2 then 1 else 0) * (1 - ∑ j, if (⟨c, u.1⟩ : Σ s, C.X s) = entry C.X w u.2 j then 1 else 0)
  have hreg : Regular C.X (c :: w) u ↔ (∀ j, entry C.X w u.2 j ≠ ⟨c, u.1⟩) ∧ Regular C.X w u.2 := by
    show Function.Injective (Fin.cons (⟨c, u.1⟩ : Σ s, C.X s) (entry C.X w u.2)) ↔ _
    rw [Fin.cons_injective_iff]
    simp only [Set.mem_range, not_exists]
    rfl
  by_cases hr : Regular C.X w u.2
  · by_cases hm : ∃ j, entry C.X w u.2 j = ⟨c, u.1⟩
    · obtain ⟨j₀, hj₀⟩ := hm
      have hsum : ∑ j, (if (⟨c, u.1⟩ : Σ s, C.X s) = entry C.X w u.2 j then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left hj₀.symm]
        · intro j _ hj
          exact ite_eq_right fun e => hj (hr (e.symm.trans hj₀.symm))
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [ite_eq_right fun h => (hreg.1 h).1 j₀ hj₀, hsum, ite_eq_left hr]
      ring
    · push Not at hm
      have hsum : ∑ j, (if (⟨c, u.1⟩ : Σ s, C.X s) = entry C.X w u.2 j then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right fun e => hm j e.symm
      rw [ite_eq_left (hreg.2 ⟨hm, hr⟩), hsum, ite_eq_left hr]
      ring
  · rw [ite_eq_right fun h => hr (hreg.1 h).2, ite_eq_right hr, zero_mul]

end Slots

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- **The word of the old letters of the sorts.** -/
abbrev oldWord (τ : Type) {N : ℕ} (s : Fin N → σ) : List (σ ⊕ τ) := sortWord fun i => Sum.inl (s i)

variable (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-! ### Points of the words in the codes of the sum -/

/-- The point of the empty word. -/
def ept : (F.toFrob.sum G M).word [] := ()

/-- The point of a word with a first old letter. -/
def cpt (c : σ) (u : List (σ ⊕ τ)) (x : F.X c) (p : (F.toFrob.sum G M).word u) :
    (F.toFrob.sum G M).word (Sum.inl c :: u) := (x, p)

/-- The point of an appended word. -/
def apt (u v : List (σ ⊕ τ)) (p : (F.toFrob.sum G M).word u) (q : (F.toFrob.sum G M).word v) :
    (F.toFrob.sum G M).word (u ++ v) :=
  (wordAppend (fun x => ((F.toFrob.sum G M).code x).H) u v).symm (p, q)

/-- The points of a word with a first old letter. -/
def cptEquiv (c : σ) (u : List (σ ⊕ τ)) : F.X c × (F.toFrob.sum G M).word u ≃ (F.toFrob.sum G M).word (Sum.inl c :: u)
    where
  toFun xp := cpt F G M c u xp.1 xp.2
  invFun m := (m.1, m.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over the coordinates of `c :: u` splits as a sum over a point of `c` and the coordinates
    of `u`. -/
theorem sum_cpt (c : σ) (u : List (σ ⊕ τ)) (f : (F.toFrob.sum G M).word (Sum.inl c :: u) → ℂ) :
    ∑ m, f m = ∑ x : F.X c, ∑ p, f (cpt F G M c u x p) := by
  rw [← (cptEquiv F G M c u).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over coordinates of `u ++ v` splits. -/
theorem sum_apt (u v : List (σ ⊕ τ)) (f : (F.toFrob.sum G M).word (u ++ v) → ℂ) :
    ∑ m, f m = ∑ p, ∑ q, f (apt F G M u v p q) := by
  rw [← (wordAppend (fun x => ((F.toFrob.sum G M).code x).H) u v).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The points of the old word of the sorts are the tuples of the frame.** -/
def tupWord : ∀ {N : ℕ} (s : Fin N → σ), (F.toFrob.sum G M).word (oldWord τ s) ≃ F.Tup s
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim0⟩
  | _ + 1, s => (Equiv.prodCongr (Equiv.refl _) (tupWord (fun i => s i.succ))).trans
      (Fin.consEquiv fun i => F.X (s i))

/-- A sum over the coordinates of an old word is a sum over tuples of points. -/
theorem sum_tup {N : ℕ} (s : Fin N → σ) (f : (F.toFrob.sum G M).word (oldWord τ s) → ℂ) :
    ∑ p, f p = ∑ a : F.Tup s, f ((tupWord F G M s).symm a) :=
  ((tupWord F G M s).symm.sum_comp f).symm

/-! ### The generators and the moves at the old letters -/

/-- The word projection on `c :: u` is the identity on the COPY slot times the projection on `u`. -/
theorem wordProj_cpt (c : σ) {u : List (σ ⊕ τ)} (x x' : F.X c) (p q : (F.toFrob.sum G M).word u) :
    (F.toFrob.sum G M).wordProj (Sum.inl c :: u) (cpt F G M c u x p) (cpt F G M c u x' q) =
      (if x = x' then 1 else 0) * (F.toFrob.sum G M).wordProj u p q :=
  rfl

/-- Coordinates built from a point and a rest determine both. -/
theorem cpt_inj (c : σ) {u : List (σ ⊕ τ)} {x x' : F.X c} {p q : (F.toFrob.sum G M).word u} :
    cpt F G M c u x p = cpt F G M c u x' q ↔ x = x' ∧ p = q := by
  constructor
  · intro h
    exact Prod.mk.inj ((cptEquiv F G M c u).injective (a₁ := (x, p)) (a₂ := (x', q)) h)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Prepending a COPY slot keeps the word projection the identity. -/
theorem wordProj_inl_cons (c : σ) {u : List (σ ⊕ τ)} (h : (F.toFrob.sum G M).wordProj u = 1) :
    (F.toFrob.sum G M).wordProj (Sum.inl c :: u) = 1 := by
  ext m m'
  rw [← (cptEquiv F G M c u).apply_symm_apply m, ← (cptEquiv F G M c u).apply_symm_apply m']
  obtain ⟨x, p⟩ := (cptEquiv F G M c u).symm m
  obtain ⟨x', q⟩ := (cptEquiv F G M c u).symm m'
  show (F.toFrob.sum G M).wordProj (Sum.inl c :: u) (cpt F G M c u x p) (cpt F G M c u x' q) =
    (1 : Matrix _ _ ℂ) (cpt F G M c u x p) (cpt F G M c u x' q)
  rw [wordProj_cpt, h, Matrix.one_apply, Matrix.one_apply]
  by_cases hx : x = x' <;> by_cases hp : p = q <;> simp [hx, hp, cpt_inj]

/-- The word projection of an old word of COPY slots is the identity. -/
theorem wordProj_oldWord : ∀ {N : ℕ} (s : Fin N → σ), (F.toFrob.sum G M).wordProj (oldWord τ s) = 1
  | 0, _ => rfl
  | _ + 1, s => wordProj_inl_cons F G M (s 0) (wordProj_oldWord (fun i => s i.succ))

/-- The word projection of two concatenated old words is the identity. -/
theorem wordProj_oldWord_append : ∀ {N : ℕ} (s : Fin N → σ) {N' : ℕ} (r : Fin N' → σ),
    (F.toFrob.sum G M).wordProj (oldWord τ s ++ oldWord τ r) = 1
  | 0, _, _, r => wordProj_oldWord F G M r
  | _ + 1, s, _, r => wordProj_inl_cons F G M (s 0) (wordProj_oldWord_append (fun i => s i.succ) r)

/-- The entry of the matrix of a diagram acting on the rest after a COPY slot is the entry of `f`
    when the two COPY points agree, and `0` otherwise. -/
theorem mat_onRest (c : σ) {w w' : List (σ ⊕ τ)} (f : (⟨w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨w'⟩)
    (x x' : F.X c) (p : (F.toFrob.sum G M).word w') (q : (F.toFrob.sum G M).word w) :
    mat ((F.toFrob.sum G M).onRest (Sum.inl c) f) (cpt F G M c w' x p) (cpt F G M c w x' q) =
      (if x = x' then 1 else 0) * mat f p q := by
  show (if x = x' then (1 : ℂ) else 0) * 1 * mat f p q = _
  rw [mul_one]

/-- The matrix of the self-crossing of two COPY slots acting on the front of a word. -/
theorem mat_onFirstTwo_sym (b c : σ) (w : List (σ ⊕ τ)) (y : F.X c) (a x : F.X b) (z : F.X c)
    (p q : (F.toFrob.sum G M).word w) :
    mat ((F.toFrob.sum G M).onFirstTwo w ((F.toFrob.sum G M).sym (Sum.inl b) (Sum.inl c)))
        (cpt F G M c (Sum.inl b :: w) y (cpt F G M b w a p)) (cpt F G M b (Sum.inl c :: w) x (cpt F G M c w z q)) =
      F.cross b c (y, a) (x, z) * (F.toFrob.sum G M).wordProj w p q := by
  show (F.cross b c * ((1 : Matrix (F.X b) (F.X b) ℂ) ⊗ₖ (1 : Matrix (F.X c) (F.X c) ℂ))) (y, a) (x, z) *
    (F.toFrob.sum G M).wordProj w p q = _
  rw [Matrix.one_kronecker_one, Matrix.mul_one]

/-- The entry of the matrix of a diagram with a COPY multiplication in front is the entry of `g`
    when the three COPY points agree, and `0` otherwise. -/
theorem mat_mulFront (c : σ) {w w' : List (σ ⊕ τ)} (g : (⟨w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨w'⟩)
    (z x y : F.X c) (p : (F.toFrob.sum G M).word w') (q : (F.toFrob.sum G M).word w) :
    mat ((F.toFrob.sum G M).mulFront (Sum.inl c) g) (cpt F G M c w' z p)
        (cpt F G M c (Sum.inl c :: w) x (cpt F G M c w y q)) =
      (if x = z ∧ y = z then 1 else 0) * mat g p q := by
  show ((1 : Matrix (F.X c) (F.X c) ℂ) * copyProduct (F.X c) *
    ((1 : Matrix (F.X c) (F.X c) ℂ) ⊗ₖ (1 : Matrix (F.X c) (F.X c) ℂ))) z (x, y) * mat g p q = _
  rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- The entry of the matrix of a diagram with a COPY unit placed in front is the entry of `g` at
    the remaining coordinates. -/
theorem mat_unitFront (c : σ) {w w' : List (σ ⊕ τ)} (g : (⟨w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨w'⟩)
    (x : F.X c) (p : (F.toFrob.sum G M).word w') (q : (F.toFrob.sum G M).word w) :
    mat ((F.toFrob.sum G M).unitFront (Sum.inl c) g) (cpt F G M c w' x p) q = mat g p q := by
  show ((1 : Matrix (F.X c) (F.X c) ℂ) * unitColumn (F.X c)) x () * mat g p q = _
  rw [Matrix.one_mul]
  exact one_mul _

/-! ### The unit -/

/-- **The units of the letters of the old word are the unit of the frame**: the constant vector. -/
theorem mat_wordUnit : ∀ {N : ℕ} (s : Fin N → σ) (x : F.Tup s),
    mat ((F.toFrob.sum G M).wordUnit (oldWord τ s)) ((tupWord F G M s).symm x) (ept F G M) = 1
  | 0, _, _ => by
    show (1 : Matrix Unit Unit ℂ) () () = 1
    rfl
  | N + 1, s, x => by
    show mat ((F.toFrob.sum G M).unitFront (Sum.inl (s 0)) ((F.toFrob.sum G M).wordUnit (oldWord τ fun i => s i.succ)))
      (cpt F G M (s 0) (oldWord τ fun i => s i.succ) (x 0) ((tupWord F G M fun i => s i.succ).symm (Fin.tail x)))
      (ept F G M) = 1
    rw [mat_unitFront, mat_wordUnit]

/-! ### The crossing back and the product -/

/-- **The crossing of a letter back over the old word is the cabled crossing of the codes**, beside the identity of
the later old letters. -/
theorem mat_crossBack (s₀ : σ) : ∀ {N : ℕ} (s' : Fin N → σ) {N' : ℕ} (r : Fin N' → σ) (y z : F.X s₀)
    (a x : F.Tup s') (t t' : F.Tup r),
    mat ((F.toFrob.sum G M).crossBack (Sum.inl s₀) (oldWord τ s') (oldWord τ r))
        (cpt F G M s₀ (oldWord τ s' ++ oldWord τ r) y
          (apt F G M (oldWord τ s') (oldWord τ r) ((tupWord F G M s').symm a) ((tupWord F G M r).symm t)))
        (apt F G M (oldWord τ s') (Sum.inl s₀ :: oldWord τ r) ((tupWord F G M s').symm x)
          (cpt F G M s₀ (oldWord τ r) z ((tupWord F G M r).symm t'))) =
      cableBlocks (fun i => F.cross (s' i) s₀) a x y z * if t = t' then 1 else 0
  | 0, s', N', r, y, z, a, x, t, t' => by
    show (F.toFrob.sum G M).wordProj (Sum.inl s₀ :: oldWord τ r)
      (cpt F G M s₀ (oldWord τ r) y ((tupWord F G M r).symm t))
      (cpt F G M s₀ (oldWord τ r) z ((tupWord F G M r).symm t')) = _
    rw [wordProj_cpt, wordProj_oldWord, Matrix.one_apply]
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  | N + 1, s', N', r, y, z, a, x, t, t' => by
    have ih := mat_crossBack s₀ (fun i => s' i.succ) r
    show ∑ m : (F.toFrob.sum G M).word (Sum.inl (s' 0) :: Sum.inl s₀ ::
        ((oldWord τ fun i => s' i.succ) ++ oldWord τ r)),
      mat ((F.toFrob.sum G M).onFirstTwo ((oldWord τ fun i => s' i.succ) ++ oldWord τ r)
          ((F.toFrob.sum G M).sym (Sum.inl (s' 0)) (Sum.inl s₀)))
        (cpt F G M s₀ (Sum.inl (s' 0) :: ((oldWord τ fun i => s' i.succ) ++ oldWord τ r)) y
          (cpt F G M (s' 0) ((oldWord τ fun i => s' i.succ) ++ oldWord τ r) (a 0)
            (apt F G M (oldWord τ fun i => s' i.succ) (oldWord τ r)
              ((tupWord F G M fun i => s' i.succ).symm (Fin.tail a)) ((tupWord F G M r).symm t)))) m *
      mat ((F.toFrob.sum G M).onRest (Sum.inl (s' 0))
          ((F.toFrob.sum G M).crossBack (Sum.inl s₀) (oldWord τ fun i => s' i.succ) (oldWord τ r))) m
        (cpt F G M (s' 0) ((oldWord τ fun i => s' i.succ) ++ Sum.inl s₀ :: oldWord τ r) (x 0)
          (apt F G M (oldWord τ fun i => s' i.succ) (Sum.inl s₀ :: oldWord τ r)
            ((tupWord F G M fun i => s' i.succ).symm (Fin.tail x))
            (cpt F G M s₀ (oldWord τ r) z ((tupWord F G M r).symm t')))) = _
    rw [sum_cpt]
    simp_rw [sum_cpt]
    simp_rw [mat_onFirstTwo_sym, mat_onRest, wordProj_oldWord_append, Matrix.one_apply]
    rw [cableBlocks_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_eq_single (x 0)]
    · refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single (apt F G M (oldWord τ fun i => s' i.succ) (oldWord τ r)
        ((tupWord F G M fun i => s' i.succ).symm (Fin.tail a)) ((tupWord F G M r).symm t))]
      · rw [ih]
        simp only [ite_true, mul_one, one_mul, passageBlock, mul_assoc]
        rfl
      · intro p _ hp
        rw [ite_eq_right (Ne.symm hp)]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro q₀ _ hq
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right hq]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **The slotwise product of the old word is the frame product** (Section 13). -/
theorem mat_wordMul : ∀ {N : ℕ} (s : Fin N → σ) (z x y : F.Tup s),
    mat ((F.toFrob.sum G M).wordMul (oldWord τ s)) ((tupWord F G M s).symm z)
        (apt F G M (oldWord τ s) (oldWord τ s) ((tupWord F G M s).symm x) ((tupWord F G M s).symm y)) =
      F.frameMul s z (x, y)
  | 0, _, _, _, _ => by
    show (1 : Matrix Unit Unit ℂ) () () = 1
    rfl
  | N + 1, s, z, x, y => by
    have ih := mat_wordMul (fun i => s i.succ)
    show ∑ m : (F.toFrob.sum G M).word (Sum.inl (s 0) :: Sum.inl (s 0) ::
        ((oldWord τ fun i => s i.succ) ++ oldWord τ fun i => s i.succ)),
      mat ((F.toFrob.sum G M).mulFront (Sum.inl (s 0)) ((F.toFrob.sum G M).wordMul (oldWord τ fun i => s i.succ)))
        (cpt F G M (s 0) (oldWord τ fun i => s i.succ) (z 0) ((tupWord F G M fun i => s i.succ).symm (Fin.tail z)))
        m *
      mat ((F.toFrob.sum G M).onRest (Sum.inl (s 0)) ((F.toFrob.sum G M).crossBack (Sum.inl (s 0))
          (oldWord τ fun i => s i.succ) (oldWord τ fun i => s i.succ))) m
        (cpt F G M (s 0) ((oldWord τ fun i => s i.succ) ++ Sum.inl (s 0) :: oldWord τ fun i => s i.succ) (x 0)
          (apt F G M (oldWord τ fun i => s i.succ) (Sum.inl (s 0) :: oldWord τ fun i => s i.succ)
            ((tupWord F G M fun i => s i.succ).symm (Fin.tail x))
            (cpt F G M (s 0) (oldWord τ fun i => s i.succ) (y 0)
              ((tupWord F G M fun i => s i.succ).symm (Fin.tail y))))) = _
    rw [sum_cpt]
    simp_rw [sum_cpt, sum_apt, sum_tup, mat_mulFront, mat_onRest, ih, mat_crossBack]
    rw [F.frameMul_succ]
    simp only [ite_and, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, CodeFamily.headCross]
    by_cases h : x 0 = z 0
    · simp only [h, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp [h]

/-! ### The head tests of the frame on the sector -/

/-- **The pair test of the first slot with slot `j + 1`, read on the sector of the sorts.** -/
abbrev headT (m : ℕ) (w : Fin (m + 2) → σ) (j : Fin (m + 1)) : Matrix (F.Tup w) (F.Tup w) ℂ :=
  (F.sectorMat w)ᴴ * F.fTest m 0 j.succ * F.sectorMat w

/-- Conjugation by the sector matrix restricts a matrix on all point tuples to the tuples of a sort
    assignment. -/
theorem sectorMat_conj_apply {N : ℕ} (w : Fin N → σ) (A : Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ)
    (x y : F.Tup w) : ((F.sectorMat w)ᴴ * A * F.sectorMat w) x y = A (F.sectorEmb w x) (F.sectorEmb w y) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, CodeFamily.sectorMat, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The test of the first two slots is the diagonal test of their points.** -/
theorem headT_zero (m : ℕ) (w : Fin (m + 2) → σ) (x y : F.Tup w) :
    headT F m w 0 x y = if x = y then
      (if (⟨w 0, x 0⟩ : F.Pt) = ⟨w (0 : Fin (m + 1)).succ, x (0 : Fin (m + 1)).succ⟩ then 1 else 0) else 0 := by
  have e01 : F.fTest m 0 (0 : Fin (m + 1)).succ =
      coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) (0 : Fin (m + 1)).succ :=
    physicalCopyPairTest_consecutive F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural (by simp)
  show ((F.sectorMat w)ᴴ * F.fTest m 0 (0 : Fin (m + 1)).succ * F.sectorMat w) x y = _
  rw [e01, sectorMat_conj_apply, coordinateEqualityProjection, diagonal_apply]
  simp only [(F.sectorEmb_injective w).eq_iff]
  rfl

/-- **The test of slots `1` and `j + 2` is the identity of slot `0` beside the test of the later slots.** -/
theorem headT_loc (m : ℕ) (w : Fin ((m + 1) + 2) → σ) (j : Fin (m + 1)) :
    (F.sectorMat w)ᴴ * F.fTest (m + 1) (0 : Fin (m + 2)).succ j.succ.succ * F.sectorMat w =
      F.headKron w (headT F m (fun i => w i.succ) j) := by
  have cons : PreservesConsecutivePorts (Fin.succEmb (m + 2)) := by intro i; simp
  have hloc := physicalCopyPairTest_localize F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
    (Fin.succEmb (m + 2)) cons (0 : Fin (m + 2)) j.succ
  calc _ = (F.sectorMat w)ᴴ * localizeMatrix (Fin.succEmb (m + 2)) (F.fTest m 0 j.succ) * F.sectorMat w := by
        rw [hloc]
        rfl
    _ = _ := F.sectorMat_localize_succ w _

/-- **The test of slots `0` and `j + 2` is carried by the exchange of the first two slots** to the test of slots `1`
and `j + 2` at the exchanged sorts. -/
theorem headT_cov (m : ℕ) (w : Fin ((m + 1) + 2) → σ) (j : Fin (m + 1)) :
    headT F (m + 1) w j.succ = (F.frontSwapMat w)ᴴ *
      ((F.sectorMat (frontSwap w))ᴴ * F.fTest (m + 1) (0 : Fin (m + 2)).succ j.succ.succ *
        F.sectorMat (frontSwap w)) * F.frontSwapMat w := by
  have h01 : Equiv.swap (0 : Fin ((m + 1) + 2)) 1 (0 : Fin (m + 2)).succ = 0 := by
    rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
  have hjj : Equiv.swap (0 : Fin ((m + 1) + 2)) 1 j.succ.succ = j.succ.succ := by
    refine Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ?_
    rw [← Fin.succ_zero_eq_one]
    exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
  have hcov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    (Equiv.swap (0 : Fin ((m + 1) + 2)) 1) (0 : Fin (m + 2)).succ j.succ.succ
  rw [h01, hjj] at hcov
  set ρ := F.fρ (m + 1) (Equiv.swap 0 1) with hρdef
  set T := F.fTest (m + 1) (0 : Fin (m + 2)).succ j.succ.succ
  have hρi : F.fρ (m + 1) (Equiv.swap 0 1)⁻¹ = ρ := by rw [Equiv.swap_inv]
  have hρH : ρᴴ = ρ := by rw [hρdef, F.fρ_conjTranspose, Equiv.swap_inv]
  have hc : ρ * F.sortProjection w = F.sortProjection (frontSwap w) * ρ := F.fρ_swap_sortProjection w
  have hc' : F.sortProjection w * ρ = ρ * F.sortProjection (frontSwap w) := by
    have e := congrArg conjTranspose hc
    rwa [conjTranspose_mul, conjTranspose_mul, F.sortProjection_adjoint, F.sortProjection_adjoint, hρH] at e
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  have hJΛ : (F.sectorMat w)ᴴ * F.sortProjection w = (F.sectorMat w)ᴴ := F.regularProjectionOn_sortProjection w
  have hJJ' := F.sectorMat_range (frontSwap w)
  have hT : F.fTest (m + 1) 0 j.succ.succ = ρ * T * ρ := by
    refine hcov.symm.trans ?_
    show ρ * T * F.fρ (m + 1) (Equiv.swap 0 1)⁻¹ = ρ * T * ρ
    rw [hρi]
  show (F.sectorMat w)ᴴ * F.fTest (m + 1) 0 j.succ.succ * F.sectorMat w = _
  rw [hT]
  unfold CodeFamily.frontSwapMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρH]
  calc (F.sectorMat w)ᴴ * (ρ * T * ρ) * F.sectorMat w
      = ((F.sectorMat w)ᴴ * F.sortProjection w) * ρ * T * ρ * (F.sortProjection w * F.sectorMat w) := by
        rw [hJΛ, hΛJ]
        simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * ρ * (F.sortProjection (frontSwap w) * T * F.sortProjection (frontSwap w)) * ρ *
          F.sectorMat w := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (F.sortProjection w) ρ, hc', ← Matrix.mul_assoc ρ (F.sortProjection w), hc]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hJJ']
        simp only [Matrix.mul_assoc]
        rfl

/-! ### The slot tests at the old letters -/

/-- The COPY multiplication generator is the indicator of equal points. -/
theorem mulGen_cpt (c : σ) (z x y : F.X c) :
    (F.toFrob.sum G M).mulGen (Sum.inl c) (cpt F G M c [] z (ept F G M))
      (cpt F G M c [Sum.inl c] x (cpt F G M c [] y (ept F G M))) = if x = z ∧ y = z then 1 else 0 := by
  show ((1 : Matrix (F.X c) (F.X c) ℂ) * copyProduct (F.X c) *
    ((1 : Matrix (F.X c) (F.X c) ℂ) ⊗ₖ (1 : Matrix (F.X c) (F.X c) ℂ))) z (x, y) = _
  rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- A sum over the coordinates of the empty word is the value at its single coordinate. -/
theorem sum_word_nil (f : (F.toFrob.sum G M).word [] → ℂ) : ∑ e, f e = f (ept F G M) :=
  Fintype.sum_eq_single (ept F G M) fun e h => absurd (rfl : e = ept F G M) h

/-- **The equality test of a code reads the equal pairs of points.** -/
theorem mat_pairTest (c : σ) (x₀ x₁ y₀ y₁ : F.X c) :
    mat ((F.toFrob.sum G M).pairTest (Sum.inl c)) (cpt F G M c [Sum.inl c] x₀ (cpt F G M c [] x₁ (ept F G M)))
        (cpt F G M c [Sum.inl c] y₀ (cpt F G M c [] y₁ (ept F G M))) =
      if x₀ = x₁ ∧ y₀ = y₁ ∧ x₀ = y₀ then 1 else 0 := by
  show (((F.toFrob.sum G M).mulGen (Sum.inl c))ᴴ * (F.toFrob.sum G M).mulGen (Sum.inl c))
    (cpt F G M c [Sum.inl c] x₀ (cpt F G M c [] x₁ (ept F G M)))
    (cpt F G M c [Sum.inl c] y₀ (cpt F G M c [] y₁ (ept F G M))) = _
  rw [Matrix.mul_apply, sum_cpt]
  simp_rw [sum_word_nil, conjTranspose_apply, mulGen_cpt]
  rw [Finset.sum_eq_single x₀ (fun z _ hz => by simp [Ne.symm hz]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases h1 : x₀ = x₁ <;> by_cases h2 : x₀ = y₀ <;> by_cases h3 : y₀ = y₁ <;>
    simp [h1, h2, h3, eq_comm] <;> simp_all

/-- **The equality test of the first two old letters**: the diagonal test of their points, beside the identity of the
later letters. -/
theorem mat_onFirstTwo_eqTest (a b : σ) (u : List (σ ⊕ τ)) (x₀ y₀ : F.X a) (x₁ y₁ : F.X b)
    (p q : (F.toFrob.sum G M).word u) :
    mat ((F.toFrob.sum G M).onFirstTwo u ((F.toFrob.sum G M).eqTest (Sum.inl a) (Sum.inl b)))
        (cpt F G M a (Sum.inl b :: u) x₀ (cpt F G M b u x₁ p)) (cpt F G M a (Sum.inl b :: u) y₀ (cpt F G M b u y₁ q)) =
      (if (⟨a, x₀⟩ : F.Pt) = ⟨b, x₁⟩ ∧ x₀ = y₀ ∧ x₁ = y₁ then 1 else 0) * (F.toFrob.sum G M).wordProj u p q := by
  by_cases h : a = b
  · subst h
    have he : (F.toFrob.sum G M).eqTest (Sum.inl a) (Sum.inl a) = (F.toFrob.sum G M).pairTest (Sum.inl a) :=
      dite_eq_left rfl
    rw [he]
    show mat ((F.toFrob.sum G M).pairTest (Sum.inl a)) (cpt F G M a [Sum.inl a] x₀ (cpt F G M a [] x₁ (ept F G M)))
      (cpt F G M a [Sum.inl a] y₀ (cpt F G M a [] y₁ (ept F G M))) * (F.toFrob.sum G M).wordProj u p q = _
    rw [mat_pairTest]
    congr 1
    by_cases h1 : x₀ = x₁ <;> by_cases h2 : x₀ = y₀ <;> by_cases h3 : x₁ = y₁ <;> simp_all
  · have he : (F.toFrob.sum G M).eqTest (Sum.inl a) (Sum.inl b) = 0 :=
      dite_eq_right fun e => h (Sum.inl_injective e)
    rw [he]
    show (0 : ℂ) * (F.toFrob.sum G M).wordProj u p q = _
    rw [ite_eq_right fun hh => h (Sigma.mk.inj_iff.1 hh.1).1]

/-- **The test of the first two old letters is the head test of the frame** on the first two slots. -/
theorem mat_slotTest_zero (m : ℕ) (w : Fin (m + 2) → σ) (x y : F.Tup w) :
    mat ((F.toFrob.sum G M).slotTest (Sum.inl (w 0)) (oldWord τ fun i => w i.succ)
        (Fin.cast (sortWord_length _).symm 0))
      (cpt F G M (w 0) (oldWord τ fun i => w i.succ) (x 0) ((tupWord F G M fun i => w i.succ).symm (Fin.tail x)))
      (cpt F G M (w 0) (oldWord τ fun i => w i.succ) (y 0) ((tupWord F G M fun i => w i.succ).symm (Fin.tail y))) =
    headT F m w 0 x y := by
  show mat ((F.toFrob.sum G M).onFirstTwo (oldWord τ fun i => w i.succ.succ)
      ((F.toFrob.sum G M).eqTest (Sum.inl (w 0)) (Sum.inl (w (0 : Fin (m + 1)).succ))))
    (cpt F G M (w 0) (Sum.inl (w (0 : Fin (m + 1)).succ) :: oldWord τ fun i => w i.succ.succ) (x 0)
      (cpt F G M (w (0 : Fin (m + 1)).succ) (oldWord τ fun i => w i.succ.succ) (x (0 : Fin (m + 1)).succ)
        ((tupWord F G M fun i => w i.succ.succ).symm fun i => x i.succ.succ)))
    (cpt F G M (w 0) (Sum.inl (w (0 : Fin (m + 1)).succ) :: oldWord τ fun i => w i.succ.succ) (y 0)
      (cpt F G M (w (0 : Fin (m + 1)).succ) (oldWord τ fun i => w i.succ.succ) (y (0 : Fin (m + 1)).succ)
        ((tupWord F G M fun i => w i.succ.succ).symm fun i => y i.succ.succ))) = _
  rw [mat_onFirstTwo_eqTest, wordProj_oldWord, Matrix.one_apply, headT_zero]
  have hxy : x = y ↔ x 0 = y 0 ∧ x (0 : Fin (m + 1)).succ = y (0 : Fin (m + 1)).succ ∧
      (fun i : Fin m => x i.succ.succ) = (fun i : Fin m => y i.succ.succ) := by
    rw [F.tup_eq_iff w x y, F.tup_eq_iff (fun i => w i.succ) (Fin.tail x) (Fin.tail y)]
    rfl
  by_cases hxy0 : x = y
  · subst hxy0
    simp only [Fin.succ_zero_eq_one, Sigma.mk.injEq, and_self, and_true, ↓reduceIte, mul_one]
    exact if_congr (and_iff_left ⟨rfl, rfl⟩) rfl rfl
  · rw [ite_eq_right hxy0]
    have h' := mt hxy.2 hxy0
    by_cases h1 : x 0 = y 0
    · by_cases h2 : x (0 : Fin (m + 1)).succ = y (0 : Fin (m + 1)).succ
      · have h3 : ¬ (fun i : Fin m => x i.succ.succ) = (fun i : Fin m => y i.succ.succ) :=
          fun h3 => h' ⟨h1, h2, h3⟩
        simp only [Equiv.apply_eq_iff_eq, h3, ↓reduceIte, mul_zero]
      · simp only [h2, and_false, ↓reduceIte, zero_mul]
    · simp only [h1, false_and, and_false, ↓reduceIte, zero_mul]

/-! ### The maps of old words read on the tuples -/

/-- **A map of old words read on the tuples of the frame.** -/
def tmat {N N' : ℕ} {s : Fin N → σ} {s' : Fin N' → σ}
    (f : (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s'⟩) : Matrix (F.Tup s') (F.Tup s) ℂ :=
  fun a b => mat f ((tupWord F G M s').symm a) ((tupWord F G M s).symm b)

/-- The tuple matrix of a composite is the product of the tuple matrices. -/
theorem tmat_comp {N N' N'' : ℕ} {s : Fin N → σ} {s' : Fin N' → σ} {s'' : Fin N'' → σ}
    (f : (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s'⟩)
    (g : (⟨oldWord τ s'⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s''⟩) :
    tmat F G M (f ≫ g) = tmat F G M g * tmat F G M f := by
  ext a b
  rw [Matrix.mul_apply]
  show (mat g * mat f) ((tupWord F G M s'').symm a) ((tupWord F G M s).symm b) = _
  rw [Matrix.mul_apply, sum_tup F G M s']
  rfl

/-- The reading on the tuples, as an additive map. -/
def tmatHom {N N' : ℕ} (s : Fin N → σ) (s' : Fin N' → σ) :
    ((⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s'⟩) →+ Matrix (F.Tup s') (F.Tup s) ℂ where
  toFun := tmat F G M
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The tuple matrix is additive on differences. -/
theorem tmat_sub {N N' : ℕ} {s : Fin N → σ} {s' : Fin N' → σ}
    (f g : (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s'⟩) :
    tmat F G M (f - g) = tmat F G M f - tmat F G M g :=
  map_sub (tmatHom F G M s s') f g

/-- The tuple matrix is additive over finite sums. -/
theorem tmat_sum {N N' : ℕ} {s : Fin N → σ} {s' : Fin N' → σ} {ι : Type} (I : Finset ι)
    (f : ι → ((⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s'⟩)) :
    tmat F G M (∑ j ∈ I, f j) = ∑ j ∈ I, tmat F G M (f j) :=
  map_sum (tmatHom F G M s s') f I

/-- The tuple matrix of the identity is the identity. -/
theorem tmat_id {N : ℕ} (s : Fin N → σ) : tmat F G M (𝟙 (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag)) = 1 := by
  ext a b
  show (F.toFrob.sum G M).wordProj (oldWord τ s) ((tupWord F G M s).symm a) ((tupWord F G M s).symm b) = _
  rw [wordProj_oldWord, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]

/-! ### The first two old letters exchanged, and the later letters beside the first -/

/-- **The exchange of the first two old letters**, from the old word of the sorts to that of the exchanged sorts. -/
def swapFront {m : ℕ} (w : Fin (m + 2) → σ) :
    (⟨oldWord τ w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ (frontSwap w)⟩ :=
  (F.toFrob.sum G M).onFirstTwo (oldWord τ fun i : Fin m => w i.succ.succ)
    ((F.toFrob.sum G M).sym (Sum.inl (w 0)) (Sum.inl (w 1)))

/-- **The exchange of the first two old letters back.** -/
def swapBack {m : ℕ} (w : Fin (m + 2) → σ) :
    (⟨oldWord τ (frontSwap w)⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ w⟩ :=
  (F.toFrob.sum G M).onFirstTwo (oldWord τ fun i : Fin m => w i.succ.succ)
    ((F.toFrob.sum G M).sym (Sum.inl (w 1)) (Sum.inl (w 0)))

/-- **A map of the later old letters beside the first.** -/
def restFirst {n : ℕ} (s : Fin (n + 1) → σ)
    (f : (⟨oldWord τ fun i : Fin n => s i.succ⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ fun i : Fin n => s i.succ⟩) :
    (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s⟩ :=
  (F.toFrob.sum G M).onRest (Sum.inl (s 0)) f

/-- **The entries of the exchange of the first two slots** are those of the crossing of the first two codes. -/
theorem frontSwapMat_cons_cross {m : ℕ} (w : Fin (m + 2) → σ) (x₁ : F.X (w 1)) (x₀ : F.X (w 0))
    (ρ' : F.Tup (fun i : Fin m => w i.succ.succ)) (z₀ : F.X (w 0)) (z₁ : F.X (w 1))
    (ρ : F.Tup (fun i : Fin m => w i.succ.succ)) :
    F.frontSwapMat w (Fin.cons x₁ (Fin.cons x₀ ρ')) (Fin.cons z₀ (Fin.cons z₁ ρ)) =
      if ρ' = ρ then F.cross (w 0) (w 1) (x₁, x₀) (z₀, z₁) else 0 := by
  rw [F.frontSwapMat_cons w x₁ x₀ ρ' z₀ z₁ ρ, CodeFamily.fR_apply,
    show (![⟨w 1, x₁⟩, ⟨w 0, x₀⟩] : Fin 2 → F.Pt) 0 = ⟨w 1, x₁⟩ from rfl,
    show (![⟨w 1, x₁⟩, ⟨w 0, x₀⟩] : Fin 2 → F.Pt) 1 = ⟨w 0, x₀⟩ from rfl,
    show (![⟨w 0, z₀⟩, ⟨w 1, z₁⟩] : Fin 2 → F.Pt) 0 = ⟨w 0, z₀⟩ from rfl,
    show (![⟨w 0, z₀⟩, ⟨w 1, z₁⟩] : Fin 2 → F.Pt) 1 = ⟨w 1, z₁⟩ from rfl, F.fusedCross_mk]

/-- The tuple matrix of the swap of the first two slots is the front swap matrix. -/
theorem tmat_swapFront {m : ℕ} (w : Fin (m + 2) → σ) : tmat F G M (swapFront F G M w) = F.frontSwapMat w := by
  ext a b
  refine Fin.consCases (fun (a₁ : F.X (w 1)) (a' : ∀ i : Fin (m + 1), F.X (frontSwap w i.succ)) => ?_) a
  refine Fin.consCases (fun (a₀ : F.X (w 0)) (α : F.Tup (fun i : Fin m => w i.succ.succ)) => ?_) a'
  refine Fin.consCases (fun (b₀ : F.X (w 0)) (b' : ∀ i : Fin (m + 1), F.X (w i.succ)) => ?_) b
  refine Fin.consCases (fun (b₁ : F.X (w 1)) (β : F.Tup (fun i : Fin m => w i.succ.succ)) => ?_) b'
  rw [frontSwapMat_cons_cross]
  show mat ((F.toFrob.sum G M).onFirstTwo (oldWord τ fun i : Fin m => w i.succ.succ)
      ((F.toFrob.sum G M).sym (Sum.inl (w 0)) (Sum.inl (w 1))))
    (cpt F G M (w 1) (Sum.inl (w 0) :: oldWord τ fun i : Fin m => w i.succ.succ) a₁
      (cpt F G M (w 0) (oldWord τ fun i : Fin m => w i.succ.succ) a₀
        ((tupWord F G M fun i : Fin m => w i.succ.succ).symm α)))
    (cpt F G M (w 0) (Sum.inl (w 1) :: oldWord τ fun i : Fin m => w i.succ.succ) b₀
      (cpt F G M (w 1) (oldWord τ fun i : Fin m => w i.succ.succ) b₁
        ((tupWord F G M fun i : Fin m => w i.succ.succ).symm β))) = _
  rw [mat_onFirstTwo_sym, wordProj_oldWord, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> simp

/-- The tuple matrix of the back swap is the adjoint front swap matrix. -/
theorem tmat_swapBack {m : ℕ} (w : Fin (m + 2) → σ) : tmat F G M (swapBack F G M w) = (F.frontSwapMat w)ᴴ := by
  ext a b
  refine Fin.consCases (fun (a₀ : F.X (w 0)) (a' : ∀ i : Fin (m + 1), F.X (w i.succ)) => ?_) a
  refine Fin.consCases (fun (a₁ : F.X (w 1)) (α : F.Tup (fun i : Fin m => w i.succ.succ)) => ?_) a'
  refine Fin.consCases (fun (b₁ : F.X (w 1)) (b' : ∀ i : Fin (m + 1), F.X (frontSwap w i.succ)) => ?_) b
  refine Fin.consCases (fun (b₀ : F.X (w 0)) (β : F.Tup (fun i : Fin m => w i.succ.succ)) => ?_) b'
  rw [conjTranspose_apply, frontSwapMat_cons_cross]
  show mat ((F.toFrob.sum G M).onFirstTwo (oldWord τ fun i : Fin m => w i.succ.succ)
      ((F.toFrob.sum G M).sym (Sum.inl (w 1)) (Sum.inl (w 0))))
    (cpt F G M (w 0) (Sum.inl (w 1) :: oldWord τ fun i : Fin m => w i.succ.succ) a₀
      (cpt F G M (w 1) (oldWord τ fun i : Fin m => w i.succ.succ) a₁
        ((tupWord F G M fun i : Fin m => w i.succ.succ).symm α)))
    (cpt F G M (w 1) (Sum.inl (w 0) :: oldWord τ fun i : Fin m => w i.succ.succ) b₁
      (cpt F G M (w 0) (oldWord τ fun i : Fin m => w i.succ.succ) b₀
        ((tupWord F G M fun i : Fin m => w i.succ.succ).symm β))) = _
  rw [mat_onFirstTwo_sym, wordProj_oldWord, Matrix.one_apply, F.opposite (w 0) (w 1), conjTranspose_apply]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases h : α = β
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **The later old letters beside the first read as the identity of the first slot beside their reading.** -/
theorem tmat_restFirst {n : ℕ} (s : Fin ((n + 1) + 2) → σ)
    (f : (⟨oldWord τ fun i : Fin (n + 2) => s i.succ⟩ : (F.toFrob.sum G M).Diag) ⟶
      ⟨oldWord τ fun i : Fin (n + 2) => s i.succ⟩) :
    tmat F G M (restFirst F G M s f) = F.headKron s (tmat F G M f) := by
  ext a b
  refine Fin.consCases (fun (a₀ : F.X (s 0)) (a' : ∀ i : Fin (n + 2), F.X (s i.succ)) => ?_) a
  refine Fin.consCases (fun (b₀ : F.X (s 0)) (b' : ∀ i : Fin (n + 2), F.X (s i.succ)) => ?_) b
  show mat ((F.toFrob.sum G M).onRest (Sum.inl (s 0)) f)
    (cpt F G M (s 0) (oldWord τ fun i : Fin (n + 2) => s i.succ) a₀
      ((tupWord F G M fun i : Fin (n + 2) => s i.succ).symm a'))
    (cpt F G M (s 0) (oldWord τ fun i : Fin (n + 2) => s i.succ) b₀
      ((tupWord F G M fun i : Fin (n + 2) => s i.succ).symm b')) = _
  rw [mat_onRest]
  simp only [CodeFamily.headKron, of_apply, Fin.cons_zero, Fin.tail_cons]
  by_cases h : a₀ = b₀
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- **The later old letters beside the first read as the identity when their reading is.** -/
theorem tmat_restFirst_one {n : ℕ} (s : Fin (n + 1) → σ)
    (f : (⟨oldWord τ fun i : Fin n => s i.succ⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ fun i : Fin n => s i.succ⟩)
    (hf : tmat F G M f = 1) : tmat F G M (restFirst F G M s f) = 1 := by
  ext a b
  refine Fin.consCases (fun (a₀ : F.X (s 0)) (a' : ∀ i : Fin n, F.X (s i.succ)) => ?_) a
  refine Fin.consCases (fun (b₀ : F.X (s 0)) (b' : ∀ i : Fin n, F.X (s i.succ)) => ?_) b
  show mat ((F.toFrob.sum G M).onRest (Sum.inl (s 0)) f)
    (cpt F G M (s 0) (oldWord τ fun i : Fin n => s i.succ) a₀ ((tupWord F G M fun i : Fin n => s i.succ).symm a'))
    (cpt F G M (s 0) (oldWord τ fun i : Fin n => s i.succ) b₀ ((tupWord F G M fun i : Fin n => s i.succ).symm b')) =
    _
  rw [mat_onRest]
  have e : mat f ((tupWord F G M fun i : Fin n => s i.succ).symm a')
      ((tupWord F G M fun i : Fin n => s i.succ).symm b') =
      (1 : Matrix (F.Tup fun i : Fin n => s i.succ) (F.Tup fun i : Fin n => s i.succ) ℂ) a' b' :=
    congrFun (congrFun hf a') b'
  rw [e, Matrix.one_apply, Matrix.one_apply]
  simp only [Fin.cons_inj]
  by_cases h₀ : a₀ = b₀ <;> by_cases h' : a' = b' <;> simp [h₀, h']

/-! ### The slot tests read on the tuples -/

/-- **The slot test of the first old letter against the later letter `j + 1`**, on the old word of the sorts. -/
def slotTestOld {m : ℕ} (w : Fin (m + 2) → σ) (j : Fin (m + 1)) :
    (⟨oldWord τ w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ w⟩ :=
  (F.toFrob.sum G M).slotTest (Sum.inl (w 0)) (oldWord τ fun i => w i.succ) (Fin.cast (sortWord_length _).symm j)

/-- The tuple matrix of a later slot test through the front swap. -/
theorem tmat_slotTestOld_succ_eq (m : ℕ) (w : Fin ((m + 1) + 2) → σ) (j : Fin (m + 1)) :
    tmat F G M (slotTestOld F G M w j.succ) =
      tmat F G M (swapFront F G M w ≫ restFirst F G M (frontSwap w)
        (slotTestOld F G M (fun i => frontSwap w i.succ) j) ≫ swapBack F G M w) :=
  rfl

/-- **The slot test of the first letter against slot `j + 1` is the head test of the frame** on the tuples. -/
theorem tmat_slotTestOld : ∀ (m : ℕ) (w : Fin (m + 2) → σ) (j : Fin (m + 1)),
    tmat F G M (slotTestOld F G M w j) = headT F m w j
  | 0, w, j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    ext x y
    exact mat_slotTest_zero F G M 0 w x y
  | m + 1, w, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · ext x y
      exact mat_slotTest_zero F G M (m + 1) w x y
    · rw [tmat_slotTestOld_succ_eq, tmat_comp, tmat_comp, tmat_swapFront, tmat_swapBack, tmat_restFirst,
        tmat_slotTestOld m (fun i => frontSwap w i.succ) j, headT_cov F m w j, headT_loc F m (frontSwap w) j]

/-- **The slot tests of the first old letter against the later ones.** -/
def headTests {n : ℕ} (s : Fin (n + 2) → σ) : (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s⟩ :=
  ∑ j : Fin (n + 1), slotTestOld F G M s j

/-- The tuple matrix of the head tests is the sum of the head test matrices. -/
theorem tmat_headTests {n : ℕ} (s : Fin (n + 2) → σ) : tmat F G M (headTests F G M s) = ∑ j, headT F n s j := by
  rw [headTests, tmat_sum]
  exact Finset.sum_congr rfl fun j _ => tmat_slotTestOld F G M n s j

/-- **The regular projection of the old word splits off its first letter by the slot tests.** -/
theorem injProj_oldWord {n : ℕ} (s : Fin (n + 2) → σ) :
    ((F.toFrob.sum G M).injProj (oldWord τ s) : (⟨oldWord τ s⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ s⟩) =
      (𝟙 _ - headTests F G M s) ≫ restFirst F G M s ((F.toFrob.sum G M).injProj (oldWord τ fun i => s i.succ)) := by
  have h := injProj_cons (F.toFrob.sum G M) (Sum.inl (s 0)) (oldWord τ fun i => s i.succ)
  have hsum : (∑ j, (F.toFrob.sum G M).slotTest (Sum.inl (s 0)) (oldWord τ fun i => s i.succ) j) =
      headTests F G M s := by
    unfold headTests slotTestOld
    exact ((finCongr (sortWord_length _).symm).sum_comp _).symm
  refine h.trans ?_
  rw [hsum]
  rfl

/-! ### The regular projection -/

/-- On at most one slot the regular projection is the identity. -/
theorem regularProjectionOn_of_le_one : ∀ {N : ℕ} (_ : N ≤ 1) (s : Fin N → σ), F.regularProjectionOn s = 1
  | 0, _, s => by
    show (F.sectorMat s)ᴴ * 1 * F.sectorMat s = 1
    rw [Matrix.mul_one, F.sectorMat_iso s]
  | 1, _, s => by
    show (F.sectorMat s)ᴴ * 1 * F.sectorMat s = 1
    rw [Matrix.mul_one, F.sectorMat_iso s]
  | _ + 2, hN, _ => absurd hN (by omega)

/-- The first projection `fQ 0` is `1 - fTest 0 0 1`. -/
theorem fQ_zero : F.fQ 0 = 1 - F.fTest 0 0 (0 : Fin (0 + 1)).succ := by
  let _ := F.eqRing 0
  have hfilt : (Finset.univ.filter fun p : Fin (0 + 2) × Fin (0 + 2) => p.1 ≠ p.2) = {(0, 1), (1, 0)} := by decide
  have hprod : (∏ p ∈ Finset.univ.filter (fun p : Fin (0 + 2) × Fin (0 + 2) => p.1 ≠ p.2),
      (1 - F.eqE 0 p.1 p.2)) = 1 - F.eqE 0 0 1 := by
    rw [hfilt, Finset.prod_insert (by decide), Finset.prod_singleton, F.eqE_symm 0 1 0]
    have h := F.eqE_idem 0 0 1
    linear_combination h
  rw [F.fQ_eq_prod 0, hprod]
  rfl

/-- **The regular projection of a two-letter old word** is that of the frame on two slots. -/
theorem tmat_injProj_two (s : Fin (0 + 2) → σ)
    (h : tmat F G M ((F.toFrob.sum G M).injProj (oldWord τ fun i : Fin (0 + 1) => s i.succ)) = 1) :
    tmat F G M ((F.toFrob.sum G M).injProj (oldWord τ s)) = F.regularProjectionOn s := by
  rw [injProj_oldWord F G M s, tmat_comp, tmat_restFirst_one F G M s _ h, Matrix.one_mul, tmat_sub, tmat_id,
    tmat_headTests, Fin.sum_univ_one]
  show 1 - headT F 0 s 0 = (F.sectorMat s)ᴴ * F.fQ 0 * F.sectorMat s
  rw [fQ_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.sectorMat_iso s]

/-- **The regular projection of the old word of the sorts is the regular projection of the frame** (Section 13). -/
theorem tmat_injProj : ∀ {N : ℕ} (s : Fin N → σ),
    tmat F G M ((F.toFrob.sum G M).injProj (oldWord τ s)) = F.regularProjectionOn s
  | 0, s => by
    rw [regularProjectionOn_of_le_one F (by omega) s]
    exact tmat_id F G M s
  | 1, s => by
    rw [regularProjectionOn_of_le_one F le_rfl s]
    show tmat F G M (s := s) (s' := s)
      (𝟙 _ ≫ restFirst F G M s ((F.toFrob.sum G M).injProj (oldWord τ fun i : Fin 0 => s i.succ))) = 1
    rw [Category.id_comp]
    exact tmat_restFirst_one F G M s _
      ((tmat_injProj fun i : Fin 0 => s i.succ).trans (regularProjectionOn_of_le_one F (by omega) _))
  | 2, s => tmat_injProj_two F G M s
    ((tmat_injProj fun i : Fin 1 => s i.succ).trans (regularProjectionOn_of_le_one F le_rfl _))
  | n + 3, s => by
    rw [injProj_oldWord F G M (n := n + 1) s, tmat_comp, tmat_restFirst, tmat_injProj (fun i : Fin (n + 2) => s i.succ),
      tmat_sub, tmat_id, tmat_headTests]
    exact (F.regularProjectionOn_succ s).symm

/-! ### The passage through a carrier -/

/-- **The cable of a carrier over the old word of the sorts is the passage of the frame through the carrier**, in the
coordinates of the tuples, for a carrier of the sum passing the old letters as a carrier of the frame (Section 13). -/
theorem cable_oldWord {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (W : (F.toFrob.sum G M).Carrier Y)
    (hW : ∀ c, W.pass (Sum.inl c) = V.pass c) : ∀ {N : ℕ} (s : Fin N → σ),
    W.cable (oldWord τ s) = (F.framePassage V s).submatrix
      (Equiv.prodCongr (Equiv.refl Y) (tupWord F G M s)) (Equiv.prodCongr (tupWord F G M s) (Equiv.refl Y))
  | 0, s => by
    ext ⟨y, u⟩ ⟨u', y'⟩
    show W.cable [] (y, u) (u', y') = _
    rw [FrobCodeFamily.Carrier.cable_nil]
    simp [unitCarrierPassage, CodeFamily.framePassage, cablePass, cableBlocks, Matrix.submatrix_apply]
    rfl
  | N + 1, s => by
    ext ⟨y, ⟨x, u⟩⟩ ⟨⟨x', u'⟩, y'⟩
    show W.cable (Sum.inl (s 0) :: oldWord τ fun i => s i.succ) (y, x, u) ((x', u'), y') = _
    rw [FrobCodeFamily.Carrier.cable_cons, cable_oldWord V W hW (fun i => s i.succ), hW]
    simp only [submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
    simp only [CodeFamily.framePassage]
    rw [cablePass_succ]
    rfl

end CopyFrame

end SymPlGH.Evaluation.Odd.Codes
