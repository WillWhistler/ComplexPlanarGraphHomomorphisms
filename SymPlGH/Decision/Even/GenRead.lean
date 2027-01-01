module

public import SymPlGH.Decision.Even.WordNum
public import SymPlGH.Decision.Even.WordRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# Readings of maps between words of the replay letters

Section 42 (an old word uses only entire letters; Lemma 43.2 with scalar
coefficients and no symmetric letters) with Section 43. The letters of the replay drawings are
general letters of a flat reading (`ℓ`); a word of letters is read as the right-nested word `balWord`
(`bal [] = 1`, `bal (a :: w) = a ⊗ bal w`). With the reference `ℂ` (identity flat projections) and
left unitors read as identities (`LetterReading`), the flat reading of a map between such words, at
the row-major numbers of two assignments (`wordNum`), is a calculus on assignments: composition sums
over the assignments of the middle word (`read_comp_num`), identities are Kronecker deltas
(`read_id_num`), adjoints conjugate-transpose (`read_adjoint_num`), and the tensor product of two
maps, reassociated (`tensorW`), multiplies at concatenated assignments (`read_tensorW_num`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.NativeOwner Finset

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} (r : FlatCat d)

/-- The right-nested general word of a word of letters. -/
def balWord (ℓ : Letter → Λ ⊕ κ) : Word → Spaces.Word (Λ ⊕ κ)
  | [] => .empty
  | a :: w => .tensor (.letter (ℓ a)) (balWord ℓ w)

variable (R D) in
/-- The object of a word of letters. -/
abbrev wobj (ℓ : Letter → Λ ⊕ κ) (w : Word) : C := Spaces.Words.real (Spaces.Words.gl R D) (balWord ℓ w)

variable (R D) in
/-- **Readings of the replay letters**: letter sizes are the dimensions of the letters, the unit
has size one, the flat projections are identities and left unitors read as identities. -/
structure LetterReading (ℓ : Letter → Λ ⊕ κ) (dim : ℕ → ℕ) : Prop where
  osz_letter : ∀ a, r.osz (Spaces.Words.gl R D (ℓ a)) = dim a.1
  osz_unit : r.osz (𝟙_ C) = 1
  fP : ∀ l, r.fP l = fid (szL r.dim l)
  lunit : ∀ X : C, r.read (λ_ X).hom = fid (r.osz X)

variable {r} {ℓ : Letter → Λ ⊕ κ} {dim : ℕ → ℕ}

/-- The size of a tensor of objects is the product of the sizes. -/
theorem osz_tensor' (X Y : C) : r.osz (X ⊗ Y) = r.osz X * r.osz Y := osz_tensor r X Y

/-- The size of the object of a word is its word size. -/
theorem LetterReading.osz_wobj (h : LetterReading R D r ℓ dim) (w : Word) :
    r.osz (wobj R D ℓ w) = wordSize dim w := by
  induction w with
  | nil => exact h.osz_unit
  | cons a w ih =>
    show r.osz (Spaces.Words.gl R D (ℓ a) ⊗ wobj R D ℓ w) = _
    rw [osz_tensor', ih, h.osz_letter, wordSize_cons]

/-- Inside the box, the reading of a composite has the entries of the product of the readings. -/
theorem read_comp_apply {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) {i j : ℕ} (hi : i < r.osz Z)
    (hj : j < r.osz X) :
    r.read (f ≫ g) i j = ∑ k ∈ range (r.osz Y), r.read g i k * r.read f k j := by
  rw [r.read_comp]
  simp only [mL, fmul, hi, hj, and_self, ite_true]

/-- Under a letter reading, the reading of a tensor of maps is the Kronecker product of the
    readings. -/
theorem LetterReading.read_tensor (h : LetterReading R D r ℓ dim) {X Y X' Y' : C} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    r.read (f ⊗ₘ g) = fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g) := by
  first | rw [r.read_tensor, h.fP, mL, kL] | (rw [r.read_tensor, h.fP]; dsimp only; rw [mL, kL])
  have hb := boxed_fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)
  rw [← szL_append, ← szL_append] at hb
  rw [fmul_fid_left hb]

/-- An entry of the reading of a tensor product is the product of the entries of the readings. -/
theorem read_tensor_apply (h : LetterReading R D r ℓ dim) {X Y X' Y' : C} (f : X ⟶ Y)
    (g : X' ⟶ Y') {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < r.osz Y) (hi₂ : i₂ < r.osz Y') (hj₁ : j₁ < r.osz X)
    (hj₂ : j₂ < r.osz X') :
    r.read (f ⊗ₘ g) (i₁ * r.osz Y' + i₂) (j₁ * r.osz X' + j₂) = r.read f i₁ j₁ * r.read g i₂ j₂ := by
  rw [h.read_tensor]
  have b1 : i₁ * r.osz Y' + i₂ < r.osz Y * r.osz Y' := by nlinarith
  have b2 : j₁ * r.osz X' + j₂ < r.osz X * r.osz X' := by nlinarith
  simp only [fkron, b1, b2, and_self, ite_true]
  rw [Nat.add_comm (i₁ * _), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi₂, zero_add,
    Nat.add_comm (j₁ * _), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj₂, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]

/-- Under a letter reading, the reading of an identity is the flat identity. -/
theorem LetterReading.read_id (h : LetterReading R D r ℓ dim) (X : C) : r.read (𝟙 X) = fid (r.osz X) := by
  rw [r.read_id, h.fP]

/-- Inside the box, the reading of an adjoint has the conjugate transposed entries. -/
theorem read_adjoint_apply {X Y : C} (f : X ⟶ Y) {i j : ℕ} (hi : i < r.osz X) (hj : j < r.osz Y) :
    r.read (d.adjoint f) i j = star (r.read f j i) := by
  rw [r.read_adjoint]
  simp only [aL, fadj, hi, hj, and_self, ite_true]

variable (R D ℓ) in
/-- **The reassociation of a tensor product of two words** into the word of the concatenation:
left unitor on the empty word, associator then the reassociation of the rest. -/
def joinW : (u v : Word) →
    (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ u) (balWord ℓ v)) ⟶ wobj R D ℓ (u ++ v))
  | [], v => (λ_ (wobj R D ℓ v)).hom
  | a :: u, v => (α_ _ _ _).hom ≫ (𝟙 (Spaces.Words.gl R D (ℓ a)) ⊗ₘ joinW u v)

/-- The join of two balanced words is generated. -/
theorem joinW_generated {G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
    Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y)}
    (u v : Word) :
    Spaces.Words.Generated d G (X := .tensor (balWord ℓ u) (balWord ℓ v)) (Y := balWord ℓ (u ++ v))
      (joinW R D ℓ u v) := by
  induction u with
  | nil => exact Spaces.Words.Generated.leftUnitor (balWord ℓ v)
  | cons a u ih =>
    exact Spaces.Words.Generated.comp (Spaces.Words.Generated.assoc (.letter (ℓ a)) (balWord ℓ u) (balWord ℓ v))
      (Spaces.Words.Generated.tensor (Spaces.Words.Generated.id (.letter (ℓ a))) ih)

/-- Under a letter reading, the associator reads as the flat identity. -/
theorem LetterReading.read_assoc (h : LetterReading R D r ℓ dim) (X Y Z : C) :
    r.read (α_ X Y Z).hom = fid (r.osz ((X ⊗ Y) ⊗ Z)) := by
  rw [r.read_assoc, h.fP]
  congr 1
  simp only [FlatCat.osz, r.ol_tensor, List.append_assoc]

/-- The join of two balanced words reads as the identity. -/
theorem LetterReading.read_joinW (h : LetterReading R D r ℓ dim) (u v : Word) :
    r.read (joinW R D ℓ u v) = fid (wordSize dim u * wordSize dim v) := by
  induction u with
  | nil =>
    show r.read (λ_ (wobj R D ℓ v)).hom = _
    rw [h.lunit, h.osz_wobj, wordSize_nil, one_mul]
  | cons a u ih =>
    show r.read ((α_ _ _ _).hom ≫ (𝟙 (Spaces.Words.gl R D (ℓ a)) ⊗ₘ joinW R D ℓ u v)) = _
    have sa : r.osz (Spaces.Words.gl R D (ℓ a)) = dim a.1 := h.osz_letter a
    have su := h.osz_wobj u
    have sv := h.osz_wobj v
    have suv := h.osz_wobj (u ++ v)
    rw [wordSize_append] at suv
    rw [r.read_comp, mL, h.read_assoc, h.read_tensor, h.read_id, ih]
    have hk : fkron (r.osz (Spaces.Words.gl R D (ℓ a))) (r.osz (Spaces.Words.gl R D (ℓ a)))
        (r.osz (wobj R D ℓ (u ++ v)))
        (r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ u) (balWord ℓ v))))
        (fid (r.osz (Spaces.Words.gl R D (ℓ a)))) (fid (wordSize dim u * wordSize dim v)) =
        fid (dim a.1 * (wordSize dim u * wordSize dim v)) := by
      rw [sa]
      refine fkron_fid' rfl rfl suv ?_
      show r.osz (wobj R D ℓ u ⊗ wobj R D ℓ v) = _
      rw [osz_tensor', su, sv]
    have ho : szL r.dim (r.ol (Spaces.Words.gl R D (ℓ a) ⊗ (wobj R D ℓ u ⊗ wobj R D ℓ v))) =
        dim a.1 * (wordSize dim u * wordSize dim v) := by
      show r.osz _ = _
      rw [osz_tensor', osz_tensor', sa, su, sv]
    have hs : szL r.dim (r.ol ((Spaces.Words.gl R D (ℓ a) ⊗ wobj R D ℓ u) ⊗ wobj R D ℓ v)) =
        dim a.1 * (wordSize dim u * wordSize dim v) := by
      show r.osz _ = _
      rw [osz_tensor', osz_tensor', sa, su, sv, Nat.mul_assoc]
    have ht : szL r.dim (r.ol (wobj R D ℓ ((a :: u) ++ v))) = dim a.1 * (wordSize dim u * wordSize dim v) := by
      show r.osz _ = _
      rw [h.osz_wobj, wordSize_append, wordSize_cons, Nat.mul_assoc]
    change fmul (szL r.dim (r.ol (wobj R D ℓ ((a :: u) ++ v))))
      (szL r.dim (r.ol (Spaces.Words.gl R D (ℓ a) ⊗ (wobj R D ℓ u ⊗ wobj R D ℓ v))))
      (szL r.dim (r.ol ((Spaces.Words.gl R D (ℓ a) ⊗ wobj R D ℓ u) ⊗ wobj R D ℓ v))) _ _ = _
    have hs' : r.osz ((Spaces.Words.gl R D (ℓ a) ⊗ Spaces.Words.real (Spaces.Words.gl R D) (balWord ℓ u)) ⊗
        Spaces.Words.real (Spaces.Words.gl R D) (balWord ℓ v)) = dim a.1 * (wordSize dim u * wordSize dim v) := by
      rw [osz_tensor', osz_tensor', sa, su, sv, Nat.mul_assoc]
    rw [hk, ho, ht, hs, hs', fmul_fid_left (boxed_fid _), wordSize_cons, Nat.mul_assoc]

/-- Summing `F k` against column `j` of the identity gives `F j`. -/
theorem sum_mul_fid (n N j : ℕ) (hj : j < n) (hjN : j < N) (F : ℕ → ℂ) :
    ∑ k ∈ range n, F k * fid N k j = F j := by
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [fid, hk]) (fun h' => absurd (mem_range.mpr hj) h')]
  simp [fid, hjN]

/-- Summing row `i` of the identity against `F k` gives `F i`. -/
theorem sum_fid_mul (n N i : ℕ) (hi : i < n) (hiN : i < N) (F : ℕ → ℂ) :
    ∑ k ∈ range n, fid N i k * F k = F i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [fid, Ne.symm hk]) (fun h' => absurd (mem_range.mpr hi) h')]
  simp [fid, hiN]

variable (r dim) in
/-- The reading of a map between two words at two assignments. -/
def rv {X Y : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) (y x : List ℕ) : ℂ :=
  r.read f (wordNum dim Y y) (wordNum dim X x)

/-- Under a letter reading, the number of a valid assignment is below the size of the realized
    word. -/
theorem LetterReading.num_lt (h : LetterReading R D r ℓ dim) {w : Word} {l : List ℕ} (hl : Valid dim w l) :
    wordNum dim w l < r.osz (wobj R D ℓ w) := by
  rw [h.osz_wobj]; exact wordNum_lt hl

/-- **Composition sums over the assignments of the middle word.** -/
theorem LetterReading.rv_comp (h : LetterReading R D r ℓ dim) {X Y Z : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y)
    (g : wobj R D ℓ Y ⟶ wobj R D ℓ Z) {z x : List ℕ} (hz : Valid dim Z z) (hx : Valid dim X x) :
    rv r dim (f ≫ g) z x = sumOver dim Y fun m => rv r dim g z m * rv r dim f m x := by
  unfold rv
  rw [read_comp_apply f g (h.num_lt hz) (h.num_lt hx), h.osz_wobj, sum_range_wordNum]

/-- Under a letter reading, the identity has entry `1` at equal valid assignments and `0`
    otherwise. -/
theorem LetterReading.rv_id (h : LetterReading R D r ℓ dim) {w : Word} {y x : List ℕ} (hy : Valid dim w y)
    (hx : Valid dim w x) : rv r dim (𝟙 (wobj R D ℓ w)) y x = if y = x then 1 else 0 := by
  unfold rv
  rw [h.read_id]
  by_cases e : y = x
  · subst e; simp [fid, h.num_lt hy]
  · have : wordNum dim w y ≠ wordNum dim w x := fun h' => e (wordNum_inj hy hx h')
    simp [fid, this, e]

/-- Under a letter reading, the entries of an adjoint are the conjugate transposed entries. -/
theorem LetterReading.rv_adjoint (h : LetterReading R D r ℓ dim) {X Y : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y)
    {y x : List ℕ} (hy : Valid dim Y y) (hx : Valid dim X x) :
    rv r dim (d.adjoint f) x y = star (rv r dim f y x) := by
  unfold rv
  rw [read_adjoint_apply f (h.num_lt hx) (h.num_lt hy)]

variable (R D ℓ) in
/-- **The tensor product of two maps between words**, as a map between the concatenated words. -/
def tensorW {X Y X' Y' : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) (g : wobj R D ℓ X' ⟶ wobj R D ℓ Y') :
    wobj R D ℓ (X ++ X') ⟶ wobj R D ℓ (Y ++ Y') :=
  d.adjoint (joinW R D ℓ X X') ≫ (f ⊗ₘ g) ≫ joinW R D ℓ Y Y'

/-- The tensor of generated maps between general words is generated. -/
theorem tensorW_generated {G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
    Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y)}
    {X Y X' Y' : Word} {f : wobj R D ℓ X ⟶ wobj R D ℓ Y} {g : wobj R D ℓ X' ⟶ wobj R D ℓ Y'}
    (hf : Spaces.Words.Generated d G f) (hg : Spaces.Words.Generated d G g) :
    Spaces.Words.Generated d G (tensorW (d := d) R D ℓ f g) :=
  Spaces.Words.Generated.comp (Spaces.Words.Generated.adjoint (joinW_generated X X'))
    (Spaces.Words.Generated.comp (Spaces.Words.Generated.tensor hf hg) (joinW_generated Y Y'))

/-- **Tensor products multiply at concatenated assignments.** -/
theorem LetterReading.rv_tensorW (h : LetterReading R D r ℓ dim) {X Y X' Y' : Word}
    (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) (g : wobj R D ℓ X' ⟶ wobj R D ℓ Y') {y₁ y₂ x₁ x₂ : List ℕ}
    (hy₁ : Valid dim Y y₁) (hy₂ : Valid dim Y' y₂) (hx₁ : Valid dim X x₁) (hx₂ : Valid dim X' x₂) :
    rv r dim (tensorW (d := d) R D ℓ f g) (y₁ ++ y₂) (x₁ ++ x₂) = rv r dim f y₁ x₁ * rv r dim g y₂ x₂ := by
  have vy : Valid dim (Y ++ Y') (y₁ ++ y₂) := List.rel_append hy₁ hy₂
  have vx : Valid dim (X ++ X') (x₁ ++ x₂) := List.rel_append hx₁ hx₂
  have bi := h.num_lt vy
  have bj := h.num_lt vx
  have sY := h.osz_wobj Y
  have sY' := h.osz_wobj Y'
  have sX := h.osz_wobj X
  have sX' := h.osz_wobj X'
  have sYY : r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ Y) (balWord ℓ Y'))) =
      wordSize dim Y * wordSize dim Y' := by
    show r.osz (wobj R D ℓ Y ⊗ wobj R D ℓ Y') = _; rw [osz_tensor', sY, sY']
  have sXX : r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ X) (balWord ℓ X'))) =
      wordSize dim X * wordSize dim X' := by
    show r.osz (wobj R D ℓ X ⊗ wobj R D ℓ X') = _; rw [osz_tensor', sX, sX']
  have bj' : wordNum dim (X ++ X') (x₁ ++ x₂) < wordSize dim X * wordSize dim X' := by
    rw [← wordSize_append]; exact wordNum_lt vx
  have bi' : wordNum dim (Y ++ Y') (y₁ ++ y₂) < wordSize dim Y * wordSize dim Y' := by
    rw [← wordSize_append]; exact wordNum_lt vy
  unfold rv tensorW
  rw [read_comp_apply _ _ bi bj]
  have e1 : ∀ k ∈ range (r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ X) (balWord ℓ X')))),
      r.read ((f ⊗ₘ g) ≫ joinW R D ℓ Y Y') (wordNum dim (Y ++ Y') (y₁ ++ y₂)) k *
        r.read (d.adjoint (joinW R D ℓ X X')) k (wordNum dim (X ++ X') (x₁ ++ x₂)) =
      r.read ((f ⊗ₘ g) ≫ joinW R D ℓ Y Y') (wordNum dim (Y ++ Y') (y₁ ++ y₂)) k *
        fid (wordSize dim X * wordSize dim X') k (wordNum dim (X ++ X') (x₁ ++ x₂)) := by
    intro k hk
    rw [read_adjoint_apply _ (mem_range.mp hk) bj, h.read_joinW]
    congr 1
    by_cases e : k = wordNum dim (X ++ X') (x₁ ++ x₂)
    · subst e; simp [fid, bj']
    · simp [fid, e, Ne.symm e]
  rw [Finset.sum_congr rfl e1, sum_mul_fid _ _ _ (by rw [sXX]; exact bj') bj',
    read_comp_apply _ _ bi (by rw [sXX]; exact bj'), h.read_joinW,
    sum_fid_mul _ _ _ (by rw [sYY]; exact bi') bi', wordNum_append hy₁, wordNum_append hx₁,
    ← sY', ← sX', read_tensor_apply h f g (h.num_lt hy₁) (h.num_lt hy₂) (h.num_lt hx₁) (h.num_lt hx₂)]

end SymPlGH.Decision.Even
