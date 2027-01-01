module

public import SymPlGH.Evaluation.Ordinary.Palette.WordPalette
public import SymPlGH.Evaluation.Ordinary.Record.PresentedTables
public import SymPlGH.Evaluation.Ordinary.Record.RolesForms
public import SymPlGH.Evaluation.Ordinary.Record.RolesEven
public import SymPlGH.Evaluation.Ordinary.Record.RolesLines

/-!
# The presented roles are the expansions of the palette generators

Theorem 17.23 (realized words: for a role `h : S → T` use the matrix `i_T h i_S^*` between the whole
words, supported on `p_S, p_T`) and Lemma 17.7. The record
tables read the compiled letters on their words of the code alphabet with the class vectors `physVec`
(`presSv`, `presLv`). Letter by letter, the coordinates of a list of compiled letters, enumerated by
`compiledLetterIdx`, are the coordinates of the realized word of the palette word (`wordTransport`),
and there the class vectors of the tables are the columns of the charts of the palette
(`presSv_transport`, `presLv_transport`). In these coordinates the presented matrix of a role of
correct parity is a multiple of the expansion of its generator of the palette (`presEntry_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Record
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter compiledLetterIdx
  presDim presEntryMat physWordOf physVec)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

/-- The class vectors of a compiled letter on its word of the code alphabet (`physVec`). -/
abbrev pVec (a : CompiledLetter L.period) :=
  physVec L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (N := L.period) a

/-- The dimension of a compiled letter on its word of the code alphabet. -/
abbrev presDimC (c : CompiledLetter L.period) : ℕ := wordDim P (some c)

/-- The class vectors of the tables on the coordinates of the letters. -/
def presSv (c : CompiledLetter L.period) (C : Fin L.order) (i : Fin (presDimC P c)) : ℂ :=
  pVec P c C ((Fintype.equivFin _).symm i)

/-- The line vectors of the tables on the coordinates of the letters. -/
def presLv (c : CompiledLetter L.period) (i : Fin (presDimC P c)) : ℂ :=
  pVec P c ⟨0, L.order_pos⟩ ((Fintype.equivFin _).symm i)

/-- The coordinates of a compiled letter on its word, read on the realized word of a letter equal to it. -/
def letterTransport (b a : CompiledLetter L.period) (h : b = a) :
    Fin (presDimC P b) ≃ Index (fun _ : Unit => L.order) (letterWordL P (some a)) :=
  ((Fintype.equivFin _).symm.trans (physLetterEquiv P (some b))).trans
    (Equiv.cast (congrArg (fun c => Index (fun _ : Unit => L.order) (letterWordL P (some c))) h))

/-- **The coordinates of a list of letters of the tables are those of the realized palette word.** -/
def wordTransport {W : Type} (words : W → List (LineLetter L.period)) :
    ∀ l : List (CompiledLetter L.period),
      WordIdx (presDim L.period (presDimC P)) (l.map (compiledLetterIdx L.period)) ≃
        Index (fun _ : Unit => L.order) (rL P words (roleWord l))
  | [] => Equiv.refl Unit
  | a :: l => Equiv.prodCongr (letterTransport P _ a ((compiledLetterIdx L.period).symm_apply_apply a))
      (wordTransport words l)

/-- **The class vectors of the tables are the class vectors of the realized letter.** -/
theorem presSv_transport (b a : CompiledLetter L.period) (h : b = a) (C : Fin L.order)
    (y : Index (fun _ : Unit => L.order) (letterWordL P (some a))) :
    presSv P b C ((letterTransport P b a h).symm y) =
      pVec P a C ((physLetterEquiv P (some a)).symm y) := by
  subst h
  exact congrArg (pVec P b C)
    (Equiv.symm_apply_apply (Fintype.equivFin _) ((physLetterEquiv P (some b)).symm y))

/-- **The line vectors of the tables are the states of the realized lines.** -/
theorem presLv_transport (b a : CompiledLetter L.period) (h : b = a)
    (y : Index (fun _ : Unit => L.order) (letterWordL P (some a))) :
    presLv P b ((letterTransport P b a h).symm y) =
      pVec P a ⟨0, L.order_pos⟩ ((physLetterEquiv P (some a)).symm y) := by
  subst h
  exact congrArg (pVec P b ⟨0, L.order_pos⟩)
    (Equiv.symm_apply_apply (Fintype.equivFin _) ((physLetterEquiv P (some b)).symm y))

/-- The expansion of a read map `line ⊗ A → Y` with the class field, entrywise. -/
theorem expand_field_entry {n : ℕ} {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix β (Fin n) ℂ) (w : Fin n → ℂ) (T : Matrix γ Unit ℂ) (p : β) (u : Unit) (x₁ : γ) (b : Fin n)
    (u' : Unit) (va : Fin n → ℂ) (hva : ∀ C, va C = A p C) (vt : ℂ) (hvt : vt = T x₁ ())
    (ve : Fin n → ℂ) (hve : ∀ C, ve C = (1 : Matrix (Fin n) (Fin n) ℂ) b C) :
    ∑ C, w C * (va C * 1) * star (vt * (ve C * 1)) =
      ((((1 : Matrix β β ℂ) * A) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (classField w).submatrix (Equiv.prodUnique (Fin n) Unit) (lineIdx (α := Fin n)) *
        ((T * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)))ᴴ) (p, u) (x₁, b, u') := by
  rw [field_reindex]
  simp only [hva, hvt, hve, Matrix.one_apply, mul_one, mul_ite, mul_zero, star_mul', apply_ite star, star_one,
    star_zero]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, classField, Finset.sum_ite_eq,
    Finset.sum_ite_eq', mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.sum_eq_single p (fun y _ hy => by simp [hy]) (by simp)]
  rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp


section Entries

variable {n : ℕ} {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

local notation "𝟙n" => ((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ))
local notation "𝟙u" => (1 : Matrix Unit Unit ℂ)
local notation "ones" => (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)

/-- Entrywise evaluation of the expanded even field role. -/
theorem expand_evenField_entry (w : Fin n → ℂ) (T : Matrix γ Unit ℂ) (a : Fin n) (u : Unit) (x₁ : γ) (b : Fin n)
    (u' : Unit) (va : Fin n → ℂ) (hva : ∀ C, va C = (1 : Matrix (Fin n) (Fin n) ℂ) a C) (vt : ℂ)
    (hvt : vt = T x₁ ()) (vb : Fin n → ℂ) (hvb : ∀ C, vb C = (1 : Matrix (Fin n) (Fin n) ℂ) b C) :
    ∑ C, w C * (va C * 1) * star (vt * (vb C * 1)) =
      ((𝟙n ⊗ₖ 𝟙u) * (diagW w).submatrix (Equiv.prodUnique (Fin n) Unit) (fun p : Fin 1 × (Fin n × Unit) => p.2.1) *
        ((T * ones) ⊗ₖ (𝟙n ⊗ₖ 𝟙u))ᴴ) (a, u) (x₁, b, u') := by
  simp only [hva, hvt, hvb]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, diagW, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

/-- Entrywise evaluation of the expanded odd leaf role. -/
theorem expand_leaf_entry (w : Fin n → ℂ) (A : Matrix β (Fin n) ℂ) (T : Matrix γ Unit ℂ) (u : Unit) (x₁ : γ) (p : β)
    (u' : Unit) (vt : ℂ) (hvt : vt = T x₁ ()) (va : Fin n → ℂ) (hva : ∀ C, va C = A p C) :
    ∑ C, w C * star (vt * (va C * 1)) =
      (𝟙u * (classLeaf w).submatrix id (lineIdx (α := Fin n)) *
        ((T * ones) ⊗ₖ (((1 : Matrix β β ℂ) * A) ⊗ₖ 𝟙u))ᴴ) u (x₁, p, u') := by
  rw [leaf_reindex]
  simp only [hva, hvt]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, classLeaf, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul, mul_comm, mul_left_comm, mul_assoc]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_eq_single p (fun y _ hy => by simp [hy]) (by simp)]
  simp only [ite_true, one_mul]
  ring

/-- Entrywise evaluation of the expanded exchange role: the entry factors through the host column
    `A p` and the two state entries. -/
theorem expand_exch_entry (A : Matrix β (Fin n) ℂ) (T : Matrix γ Unit ℂ) (p : β) (z₂ : γ) (u : Unit) (x₁ : γ) (q : β)
    (u' : Unit) (va : Fin n → ℂ) (hva : ∀ C, va C = A p C) (vz : ℂ) (hvz : vz = T z₂ ()) (vx : ℂ)
    (hvx : vx = T x₁ ()) (vq : Fin n → ℂ) (hvq : ∀ C, vq C = A q C) :
    ∑ C, va C * (vz * 1) * star (vx * (vq C * 1)) =
      ((((1 : Matrix β β ℂ) * A) ⊗ₖ ((T * ones) ⊗ₖ 𝟙u)) *
        (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (fun p : Fin n × (Fin 1 × Unit) => p.1)
          (fun p : Fin 1 × (Fin n × Unit) => p.2.1) *
        ((T * ones) ⊗ₖ (((1 : Matrix β β ℂ) * A) ⊗ₖ 𝟙u))ᴴ) (p, z₂, u) (x₁, q, u') := by
  simp only [hva, hvz, hvx, hvq]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Entrywise evaluation of the expanded split role. -/
theorem expand_split_entry (A : Matrix β (Fin n) ℂ) (p : β) (a : Fin n) (u : Unit) (q : β) (u' : Unit)
    (va : Fin n → ℂ) (hva : ∀ C, va C = A p C) (vb : Fin n → ℂ) (hvb : ∀ C, vb C = (1 : Matrix (Fin n) (Fin n) ℂ) a C)
    (vq : Fin n → ℂ) (hvq : ∀ C, vq C = A q C) :
    ∑ C, va C * (vb C * 1) * star (vq C * 1) =
      ((((1 : Matrix β β ℂ) * A) ⊗ₖ (𝟙n ⊗ₖ 𝟙u)) *
        (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
        (((1 : Matrix β β ℂ) * A) ⊗ₖ 𝟙u)ᴴ) (p, a, u) (q, u') := by
  simp only [hva, hvb, hvq]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, classCopy,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp
  ring

/-- Entrywise evaluation of the expanded cup role. -/
theorem expand_cup_entry (A A' : Matrix β (Fin n) ℂ) (p p' : β) (u : Unit) (a : Fin n) (u' : Unit)
    (va : Fin n → ℂ) (hva : ∀ C, va C = A p C) (va' : Fin n → ℂ) (hva' : ∀ C, va' C = A' p' C)
    (vb : Fin n → ℂ) (hvb : ∀ C, vb C = (1 : Matrix (Fin n) (Fin n) ℂ) a C) :
    ∑ C, va C * (va' C * 1) * star (vb C * 1) =
      ((((1 : Matrix β β ℂ) * A) ⊗ₖ (((1 : Matrix β β ℂ) * A') ⊗ₖ 𝟙u)) *
        (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
        (𝟙n ⊗ₖ 𝟙u)ᴴ) (p, p', u) (a, u') := by
  simp only [hva, hva', hvb]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, classCopy,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- Entrywise evaluation of the expanded edge role. -/
theorem expand_edge_entry (A : Matrix β (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (U : Fin n → Fin n → ℂ) (s : ℂ)
    (hU : ∀ D C, U D C = s * R D C) (p : β) (u : Unit) (q : β) (u' : Unit)
    (va : Fin n → ℂ) (hva : ∀ C, va C = A p C) (vq : Fin n → ℂ) (hvq : ∀ C, vq C = A q C) :
    ∑ C, (∑ D, U D C * (va D * 1)) * star (vq C * 1) =
      s * ((((1 : Matrix β β ℂ) * A) ⊗ₖ 𝟙u) * R.submatrix (Equiv.prodUnique (Fin n) Unit) (Equiv.prodUnique (Fin n) Unit) *
        (((1 : Matrix β β ℂ) * A) ⊗ₖ 𝟙u)ᴴ) (p, u) (q, u') := by
  simp only [hva, hvq, hU]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Entrywise evaluation of the expanded cap role. -/
theorem expand_cap_entry (A A' : Matrix β (Fin n) ℂ) (u : Unit) (x₁ x₂ : β) (u' : Unit)
    (va : Fin n → ℂ) (hva : ∀ C, va C = A x₁ C) (va' : Fin n → ℂ) (hva' : ∀ C, va' C = A' x₂ C) :
    ∑ p : Fin n × Fin n, (if p.1 = p.2 then (1 : ℂ) else 0) * star (va p.1 * (va' p.2 * 1)) =
      (𝟙u * (classCap (n := n)).submatrix id (pu (Fin n) (Fin n)) *
        (((1 : Matrix β β ℂ) * A) ⊗ₖ (((1 : Matrix β β ℂ) * A') ⊗ₖ 𝟙u))ᴴ) u (x₁, x₂, u') := by
  simp only [hva, hva']
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, classCap,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

/-- Entrywise evaluation of the expanded root role. -/
theorem expand_root_entry (a : Fin n) (u u' : Unit) (va : Fin n → ℂ) (hva : ∀ C, va C = (1 : Matrix (Fin n) (Fin n) ℂ) a C) :
    ∑ C, va C = ((𝟙n ⊗ₖ 𝟙u) * (unitMatrix (n := n)).submatrix (Equiv.prodUnique (Fin n) Unit) id * 𝟙uᴴ) (a, u) u' := by
  simp only [hva]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, unitMatrix]

/-- Entrywise evaluation of the expanded counit role. -/
theorem expand_counit_entry (a : Fin n) (u u' : Unit) (va : Fin n → ℂ) (hva : ∀ C, va C = (1 : Matrix (Fin n) (Fin n) ℂ) a C) :
    ∑ C, star (va C) =
      (𝟙u * (unitMatrix (n := n))ᴴ.submatrix id (Equiv.prodUnique (Fin n) Unit) * (𝟙n ⊗ₖ 𝟙u)ᴴ) u (a, u') := by
  simp only [hva]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, unitMatrix]

/-- Entrywise evaluation of the expanded copy role. -/
theorem expand_copy_entry (a b c : Fin n) (u u' : Unit) (va vb vc : Fin n → ℂ)
    (hva : ∀ C, va C = (1 : Matrix (Fin n) (Fin n) ℂ) a C) (hvb : ∀ C, vb C = (1 : Matrix (Fin n) (Fin n) ℂ) b C)
    (hvc : ∀ C, vc C = (1 : Matrix (Fin n) (Fin n) ℂ) c C) :
    ∑ C, va C * vb C * star (vc C) =
      ((𝟙n ⊗ₖ (𝟙n ⊗ₖ 𝟙u)) * (copyMatrix (Fin n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
        (𝟙n ⊗ₖ 𝟙u)ᴴ) (a, b, u) (c, u') := by
  simp only [hva, hvb, hvc]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, copyMatrix,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]
  by_cases h1 : b = c <;> by_cases h2 : a = c <;> simp [h1, h2]

/-- Compressing the all-ones matrix by tensors of all-ones columns. -/
theorem ones_compress :
    (ones ⊗ₖ (ones ⊗ₖ 𝟙u))ᴴ * (Matrix.of fun _ _ => 1 : Matrix (Unit × (Unit × Unit)) (Unit × (Unit × Unit)) ℂ) *
        (ones ⊗ₖ (ones ⊗ₖ 𝟙u)) = Matrix.of fun _ _ => 1 := by
  ext ⟨i, j, u⟩ ⟨i', j', u'⟩
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

/-- Entrywise evaluation of the expanded swap role. -/
theorem expand_swap_entry {γ' : Type} [Fintype γ'] [DecidableEq γ'] (T : Matrix γ Unit ℂ) (T' : Matrix γ' Unit ℂ)
    (z₁ : γ') (z₂ : γ) (u : Unit) (x₁ : γ) (x₂ : γ') (u' : Unit) (a b c d : ℂ) (ha : a = T' z₁ ()) (hb : b = T z₂ ())
    (hc : c = T x₁ ()) (hd : d = T' x₂ ()) :
    a * (b * 1) * star (c * (d * 1)) =
      (((T' * ones) ⊗ₖ ((T * ones) ⊗ₖ 𝟙u)) * (Matrix.of fun _ _ => 1 : Matrix (Fin 1 × (Fin 1 × Unit)) (Fin 1 × (Fin 1 × Unit)) ℂ) *
        ((T * ones) ⊗ₖ ((T' * ones) ⊗ₖ 𝟙u))ᴴ) (z₁, z₂, u) (x₁, x₂, u') := by
  subst ha hb hc hd
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

/-- The entries of `A * B * (1 ⊗ₖ 1)ᴴ` at `(y, (x, u'))` are `∑ y', A y y' * B y' (x, u')`. -/
theorem block_tail {α β : Type} [Fintype β] (A : Matrix α β ℂ) (B : Matrix β (Fin n × Unit) ℂ) (y : α) (x : Fin n)
    (u' : Unit) : (A * B * (𝟙n ⊗ₖ 𝟙u)ᴴ) y (x, u') = ∑ y', A y y' * B y' (x, u') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, u')]
  · simp [Matrix.kroneckerMap_apply, Matrix.mul_apply]
  · rintro ⟨b, v⟩ _ hb
    have hb' : b ≠ x := fun h => hb (Prod.ext h (Subsingleton.elim _ _))
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb']
  · simp

/-- The class sum of the block chart. -/
theorem block_classes (a : ℂ) (b x : Fin n) (v : Fin n → ℂ) (hv : ∀ C, v C = (1 : Matrix (Fin n) (Fin n) ℂ) x C) :
    ∑ C, a * (1 : Matrix (Fin n) (Fin n) ℂ) b C * star (v C) = a * (1 : Matrix (Fin n) (Fin n) ℂ) b x := by
  simp only [hv, Matrix.one_apply, mul_one]
  by_cases h : b = x
  · subst h; simp
  · simp [h]

/-- A sum of the identity against an indicator. -/
theorem one_sum_ite (a c : Fin n) :
    ∑ x, (1 : Matrix (Fin n) (Fin n) ℂ) a x * (if x = c then (1 : ℂ) else 0) = (1 : Matrix (Fin n) (Fin n) ℂ) a c := by
  simp [Matrix.one_apply]

/-- A column `T` times the all-ones row has entries `T y ()`. -/
theorem col_ones (T : Matrix γ Unit ℂ) (y : γ) (i : Fin 1) : (T * ones) y i = T y () := by
  simp [Matrix.mul_apply]

end Entries

variable {W : Type} [Fintype W] (words : W → List (LineLetter L.period)) (F₀ : PlanarCounting.Statement.ExactFieldPresentation)

/-- The presented matrix of a role in the coordinates of the tables, with the edge matrix and the
weights of the lift. -/
abbrev presCC :=
  TypedRecord.presCoords F₀ (presDimC P) words (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => by simp)
    (presSv P) (presLv P)

/-- The coordinates of the tables at a realized letter. -/
abbrev ltr (a : CompiledLetter L.period) :
    Index (fun _ : Unit => L.order) (letterWordL P (some a)) → Fin (presDimC P ((compiledLetterIdx L.period).symm
      (compiledLetterIdx L.period a))) :=
  ⇑(letterTransport P _ a ((compiledLetterIdx L.period).symm_apply_apply a)).symm

/-- The class vectors on the realized letter. -/
abbrev pv (a : CompiledLetter L.period) (C : Fin L.order) (y : Index (fun _ : Unit => L.order) (letterWordL P (some a))) :
    ℂ :=
  pVec P a C ((physLetterEquiv P (some a)).symm y)

/-- The transported chart of a sort letter. -/
theorem sort_t (a : CompiledLetter L.period) (C : Fin L.order) (y : Index (fun _ : Unit => L.order) (letterWordL P (some a))) :
    (presCC P words F₀).sort a C (ltr P a y) = pv P a C y :=
  presSv_transport P _ a _ C y

/-- The transported chart of a line letter. -/
theorem line_t' (ℓ : LineLetter L.period) (y : Index (fun _ : Unit => L.order) (letterWordL P (some (.line ℓ.1 ℓ.2)))) :
    (presCC P words F₀).line ℓ (ltr P (.line ℓ.1 ℓ.2) y) = pv P (.line ℓ.1 ℓ.2) ⟨0, L.order_pos⟩ y :=
  presLv_transport P _ _ _ y

/-- The presented matrix of a role in the coordinates of the tables. -/
abbrev presRoleMat (k : CompiledRole L.period W) :=
  presEntryMat F₀ (presDimC P) words (presSv P) (presLv P) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) k

/-- The presented odd field role, transported to the palette words, is the expansion of the odd
    field generator. -/
theorem presRole_oddField (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.oddField r o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.oddField r o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.oddField r o))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.oddField r o) hk) := by
  rw [one_smul]
  ext ⟨p, u⟩ ⟨x₁, b, u'⟩
  have h1 := TypedRecord.presentedRole_oddField_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) r o
    ((letterTransport P _ (.odd o) ((compiledLetterIdx L.period).symm_apply_apply _)).symm p)
    ((letterTransport P _ (.line r (!o)) ((compiledLetterIdx L.period).symm_apply_apply _)).symm x₁)
    ((letterTransport P _ .even ((compiledLetterIdx L.period).symm_apply_apply _)).symm b)
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [sort_t P words F₀ (.odd o) C p, sort_t P words F₀ .even C b, line_t' P words F₀ (r, !o) x₁]
  unfold expandGen
  rw [read_oddField]
  cases o
  · exact expand_field_entry (oddDualIso P.tri P.φ₀) (wt r) (palLineState P (r, true)) p u x₁ b u' _ (fun C => rfl) _ rfl _
      (fun C => rfl)
  · exact expand_field_entry (oddIso P.tri P.φ₀) (wt r) (palLineState P (r, false)) p u x₁ b u' _ (fun C => rfl) _ rfl _
      (fun C => rfl)


/-- The presented even field role, transported, is the expansion of the even field generator. -/
theorem presRole_evenField (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.evenField r)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.evenField r))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.evenField r))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.evenField r) hk) := by
  rw [one_smul]
  ext ⟨a, u⟩ ⟨x₁, b, u'⟩
  have h1 := TypedRecord.presentedRole_evenField_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) r
    (ltr P .even a) (ltr P (.line r false) x₁) (ltr P .even b)
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [sort_t P words F₀ .even C a, sort_t P words F₀ .even C b,
    line_t' P words F₀ (r, false) x₁]
  unfold expandGen
  rw [read_evenField]
  exact expand_evenField_entry (wt r) (palLineState P (r, false)) a u x₁ b u' _ (fun C => rfl) _ rfl _ (fun C => rfl)

/-- The presented odd leaf role, transported to the palette words, is the expansion of the odd leaf
    generator. -/
theorem presRole_oddLeaf (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.oddLeaf r o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.oddLeaf r o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.oddLeaf r o))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.oddLeaf r o) hk) := by
  rw [one_smul]
  ext u ⟨x₁, p, u'⟩
  have h1 := TypedRecord.presentedRole_oddLeaf_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) r o u
    (ltr P (.line r o) x₁) (ltr P (.odd o) p)
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [sort_t P words F₀ (.odd o) C p, line_t' P words F₀ (r, o) x₁]
  unfold expandGen
  rw [read_oddLeaf]
  cases o
  · exact expand_leaf_entry (wt r) (oddDualIso P.tri P.φ₀) (palLineState P (r, false)) u x₁ p u' _ rfl _ (fun C => rfl)
  · exact expand_leaf_entry (wt r) (oddIso P.tri P.φ₀) (palLineState P (r, true)) u x₁ p u' _ rfl _ (fun C => rfl)

/-- The presented exchange role, transported to the palette words, is the expansion of the exchange
    generator. -/
theorem presRole_exch (ℓ : LineLetter L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.exch ℓ o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.exch ℓ o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.exch ℓ o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.exch ℓ o))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.exch ℓ o) hk) := by
  rw [one_smul]
  ext ⟨p, z₂, u⟩ ⟨x₁, q, u'⟩
  have h1 := TypedRecord.presentedRole_exch_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) ℓ o
    (ltr P (.odd o) p) (ltr P (.line ℓ.1 ℓ.2) z₂) (ltr P (.line ℓ.1 ℓ.2) x₁) (ltr P (.odd o) q)
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [sort_t P words F₀ (.odd o) C p, sort_t P words F₀ (.odd o) C q,
    line_t' P words F₀ ℓ z₂, line_t' P words F₀ ℓ x₁]
  unfold expandGen
  rw [read_exch]
  cases o
  · exact expand_exch_entry (oddDualIso P.tri P.φ₀) (palLineState P ℓ) p z₂ u x₁ q u' _ (fun C => rfl) _ rfl _ rfl _
      (fun C => rfl)
  · exact expand_exch_entry (oddIso P.tri P.φ₀) (palLineState P ℓ) p z₂ u x₁ q u' _ (fun C => rfl) _ rfl _ rfl _
      (fun C => rfl)

/-- The presented split role, transported to the palette words, is the expansion of the split
    generator. -/
theorem presRole_split (o : Bool)
    (hk : RoleParity (CompiledRole.split o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.split o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.split o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.split o))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.split o) hk) := by
  rw [one_smul]
  ext ⟨p, a, u⟩ ⟨q, u'⟩
  have h1 := TypedRecord.presentedRole_split_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) o
    (ltr P (.odd o) p) (ltr P .even a) (ltr P (.odd o) q)
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [sort_t P words F₀ (.odd o) C p, sort_t P words F₀ .even C a,
    sort_t P words F₀ (.odd o) C q]
  unfold expandGen
  rw [read_split]
  cases o
  · exact expand_split_entry (oddDualIso P.tri P.φ₀) p a u q u' _ (fun C => rfl) _ (fun C => rfl) _ (fun C => rfl)
  · exact expand_split_entry (oddIso P.tri P.φ₀) p a u q u' _ (fun C => rfl) _ (fun C => rfl) _ (fun C => rfl)

/-- The presented cup role, transported to the palette words, is the expansion of the cup
    generator. -/
theorem presRole_cup (o : Bool)
    (hk : RoleParity (CompiledRole.cup o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.cup o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.cup o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.cup o))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.cup o) hk) := by
  rw [one_smul]
  ext ⟨p, p', u⟩ ⟨a, u'⟩
  have h1 := TypedRecord.presentedRole_cup_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) o
    (ltr P (.odd o) p) (ltr P (.odd (!o)) p') (ltr P .even a)
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [sort_t P words F₀ (.odd o) C p, sort_t P words F₀ (.odd (!o)) C p',
    sort_t P words F₀ .even C a]
  unfold expandGen
  rw [read_cup]
  cases o
  · exact expand_cup_entry (oddDualIso P.tri P.φ₀) (oddIso P.tri P.φ₀) p p' u a u' _ (fun C => rfl) _ (fun C => rfl) _
      (fun C => rfl)
  · exact expand_cup_entry (oddIso P.tri P.φ₀) (oddDualIso P.tri P.φ₀) p p' u a u' _ (fun C => rfl) _ (fun C => rfl) _
      (fun C => rfl)

/-- The presented edge role, transported to the palette words, is the expansion of the edge
    generator. -/
theorem presRole_edge (o : Bool)
    (hk : RoleParity (CompiledRole.edge o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.edge o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.edge o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.edge o))).symm =
      P.tri.scale • expandGen P words (PalGen.role (.edge o) hk) := by
  ext ⟨p, u⟩ ⟨q, u'⟩
  have h1 := TypedRecord.presentedRole_edge_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) o
    (ltr P (.odd o) p) (ltr P (.odd o) q)
  refine h1.trans ?_
  conv_lhs => enter [2, C, 2]; rw [sort_t P words F₀ (.odd o) C q]
  conv_lhs => enter [2, C, 1, 2, D]; rw [sort_t P words F₀ (.odd o) D p]
  unfold expandGen
  rw [read_edge]
  have hU : ∀ D C, L.scale * L.core D C = P.tri.scale * ((P.tri.scale)⁻¹ • P.tri.H) D C := fun D C => by
    first | rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ P.tri.scale_ne_zero, one_mul, P.scale, one_mul] | (rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ P.tri.scale_ne_zero, one_mul, P.scale]; dsimp only; rw [one_mul])
    rfl
  cases o
  · exact expand_edge_entry (oddDualIso P.tri P.φ₀) _ _ _ hU p u q u' _ (fun C => rfl) _ (fun C => rfl)
  · exact expand_edge_entry (oddIso P.tri P.φ₀) _ _ _ hU p u q u' _ (fun C => rfl) _ (fun C => rfl)

/-- The presented cap role, transported to the palette words, is the expansion of the cap
    generator. -/
theorem presRole_cap (o : Bool)
    (hk : RoleParity (CompiledRole.cap o : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.cap o)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.cap o))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.cap o))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.cap o) hk) := by
  rw [one_smul]
  ext u ⟨x₁, x₂, u'⟩
  have h1 := TypedRecord.presentedRole_cap_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) o u
    (ltr P (.odd o) x₁) (ltr P (.odd (!o)) x₂)
  refine h1.trans ?_
  conv_lhs => enter [2, c]; rw [sort_t P words F₀ (.odd o) c.1 x₁, sort_t P words F₀ (.odd (!o)) c.2 x₂]
  unfold expandGen
  rw [read_cap]
  cases o
  · exact expand_cap_entry (oddDualIso P.tri P.φ₀) (oddIso P.tri P.φ₀) u x₁ x₂ u' (fun C => pv P (.odd false) C x₁)
      (fun C => rfl) (fun C => pv P (.odd true) C x₂) (fun C => rfl)
  · exact expand_cap_entry (oddIso P.tri P.φ₀) (oddDualIso P.tri P.φ₀) u x₁ x₂ u' (fun C => pv P (.odd true) C x₁)
      (fun C => rfl) (fun C => pv P (.odd false) C x₂) (fun C => rfl)

/-- The presented root role, transported to the palette words, is the expansion of the root
    generator. -/
theorem presRole_root (hk : RoleParity (CompiledRole.root : CompiledRole L.period W)) :
    (presRoleMat P words F₀ .root).submatrix
        ⇑(wordTransport P words (CompiledRole.output words .root)).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) .root)).symm =
      (1 : ℂ) • expandGen P words (PalGen.role .root hk) := by
  rw [one_smul]
  ext ⟨a, u⟩ u'
  have h1 := TypedRecord.presentedRole_root_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) (ltr P .even a, ()) u'
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [TypedRecord.wv_even_apply (presCC P words F₀) C (ltr P .even a),
    sort_t P words F₀ .even C a]
  unfold expandGen
  rw [read_root]
  exact expand_root_entry a u u' _ (fun C => rfl)

/-- The presented counit role, transported to the palette words, is the expansion of the counit
    generator. -/
theorem presRole_counit (hk : RoleParity (CompiledRole.counit : CompiledRole L.period W)) :
    (presRoleMat P words F₀ .counit).submatrix
        ⇑(wordTransport P words (CompiledRole.output words .counit)).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) .counit)).symm =
      (1 : ℂ) • expandGen P words (PalGen.role .counit hk) := by
  rw [one_smul]
  ext u ⟨a, u'⟩
  have h1 := TypedRecord.presentedRole_counit_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) u (ltr P .even a, ())
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [TypedRecord.wv_even_apply (presCC P words F₀) C (ltr P .even a),
    sort_t P words F₀ .even C a]
  unfold expandGen
  rw [read_counit]
  exact expand_counit_entry a u u' _ (fun C => rfl)

/-- The presented copy role, transported to the palette words, is the expansion of the copy
    generator. -/
theorem presRole_copy (hk : RoleParity (CompiledRole.copy : CompiledRole L.period W)) :
    (presRoleMat P words F₀ .copy).submatrix
        ⇑(wordTransport P words (CompiledRole.output words .copy)).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) .copy)).symm =
      (1 : ℂ) • expandGen P words (PalGen.role .copy hk) := by
  rw [one_smul]
  ext ⟨a, b, u⟩ ⟨c, u'⟩
  have h1 := TypedRecord.presentedRole_copy_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1)
    (ltr P .even a, (ltr P .even b, ())) (ltr P .even c, ())
  refine h1.trans ?_
  conv_lhs => enter [2, C]; rw [TypedRecord.wv_even_even_apply (presCC P words F₀) C (ltr P .even a) (ltr P .even b),
    TypedRecord.wv_even_apply (presCC P words F₀) C (ltr P .even c), sort_t P words F₀ .even C a,
    sort_t P words F₀ .even C b, sort_t P words F₀ .even C c]
  unfold expandGen
  rw [read_copy]
  exact expand_copy_entry a b c u u' _ _ _ (fun C => rfl) (fun C => rfl) (fun C => rfl)

/-- The exchange of two lines reads as the identity of the unit. -/
theorem read_swap (ℓ ℓ' : LineLetter L.period)
    (hk : RoleParity (CompiledRole.swap ℓ ℓ' : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.swap ℓ ℓ') hk) = Matrix.of fun _ _ => 1 :=
  ones_compress

/-- The presented swap role, transported, is the expansion of the swap generator. -/
theorem presRole_swap (ℓ ℓ' : LineLetter L.period)
    (hk : RoleParity (CompiledRole.swap ℓ ℓ' : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.swap ℓ ℓ')).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.swap ℓ ℓ'))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.swap ℓ ℓ'))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.swap ℓ ℓ') hk) := by
  rw [one_smul]
  ext ⟨z₁, z₂, u⟩ ⟨x₁, x₂, u'⟩
  have h1 := TypedRecord.presentedRole_swap_apply (presCC P words F₀) (fun C D => L.scale * L.core C D)
    (fun ℓ C => liftMoment L C ℓ.1) ℓ ℓ'
    (ltr P (.line ℓ'.1 ℓ'.2) z₁, (ltr P (.line ℓ.1 ℓ.2) z₂, ())) (ltr P (.line ℓ.1 ℓ.2) x₁, (ltr P (.line ℓ'.1 ℓ'.2) x₂, ()))
  refine h1.trans ?_
  refine (congrArg₂ (fun a b => a * star b)
    (TypedRecord.wv_two_lines_apply (presCC P words F₀) ℓ' ℓ (ltr P (.line ℓ'.1 ℓ'.2) z₁) (ltr P (.line ℓ.1 ℓ.2) z₂))
    (TypedRecord.wv_two_lines_apply (presCC P words F₀) ℓ ℓ' (ltr P (.line ℓ.1 ℓ.2) x₁)
      (ltr P (.line ℓ'.1 ℓ'.2) x₂))).trans ?_
  rw [line_t' P words F₀ ℓ' z₁, line_t' P words F₀ ℓ z₂, line_t' P words F₀ ℓ x₁, line_t' P words F₀ ℓ' x₂]
  unfold expandGen
  rw [read_swap]
  exact expand_swap_entry (palLineState P ℓ) (palLineState P ℓ') z₁ z₂ u x₁ x₂ u' _ _ _ _ rfl rfl rfl rfl

/-- The coordinates of the tables of a list of letters, from those of its realized word. -/
abbrev wTs {W : Type} (words : W → List (LineLetter L.period)) (l : List (CompiledLetter L.period)) :
    Index (fun _ : Unit => L.order) (rL P words (roleWord l)) →
      WordIdx (presDim L.period (presDimC P)) (l.map (compiledLetterIdx L.period)) :=
  ⇑(wordTransport P words l).symm

/-- The class coordinate of the even strand at the end of a collected word. -/
def blockAL : ∀ l : List (LineLetter L.period),
    Index (fun _ : Unit => L.order) (rL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))) →
      Fin L.order
  | [], y => y.1
  | _ :: l, y => blockAL l y.2

/-- The product of the states of the lines of a collected word. -/
def blockLineProd : ∀ l : List (LineLetter L.period),
    Index (fun _ : Unit => L.order) (rL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))) → ℂ
  | [], _ => 1
  | ℓ :: l, y => pv P (.line ℓ.1 ℓ.2) ⟨0, L.order_pos⟩ y.1 * blockLineProd l y.2

/-- **The product vector of a collected word**, in the coordinates of its realized word. -/
theorem wv_block_transport (C : Fin L.order) : ∀ (l : List (LineLetter L.period))
    (y : Index (fun _ : Unit => L.order) (rL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])))),
    TypedRecord.wv (presCC P words F₀) (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]) [C]
        (wTs P words (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]) y) =
      blockLineProd P words l y * (1 : Matrix (Fin L.order) (Fin L.order) ℂ) (blockAL P words l y) C
  | [], (a, u) => by
    refine (TypedRecord.wordVec_cons (presCC P words F₀) .even [] [] [C] (ltr P .even a) ()).trans ?_
    change (presCC P words F₀).sort .even C (ltr P .even a) * 1 = 1 * (1 : Matrix (Fin L.order) (Fin L.order) ℂ) a C
    rw [sort_t P words F₀ .even C a, mul_one, one_mul]
    rfl
  | ℓ :: l, (y₁, y') => by
    refine (TypedRecord.wordVec_cons (presCC P words F₀) (CompiledLetter.ofLine ℓ)
      (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])
      ((l.map CompiledLetter.ofLine ++ [CompiledLetter.even]).map (compiledLetterIdx L.period)) [C]
      (ltr P (.line ℓ.1 ℓ.2) y₁)
      (wTs P words (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]) y')).trans ?_
    change (presCC P words F₀).line ℓ (ltr P (.line ℓ.1 ℓ.2) y₁) *
        TypedRecord.wv (presCC P words F₀) (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]) [C]
          (wTs P words (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]) y') =
      (pv P (.line ℓ.1 ℓ.2) ⟨0, L.order_pos⟩ y₁ * blockLineProd P words l y') *
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ) (blockAL P words l y') C
    rw [line_t' P words F₀ ℓ y₁, wv_block_transport C l y', mul_assoc]

/-- **The charts of a collected word against the read of the block.** -/
theorem block_chart_sum (c : Fin L.order) : ∀ (l : List (LineLetter L.period))
    (y : Index (fun _ : Unit => L.order) (rL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])))),
    ∑ y', chartL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) y y' *
        (if blockAP P l y' = c then (1 : ℂ) else 0) =
      blockLineProd P words l y * (1 : Matrix (Fin L.order) (Fin L.order) ℂ) (blockAL P words l y) c
  | [], (a, u) => by
    change ∑ y' : Fin L.order × Unit, ((((1 : Matrix (Fin L.order) (Fin L.order) ℂ) *
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) (a, u) y') *
        (if y'.1 = c then (1 : ℂ) else 0) = 1 * (1 : Matrix (Fin L.order) (Fin L.order) ℂ) a c
    cases u
    simp only [Matrix.one_mul, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Matrix.one_apply_eq, mul_one, one_mul]
    exact one_sum_ite a c
  | ℓ :: l, (y₁, y') => by
    change ∑ z : Fin 1 × _, (palLineState P ℓ * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) y₁ z.1 *
        chartL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) y' z.2 *
        (if blockAP P l z.2 = c then (1 : ℂ) else 0) =
      (pv P (.line ℓ.1 ℓ.2) ⟨0, L.order_pos⟩ y₁ * blockLineProd P words l y') *
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ) (blockAL P words l y') c
    have ih := block_chart_sum c l y'
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    calc _ = pv P (.line ℓ.1 ℓ.2) ⟨0, L.order_pos⟩ y₁ *
          ∑ z, chartL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) y' z *
            (if blockAP P l z = c then (1 : ℂ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← mul_assoc]
          exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (col_ones _ y₁ _) rfl) rfl
      _ = _ := by rw [ih, mul_assoc]

/-- The presented block role, transported, is the expansion of the block generator. -/
theorem presRole_block (w : W)
    (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    (presRoleMat P words F₀ (.block w)).submatrix
        ⇑(wordTransport P words (CompiledRole.output words (.block w))).symm
        ⇑(wordTransport P words (CompiledRole.input (W := W) (.block w))).symm =
      (1 : ℂ) • expandGen P words (PalGen.role (.block w) hk) := by
  rw [one_smul]
  ext y ⟨x, u'⟩
  change ∑ C, TypedRecord.wv (presCC P words F₀) ((words w).map CompiledLetter.ofLine ++ [CompiledLetter.even]) [C]
        (wTs P words ((words w).map CompiledLetter.ofLine ++ [CompiledLetter.even]) y) *
      star (TypedRecord.wv (presCC P words F₀) [CompiledLetter.even] [C] (ltr P .even x, ())) = _
  conv_lhs => enter [2, C]; rw [wv_block_transport P words F₀ C (words w) y,
    TypedRecord.wv_even_apply (presCC P words F₀) C (ltr P .even x), sort_t P words F₀ .even C x]
  unfold expandGen
  rw [read_block]
  refine (block_classes _ _ x _ (fun C => rfl)).trans ?_
  refine Eq.trans ?_ (block_tail _ _ y x u').symm
  exact (block_chart_sum P words x (words w) y).symm

/-- **The presented matrix of a role of correct parity is a multiple of the expansion of its palette
generator**, in the coordinates of the realized words Lemma 17.7 and Theorem 17.23; the multiple is one,
except `√n` for the edge, whose presented matrix carries the edge matrix `a H` and whose generator the
normalised core. -/
theorem presRole_expand : ∀ (k : CompiledRole L.period W) (hk : RoleParity k), ∃ s : ℂ,
    (presRoleMat P words F₀ k).submatrix
        ⇑(wordTransport P words (CompiledRole.output words k)).symm
        ⇑(wordTransport P words (CompiledRole.input k)).symm =
      s • expandGen P words (PalGen.role k hk)
  | .root, hk => ⟨1, presRole_root P words F₀ hk⟩
  | .copy, hk => ⟨1, presRole_copy P words F₀ hk⟩
  | .counit, hk => ⟨1, presRole_counit P words F₀ hk⟩
  | .split o, hk => ⟨1, presRole_split P words F₀ o hk⟩
  | .cup o, hk => ⟨1, presRole_cup P words F₀ o hk⟩
  | .edge o, hk => ⟨P.tri.scale, presRole_edge P words F₀ o hk⟩
  | .cap o, hk => ⟨1, presRole_cap P words F₀ o hk⟩
  | .evenField r, hk => ⟨1, presRole_evenField P words F₀ r hk⟩
  | .oddField r o, hk => ⟨1, presRole_oddField P words F₀ r o hk⟩
  | .oddLeaf r o, hk => ⟨1, presRole_oddLeaf P words F₀ r o hk⟩
  | .exch ℓ o, hk => ⟨1, presRole_exch P words F₀ ℓ o hk⟩
  | .swap ℓ ℓ', hk => ⟨1, presRole_swap P words F₀ ℓ ℓ' hk⟩
  | .block w, hk => ⟨1, presRole_block P words F₀ w hk⟩

end SymPlGH.Evaluation.Ordinary.Palette
