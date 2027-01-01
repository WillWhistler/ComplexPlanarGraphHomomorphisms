module

public import SymPlGH.Decision.Compile.Bal.Univ.Decode

/-!
# Compatible families on coordinates and on flat matrices

Lemma 43.1, the compatibility condition. The readings, unitaries and families of the joint criterion
(`Spaces.JointCompatible`) are matrices indexed by the coordinates of words; read as flat matrices
in row-major order (`matFM`) they are the flat readings, unitaries and families of `FCompat`. The
action of a unitary on the coordinates of a word reads as `fact` (`matFM_actR`), unitarity as
`FUnitary`, carrying a reading as `FCarries`, and the compatibility condition as `FCompat`
(`fcompat_iff_jointCompatible`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile OrderedCoordinateMatrix Finset
open scoped Matrix Kronecker

variable {n : ℕ}

/-- The matrix between two words of a flat matrix. -/
def ufl {X Y : Word Bool} (F : FM) : Word.Mat (fun _ : Bool => n) X Y :=
  fun y x => F (flE (fun _ => n) Y y) (flE (fun _ => n) X x)

/-- The flat matrix of the map built from a boxed flat matrix is that flat matrix. -/
theorem matFM_ufl {X Y : Word Bool} {F : FM} (hF : Boxed (sz n Y) (sz n X) F) :
    matFM (ufl (n := n) (X := X) (Y := Y) F) = F := by
  refine Boxed.ext (boxed_matFM _) hF fun i hi j hj => ?_
  rw [matFM_apply _ _ _ hi hj]
  simp [ufl]

/-- The flat matrix of a square matrix. -/
def sqFM (u : Matrix (Fin n) (Fin n) ℂ) : FM := fun i j => if h : i < n ∧ j < n then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The flat matrix of a square matrix is boxed. -/
theorem boxed_sqFM (u : Matrix (Fin n) (Fin n) ℂ) : Boxed n n (sqFM u) := fun i j h => by
  simp [sqFM, h]

/-- The flat matrix of a matrix on one letter is its square flat matrix. -/
theorem matFM_letter (b : Bool) (u : Matrix (Fin n) (Fin n) ℂ) :
    matFM (X := .letter b) (Y := .letter b) (dim := fun _ : Bool => n) u = sqFM u := by
  funext i j
  unfold matFM sqFM
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- The square matrix of a flat matrix. -/
def usq (u : FM) : Matrix (Fin n) (Fin n) ℂ := fun a b => u a b

/-- Unflattening and flattening a boxed square matrix gives it back. -/
theorem sqFM_usq {u : FM} (hu : Boxed n n u) : sqFM (usq (n := n) u) = u := by
  refine Boxed.ext (boxed_sqFM _) hu fun i hi j hj => ?_
  simp [sqFM, usq, hi, hj]

/-- Boxing the flat matrix of a square matrix does nothing. -/
theorem fbox_sqFM (u : Matrix (Fin n) (Fin n) ℂ) : fbox n n (sqFM u) = sqFM u :=
  fbox_of_boxed (boxed_sqFM u)

/-- **The action on the coordinates of a word reads as `fact`.** -/
theorem matFM_actR (u : Matrix (Fin n) (Fin n) ℂ) :
    ∀ W : Word Bool, matFM (actR u W) = fact n (sqFM u) W
  | .empty => by
    show matFM (1 : Word.Mat (fun _ : Bool => n) .empty .empty) = fid 1
    rw [matFM_one]; rfl
  | .letter true => by
    show matFM (X := .letter true) (Y := .letter true) (dim := fun _ : Bool => n) u = fbox n n (sqFM u)
    rw [matFM_letter, fbox_sqFM]
  | .letter false => by
    show matFM (X := .letter false) (Y := .letter false) (dim := fun _ : Bool => n) (u.map star) =
      fbox n n fun i j => star (sqFM u i j)
    rw [matFM_letter]
    funext i j
    simp only [sqFM, fbox, Matrix.map_apply]
    split_ifs <;> simp
  | .tensor X Y => by
    rw [show actR u (.tensor X Y) = (actR u X ⊗ₖ actR u Y : Word.Mat (fun _ : Bool => n)
      (.tensor X Y) (.tensor X Y)) from rfl, matFM_kron, matFM_actR u X, matFM_actR u Y]; rfl

/-- Flattening commutes with adjoints. -/
theorem sqFM_adj (u : Matrix (Fin n) (Fin n) ℂ) : sqFM uᴴ = fadj n n (sqFM u) := by
  simpa only [matFM_letter, wsize_letter] using
    matFM_conjTranspose (dim := fun _ : Bool => n) (X := .letter true) (Y := .letter true) u

/-- Flattening is multiplicative. -/
theorem sqFM_mul (a b : Matrix (Fin n) (Fin n) ℂ) : sqFM (a * b) = fmul n n n (sqFM a) (sqFM b) := by
  simpa only [matFM_letter, wsize_letter] using
    matFM_mul (dim := fun _ : Bool => n) (X := .letter true) (Y := .letter true) (Z := .letter true) a b

/-- Flattening the identity gives the flat identity. -/
theorem sqFM_one : sqFM (1 : Matrix (Fin n) (Fin n) ℂ) = fid n := by
  simpa only [matFM_letter, wsize_letter] using matFM_one (dim := fun _ : Bool => n) (X := .letter true)

/-- Flattening square matrices is injective. -/
theorem sqFM_injective : Function.Injective (sqFM (n := n)) := by
  intro a b h
  rw [← matFM_letter true, ← matFM_letter true] at h
  exact matFM_injective h

/-- A square matrix is unitary exactly when its flat matrix is. -/
theorem fUnitary_iff (u : Matrix (Fin n) (Fin n) ℂ) : FUnitary n (sqFM u) ↔ IsUnitaryR u := by
  unfold FUnitary IsUnitaryR
  rw [← sqFM_adj, ← sqFM_mul, ← sqFM_mul, ← sqFM_one]
  exact ⟨fun h => ⟨sqFM_injective h.2.2, sqFM_injective h.2.1⟩,
    fun h => ⟨boxed_sqFM u, by rw [h.2], by rw [h.1]⟩⟩

variable {gs : GenL}

/-- The reading of the given maps from a flat table. -/
def tOf (T : ℕ → FM) : Reading (GG gs) n := fun {_ _} g => ufl (T g.1)

/-- The flat table of a reading of the given maps. -/
def flatR (t : Reading (GG gs) n) (k : ℕ) : FM :=
  if h : k < gs.length ∧ gkind gs k = 0 then matFM (t (X := gsrc gs k) (Y := gtgt gs k) ⟨k, h.1, h.2, rfl, rfl⟩)
  else 0

/-- The flat reading of every generator of kind `0` built from a boxed table is the table entry. -/
theorem flatR_tOf {T : ℕ → FM} (hT : TBoxed n gs T) : ∀ k < gs.length, gkind gs k = 0 →
    flatR (gs := gs) (tOf (n := n) T) k = T k := by
  intro k hk h0
  simp only [flatR, dite_of (show k < gs.length ∧ gkind gs k = 0 from ⟨hk, h0⟩), tOf]
  exact matFM_ufl (hT k hk h0)

/-- A unitary carries one flat family to another exactly when it carries the readings. -/
theorem fCarries_iff (u : Matrix (Fin n) (Fin n) ℂ) (t t' : Reading (GG gs) n) :
    FCarries n gs (sqFM u) (flatR t) (flatR t') ↔ CarriesR u t t' := by
  constructor
  · intro h X Y g
    obtain ⟨k, hk, h0, rfl, rfl⟩ := g
    have e := h k hk h0
    simp only [flatR, dite_of (show k < gs.length ∧ gkind gs k = 0 from ⟨hk, h0⟩)] at e
    rw [← matFM_actR, ← matFM_actR, ← matFM_mul, ← matFM_mul] at e
    exact matFM_injective e
  · intro h k hk h0
    let g : GG gs (gsrc gs k) (gtgt gs k) := ⟨k, hk, h0, rfl, rfl⟩
    have e := congrArg matFM (h g)
    rw [matFM_mul, matFM_mul, matFM_actR, matFM_actR] at e
    simpa only [flatR, dite_of (show k < gs.length ∧ gkind gs k = 0 from ⟨hk, h0⟩)] using e

/-- The compatibility condition for one pair of readings of equal dimension, on coordinates and flat. -/
theorem pair_iff {m m' : ℕ} (hm : m = m') (t : Reading (GG gs) m) (t' : Reading (GG gs) m')
    {X Y : Word Bool} (w : Word.Mat (fun _ : Bool => m) X Y) (w' : Word.Mat (fun _ : Bool => m') X Y) :
    (∀ u : Matrix (Fin m') (Fin m) ℂ, IsUnitaryR u → CarriesR u t t' → actR u Y * w = w' * actR u X) ↔
    (∀ u, FUnitary m u → FCarries m gs u (flatR t) (flatR t') →
      fmul (sz m Y) (sz m Y) (sz m X) (fact m u Y) (matFM w) =
        fmul (sz m Y) (sz m X) (sz m X) (matFM w') (fact m u X)) := by
  subst hm
  constructor
  · intro h u hu hc
    have hb := hu.1
    rw [← sqFM_usq hb] at hu hc ⊢
    rw [fUnitary_iff] at hu
    rw [fCarries_iff] at hc
    rw [← matFM_actR, ← matFM_actR, ← matFM_mul, ← matFM_mul, h _ hu hc]
  · intro h u hu hc
    rw [← fUnitary_iff] at hu
    rw [← fCarries_iff] at hc
    have e := h _ hu hc
    rw [← matFM_actR, ← matFM_actR, ← matFM_mul, ← matFM_mul] at e
    exact matFM_injective e

/-- A rectangular unitary is square. -/
theorem eq_of_isUnitaryR {m m' : ℕ} {u : Matrix (Fin m') (Fin m) ℂ} (hu : IsUnitaryR u) : m = m' := by
  let e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m' → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' u) (Matrix.toLin' uᴴ)
      (by rw [← Matrix.toLin'_mul, hu.2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hu.1, Matrix.toLin'_one])
  simpa using e.finrank_eq

/-- **The compatibility condition on coordinates is the compatibility condition on flat matrices.** -/
theorem fcompat_iff_jointCompatible {a : ℕ} (ns : Fin a → ℕ) (t : ∀ i, Reading (GG gs) (ns i))
    {X Y : Word Bool} (w : ∀ i, Word.Mat (fun _ : Bool => ns i) X Y) :
    FCompat ns gs (fun i => flatR (t i)) X Y (fun i => matFM (w i)) ↔ JointCompatible ns t w := by
  constructor
  · intro h i j u hu hc
    have hm := eq_of_isUnitaryR hu
    exact ((pair_iff hm (t i) (t j) (w i) (w j)).2 (h i j hm)) u hu hc
  · intro h i j hm
    exact (pair_iff hm (t i) (t j) (w i) (w j)).1 (h i j)

end SymPlGH.Decision.Compile.Bal.Univ
