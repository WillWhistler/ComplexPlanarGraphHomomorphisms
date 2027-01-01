module

public import SymPlGH.Decision.Compile.ListMat

/-!
# Native classes of flat matrices between words of letters

Section 42 (in the native category one takes the spans of cyclic diagrams on replica charge words, with finite
sums and orthogonal ranges of projections in the spans; by Theorem 41.3 and the coordinate cups this is a
rigid dagger category with scalar unit, and every transition is native, hence block scalar by simplicity).

The letters of the words of an even certificate are the physical kinds and the remainder codes, the code
`0` being the unit `R₀` (`ELtr`). A **native class** (`NClass`) assigns to every pair of words a space of
flat matrices between their sizes, closed under composition, tensor product (Kronecker product in
row-major order) and adjoint, containing the identities, and in which the unit letter is invisible (the
identity of size one maps the unit letter to the empty word). These are the readings of the native maps
of Theorem 42.2 in fixed orthonormal charts. The unit letter can be inserted and removed on either side
(`mem_cons_unit_left` .. `mem_append_unit_right`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile

/-- **The letters of the words of an even certificate**: the physical kinds and the remainder codes
(`rem 0` is the unit `R₀`, `rem (l + 1)` the remainder `l`). -/
inductive ELtr where
  | kind (k : ℕ)
  | rem (c : ℕ)
  deriving DecidableEq

/-- The size of a word of letters. -/
def eszL (sz : ELtr → ℕ) (X : List ELtr) : ℕ := (X.map sz).prod

/-- The empty letter list has size one. -/
@[simp] theorem eszL_nil (sz : ELtr → ℕ) : eszL sz [] = 1 := rfl

/-- The size of `a :: X` is the size of `a` times the size of `X`. -/
@[simp] theorem eszL_cons (sz : ELtr → ℕ) (a : ELtr) (X : List ELtr) : eszL sz (a :: X) = sz a * eszL sz X := by
  simp [eszL]

/-- The size of a concatenation is the product of the sizes. -/
theorem eszL_append (sz : ELtr → ℕ) (X Y : List ELtr) : eszL sz (X ++ Y) = eszL sz X * eszL sz Y := by
  simp [eszL]

/-- **A native class of flat matrices** (Theorem 42.2): spaces of flat matrices between the sizes of two
words, closed under composition, Kronecker product and adjoint, containing the identities, with the unit
letter of size one invisible. -/
structure NClass (sz : ELtr → ℕ) where
  N : List ELtr → List ELtr → Submodule ℂ FM
  unitSz : sz (.rem 0) = 1
  boxed : ∀ {X Y : List ELtr} {F : FM}, F ∈ N X Y → Boxed (eszL sz Y) (eszL sz X) F
  id : ∀ X, fid (eszL sz X) ∈ N X X
  comp : ∀ {X Y Z : List ELtr} {F G : FM}, F ∈ N X Y → G ∈ N Y Z →
    fmul (eszL sz Z) (eszL sz Y) (eszL sz X) G F ∈ N X Z
  kron : ∀ {X Y X' Y' : List ELtr} {F G : FM}, F ∈ N X Y → G ∈ N X' Y' →
    fkron (eszL sz Y) (eszL sz X) (eszL sz Y') (eszL sz X') F G ∈ N (X ++ X') (Y ++ Y')
  adj : ∀ {X Y : List ELtr} {F : FM}, F ∈ N X Y → fadj (eszL sz Y) (eszL sz X) F ∈ N Y X
  unit : fid 1 ∈ N [.rem 0] []

namespace NClass

variable {sz : ELtr → ℕ} (C : NClass sz)

include C in
/-- Prepending the unit remainder keeps the size. -/
theorem eszL_cons_unit (X : List ELtr) : eszL sz (.rem 0 :: X) = eszL sz X := by
  rw [eszL_cons, C.unitSz, one_mul]

include C in
/-- Appending the unit remainder keeps the size. -/
theorem eszL_append_unit (X : List ELtr) : eszL sz (X ++ [.rem 0]) = eszL sz X := by
  rw [eszL_append, eszL_cons, eszL_nil, C.unitSz, mul_one, mul_one]

include C in
/-- The unit remainder has size one. -/
theorem eszL_unit : eszL sz [.rem 0] = 1 := by
  rw [eszL_cons, eszL_nil, C.unitSz, mul_one]

/-- The `1 × 1` identity is a native map from the empty list to the unit remainder. -/
theorem unit' : fid 1 ∈ C.N [] [.rem 0] := by
  have h := C.adj C.unit
  rw [C.eszL_unit, eszL_nil, fadj_fid] at h
  exact h

/-- The identity from a word to the word with a unit letter in front. -/
theorem id_cons_unit_right (X : List ELtr) : fid (eszL sz X) ∈ C.N X (.rem 0 :: X) := by
  have h := C.kron C.unit' (C.id X)
  rw [C.eszL_unit, eszL_nil, fkron_fid, one_mul] at h
  exact h

/-- The identity from a word with a unit letter in front to the word. -/
theorem id_cons_unit_left (X : List ELtr) : fid (eszL sz X) ∈ C.N (.rem 0 :: X) X := by
  have h := C.kron C.unit (C.id X)
  rw [C.eszL_unit, eszL_nil, fkron_fid, one_mul] at h
  exact h

/-- The identity from a word to the word with a unit letter at the end. -/
theorem id_append_unit_right (X : List ELtr) : fid (eszL sz X) ∈ C.N X (X ++ [.rem 0]) := by
  have h := C.kron (C.id X) C.unit'
  rw [C.eszL_unit, eszL_nil, fkron_fid, mul_one, List.append_nil] at h
  exact h

/-- The identity from a word with a unit letter at the end to the word. -/
theorem id_append_unit_left (X : List ELtr) : fid (eszL sz X) ∈ C.N (X ++ [.rem 0]) X := by
  have h := C.kron (C.id X) C.unit
  rw [C.eszL_unit, eszL_nil, fkron_fid, mul_one, List.append_nil] at h
  exact h

/-- **Removing a unit letter at the front of the source.** -/
theorem mem_of_cons_unit_left {X Y : List ELtr} {F : FM} (hF : F ∈ C.N (.rem 0 :: X) Y) : F ∈ C.N X Y := by
  have h := C.comp (C.id_cons_unit_right X) hF
  rw [C.eszL_cons_unit X, fmul_fid_right ((C.boxed hF).mono rfl (C.eszL_cons_unit X))] at h
  exact h

/-- **Inserting a unit letter at the front of the source.** -/
theorem mem_cons_unit_left {X Y : List ELtr} {F : FM} (hF : F ∈ C.N X Y) : F ∈ C.N (.rem 0 :: X) Y := by
  have h := C.comp (C.id_cons_unit_left X) hF
  rw [C.eszL_cons_unit X, fmul_fid_right (C.boxed hF)] at h
  exact h

/-- **Removing a unit letter at the front of the target.** -/
theorem mem_of_cons_unit_right {X Y : List ELtr} {F : FM} (hF : F ∈ C.N X (.rem 0 :: Y)) : F ∈ C.N X Y := by
  have h := C.comp hF (C.id_cons_unit_left Y)
  rw [C.eszL_cons_unit Y, fmul_fid_left ((C.boxed hF).mono (C.eszL_cons_unit Y) rfl)] at h
  exact h

/-- **Inserting a unit letter at the front of the target.** -/
theorem mem_cons_unit_right {X Y : List ELtr} {F : FM} (hF : F ∈ C.N X Y) : F ∈ C.N X (.rem 0 :: Y) := by
  have h := C.comp hF (C.id_cons_unit_right Y)
  rw [C.eszL_cons_unit Y, fmul_fid_left (C.boxed hF)] at h
  exact h

/-- **Removing a unit letter at the end of the source.** -/
theorem mem_of_append_unit_left {X Y : List ELtr} {F : FM} (hF : F ∈ C.N (X ++ [.rem 0]) Y) : F ∈ C.N X Y := by
  have h := C.comp (C.id_append_unit_right X) hF
  rw [C.eszL_append_unit X, fmul_fid_right ((C.boxed hF).mono rfl (C.eszL_append_unit X))] at h
  exact h

/-- **Inserting a unit letter at the end of the source.** -/
theorem mem_append_unit_left {X Y : List ELtr} {F : FM} (hF : F ∈ C.N X Y) : F ∈ C.N (X ++ [.rem 0]) Y := by
  have h := C.comp (C.id_append_unit_left X) hF
  rw [C.eszL_append_unit X, fmul_fid_right (C.boxed hF)] at h
  exact h

/-- **Removing a unit letter at the end of the target.** -/
theorem mem_of_append_unit_right {X Y : List ELtr} {F : FM} (hF : F ∈ C.N X (Y ++ [.rem 0])) : F ∈ C.N X Y := by
  have h := C.comp hF (C.id_append_unit_left Y)
  rw [C.eszL_append_unit Y, fmul_fid_left ((C.boxed hF).mono (C.eszL_append_unit Y) rfl)] at h
  exact h

/-- **Inserting a unit letter at the end of the target.** -/
theorem mem_append_unit_right {X Y : List ELtr} {F : FM} (hF : F ∈ C.N X Y) : F ∈ C.N X (Y ++ [.rem 0]) := by
  have h := C.comp hF (C.id_append_unit_right Y)
  rw [C.eszL_append_unit Y, fmul_fid_left (C.boxed hF)] at h
  exact h

/-- **Unit letters at the front of the source are invisible.** -/
theorem mem_replicate_left_iff (n : ℕ) {X Y : List ELtr} {F : FM} :
    F ∈ C.N (List.replicate n (.rem 0) ++ X) Y ↔ F ∈ C.N X Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨fun h => ih.1 (C.mem_of_cons_unit_left h), fun h => C.mem_cons_unit_left (ih.2 h)⟩

/-- **Unit letters at the end of the source are invisible.** -/
theorem mem_append_replicate_left_iff (n : ℕ) {X Y : List ELtr} {F : FM} :
    F ∈ C.N (X ++ List.replicate n (.rem 0)) Y ↔ F ∈ C.N X Y := by
  induction n with
  | zero => rw [List.replicate_zero, List.append_nil]
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    exact ⟨fun h => ih.1 (C.mem_of_append_unit_left h), fun h => C.mem_append_unit_left (ih.2 h)⟩

/-- **Unit letters at the end of the target are invisible.** -/
theorem mem_append_replicate_right_iff (n : ℕ) {X Y : List ELtr} {F : FM} :
    F ∈ C.N X (Y ++ List.replicate n (.rem 0)) ↔ F ∈ C.N X Y := by
  induction n with
  | zero => rw [List.replicate_zero, List.append_nil]
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    exact ⟨fun h => ih.1 (C.mem_of_append_unit_right h), fun h => C.mem_append_unit_right (ih.2 h)⟩

end NClass

end SymPlGH.Decision.Even.Exist
