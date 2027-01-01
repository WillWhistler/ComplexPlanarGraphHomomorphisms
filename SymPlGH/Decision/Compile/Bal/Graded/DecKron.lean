module

public import SymPlGH.Decision.Compile.Bal.RowsSpan
public import SymPlGH.Decision.Compile.Bal.ReadKron

/-!
# Decoded values beside identities

Section 43, at tested maps beside identities.

A decoded value `N · read f · R` is moved through composition (`sandwich_comp`): the outer factors absorb the
readings of the maps before and after. At a map whiskered by objects on both sides it is the value
`N (I_m ⊗ read h ⊗ I_n) R` beside identities (`sandwich_whisker`, from `FlatCat.read_whisker_kron`), which moves
through composition in the same way (`sandK_comp`, `(I ⊗ A ⊗ I)(I ⊗ B ⊗ I) = I ⊗ AB ⊗ I`). At a map of `H`
between two words such a value is the sum of its values at the blocks of the encodings of the words, so it lies in
the span of any set containing the values `(N (I ⊗ q^† ⊗ I)) (I ⊗ h ⊗ I) ((I ⊗ p ⊗ I) R)` of the listed terms `h`
between the blocks (`kron_span`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile

/-! ### Products beside identities -/

/-- **Products beside identities**: `(I ⊗ A ⊗ I)(I ⊗ B ⊗ I) = I ⊗ AB ⊗ I`. -/
theorem fmul_fkronI (m n r k c : ℕ) (A B : FM) :
    fmul (m * (r * n)) (m * (k * n)) (m * (c * n)) (fkronI m n r k A) (fkronI m n k c B) =
      fkronI m n r c (fmul r k c A B) := by
  unfold fkronI
  rw [fmul_fkron, fmul_fkron, fmul_fid_left (boxed_fid m), fmul_fid_left (boxed_fid n)]

/-- The Kronecker product with identities is additive. -/
theorem fkronI_add (m n r c : ℕ) (A B : FM) : fkronI m n r c (A + B) = fkronI m n r c A + fkronI m n r c B := by
  unfold fkronI; rw [fkron_add_left, fkron_add_right]

/-- The Kronecker product with identities commutes with scalars. -/
theorem fkronI_smul (m n r c : ℕ) (a : ℂ) (A : FM) : fkronI m n r c (a • A) = a • fkronI m n r c A := by
  unfold fkronI; rw [fkron_smul_left, fkron_smul_right]

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

local notation "Gw" => real (gl M.R M.D)

/-- The left factor `N (I_m ⊗ read q ⊗ I_n)` after a map `q`. -/
def lK (rr m n : ℕ) (Lm : FM) {Q Y : M.C} (q : Q ⟶ Y) : FM :=
  fmul rr (m * (M.r.osz Y * n)) (m * (M.r.osz Q * n)) Lm (fkronI m n (M.r.osz Y) (M.r.osz Q) (M.r.read q))

/-- The right factor `(I_m ⊗ read p ⊗ I_n) R` before a map `p`. -/
def rK (cc m n : ℕ) {X P : M.C} (p : X ⟶ P) (Rm : FM) : FM :=
  fmul (m * (M.r.osz P * n)) (m * (M.r.osz X * n)) cc (fkronI m n (M.r.osz P) (M.r.osz X) (M.r.read p)) Rm

/-- **The decoded value beside identities** `N (I_m ⊗ read g ⊗ I_n) R` of a map, as a linear map. -/
def sandK (rr cc m n : ℕ) (Lm Rm : FM) (X Y : M.C) : (X ⟶ Y) →ₗ[ℂ] FM where
  toFun g := fmul rr (m * (M.r.osz Y * n)) cc Lm (fmul (m * (M.r.osz Y * n)) (m * (M.r.osz X * n)) cc
    (fkronI m n (M.r.osz Y) (M.r.osz X) (M.r.read g)) Rm)
  map_add' f g := by simp only [map_add, fkronI_add, fmul_add_left, fmul_add_right]
  map_smul' z f := by simp only [map_smul, fkronI_smul, fmul_smul_left, fmul_smul_right, RingHom.id_apply]

/-- The sandwiched value `sandK` of a map is the product of `Lm`, the map tensored with identities
    of sizes `m` and `n`, and `Rm`. -/
theorem sandK_apply (rr cc m n : ℕ) (Lm Rm : FM) {X Y : M.C} (g : X ⟶ Y) :
    sandK M rr cc m n Lm Rm X Y g = fmul rr (m * (M.r.osz Y * n)) cc Lm (fmul (m * (M.r.osz Y * n))
      (m * (M.r.osz X * n)) cc (fkronI m n (M.r.osz Y) (M.r.osz X) (M.r.read g)) Rm) := rfl

/-- **A decoded value beside identities moves through composition.** -/
theorem sandK_comp (rr cc m n : ℕ) (Lm Rm : FM) {X P Q Y : M.C} (p : X ⟶ P) (b : P ⟶ Q) (q : Q ⟶ Y) :
    sandK M rr cc m n Lm Rm X Y (p ≫ b ≫ q) = sandK M rr cc m n (lK M rr m n Lm q) (rK M cc m n p Rm) P Q b := by
  simp only [sandK_apply, lK, rK, M.r.read_comp, mL]
  rw [← fmul_fkronI, ← fmul_fkronI]
  simp only [fmul_assoc]

/-- The sandwiched value of a map in the rows reading is the corresponding flat product of
    matrices. -/
theorem sandwich_apply (a b c e : ℕ) (Lm Rm : FM) {X Y : M.C} (g : X ⟶ Y) :
    RowsRd.sandwich (M := M) a b c e Lm Rm X Y g = fmul a b c Lm (fmul b e c (M.r.read g) Rm) := rfl

/-- **A decoded value moves through composition.** -/
theorem sandwich_comp (a c : ℕ) (Lm Rm : FM) {X P Q Y : M.C} (p : X ⟶ P) (b : P ⟶ Q) (q : Q ⟶ Y) :
    RowsRd.sandwich (M := M) a (M.r.osz Y) c (M.r.osz X) Lm Rm X Y (p ≫ b ≫ q) =
      RowsRd.sandwich (M := M) a (M.r.osz Q) c (M.r.osz P)
        (fmul a (M.r.osz Y) (M.r.osz Q) Lm (M.r.read q)) (fmul (M.r.osz P) (M.r.osz X) c (M.r.read p) Rm) P Q b := by
  simp only [sandwich_apply, M.r.read_comp, mL]
  simp only [fmul_assoc]

/-- **A decoded value at a whiskered map is a value beside identities**: when the outer factors are the readings of
maps after and before it, `N read(X (h Z)) R = N (I_X ⊗ read h ⊗ I_Z) R`. -/
theorem sandwich_whisker (a c : ℕ) (Lm Rm : FM) {X Z P Q W W' : M.C} (post : X ⊗ (Q ⊗ Z) ⟶ W')
    (pre : W ⟶ X ⊗ (P ⊗ Z)) (h : P ⟶ Q) :
    RowsRd.sandwich (M := M) a (M.r.osz (X ⊗ (Q ⊗ Z))) c (M.r.osz (X ⊗ (P ⊗ Z)))
      (fmul a (M.r.osz W') (M.r.osz (X ⊗ (Q ⊗ Z))) Lm (M.r.read post))
      (fmul (M.r.osz (X ⊗ (P ⊗ Z))) (M.r.osz W) c (M.r.read pre) Rm) _ _ (X ◁ (h ▷ Z)) =
    sandK M a c (M.r.osz X) (M.r.osz Z) (fmul a (M.r.osz W') (M.r.osz (X ⊗ (Q ⊗ Z))) Lm (M.r.read post))
      (fmul (M.r.osz (X ⊗ (P ⊗ Z))) (M.r.osz W) c (M.r.read pre) Rm) P Q h := by
  have e1 := M.r.read_id_mul post
  have e2 := M.r.read_mul_id pre
  have ek := M.r.read_whisker_kron X Z h
  simp only [mL, kL, iL, M.r.ol_tensor, szL_append] at e1 e2 ek
  simp only [sandwich_apply, sandK_apply, ek, FlatCat.osz, M.r.ol_tensor, szL_append]
  have e1' : ∀ (k : ℕ) (Y : FM), fmul (szL M.r.dim (M.r.ol W'))
      (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol Q) * szL M.r.dim (M.r.ol Z))) k (M.r.read post)
      (fmul (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol Q) * szL M.r.dim (M.r.ol Z)))
        (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol Q) * szL M.r.dim (M.r.ol Z))) k
        (M.r.fP (M.r.ol X ++ (M.r.ol Q ++ M.r.ol Z))) Y) =
      fmul (szL M.r.dim (M.r.ol W')) (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol Q) * szL M.r.dim (M.r.ol Z)))
        k (M.r.read post) Y := fun k Y => by
    rw [← fmul_assoc, e1]
  have e2' : ∀ (k : ℕ) (Y : FM), fmul (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol P) * szL M.r.dim (M.r.ol Z)))
      (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol P) * szL M.r.dim (M.r.ol Z))) k
      (M.r.fP (M.r.ol X ++ (M.r.ol P ++ M.r.ol Z)))
      (fmul (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol P) * szL M.r.dim (M.r.ol Z))) (szL M.r.dim (M.r.ol W))
        k (M.r.read pre) Y) =
      fmul (szL M.r.dim (M.r.ol X) * (szL M.r.dim (M.r.ol P) * szL M.r.dim (M.r.ol Z))) (szL M.r.dim (M.r.ol W))
        k (M.r.read pre) Y := fun k Y => by
    rw [← fmul_assoc, e2]
  simp only [fmul_assoc]
  rw [e1', e2']
  rfl

/-! ### The blocks of the encodings -/

variable {M} {Dt : M.WData}

/-- **A decoded value beside identities is decided at the blocks of the encodings** (Lemmas 43.1 and 43.2): at a
map of `H` between two words, `N (I_m ⊗ g ⊗ I_n) R` lies in the span of any set containing the values
`(N (I ⊗ q^† ⊗ I)) (I ⊗ h ⊗ I) ((I ⊗ p ⊗ I) R)` of the listed terms `h` between the blocks `p`, `q` of the
encodings. -/
theorem kron_span (hS : M.SlotsRead) (hD : Dt.Matches) {X Y : Word (s.Sym ⊕ s.Rem)}
    (hP : IsIsometryList M.d (encodings Dt.P Dt.E X)) (hQ : IsIsometryList M.d (encodings Dt.P Dt.E Y))
    (hsp : ∀ p ∈ encodings Dt.P Dt.E X, ∀ q ∈ encodings Dt.P Dt.E Y, M.SpansH Dt p.1 p.2.1 q.1 q.2.1)
    (rr cc m n : ℕ) (Lm Rm : FM) (S : Set FM)
    (hT : ∀ p ∈ encodings Dt.P Dt.E X, ∀ q ∈ encodings Dt.P Dt.E Y, ∀ h ∈ M.hterms p.1 q.1 p.2.1 q.2.1,
      sandK M rr cc m n (lK M rr m n Lm (M.d.adjoint q.2.2)) (rK M cc m n p.2.2 Rm) _ _ h ∈ S)
    {g : Gw X ⟶ Gw Y} (hg : g ∈ Hfam Dt.sym Dt.bs Dt.P Dt.E X Y) :
    sandK M rr cc m n Lm Rm (Gw X) (Gw Y) g ∈ Submodule.span ℂ S := by
  refine RowsRd.mem_of_blocks hP hQ (sandK M rr cc m n Lm Rm (Gw X) (Gw Y)) (Submodule.span ℂ S) g
    fun p hp q hq => ?_
  have hl := Model.lmem_of_mem hS hD (hsp p hp q hq) (hg p hp q hq)
  rw [sandK_comp]
  have hm := Submodule.mem_map_of_mem (f := sandK M rr cc m n (lK M rr m n Lm (M.d.adjoint q.2.2))
    (rK M cc m n p.2.2 Rm) _ _) hl
  rw [Submodule.map_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨h, hh, rfl⟩
  exact hT p hp q hq h hh

end SymPlGH.Decision.Compile.Bal.Graded
