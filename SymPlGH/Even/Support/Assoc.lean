module

public import SymPlGH.Even.Support.Words
public import SymPlGH.Problem.NeutralCodeMapBankAssociator
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds

/-!
# Reassociating native words

Theorem 42.2 (the native category is monoidal). A change of parentheses moves no physical port:
a placed map read with its cuts recast along an equality of lengths is the same placed map
(`recastCuts`), so the associator of three native objects is native (`NativeObject.assocMat`,
`NativeObject.assocMat_mem`), and so is the left unitor (`NativeObject.lunit`).

* `nativeMaps_recast`, `nativeSpan_recast`, `mem_nativeSpan_of_recast`: native maps and the native span read
  through recast cuts and reindexed charts.
* `NativeObject.assocMat`, `assocMat_mem`, `assocMat_iso`, `assocMat_coiso`, `assocMat_natural`.
* `NativeObject.lunit`, `lunit_mem`, `lunit_iso`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **Recast the two cuts of a placed map** along equalities of lengths, with the same words and currents
read through the casts. -/
def recastCuts {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {p' : Fin c → R.PortCurrent}
    {q' : Fin d → R.PortCurrent} (G : MarkedRectangularOperator R u v p q) (aEq : c = a) (bEq : d = b)
    (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z) (t₃ : p ∘ Fin.cast aEq = p')
    (t₄ : q ∘ Fin.cast bEq = q') : MarkedRectangularOperator R w z p' q' := by
  subst c d
  have e₁ : u = w := t₁
  have e₂ : v = z := t₂
  have e₃ : p = p' := t₃
  have e₄ : q = q' := t₄
  subst w z p' q'
  exact G

/-- The table of a recast is the table of the map with recast indices. -/
theorem table_recastCuts {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {z : Fin d → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {p' : Fin c → R.PortCurrent}
    {q' : Fin d → R.PortCurrent} (G : MarkedRectangularOperator R u v p q) (aEq : c = a) (bEq : d = b)
    (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z) (t₃ : p ∘ Fin.cast aEq = p')
    (t₄ : q ∘ Fin.cast bEq = q') (out : Fin d → Fin l ⊕ Fin r) (input : Fin c → Fin l ⊕ Fin r) :
    (recastCuts G aEq bEq t₁ t₂ t₃ t₄).table out input =
      G.table (out ∘ Fin.cast bEq.symm) (input ∘ Fin.cast aEq.symm) := by
  subst c d
  have e₁ : u = w := t₁
  have e₂ : v = z := t₂
  have e₃ : p = p' := t₃
  have e₄ : q = q' := t₄
  subst w z p' q'
  rfl

/-- **The native span on recast cuts**: a table of the native span read through recast cuts. -/
theorem nativeSpan_recast {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {z : Fin d → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {p' : Fin c → R.PortCurrent}
    {q' : Fin d → R.PortCurrent} (aEq : c = a) (bEq : d = b) (t₁ : u ∘ Fin.cast aEq = w)
    (t₂ : v ∘ Fin.cast bEq = z) (t₃ : p ∘ Fin.cast aEq = p') (t₄ : q ∘ Fin.cast bEq = q')
    {S : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ} (hS : S ∈ nativeSpan R u v p q) :
    S.submatrix (fun y => y ∘ Fin.cast bEq.symm) (fun x => x ∘ Fin.cast aEq.symm) ∈ nativeSpan R w z p' q' := by
  let Sp := nativeSpan R w z p' q'
  refine Submodule.span_induction
    (p := fun G _ => G.submatrix (fun y => y ∘ Fin.cast bEq.symm) (fun x => x ∘ Fin.cast aEq.symm) ∈ Sp)
    ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨G, rfl⟩
    have h : (recastCuts G aEq bEq t₁ t₂ t₃ t₄).table.map P.field.complexEmbedding =
        (G.table.map P.field.complexEmbedding).submatrix (fun y => y ∘ Fin.cast bEq.symm)
          (fun x => x ∘ Fin.cast aEq.symm) := by
      ext y x
      simp only [Matrix.map_apply, Matrix.submatrix_apply, table_recastCuts]
    rw [← h]
    exact table_mem_nativeSpan _
  · simp only [Matrix.submatrix_zero]
    exact Sp.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.submatrix_add]
    exact Sp.add_mem hx hy
  · intro t x _ hx
    rw [Matrix.submatrix_smul]
    exact Sp.smul_mem t hx

/-- **A map read through recast cuts and reindexed charts** lies in the native span when its read in the
original charts does. -/
theorem mem_nativeSpan_of_recast {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {z : Fin d → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {p' : Fin c → R.PortCurrent}
    {q' : Fin d → R.PortCurrent} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {A' : Matrix (Fin c → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin d → Fin l ⊕ Fin r) J' ℂ}
    (aEq : c = a) (bEq : d = b) (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z)
    (t₃ : p ∘ Fin.cast aEq = p') (t₄ : q ∘ Fin.cast bEq = q') (source : I' ≃ I) (target : J' ≃ J)
    (hA : A.submatrix (fun x => x ∘ Fin.cast aEq.symm) source = A')
    (hB : B.submatrix (fun y => y ∘ Fin.cast bEq.symm) target = B')
    {T : Matrix J I ℂ} (hT : B * T * Aᴴ ∈ nativeSpan R u v p q) :
    B' * T.submatrix target source * A'ᴴ ∈ nativeSpan R w z p' q' := by
  have e : B' * T.submatrix target source * A'ᴴ =
      (B * T * Aᴴ).submatrix (fun y => y ∘ Fin.cast bEq.symm) (fun x => x ∘ Fin.cast aEq.symm) := by
    rw [← hA, ← hB, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [e]
  exact nativeSpan_recast aEq bEq t₁ t₂ t₃ t₄ hT

/-- **The permutation matrix of an equivalence of coordinates.** -/
def permMat {S T : Type} [Fintype S] [DecidableEq S] (e : S ≃ T) : Matrix T S ℂ :=
  (1 : Matrix S S ℂ).submatrix e.symm id

/-- The entry of a permutation matrix at `t` and `s` is one when `e.symm t = s`, and zero
    otherwise. -/
theorem permMat_apply {S T : Type} [Fintype S] [DecidableEq S] (e : S ≃ T) (t : T) (s : S) :
    permMat e t s = if e.symm t = s then 1 else 0 := by
  simp [permMat, Matrix.one_apply]

/-- Permutation matrices multiply by composing the permutations. -/
theorem permMat_mul {S T U : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (e : S ≃ T) (f : T ≃ U) : permMat f * permMat e = permMat (e.trans f) := by
  ext u s
  rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm u)]
  · simp only [permMat_apply, Equiv.symm_trans_apply]
    by_cases h : e.symm (f.symm u) = s <;> simp [h]
  · intro t _ ht
    simp [permMat_apply, Ne.symm ht]
  · simp

/-- The permutation matrix of the identity is one. -/
theorem permMat_refl {S : Type} [Fintype S] [DecidableEq S] : permMat (Equiv.refl S) = 1 := by
  ext s s'
  rw [permMat_apply, Matrix.one_apply]
  by_cases h : s = s' <;> simp [h]

/-- The adjoint of a permutation matrix is the matrix of the inverse permutation. -/
theorem permMat_conjTranspose {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] (e : S ≃ T) :
    (permMat e)ᴴ = permMat e.symm := by
  ext s t
  simp only [Matrix.conjTranspose_apply, permMat_apply, Equiv.symm_symm]
  by_cases h : e s = t
  · have h' : e.symm t = s := by rw [← h]; simp
    simp [h, h']
  · have h' : ¬ e.symm t = s := by intro h'; apply h; rw [← h']; simp
    simp [h, h']

/-- A permutation matrix tensor the identity is a permutation matrix. -/
theorem permMat_kron_one {S T V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (e : S ≃ T) : permMat e ⊗ₖ (1 : Matrix V V ℂ) = permMat (Equiv.prodCongr e (Equiv.refl V)) := by
  ext ⟨t, v⟩ ⟨s, v'⟩
  simp only [Matrix.kroneckerMap_apply, permMat_apply, Matrix.one_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : e.symm t = s <;> by_cases h₂ : v = v' <;> simp [h₁, h₂]

/-- The identity tensor a permutation matrix is a permutation matrix. -/
theorem one_kron_permMat {S T V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (e : S ≃ T) : (1 : Matrix V V ℂ) ⊗ₖ permMat e = permMat (Equiv.prodCongr (Equiv.refl V) e) := by
  ext ⟨v, t⟩ ⟨v', s⟩
  simp only [Matrix.kroneckerMap_apply, permMat_apply, Matrix.one_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : e.symm t = s <;> by_cases h₂ : v = v' <;> simp [h₁, h₂]

namespace NativeObject

private theorem append_assoc_cast' {T : Type} {a b c : ℕ} (x : Fin a → T) (y : Fin b → T) (z : Fin c → T) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

/-- **The associator** `(A B) C → A (B C)` of three native objects: the reindexing of coordinates. -/
def assocMat (A B C : NativeObject R) : Matrix (A.tensor (B.tensor C)).X ((A.tensor B).tensor C).X ℂ :=
  (1 : Matrix ((A.tensor B).tensor C).X ((A.tensor B).tensor C).X ℂ).submatrix
    (Equiv.prodAssoc A.X B.X C.X).symm id

/-- **The associator is native** (Theorem 42.2, the native category is monoidal). -/
theorem assocMat_mem (A B C : NativeObject R) :
    assocMat A B C ∈ ((A.tensor B).tensor C).Hom (A.tensor (B.tensor C)) := by
  have hT : ((A.tensor B).tensor C).chart * (1 : Matrix ((A.tensor B).tensor C).X ((A.tensor B).tensor C).X ℂ) *
      ((A.tensor B).tensor C).chartᴴ ∈ nativeSpan R ((A.tensor B).tensor C).word ((A.tensor B).tensor C).word
        ((A.tensor B).tensor C).cur ((A.tensor B).tensor C).cur := by
    rw [Matrix.mul_one]; exact ((A.tensor B).tensor C).proj
  have h := mem_nativeSpan_of_recast (u := Fin.append (Fin.append A.word B.word) C.word)
    (v := Fin.append (Fin.append A.word B.word) C.word) (p := Fin.append (Fin.append A.cur B.cur) C.cur)
    (q := Fin.append (Fin.append A.cur B.cur) C.cur) rfl (Nat.add_assoc A.n B.n C.n).symm rfl
    (append_assoc_cast' A.word B.word C.word) rfl (append_assoc_cast' A.cur B.cur C.cur)
    (Equiv.refl _) (Equiv.prodAssoc A.X B.X C.X).symm (by ext x i; rfl)
    (orderedProductChart_assocRight A.chart B.chart C.chart) hT
  exact h

/-- The associator is an isometry. -/
theorem assocMat_iso (A B C : NativeObject R) : (assocMat A B C)ᴴ * assocMat A B C = 1 := by
  have e : ((1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix
      (Equiv.prodAssoc A.X B.X C.X).symm id)ᴴ *
      (1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix (Equiv.prodAssoc A.X B.X C.X).symm id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    change (1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix id (Equiv.prodAssoc A.X B.X C.X).symm *
      (1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix (Equiv.prodAssoc A.X B.X C.X).symm id = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  exact e

/-- The associator is a coisometry. -/
theorem assocMat_coiso (A B C : NativeObject R) : assocMat A B C * (assocMat A B C)ᴴ = 1 := by
  have e : (1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix
      (Equiv.prodAssoc A.X B.X C.X).symm id *
      ((1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix
        (Equiv.prodAssoc A.X B.X C.X).symm id)ᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    change (1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix (Equiv.prodAssoc A.X B.X C.X).symm
        (Equiv.refl _) *
      (1 : Matrix ((A.X × B.X) × C.X) ((A.X × B.X) × C.X) ℂ).submatrix (Equiv.refl _)
        (Equiv.prodAssoc A.X B.X C.X).symm = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]
  exact e

/-- The associator is natural. -/
theorem assocMat_natural {A B C A' B' C' : NativeObject R} (f : Matrix A'.X A.X ℂ) (g : Matrix B'.X B.X ℂ)
    (h : Matrix C'.X C.X ℂ) :
    assocMat A' B' C' * ((f ⊗ₖ g) ⊗ₖ h) = (f ⊗ₖ (g ⊗ₖ h)) * assocMat A B C := by
  ext ⟨x₁, x₂, x₃⟩ ⟨⟨y₁, y₂⟩, y₃⟩
  unfold assocMat
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((x₁, x₂), x₃),
    Finset.sum_eq_single (y₁, (y₂, y₃))]
  · simp [Matrix.one_apply, Matrix.kroneckerMap_apply, mul_assoc]
  · intro j _ hj
    simp [Matrix.submatrix_apply, Matrix.one_apply]
    intro h1 h2 h3
    exact absurd (Prod.ext h1 (Prod.ext h2 h3)) hj
  · simp
  · intro j _ hj
    simp [Matrix.submatrix_apply, Matrix.one_apply]
    intro h'
    exact absurd h'.symm hj
  · simp

/-- The associator is the permutation matrix of the reassociation. -/
theorem assocMat_eq_permMat (A B C : NativeObject R) :
    assocMat A B C = permMat (Equiv.prodAssoc A.X B.X C.X) := rfl

/-- **The pentagon** of the associators. -/
theorem assocMat_pentagon (A B C D : NativeObject R) :
    assocMat A B (C.tensor D) * assocMat (A.tensor B) C D =
      ((1 : Matrix A.X A.X ℂ) ⊗ₖ assocMat B C D) * assocMat A (B.tensor C) D *
        (assocMat A B C ⊗ₖ (1 : Matrix D.X D.X ℂ)) := by
  have e : permMat (Equiv.prodAssoc A.X B.X (C.X × D.X)) * permMat (Equiv.prodAssoc (A.X × B.X) C.X D.X) =
      ((1 : Matrix A.X A.X ℂ) ⊗ₖ permMat (Equiv.prodAssoc B.X C.X D.X)) *
        permMat (Equiv.prodAssoc A.X (B.X × C.X) D.X) *
        (permMat (Equiv.prodAssoc A.X B.X C.X) ⊗ₖ (1 : Matrix D.X D.X ℂ)) := by
    rw [one_kron_permMat, permMat_kron_one, permMat_mul, permMat_mul, permMat_mul]
    congr 1
  exact e

/-- The associator carries a product of three maps across. -/
theorem assocMat_conj {A B C A' B' C' : NativeObject R} (f : Matrix A'.X A.X ℂ) (g : Matrix B'.X B.X ℂ)
    (h : Matrix C'.X C.X ℂ) :
    assocMat A' B' C' * ((f ⊗ₖ g) ⊗ₖ h) * (assocMat A B C)ᴴ = f ⊗ₖ (g ⊗ₖ h) := by
  rw [assocMat_natural, Matrix.mul_assoc, assocMat_coiso, Matrix.mul_one]

/-- Conjugating `f ⊗ (g ⊗ h)` by the associators gives `(f ⊗ g) ⊗ h`. -/
theorem assocMat_conj' {A B C A' B' C' : NativeObject R} (f : Matrix A'.X A.X ℂ) (g : Matrix B'.X B.X ℂ)
    (h : Matrix C'.X C.X ℂ) :
    (assocMat A' B' C')ᴴ * (f ⊗ₖ (g ⊗ₖ h)) * assocMat A B C = (f ⊗ₖ g) ⊗ₖ h := by
  rw [Matrix.mul_assoc, ← assocMat_natural, ← Matrix.mul_assoc, assocMat_iso, Matrix.one_mul]

private theorem append_elim0 {T : Type} {n : ℕ} (x : Fin n → T) (e : Fin 0 → T) :
    x ∘ Fin.cast (Nat.zero_add n) = Fin.append e x := by
  funext i
  have h : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) := Fin.ext (by simp)
  conv_rhs => rw [h]
  rw [Fin.append_right]
  rfl

/-- **The left unitor** `W → 1 W` of a native object: the reindexing of coordinates. -/
def lunit (W : NativeObject R) : Matrix ((unitObj R).tensor W).X W.X ℂ :=
  (1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) id

/-- The left unitor is a native map. -/
theorem lunit_mem (W : NativeObject R) : lunit W ∈ W.Hom ((unitObj R).tensor W) := by
  have hchart : W.chart.submatrix (fun y => y ∘ Fin.cast (Nat.zero_add W.n).symm)
      (Equiv.uniqueProd W.X Unit) = ((unitObj R).tensor W).chart := by
    ext y ⟨u, j⟩
    obtain ⟨⟨x, z⟩, rfl⟩ := (Fin.appendEquiv 0 W.n).surjective y
    change W.chart (Fin.append x z ∘ Fin.cast (Nat.zero_add W.n).symm) j =
      (orderedProductChart (NativePacketCut.empty R P.field.complexEmbedding).chart W.chart) (Fin.append x z) (u, j)
    have hz : Fin.append x z ∘ Fin.cast (Nat.zero_add W.n).symm = z := by
      funext i
      have h : Fin.cast (Nat.zero_add W.n).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
      simp only [Function.comp_apply, h, Fin.append_right]
    rw [hz]
    change W.chart z j = ((NativePacketCut.empty R P.field.complexEmbedding).chart ⊗ₖ W.chart)
      ((Fin.appendEquiv 0 W.n).symm (Fin.appendEquiv 0 W.n (x, z))) (u, j)
    rw [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
    change W.chart z j = emptyPacketChart x u * W.chart z j
    simp [emptyPacketChart]
  have hT : W.chart * (1 : Matrix W.X W.X ℂ) * W.chartᴴ ∈ nativeSpan R W.word W.word W.cur W.cur := by
    rw [Matrix.mul_one]; exact W.proj
  exact mem_nativeSpan_of_recast rfl (Nat.zero_add W.n) rfl (append_elim0 W.word Fin.elim0) rfl
    (append_elim0 W.cur 0) (Equiv.refl _) (Equiv.uniqueProd W.X Unit) (by ext x i; rfl) hchart hT

/-- The left unitor is an isometry. -/
theorem lunit_iso (W : NativeObject R) : (lunit W)ᴴ * lunit W = 1 := by
  have e : ((1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) id)ᴴ *
      (1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    change (1 : Matrix W.X W.X ℂ).submatrix id (Equiv.uniqueProd W.X Unit) *
      (1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) id = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  exact e

/-- The left unitor is a coisometry. -/
theorem lunit_coiso (W : NativeObject R) : lunit W * (lunit W)ᴴ = 1 := by
  have e : (1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) id *
      ((1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) id)ᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    change (1 : Matrix W.X W.X ℂ).submatrix (Equiv.uniqueProd W.X Unit) (Equiv.refl _) *
      (1 : Matrix W.X W.X ℂ).submatrix (Equiv.refl _) (Equiv.uniqueProd W.X Unit) = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]
  exact e

end NativeObject

end SymPlGH.Even.Support
