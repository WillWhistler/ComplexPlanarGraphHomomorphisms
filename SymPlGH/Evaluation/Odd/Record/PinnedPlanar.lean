module

public import SymPlGH.Evaluation.Odd.Record.MaskedRoot
public import SymPlGH.Evaluation.Odd.Record.KernelOneValue
public import SymPlGH.Evaluation.Odd.Record.TwistMembership
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.LetterFrobeniusPhys
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# Physical maps at fixed leg values

Lemmas 15.17 and 17.24 (the records closed under products, identification, permutation, summation and pinning),
Lemmas 13.19 and 15.19.

A map is *physical at fixed leg values* (`PinHolds`) when it is zero or a multiple of the value, at one tuple of leg
values, of a planar map with free code legs over given generators `X` (`PlanarHolds`): the labels of the record
terms and of the readers are read on code legs pinned at their codes. For opened maps this is `OPinHolds`.

* Closure: products, tensor products with the identity of a word on the right and with a map without legs on the
  left, scalar multiples, reassociation, and the node rules of the reference tree (`pinHolds_atUnit`,
  `pinHolds_leftExtend`, `pinHolds_compNode`, `pinHolds_tensorConj`, `pinHolds_tensorNode`); for opened maps
  composition, tensor product and transport (`opinHolds_ocomp`, `opinHolds_otensor`, `opinHolds_ocast`).
* The record maps: identities, cups and caps with their adjoints, readers, and the terms of the record at their
  labels (`opinHolds_termOf`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Group G] {readers : Fin n → ℕ}

/-- No mask inverts nothing. -/
theorem invAt_false : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
    invAt e (fun _ => false) ℓ = ℓ
  | _, _, coupon _, _ => rfl
  | _, _, id _, _ => rfl
  | _, _, read _, _ => rfl
  | _, _, comp f g, ℓ => by
    change (invIf false ℓ.1, invAt f (fun _ => false) ℓ.2.1, invAt g (fun _ => false) ℓ.2.2) = ℓ
    rw [invAt_false f, invAt_false g]
    rfl
  | _, _, tensor f g, ℓ => by
    change (invIf false ℓ.1, invAt f (fun _ => false) ℓ.2.1, invAt g (fun _ => false) ℓ.2.2) = ℓ
    rw [invAt_false f, invAt_false g]
    rfl

end Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

variable (CL : RecordCodeLegs R laws q) (X : LegGens R q)

/-- **A map physical at fixed leg values** (Lemma 17.24, pins): zero, or a multiple of the value at one tuple of leg
values of a planar map with free code legs over the generators `X`. -/
def PinHolds {s t : Shape R.letters} (M : Matrix ⟦t⟧ ⟦s⟧ L.K) : Prop :=
  M = 0 ∨ ∃ (c : L.K) (m : ℕ) (T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) (x : Fin m → Fin q),
    PlanarHolds R laws CL X T ∧ M = c • T x

/-- **An opened map physical at fixed leg values.** -/
abbrev OPinHolds {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  PinHolds CL X (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v)) f

namespace PinHolds

variable {CL X}

/-- The zero map is pinned physical. -/
theorem zero {s t : Shape R.letters} : PinHolds CL X (0 : Matrix ⟦t⟧ ⟦s⟧ L.K) := Or.inl rfl

/-- The value of a planar map at fixed leg values. -/
theorem of_planar {m : ℕ} {s t : Shape R.letters} {T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : PlanarHolds R laws CL X T) (x : Fin m → Fin q) : PinHolds CL X (T x) :=
  Or.inr ⟨1, m, T, x, h, (one_smul _ _).symm⟩

/-- A planar map without legs. -/
theorem planar0 {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : PlanarHolds R laws CL X (m := 0) fun _ => M) : PinHolds CL X M :=
  of_planar h Fin.elim0

/-- **A labelled map of the calculus of code legs at one label**: its planar map at the code legs of the label. -/
theorem of_holds {σ : LabShape R.letters} {s t : Shape R.letters}
    {T : LabShape.Idx R.Perms R.readerCount σ → Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : (legCalculus R laws CL X).Holds T) (ℓ : LabShape.Idx R.Perms R.readerCount σ) : PinHolds CL X (T ℓ) := by
  obtain ⟨T', hT', e, -⟩ := h
  rw [e ℓ]
  exact of_planar hT' _

/-- Pinned physical maps are closed under scalar multiplication. -/
theorem smul {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K} (c : L.K) (h : PinHolds CL X M) :
    PinHolds CL X (c • M) := by
  rcases h with rfl | ⟨d, m, T, x, hT, rfl⟩
  · exact Or.inl (smul_zero c)
  · exact Or.inr ⟨c * d, m, T, x, hT, by rw [smul_smul]⟩

/-- Pinned physical maps are closed under composition. -/
theorem mul {s t r : Shape R.letters} {M : Matrix ⟦r⟧ ⟦t⟧ L.K} {N : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (hM : PinHolds CL X M) (hN : PinHolds CL X N) : PinHolds CL X (M * N) := by
  rcases hM with rfl | ⟨c, m, T, x, hT, rfl⟩
  · exact Or.inl (Matrix.zero_mul N)
  rcases hN with rfl | ⟨d, m', S, y, hS, rfl⟩
  · exact Or.inl (Matrix.mul_zero _)
  refine Or.inr ⟨c * d, m + m', _, Fin.append x y, PlanarHolds.mul T S hT hS, ?_⟩
  simp only [Fin.append_left, Fin.append_right, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm c d]

/-- A pinned physical map stays pinned physical when tensored with the identity of a word. -/
theorem kron_one {s t : Shape R.letters} {w : List (Fin R.letters)} {M : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : PinHolds CL X M) :
    PinHolds CL X (s := .prod s (.word w)) (t := .prod t (.word w))
      (M ⊗ₖ (1 : Matrix ⟦.word w⟧ ⟦.word w⟧ L.K)) := by
  rcases h with rfl | ⟨c, m, T, x, hT, rfl⟩
  · exact Or.inl (Matrix.zero_kronecker _)
  · exact Or.inr ⟨c, m, _, x, PlanarHolds.kron_one T hT, Matrix.smul_kronecker c (T x) _⟩

/-- The Kronecker product of a planar map with no legs and a pinned physical map is pinned physical.
-/
theorem const_kron {s t s' t' : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K} {N : Matrix ⟦t'⟧ ⟦s'⟧ L.K}
    (hM : PlanarHolds R laws CL X (m := 0) fun _ => M) (hN : PinHolds CL X N) :
    PinHolds CL X (s := .prod s s') (t := .prod t t') (M ⊗ₖ N) := by
  rcases hN with rfl | ⟨c, m, T, x, hT, rfl⟩
  · exact Or.inl (Matrix.kronecker_zero _)
  · exact Or.inr ⟨c, m, _, x, PlanarHolds.const_kron M T hM hT, Matrix.kronecker_smul c M (T x)⟩

/-- A planar map with no legs composed with a pinned physical map is pinned physical. -/
theorem const_mul {s t r : Shape R.letters} {M : Matrix ⟦r⟧ ⟦t⟧ L.K} {N : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (hM : PlanarHolds R laws CL X (m := 0) fun _ => M) (hN : PinHolds CL X N) : PinHolds CL X (M * N) :=
  mul (planar0 hM) hN

/-- A pinned physical map composed with a planar map with no legs is pinned physical. -/
theorem mul_const {s t r : Shape R.letters} {M : Matrix ⟦r⟧ ⟦t⟧ L.K} {N : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (hM : PinHolds CL X M) (hN : PlanarHolds R laws CL X (m := 0) fun _ => N) : PinHolds CL X (M * N) :=
  mul hM (planar0 hN)

/-- Reindexing the rows by the inverse associator. -/
theorem rows_assoc_symm {a b c s : Shape R.letters} {M : Matrix ⟦.prod (.prod a b) c⟧ ⟦s⟧ L.K}
    (h : PinHolds CL X M) : PinHolds CL X (s := s) (t := .prod a (.prod b c))
      (M.submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id) := by
  rw [submatrix_rows_eq M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm]
  exact const_mul PlanarHolds.assoc_symm h

/-- Reindexing the rows by the associator. -/
theorem rows_assoc {a b c s : Shape R.letters} {M : Matrix ⟦.prod a (.prod b c)⟧ ⟦s⟧ L.K}
    (h : PinHolds CL X M) : PinHolds CL X (s := s) (t := .prod (.prod a b) c)
      (M.submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧) id) := by
  rw [submatrix_rows_eq' M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)]
  exact const_mul PlanarHolds.assoc h

/-- Reindexing the columns by the inverse associator. -/
theorem cols_assoc {a b c s : Shape R.letters} {M : Matrix ⟦s⟧ ⟦.prod (.prod a b) c⟧ L.K}
    (h : PinHolds CL X M) : PinHolds CL X (s := .prod a (.prod b c)) (t := s)
      (M.submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm) := by
  rw [submatrix_cols_eq M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm]
  exact mul_const h PlanarHolds.assoc

/-- Reindexing the columns by the associator. -/
theorem cols_assoc_symm {a b c s : Shape R.letters} {M : Matrix ⟦s⟧ ⟦.prod a (.prod b c)⟧ L.K}
    (h : PinHolds CL X M) : PinHolds CL X (s := .prod (.prod a b) c) (t := s)
      (M.submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)) := by
  rw [submatrix_cols_eq' M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)]
  exact mul_const h PlanarHolds.assoc_symm

end PinHolds

open PinHolds

variable {CL X}

/-! ## The node rules of the reference tree -/

/-- **The value at the unit of a physical map is physical**: the composite with `η ⊗ I`. -/
theorem pinHolds_atUnit {sV sY : Shape R.letters} {M : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    (h : PinHolds CL X M) :
    PinHolds CL X (s := .prod .ref sY) (t := .prod .ref sV) (atUnit (R.regAlgebra laws) M) := by
  rw [atUnit_eq_mul]
  exact mul_const h (PlanarHolds.const_kron _ _ (PlanarHolds.base _ RecordBase.unit) PlanarHolds.one)

/-- **The extension on the left of a physical map is physical**: `(m ⊗ I)(I ⊗ X)`. -/
theorem pinHolds_leftExtend {sV sY : Shape R.letters} {M : Matrix ⟦.prod .ref sV⟧ ⟦.prod .ref sY⟧ L.K}
    (h : PinHolds CL X M) :
    PinHolds CL X (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sV) (leftExtend (R.regAlgebra laws) M) := by
  have e : leftExtend (R.regAlgebra laws) M = ((R.regAlgebra laws).mul ⊗ₖ (1 : Matrix ⟦sV⟧ ⟦sV⟧ L.K)) *
      (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ M).submatrix (Equiv.prodAssoc R.Reg R.Reg ⟦sV⟧) id).submatrix id
        (Equiv.prodAssoc R.Reg R.Reg ⟦sY⟧) := by
    rw [leftExtend_eq_mul, Matrix.submatrix_submatrix]
    rfl
  rw [e]
  exact const_mul (PlanarHolds.const_kron _ _ (PlanarHolds.base _ RecordBase.mul) PlanarHolds.one)
    (cols_assoc_symm (rows_assoc (const_kron (PlanarHolds.one (s := .ref)) h)))

/-- **The composition rule of physical maps is physical**: `Z (I ⊗ atUnit M)`. -/
theorem pinHolds_compNode {sW sV sY : Shape R.letters}
    {Z : Matrix ⟦.prod .ref sW⟧ ⟦.prod (.prod .ref .ref) sV⟧ L.K}
    {M : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    (hZ : PinHolds CL X Z) (hM : PinHolds CL X M) :
    PinHolds CL X (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sW) (compNode (R.regAlgebra laws) Z M) := by
  have e : compNode (R.regAlgebra laws) Z M = Z *
      (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ atUnit (R.regAlgebra laws) M).submatrix
        (Equiv.prodAssoc R.Reg R.Reg ⟦sV⟧) id).submatrix id (Equiv.prodAssoc R.Reg R.Reg ⟦sY⟧) := by
    rw [compNode_eq_mul, Matrix.submatrix_submatrix]
    rfl
  rw [e]
  exact mul hZ (cols_assoc_symm (rows_assoc (const_kron (PlanarHolds.one (s := .ref)) (pinHolds_atUnit hM))))

/-- **The second branch carried past a word, for physical maps, is physical.** -/
theorem pinHolds_tensorConj {sV sY sY' : Shape R.letters} {wV' : List (Fin R.letters)}
    (PY : RefPassage R.Reg ⟦sY⟧ L.K)
    (c : PlanarHolds R laws CL X (m := 0) (s := .prod .ref sY) (t := .prod sY .ref) fun _ => PY.c)
    (cinv : PlanarHolds R laws CL X (m := 0) (s := .prod sY .ref) (t := .prod .ref sY) fun _ => PY.cinv)
    {Z : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    {M : Matrix ⟦.prod .ref (.word wV')⟧ ⟦.prod (.prod .ref .ref) sY'⟧ L.K}
    (hZ : PinHolds CL X Z) (hM : PinHolds CL X M) :
    PinHolds CL X (s := .prod .ref (.prod sY sY')) (t := .prod .ref (.prod sV (.word wV')))
      (tensorConj (R.regAlgebra laws) PY Z M) := by
  rw [tensorConj_eq_mul]
  have hA := cols_assoc (rows_assoc_symm (kron_one (w := wV')
    (mul_const (r := .prod .ref sV) (t := .prod .ref sY) (s := .prod sY .ref) (pinHolds_atUnit hZ) cinv)))
  have hB := const_kron (s := sY) (t := sY) (s' := .prod .ref sY') (t' := .prod .ref (.word wV'))
    PlanarHolds.one (pinHolds_atUnit hM)
  have hC : PlanarHolds R laws CL X (m := 0) (s := .prod .ref (.prod sY sY')) (t := .prod sY (.prod .ref sY'))
      fun _ => (PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)).submatrix (Equiv.prodAssoc ⟦sY⟧ R.Reg ⟦sY'⟧).symm
        (Equiv.prodAssoc R.Reg ⟦sY⟧ ⟦sY'⟧).symm := by
    have h1 : PlanarHolds R laws CL X (m := 0) (s := .prod (.prod .ref sY) sY') (t := .prod (.prod sY .ref) sY')
        fun _ => PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K) := PlanarHolds.const_kron _ _ c PlanarHolds.one
    have e : (PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)).submatrix (Equiv.prodAssoc ⟦sY⟧ R.Reg ⟦sY'⟧).symm
        (Equiv.prodAssoc R.Reg ⟦sY⟧ ⟦sY'⟧).symm =
        (1 : Matrix ⟦.prod (.prod sY .ref) sY'⟧ ⟦.prod (.prod sY .ref) sY'⟧ L.K).submatrix
          (Equiv.prodAssoc ⟦sY⟧ R.Reg ⟦sY'⟧).symm id * (PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)) *
        (1 : Matrix ⟦.prod (.prod .ref sY) sY'⟧ ⟦.prod (.prod .ref sY) sY'⟧ L.K).submatrix id
          (Equiv.prodAssoc R.Reg ⟦sY⟧ ⟦sY'⟧).symm := submatrix_eq_mul _ _ _
    rw [e]
    exact PlanarHolds.mul_const (PlanarHolds.const_mul PlanarHolds.assoc_symm h1) PlanarHolds.assoc
  exact mul_const (r := .prod .ref (.prod sV (.word wV'))) (t := .prod sY (.prod .ref sY'))
    (s := .prod .ref (.prod sY sY'))
    (mul (r := .prod .ref (.prod sV (.word wV'))) (t := .prod sY (.prod .ref (.word wV')))
      (s := .prod sY (.prod .ref sY')) hA hB) hC

/-- **The tensor rule of physical maps is physical.** -/
theorem pinHolds_tensorNode {sV sY sY' : Shape R.letters} {wV' : List (Fin R.letters)}
    (PY : RefPassage R.Reg ⟦sY⟧ L.K)
    (c : PlanarHolds R laws CL X (m := 0) (s := .prod .ref sY) (t := .prod sY .ref) fun _ => PY.c)
    (cinv : PlanarHolds R laws CL X (m := 0) (s := .prod sY .ref) (t := .prod .ref sY) fun _ => PY.cinv)
    {Z : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    {M : Matrix ⟦.prod .ref (.word wV')⟧ ⟦.prod (.prod .ref .ref) sY'⟧ L.K}
    (hZ : PinHolds CL X Z) (hM : PinHolds CL X M) :
    PinHolds CL X (s := .prod (.prod .ref .ref) (.prod sY sY')) (t := .prod .ref (.prod sV (.word wV')))
      (tensorNode (R.regAlgebra laws) PY Z M) :=
  pinHolds_leftExtend (sV := .prod sV (.word wV')) (sY := .prod sY sY') (pinHolds_tensorConj PY c cinv hZ hM)

/-! ## Opened maps -/

/-- **The composite of physical opened maps is physical.** -/
theorem opinHolds_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : OPinHolds CL X g) (hf : OPinHolds CL X f) : OPinHolds CL X (ocomp laws g f) :=
  pinHolds_compNode (sW := .word w) (sV := .word v) (sY := .word u) hg hf

/-- **The tensor product of physical opened maps is physical.** -/
theorem opinHolds_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'}
    (hf : OPinHolds CL X f) (hg : OPinHolds CL X g) : OPinHolds CL X (otensor laws f g) := by
  have hX := pinHolds_tensorNode (sY := .word u) (sY' := .word u') (sV := .word v) (wV' := v')
    _ (PlanarHolds.base _ (RecordBase.passage u)) (PlanarHolds.base _ (RecordBase.passageInv u)) hf hg
  have e : otensor laws f g =
      (1 : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
        (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) L.K).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) id *
        tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) f g *
        (1 : Matrix ((R.Reg × R.Reg) × (WordIdx R.letterDim u × WordIdx R.letterDim u'))
          ((R.Reg × R.Reg) × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K).submatrix id
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim u u')) :=
    submatrix_eq_mul _ _ _
  rw [e]
  exact mul_const (const_mul (PlanarHolds.base _ (RecordBase.appendRows v v')) hX)
    (PlanarHolds.base _ (RecordBase.appendCols u u'))

/-- Transport of a physical opened map along equalities of its words. -/
theorem opinHolds_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : OPinHolds CL X f) : OPinHolds CL X (ocast R hu hv f) := by
  subst hu hv
  exact hf

/-- Pinned physical opened maps are closed under scalar multiplication. -/
theorem opinHolds_smul {u v : List (Fin R.letters)} (c : L.K) {f : R.OMap u v} (hf : OPinHolds CL X f) :
    OPinHolds CL X (c • f) :=
  hf.smul c

/-- The zero opened map is pinned physical. -/
theorem opinHolds_zero {u v : List (Fin R.letters)} : OPinHolds CL X (0 : R.OMap u v) :=
  PinHolds.zero

/-- **The opened completion of a map between words without legs is physical.** -/
theorem opinHolds_ocomplete {u v : List (Fin R.letters)}
    {M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K}
    (hM : (legCalculus R laws CL X).Holds (σ := .unit) (s := .word u) (t := .word v) fun _ => M) :
    OPinHolds CL X (ocomplete laws M) :=
  of_holds ((legCalculus R laws CL X).holds_completion (sY := .word u) (sV := .word v) (R.regAlgebra laws)
    (legCalculus_base R laws CL RecordBase.mul) _ _ (legCalculus_base R laws CL (RecordBase.passage u))
    (legCalculus_base R laws CL (RecordBase.passageInv v)) hM) ()

/-- **The opened identity of a word is physical.** -/
theorem opinHolds_oid (u : List (Fin R.letters)) : OPinHolds CL X (oid laws u) :=
  opinHolds_ocomplete (legCalculus R laws CL X).one

variable (CL X) in
/-- The cup of a letter is pinned physical. -/
theorem opinHolds_ocup (a : Fin R.letters) : OPinHolds CL X (ocup laws a) :=
  opinHolds_ocomplete (holds_cup R laws CL X a)

variable (CL X) in
/-- The cap of a letter is pinned physical. -/
theorem opinHolds_ocap (a : Fin R.letters) : OPinHolds CL X (ocap laws a) :=
  opinHolds_ocomplete (holds_cap R laws CL X a)

variable (CL X) in
/-- The adjoint of the cup of a letter is pinned physical. -/
theorem opinHolds_oadj_ocup (a : Fin R.letters) : OPinHolds CL X (oadj laws (ocup laws a)) := by
  rw [ocup, oadj_ocomplete]
  exact opinHolds_ocomplete (holds_cupAdj R laws CL X a)

variable (CL X) in
/-- The adjoint of the cap of a letter is pinned physical. -/
theorem opinHolds_oadj_ocap (a : Fin R.letters) : OPinHolds CL X (oadj laws (ocap laws a)) := by
  rw [ocap, oadj_ocomplete]
  exact opinHolds_ocomplete (holds_capAdj R laws CL X a)

variable (CL X) in
/-- **The reader of a letter at a slot is physical**: the labelled reader at the code legs of the slot. -/
theorem opinHolds_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    OPinHolds CL X (oreader laws a i) := by
  have h : PinHolds CL X (s := .prod .ref (.word [a])) (t := .prod .ref (.word [a])) (R.wordReader a i) := by
    rw [← CL.rd_block a i]
    exact of_planar (PlanarHolds.rd a) _
  exact pinHolds_leftExtend (sV := .word [a]) (sY := .word [a]) h

variable (CL X) in
/-- **The term of the record at its labels is physical** (Lemma 17.24: the labels read on code legs). -/
theorem opinHolds_termOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : OPinHolds CL X (termOf R laws e ℓ) := by
  have h := of_holds (holds_term_invAt R laws CL (X := X) e (fun _ => false))
    ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Expr.invAt_false] at h
  exact h

variable (CL X) in
/-- **The terms of the datum with the mirrors of the coupon types are physical** for the datum: its planar maps are
planar maps of the datum (`PlanarHolds.ofMirrors`). -/
theorem opinHolds_termOf_withMirrors {u v : List (Fin R.withMirrors.letters)} (E : Expr R.withMirrors.signature u v)
    (ℓ : Expr.Labels R.withMirrors.Perms R.withMirrors.readerCount E) :
    OPinHolds CL X (u := u) (v := v) (termOf R.withMirrors (R.withMirrors_laws laws) E ℓ) := by
  obtain ⟨T', hT', eT, -⟩ := holds_term_invAt R.withMirrors (R.withMirrors_laws laws) CL.toMirrors
    (X := fun _ => False) E (fun _ => false)
  have hval := eT ((Expr.labelsEquiv R.withMirrors.Perms R.withMirrors.readerCount E).symm ℓ)
  rw [Function.comp_apply, Equiv.apply_symm_apply, Expr.invAt_false] at hval
  rw [show termOf R.withMirrors (R.withMirrors_laws laws) E ℓ = recTerm R.withMirrors (R.withMirrors_laws laws) E ℓ
    from rfl, hval]
  exact of_planar (PlanarHolds.ofMirrors CL (fun _ h => h.elim) hT') _

variable (CL X) in
/-- **The adjoint of a term of the record is physical** (Lemma 17.24; reflection takes the adjoint): it is the term
of the adjoint expression in the datum with the mirrors of the coupon types. -/
theorem opinHolds_oadj_termOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : OPinHolds CL X (oadj laws (termOf R laws e ℓ)) := by
  have hg := R.mirrorAdjointsOne_good laws (R.toMirrors e)
  have hX : R.adj (R.termX laws e ℓ) = R.withMirrors.termX (R.withMirrors_laws laws)
      (adjExpr (R.mirrorAdjointsOne laws) (R.toMirrors e) hg)
      (adjLabels (R.mirrorAdjointsOne laws) (R.toMirrors e) hg (R.labelsToMirrors e ℓ)
        (R.adjInnerOne laws (R.toMirrors e) hg)) := by
    rw [← R.termX_toMirrors laws e ℓ]
    exact (R.termX_adjExprOne laws (R.toMirrors e) (R.labelsToMirrors e ℓ)).symm
  change OPinHolds CL X (leftExtend (R.regAlgebra laws) (R.adj (R.termX laws e ℓ)))
  rw [hX]
  exact pinHolds_leftExtend (sV := .word u) (sY := .word v)
    (pinHolds_atUnit (sV := .word u) (sY := .word v) (opinHolds_termOf_withMirrors CL X _ _))

end SymPlGH.Evaluation.Odd.Record
