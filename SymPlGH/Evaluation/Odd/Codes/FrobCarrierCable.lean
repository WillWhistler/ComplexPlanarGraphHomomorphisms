module

public import SymPlGH.Evaluation.Odd.Codes.FrobDiagCat
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.OrderedCablePassageUnitarity
public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# The cable of a carrier over the words of the codes

Lemma 13.19 (the passages `c_Y` of the codes through a letter `Y`, natural for the products, the units and
the crossings of the codes): a carrier passed by the codes passes every word, letter by letter, and its cable passes
every code diagram.

* `FrobCodeFamily.Carrier.cable`: the cable of a carrier over a word; unitary (`cable_unitary`); on one and two letters
  the passages of the codes (`cable_single`, `cable_double`); split at an append (`cable_append`).
* `Carrier.cable_natural`: **the cable passes every code diagram**, by induction on the code diagrams: the products, the
  units and the projections of the codes pass by the passage laws, the crossings by the braid of the carrier with the
  crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Passages

variable {Y U U' V V' W : Type} [Fintype Y]

/-- A passage natural for a map stays natural with the target reindexed. -/
theorem _root_.SymPlGH.CopyPartition.MatrixPassNatural.submatrix_target [DecidableEq Y] [Fintype U] [Fintype V]
    [Fintype V'] {source : Matrix (Y × U) (U × Y) ℂ}
    {target : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ} (h : MatrixPassNatural source target M) (e' : V' ≃ V) :
    MatrixPassNatural source
      (target.submatrix (Equiv.prodCongr (Equiv.refl Y) e') (Equiv.prodCongr e' (Equiv.refl Y)))
      (M.submatrix e' id) := by
  unfold MatrixPassNatural at h ⊢
  have h1 : M.submatrix e' id ⊗ₖ (1 : Matrix Y Y ℂ) =
      (M ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodCongr e' (Equiv.refl Y)) id := by
    ext ⟨a, y⟩ ⟨b, z⟩
    rfl
  have h2 : (1 : Matrix Y Y ℂ) ⊗ₖ M.submatrix e' id =
      ((1 : Matrix Y Y ℂ) ⊗ₖ M).submatrix (Equiv.prodCongr (Equiv.refl Y) e') id := by
    ext ⟨y, a⟩ ⟨z, b⟩
    rfl
  rw [h1, h2, submatrix_mul_equiv, ← submatrix_id_id source, ← submatrix_mul _ _ _ id _ Function.bijective_id, h]

/-- A passage natural for a map stays natural with the source reindexed. -/
theorem _root_.SymPlGH.CopyPartition.MatrixPassNatural.submatrix_source [DecidableEq Y] [Fintype U] [Fintype U']
    [Fintype V] {source : Matrix (Y × U) (U × Y) ℂ}
    {target : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ} (h : MatrixPassNatural source target M) (e : U' ≃ U) :
    MatrixPassNatural (source.submatrix (Equiv.prodCongr (Equiv.refl Y) e) (Equiv.prodCongr e (Equiv.refl Y))) target
      (M.submatrix id e) := by
  unfold MatrixPassNatural at h ⊢
  have h1 : M.submatrix id e ⊗ₖ (1 : Matrix Y Y ℂ) =
      (M ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (Equiv.prodCongr e (Equiv.refl Y)) := by
    ext ⟨a, y⟩ ⟨b, z⟩
    rfl
  have h2 : (1 : Matrix Y Y ℂ) ⊗ₖ M.submatrix id e =
      ((1 : Matrix Y Y ℂ) ⊗ₖ M).submatrix id (Equiv.prodCongr (Equiv.refl Y) e) := by
    ext ⟨y, a⟩ ⟨z, b⟩
    rfl
  rw [h1, h2, submatrix_mul_equiv, ← submatrix_id_id target, ← submatrix_mul _ _ _ id _ Function.bijective_id, h]

/-- The successive passage with the passage of the empty word. -/
theorem successiveCablePassage_unitCarrierPassage [DecidableEq Y] (R : Matrix (Y × U) (U × Y) ℂ) :
    successiveCablePassage R (unitCarrierPassage (H := Y)) =
      R.submatrix (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodPUnit U))
        (Equiv.prodCongr (Equiv.prodPUnit U) (Equiv.refl Y)) := by
  ext ⟨y, a, ⟨⟩⟩ ⟨⟨b, ⟨⟩⟩, z⟩
  simp [successiveCablePassage, passageBlock, Matrix.mul_apply, unitCarrierPassage, Matrix.one_apply]

/-- The passage of the empty word followed by a passage. -/
theorem unitCarrierPassage_successiveCablePassage [DecidableEq Y] (R : Matrix (Y × U) (U × Y) ℂ) :
    successiveCablePassage (unitCarrierPassage (H := Y)) R =
      R.submatrix (Equiv.prodCongr (Equiv.refl Y) (Equiv.uniqueProd U Unit))
        (Equiv.prodCongr (Equiv.uniqueProd U Unit) (Equiv.refl Y)) := by
  ext ⟨y, ⟨⟩, a⟩ ⟨⟨⟨⟩, b⟩, z⟩
  simp [successiveCablePassage, passageBlock, Matrix.mul_apply, unitCarrierPassage, Matrix.one_apply]

/-- The successive passages are associative. -/
theorem successiveCablePassage_assoc (A : Matrix (Y × U) (U × Y) ℂ) (B : Matrix (Y × V) (V × Y) ℂ)
    (C : Matrix (Y × W) (W × Y) ℂ) :
    successiveCablePassage A (successiveCablePassage B C) =
      (successiveCablePassage (successiveCablePassage A B) C).submatrix
        (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodAssoc U V W).symm)
        (Equiv.prodCongr (Equiv.prodAssoc U V W).symm (Equiv.refl Y)) := by
  ext ⟨y, a, b, c⟩ ⟨⟨a', b', c'⟩, z⟩
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id_eq, Equiv.prodAssoc_symm_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The successive passage with a reindexed second passage. -/
theorem successiveCablePassage_submatrix (A : Matrix (Y × U) (U × Y) ℂ) (B : Matrix (Y × V) (V × Y) ℂ)
    (e : V' ≃ V) :
    successiveCablePassage A (B.submatrix (Equiv.prodCongr (Equiv.refl Y) e) (Equiv.prodCongr e (Equiv.refl Y))) =
      (successiveCablePassage A B).submatrix (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodCongr (Equiv.refl U) e))
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl U) e) (Equiv.refl Y)) := by
  ext ⟨y, a, b⟩ ⟨⟨a', b'⟩, z⟩
  rfl

end Passages

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

namespace Carrier

variable (V : F.Carrier Y)

/-- **The cable of a carrier over a word** (Lemma 13.19): the carrier passes the letters of the word
from the last to the
first. -/
def cable : ∀ w : List σ, Matrix (Y × F.word w) (F.word w × Y) ℂ
  | [] => unitCarrierPassage (H := Y)
  | s :: w => successiveCablePassage (V.pass s) (cable w)

/-- The cable of a carrier over the empty word is the unit carrier passage. -/
theorem cable_nil : V.cable [] = unitCarrierPassage (H := Y) := rfl

/-- The cable of a carrier over `s :: w` is the successive cable of the passage of `s` and the
    cable over `w`. -/
theorem cable_cons (s : σ) (w : List σ) : V.cable (s :: w) = successiveCablePassage (V.pass s) (V.cable w) := rfl

/-- **The cable of a carrier is unitary.** -/
theorem cable_unitary : ∀ w : List σ, (V.cable w)ᴴ * V.cable w = 1 ∧ V.cable w * (V.cable w)ᴴ = 1
  | [] => unitCarrierPassage_unitary
  | s :: w => successiveCablePassage_unitary (V.pass s) (V.cable w) (V.laws s).iso (V.laws s).coiso
      (cable_unitary w).1 (cable_unitary w).2

/-- The cable over one letter is the passage of its code. -/
theorem cable_single (s : σ) :
    V.cable [s] = (V.pass s).submatrix (Equiv.prodCongr (Equiv.refl Y) (wordOne (fun t => (F.code t).H) s))
      (Equiv.prodCongr (wordOne (fun t => (F.code t).H) s) (Equiv.refl Y)) :=
  successiveCablePassage_unitCarrierPassage (V.pass s)

/-- The cable over two letters is the successive passage of their codes. -/
theorem cable_double (s t : σ) :
    V.cable [s, t] = (successiveCablePassage (V.pass s) (V.pass t)).submatrix
      (Equiv.prodCongr (Equiv.refl Y) (wordTwo (fun u => (F.code u).H) s t))
      (Equiv.prodCongr (wordTwo (fun u => (F.code u).H) s t) (Equiv.refl Y)) :=
  (congrArg (successiveCablePassage (V.pass s)) (successiveCablePassage_unitCarrierPassage (V.pass t))).trans
    (successiveCablePassage_submatrix _ _ _)

/-- **The cable over appended words is the successive cable.** -/
theorem cable_append : ∀ u v : List σ,
    V.cable (u ++ v) = (successiveCablePassage (V.cable u) (V.cable v)).submatrix
      (Equiv.prodCongr (Equiv.refl Y) (wordAppend (fun t => (F.code t).H) u v))
      (Equiv.prodCongr (wordAppend (fun t => (F.code t).H) u v) (Equiv.refl Y))
  | [], v => by
      show V.cable v = (successiveCablePassage (unitCarrierPassage (H := Y)) (V.cable v)).submatrix
        (Equiv.prodCongr (Equiv.refl Y) (Equiv.uniqueProd (F.word v) Unit).symm)
        (Equiv.prodCongr (Equiv.uniqueProd (F.word v) Unit).symm (Equiv.refl Y))
      rw [unitCarrierPassage_successiveCablePassage, submatrix_submatrix]
      ext ⟨y, a⟩ ⟨b, z⟩
      rfl
  | s :: u, v => by
      have h1 := congrArg (successiveCablePassage (V.pass s)) (cable_append u v)
      rw [successiveCablePassage_submatrix, successiveCablePassage_assoc, submatrix_submatrix] at h1
      refine h1.trans ?_
      ext ⟨y, a⟩ ⟨b, z⟩
      rfl

/-- **The cable of a carrier passes every code diagram** (Lemma 13.19). -/
theorem cable_natural {u v : List σ} {f : Matrix (F.word v) (F.word u) ℂ} (hf : F.IsDiagram f) :
    MatrixPassNatural (V.cable u) (V.cable v) f := by
  induction hf with
  | mul s =>
      rw [V.cable_single, V.cable_double]
      exact MatrixPassNatural.reindex
        (MatrixPassNatural.mul (MatrixPassNatural.mul (V.laws s).support (V.laws s).mul)
          (MatrixPassNatural.kronecker (V.laws s).support (V.laws s).support))
        (wordTwo (fun t => (F.code t).H) s s) (wordOne (fun t => (F.code t).H) s)
  | unit s =>
      rw [V.cable_single]
      exact MatrixPassNatural.submatrix_target (MatrixPassNatural.mul (V.laws s).support (V.laws s).unit)
        (wordOne (fun t => (F.code t).H) s)
  | proj s =>
      rw [V.cable_single]
      exact MatrixPassNatural.reindex (V.laws s).support (wordOne (fun t => (F.code t).H) s)
        (wordOne (fun t => (F.code t).H) s)
  | cross s t =>
      rw [V.cable_double, V.cable_double]
      exact MatrixPassNatural.reindex
        (MatrixPassNatural.mul ((probeHalfBraid_iff_cableNatural _ _ _).mp (V.braid s t))
          (MatrixPassNatural.kronecker (V.laws s).support (V.laws t).support))
        (wordTwo (fun u => (F.code u).H) s t) (wordTwo (fun u => (F.code u).H) t s)
  | empty => exact MatrixPassNatural.one _
  | zero => exact MatrixPassNatural.zero
  | comp _ _ ihf ihg => exact MatrixPassNatural.mul ihg ihf
  | @kron v w v' w' f g _ _ ihf ihg =>
      rw [V.cable_append, V.cable_append]
      exact MatrixPassNatural.reindex (MatrixPassNatural.kronecker ihf ihg)
        (wordAppend (fun t => (F.code t).H) w w') (wordAppend (fun t => (F.code t).H) v v')
  | adjoint _ ih => exact MatrixPassNatural.adjoint ih (V.cable_unitary _).2 (V.cable_unitary _).1
  | add _ _ ihf ihg => exact MatrixPassNatural.add ihf ihg
  | smul c _ ih => exact MatrixPassNatural.smul c ih

end Carrier

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
