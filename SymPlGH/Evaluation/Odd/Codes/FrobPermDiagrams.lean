module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedReaders

/-!
# The permutation diagrams of a family of Frobenius codes

Lemma 13.27 (the slot permutations act on the frame by crossing the slots of one sort).

A bijection of the places of two words that keeps the letters is drawn by crossings alone: the letter at the first
place of the target is crossed to the front of the source (`toFront`), and the rest is drawn on the remaining places
(`permDiag`). Read in coordinates, the diagram permutes the entries of the points literally (`Coords.read_permDiag`),
so it depends on the bijection alone.

* `eraseIdxEquiv`: the places of a word with a place erased, as the other places of the word;
* `frontMove`, `permEquiv`: the points of a word with an entry moved to the front, and permuted by places;
* `toFront`, `permDiag`: the diagrams; `Coords.read_toFront`, `Coords.read_permDiag`: their readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix

/-! ## Places -/

section Places

variable {σ : Type}

/-- **The places of a word with a place erased are the other places of the word.** -/
def eraseIdxEquiv (u : List σ) (j : Fin u.length) : Fin (u.eraseIdx j).length ≃ {p : Fin u.length // p ≠ j} where
  toFun k := ⟨⟨if (k : ℕ) < j then k else k + 1, by
      have hk := k.isLt
      have hl : (u.eraseIdx j).length = u.length - 1 := List.length_eraseIdx_of_lt j.isLt
      split_ifs <;> omega⟩, fun h => by
    have := Fin.val_eq_of_eq h
    dsimp only at this
    split_ifs at this <;> omega⟩
  invFun p := ⟨if (p.1 : ℕ) < j then p.1 else p.1 - 1, by
    have hp := p.1.isLt
    have hne : (p.1 : ℕ) ≠ j := fun h => p.2 (Fin.ext h)
    have hl : (u.eraseIdx j).length = u.length - 1 := List.length_eraseIdx_of_lt j.isLt
    split_ifs <;> omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv p := by
    have hne : (p.1 : ℕ) ≠ j := fun h => p.2 (Fin.ext h)
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

/-- The letter of a word with a place erased at a place is the letter of the word at that other place. -/
theorem get_eraseIdx (u : List σ) (j : Fin u.length) (k : Fin (u.eraseIdx j).length) :
    (u.eraseIdx j).get k = u.get (eraseIdxEquiv u j k).1 := by
  simp only [List.get_eq_getElem, eraseIdxEquiv, Equiv.coe_fn_mk]
  rw [List.getElem_eraseIdx]
  split <;> rfl

/-- The places other than the first of a word with a first letter. -/
def succEquiv (n : ℕ) : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} where
  toFun k := ⟨k.succ, Fin.succ_ne_zero k⟩
  invFun i := i.1.pred i.2
  left_inv k := Fin.pred_succ k
  right_inv i := Subtype.ext (Fin.succ_pred i.1 i.2)

/-- **The rest of a bijection of places**: the bijection of the places other than the first of the target with the
places other than the image of the first in the source. -/
def restPerm {d : σ} {v u : List σ} (π : Fin (d :: v).length ≃ Fin u.length) :
    Fin v.length ≃ Fin (u.eraseIdx (π 0)).length :=
  (succEquiv v.length).trans ((π.subtypeEquiv (p := fun i => i ≠ 0) (q := fun p => p ≠ π 0)
    fun _ => π.injective.ne_iff.symm).trans (eraseIdxEquiv u (π 0)).symm)

/-- The first component of the erased index of the rest permutation at `i` is `π i.succ`. -/
theorem eraseIdxEquiv_restPerm {d : σ} {v u : List σ} (π : Fin (d :: v).length ≃ Fin u.length) (i : Fin v.length) :
    (eraseIdxEquiv u (π 0) (restPerm π i)).1 = π i.succ := by
  simp [restPerm, succEquiv]

/-- The rest of a bijection of places keeping the letters keeps the letters. -/
theorem get_restPerm {d : σ} {v u : List σ} (π : Fin (d :: v).length ≃ Fin u.length)
    (h : ∀ i, u.get (π i) = (d :: v).get i) (i : Fin v.length) :
    (u.eraseIdx (π 0)).get (restPerm π i) = v.get i := by
  rw [get_eraseIdx, eraseIdxEquiv_restPerm, h]
  rfl

/-- The letter at the image of the first place is the first letter of the target. -/
theorem front_eq {d : σ} {v u : List σ} (π : Fin (d :: v).length ≃ Fin u.length)
    (h : ∀ i, u.get (π i) = (d :: v).get i) : u.get (π 0) :: u.eraseIdx (π 0) = d :: u.eraseIdx (π 0) :=
  congrArg (· :: u.eraseIdx (π 0)) (h 0)

variable (X : σ → Type)

/-- **The points of a word with the entry at a place moved to the front.** -/
def frontMove : ∀ (u : List σ) (j : Fin u.length), wordOf X u ≃ wordOf X (u.get j :: u.eraseIdx j)
  | _ :: _, ⟨0, _⟩ => Equiv.refl _
  | c :: u, ⟨j + 1, hj⟩ =>
      ((Equiv.refl (X c)).prodCongr (frontMove u ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).trans
        (swapFirst X c (u.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩) (u.eraseIdx j))

/-- **A point of a word is determined by its entries.** -/
theorem entry_injective : ∀ (w : List σ) {u u' : wordOf X w}, entry X w u = entry X w u' → u = u'
  | [], _, _, _ => rfl
  | c :: w, (a, r), (a', r'), h => by
      have h0 : (⟨c, a⟩ : Σ s, X s) = ⟨c, a'⟩ := congrFun h 0
      have hr : r = r' := entry_injective w (funext fun i => congrFun h i.succ)
      rw [eq_of_heq (Sigma.mk.inj h0).2, hr]

/-- The first entry of a point with an entry moved to the front is that entry. -/
theorem entry_frontMove_zero : ∀ (u : List σ) (j : Fin u.length) (x : wordOf X u),
    entry X (u.get j :: u.eraseIdx j) (frontMove X u j x) 0 = entry X u x j
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: u, ⟨j + 1, hj⟩, x => entry_frontMove_zero u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x.2

/-- The entries after the first of a point with an entry moved to the front are the entries at the other places. -/
theorem entry_frontMove_succ : ∀ (u : List σ) (j : Fin u.length) (x : wordOf X u) (k : Fin (u.eraseIdx j).length),
    entry X (u.get j :: u.eraseIdx j) (frontMove X u j x) k.succ = entry X u x (eraseIdxEquiv u j k).1
  | c :: u, ⟨0, _⟩, x, k => by
      show entry X (c :: u) x k.succ = entry X (c :: u) x _
      congr 1
  | c :: u, ⟨j + 1, hj⟩, x, k => by
      refine Fin.cases ?_ (fun k' => ?_) k
      · show (⟨c, x.1⟩ : Σ s, X s) = entry X (c :: u) x _
        have h0 : (eraseIdxEquiv (c :: u) ⟨j + 1, hj⟩ (0 : Fin ((u.eraseIdx j).length + 1))).1 = 0 := rfl
        rw [h0]
        rfl
      · have ih := entry_frontMove_succ u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x.2 k'
        show entry X (u.get ⟨j, _⟩ :: u.eraseIdx j) (frontMove X u ⟨j, _⟩ x.2) k'.succ = _
        rw [ih]
        have hk : (eraseIdxEquiv (c :: u) ⟨j + 1, hj⟩ k'.succ).1 =
            (eraseIdxEquiv u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k').1.succ := by
          apply Fin.ext
          simp only [eraseIdxEquiv, Equiv.coe_fn_mk, Fin.val_succ]
          split_ifs <;> omega
        rw [hk]
        rfl

/-- **The points of a word permuted by places** (a bijection of the places keeping the letters): the entry of the
target at a place is the entry of the source at its image. -/
def permEquiv (u v : List σ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i) :
    wordOf X u ≃ wordOf X v where
  toFun x := pointOf X v (fun i => entry X u x (π i)) fun i => (entry_fst X u x (π i)).trans (h i)
  invFun y := pointOf X u (fun j => entry X v y (π.symm j)) fun j => by
    rw [entry_fst, ← h (π.symm j), Equiv.apply_symm_apply]
  left_inv x := entry_injective X u (funext fun j => by
    rw [entry_pointOf, entry_pointOf, Equiv.apply_symm_apply])
  right_inv y := entry_injective X v (funext fun i => by
    rw [entry_pointOf, entry_pointOf, Equiv.symm_apply_apply])

/-- The entries of a permuted word coordinate are the permuted entries. -/
theorem entry_permEquiv (u v : List σ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i)
    (x : wordOf X u) (i : Fin v.length) : entry X v (permEquiv X u v π h x) i = entry X u x (π i) :=
  congrFun (entry_pointOf X v _ _) i

/-- The entries of a point cast along an equality of words. -/
theorem entry_cast {w w' : List σ} (hw : w = w') (x : wordOf X w) (i : Fin w'.length) :
    entry X w' (Equiv.cast (congrArg (wordOf X) hw) x) i = entry X w x (Fin.cast (congrArg List.length hw).symm i) := by
  subst hw
  rfl

/-- **A permutation by places with a first target place**: the entry at the image of the first place is moved to the
front, and the rest is permuted by the rest of the bijection. -/
theorem permEquiv_cons (u : List σ) (d : σ) (v : List σ) (π : Fin (d :: v).length ≃ Fin u.length)
    (h : ∀ i, u.get (π i) = (d :: v).get i) :
    permEquiv X u (d :: v) π h = (frontMove X u (π 0)).trans
      ((Equiv.cast (congrArg (wordOf X) (front_eq π h))).trans
        ((Equiv.refl (X d)).prodCongr (permEquiv X (u.eraseIdx (π 0)) v (restPerm π) (get_restPerm π h)))) := by
  refine Equiv.ext fun x => entry_injective X (d :: v) (funext fun i => ?_)
  rw [entry_permEquiv]
  refine Fin.cases ?_ (fun i => ?_) i
  · calc entry X u x (π 0)
        = entry X (u.get (π 0) :: u.eraseIdx (π 0)) (frontMove X u (π 0) x) 0 :=
          (entry_frontMove_zero X u (π 0) x).symm
      _ = entry X (d :: u.eraseIdx (π 0)) (Equiv.cast (congrArg (wordOf X)
            (front_eq π h)) (frontMove X u (π 0) x)) 0 :=
          (entry_cast X (front_eq π h) (frontMove X u (π 0) x) 0).symm
  · calc entry X u x (π i.succ)
        = entry X u x (eraseIdxEquiv u (π 0) (restPerm π i)).1 := by rw [eraseIdxEquiv_restPerm]
      _ = entry X (u.get (π 0) :: u.eraseIdx (π 0)) (frontMove X u (π 0) x) (restPerm π i).succ :=
          (entry_frontMove_succ X u (π 0) x _).symm
      _ = entry X (d :: u.eraseIdx (π 0)) (Equiv.cast (congrArg (wordOf X)
            (front_eq π h)) (frontMove X u (π 0) x)) (restPerm π i).succ :=
          (entry_cast X (front_eq π h) (frontMove X u (π 0) x)
            (restPerm π i).succ).symm
      _ = entry X (u.eraseIdx (π 0)) (Equiv.cast (congrArg (wordOf X)
            (front_eq π h)) (frontMove X u (π 0) x)).2 (restPerm π i) := rfl
      _ = entry X v (permEquiv X (u.eraseIdx (π 0)) v (restPerm π) (get_restPerm π h) (Equiv.cast (congrArg (wordOf X)
            (front_eq π h)) (frontMove X u (π 0) x)).2) i :=
          (entry_permEquiv X _ _ _ _ _ i).symm

end Places

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The crossing of the letter at a place of a word to the front**, past the letters before it. -/
def toFront : ∀ (u : List σ) (j : Fin u.length), (⟨u⟩ : F.Diag) ⟶ ⟨u.get j :: u.eraseIdx j⟩
  | _ :: _, ⟨0, _⟩ => 𝟙 _
  | c :: u, ⟨j + 1, hj⟩ =>
      F.onRest c (toFront u ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ≫
        F.onFirstTwo (u.eraseIdx j) (F.sym c (u.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

/-- **The permutation diagram of a bijection of places keeping the letters**: the letter of the target at its first
place is crossed to the front of the source, and the rest is drawn on the remaining places. -/
def permDiag : ∀ (v u : List σ) (π : Fin v.length ≃ Fin u.length), (∀ i, u.get (π i) = v.get i) →
    ((⟨u⟩ : F.Diag) ⟶ ⟨v⟩)
  | [], u, π, _ => eqToHom (congrArg Diag.mk (List.eq_nil_of_length_eq_zero (by
      have := Fintype.card_congr π
      simp only [Fintype.card_fin, List.length_nil] at this
      exact this.symm)))
  | d :: v, u, π, h =>
      F.toFront u (π 0) ≫ eqToHom (congrArg Diag.mk (front_eq π h)) ≫
        F.onRest d (permDiag v (u.eraseIdx (π 0)) (restPerm π) (get_restPerm π h))

variable {F} (C : F.Coords)

namespace Coords

/-- The reading of the move of a letter to the front is a permutation matrix. -/
theorem read_toFront : ∀ (u : List σ) (j : Fin u.length),
    C.read u (u.get j :: u.eraseIdx j) (F.toFront u j) = ofEquiv (frontMove C.X u j)
  | c :: u, ⟨0, _⟩ => (C.read_id (c :: u)).trans SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl.symm
  | c :: u, ⟨j + 1, hj⟩ => by
      show C.read (c :: u) (u.get ⟨j, _⟩ :: c :: u.eraseIdx j)
        (F.onRest c (F.toFront u ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ≫
          F.onFirstTwo (u.eraseIdx j) (F.sym c (u.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩))) = _
      rw [C.read_comp, C.read_sym_first, C.read_onRest, read_toFront u, wordKron_one_ofEquiv,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- **The permutation diagram reads as the literal permutation of the entries.** -/
theorem read_permDiag : ∀ (v u : List σ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i),
    C.read u v (F.permDiag v u π h) = ofEquiv (permEquiv C.X u v π h)
  | [], u, π, h => by
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by
        have := Fintype.card_congr π
        simp only [Fintype.card_fin, List.length_nil] at this
        exact this.symm)
      subst hu
      show C.read [] [] (eqToHom _) = _
      rw [eqToHom_refl, C.read_id]
      exact (SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl).symm.trans
        (congrArg ofEquiv (Equiv.ext fun _ => rfl))
  | d :: v, u, π, h => by
      show C.read u (d :: v) (F.toFront u (π 0) ≫ eqToHom _ ≫ F.onRest d (F.permDiag v (u.eraseIdx (π 0))
        (restPerm π) (get_restPerm π h))) = _
      rw [C.read_comp, C.read_comp, read_toFront, read_onRest, read_permDiag v, wordKron_one_ofEquiv,
        read_eqToHom C (front_eq π h), SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans, permEquiv_cons]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
