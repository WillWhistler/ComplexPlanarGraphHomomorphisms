module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Codes.FrobPermDiagrams
public import SymPlGH.Evaluation.Odd.Fine.SlotOrderAdjacent

/-!
# The permutations of the old letters read on the tuples (Section 13)

Lemma 13.27 (`α_g` moves factor `i` to `g_s(i)`; the slot permutations act on the frame by crossing
the slots of one sort), Section 13 (a family of COPY codes with magic crossings is a family of codes).

A permutation diagram of a family of Frobenius codes is determined by its bijection of the places, since it reads in
coordinates as the literal permutation of the entries (`Coords.read_permDiag`): the composite of two permutation
diagrams is the permutation diagram of the composite bijection (`FrobCodeFamily.permDiag_comp`), the identity of the
first letter beside a permutation diagram is a permutation diagram (`FrobCodeFamily.onRest_permDiag`), and the
crossing of the first two letters is one (`FrobCodeFamily.onFirstTwo_sym_eq_permDiag`).

For a family `F` of COPY codes and a permutation `π` of `m + 2` slots carrying the sorts `w` to the sorts `w'`
(`w' i = w (π⁻¹ i)`), the permutation diagram of the old words (`CopyFrame.oldPermDiag`) read on the tuples of the
frame is the coherent exchange of `π` between the two orders (`CopyFrame.tmat_oldPermDiag`,
`CodeFamily.orderMat`): both are multiplicative, and on the exchange of two adjacent slots both are the crossing of
the two codes beside the identity of the others (`tmat_swapFront`, `CodeFamily.orderMat_cons_succ`); the exchanges
of adjacent slots generate the permutations. For a slot permutation `g` of the frame on `w` the permutation diagram
of `slotPerm w g` reads as the slot exchange (`CopyFrame.tmat_oldPermDiag_slotPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily Equiv
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ)

/-- **A diagram reading as a literal permutation of the entries is the permutation diagram.** -/
theorem eq_permDiag_of_read (C : Φ.Coords) {u v : List ρ} (f : (⟨u⟩ : Φ.Diag) ⟶ ⟨v⟩)
    (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i) (e : wordOf C.X u ≃ wordOf C.X v)
    (hf : C.read u v f = ofEquiv e) (he : ∀ x i, entry C.X v (e x) i = entry C.X u x (π i)) :
    f = Φ.permDiag v u π h := by
  apply C.read_injective
  rw [hf, Coords.read_permDiag]
  congr 1
  exact Equiv.ext fun x => entry_injective C.X v (funext fun i => by rw [he, entry_permEquiv])

/-- **The composite of two permutation diagrams** is the permutation diagram of the composite bijection. -/
theorem permDiag_comp (u v w : List ρ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i)
    (π' : Fin w.length ≃ Fin v.length) (h' : ∀ i, v.get (π' i) = w.get i) :
    Φ.permDiag v u π h ≫ Φ.permDiag w v π' h' = Φ.permDiag w u (π'.trans π) (fun i => (h (π' i)).trans (h' i)) := by
  obtain ⟨C⟩ := Φ.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, Coords.read_permDiag, Coords.read_permDiag, SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans,
    permEquiv_trans C.X u v w π h π' h' fun i => (h (π' i)).trans (h' i)]
  exact (Coords.read_permDiag C w u _ _).symm

/-- The places of a word with a first letter, the first fixed and the others moved by a bijection. -/
def consPerm (c : ρ) {u v : List ρ} (π : Fin v.length ≃ Fin u.length) :
    Fin (c :: v).length ≃ Fin (c :: u).length where
  toFun := Fin.cases 0 fun i => (π i).succ
  invFun := Fin.cases 0 fun j => (π.symm j).succ
  left_inv i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simp
  right_inv j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp

/-- The cons permutation preserves letters when the inner one does. -/
theorem get_consPerm (c : ρ) {u v : List ρ} (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i) :
    ∀ i, (c :: u).get (consPerm c π i) = (c :: v).get i := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · exact h i

/-- **The identity of the first letter beside a permutation diagram is a permutation diagram.** -/
theorem onRest_permDiag (c : ρ) (u v : List ρ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i) :
    Φ.onRest c (Φ.permDiag v u π h) = Φ.permDiag (c :: v) (c :: u) (consPerm c π) (get_consPerm c π h) := by
  obtain ⟨C⟩ := Φ.nonempty_coords
  refine Φ.eq_permDiag_of_read C _ _ _ ((Equiv.refl _).prodCongr (permEquiv C.X u v π h)) ?_ ?_
  · rw [Coords.read_onRest, Coords.read_permDiag, wordKron_one_ofEquiv]
    congr 1
  · intro x i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · show entry C.X v (permEquiv C.X u v π h x.2) i = entry C.X u x.2 (π i)
      rw [entry_permEquiv]

/-- The exchange of the first two places. -/
def swapTwo (c d : ρ) (w : List ρ) : Fin (d :: c :: w).length ≃ Fin (c :: d :: w).length :=
  Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩

/-- The swap of the first two positions, on values. -/
theorem swapTwo_val (c d : ρ) (w : List ρ) (i : Fin (d :: c :: w).length) :
    ((swapTwo c d w i : Fin (c :: d :: w).length) : ℕ) =
      if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 0 else i := by
  rcases i with ⟨i, hi⟩
  unfold swapTwo
  rw [Equiv.swap_apply_def]
  by_cases h0 : i = 0
  · subst h0
    simp
  · by_cases h1 : i = 1
    · subst h1
      simp
    · rw [ite_eq_right (fun e => h0 (Fin.mk.inj_iff.mp e)), ite_eq_right (fun e => h1 (Fin.mk.inj_iff.mp e))]
      simp [h0, h1]

/-- **The crossing of the first two letters is a permutation diagram.** -/
theorem onFirstTwo_sym_eq_permDiag (c d : ρ) (w : List ρ) (h : ∀ i, (c :: d :: w).get (swapTwo c d w i) =
    (d :: c :: w).get i) :
    Φ.onFirstTwo w (Φ.sym c d) = Φ.permDiag (d :: c :: w) (c :: d :: w) (swapTwo c d w) h := by
  obtain ⟨C⟩ := Φ.nonempty_coords
  refine Φ.eq_permDiag_of_read C _ _ _ (swapFirst C.X c d w) (Coords.read_sym_first C c d w) ?_
  intro x i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · show entry C.X w x.2.2 i = entry C.X (c :: d :: w) x (Equiv.swap ⟨0, _⟩ ⟨1, _⟩ i.succ.succ)
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => by simp [Fin.ext_iff] at e) (fun e => by simp [Fin.ext_iff] at e)]
      rfl

/-- Permutation diagrams along equal permutations are equal. -/
theorem permDiag_congr {u v : List ρ} {π π' : Fin v.length ≃ Fin u.length} (e : π = π')
    (h : ∀ i, u.get (π i) = v.get i) (h' : ∀ i, u.get (π' i) = v.get i) :
    Φ.permDiag v u π h = Φ.permDiag v u π' h' := by
  subst e
  rfl

/-- **The permutation diagram of the identity bijection is the identity.** -/
theorem permDiag_refl (u : List ρ) (h : ∀ i, u.get (Equiv.refl _ i) = u.get i) :
    Φ.permDiag u u (Equiv.refl _) h = 𝟙 _ := by
  obtain ⟨C⟩ := Φ.nonempty_coords
  refine (Φ.eq_permDiag_of_read C (𝟙 _) _ h (Equiv.refl _) ?_ fun _ _ => rfl).symm
  rw [C.read_id, SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl]

end FrobCodeFamily

namespace CopyFrame

open FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- **The places of the old word of `w'` in the old word of `w`**, along `π⁻¹`. -/
def oldPerm {m : ℕ} (w w' : Fin (m + 2) → σ) (π : Perm (Fin (m + 2))) :
    Fin (oldWord τ w').length ≃ Fin (oldWord τ w).length :=
  (finCongr (sortWord_length _)).trans (π.symm.trans (finCongr (sortWord_length _).symm))

/-- The value of the permutation of old letters at `i` is the value of `π⁻¹` at the cast of `i`. -/
theorem oldPerm_val {m : ℕ} (w w' : Fin (m + 2) → σ) (π : Perm (Fin (m + 2))) (i : Fin (oldWord τ w').length) :
    ((oldPerm (τ := τ) w w' π i : Fin (oldWord τ w).length) : ℕ) =
      (π.symm (Fin.cast (sortWord_length _) i) : ℕ) := rfl

/-- The permutation of old letters sends the letters of the permuted word to those of the original. -/
theorem oldPerm_get {m : ℕ} {w w' : Fin (m + 2) → σ} {π : Perm (Fin (m + 2))} (hw : ∀ i, w' i = w (π⁻¹ i)) :
    ∀ i, (oldWord τ w).get (oldPerm w w' π i) = (oldWord τ w').get i := by
  intro i
  obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 2), Fin.cast (sortWord_length _).symm j = i :=
    ⟨Fin.cast (sortWord_length _) i, Fin.ext rfl⟩
  have e : oldPerm (τ := τ) w w' π (Fin.cast (sortWord_length _).symm j) =
      Fin.cast (sortWord_length _).symm (π⁻¹ j) := Fin.ext rfl
  rw [e, sortWord_get (fun i => (Sum.inl (w i) : σ ⊕ τ)), sortWord_get (fun i => (Sum.inl (w' i) : σ ⊕ τ)), hw]

/-- **The permutation diagram of the old words** of a permutation `π` of the slots carrying the sorts `w` to `w'`. -/
def oldPermDiag {m : ℕ} (w w' : Fin (m + 2) → σ) (π : Perm (Fin (m + 2))) (hw : ∀ i, w' i = w (π⁻¹ i)) :
    (⟨oldWord τ w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ w'⟩ :=
  (F.toFrob.sum G M).permDiag (oldWord τ w') (oldWord τ w) (oldPerm w w' π) (oldPerm_get hw)

/-- **The identity of the first old letter beside a map of the later ones, read on the tuples.** -/
theorem tmat_onRest_apply {n n' : ℕ} (s : Fin (n + 1) → σ) (v' : Fin n' → σ)
    (f : (⟨oldWord τ fun i : Fin n => s i.succ⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ v'⟩)
    (x : F.X (s 0)) (ρ' : F.Tup v') (z : F.X (s 0)) (ρ : F.Tup fun i : Fin n => s i.succ) :
    tmat F G M (s := s) (s' := (Fin.cons (s 0) v' : Fin (n' + 1) → σ))
        ((F.toFrob.sum G M).onRest (Sum.inl (s 0)) f)
        (Fin.cons x ρ' : F.Tup (Fin.cons (s 0) v' : Fin (n' + 1) → σ)) (Fin.cons z ρ : F.Tup s) =
      if x = z then tmat F G M f ρ' ρ else 0 := by
  show mat ((F.toFrob.sum G M).onRest (Sum.inl (s 0)) f)
    (cpt F G M (s 0) (oldWord τ v') x ((tupWord F G M v').symm ρ'))
    (cpt F G M (s 0) (oldWord τ fun i : Fin n => s i.succ) z
      ((tupWord F G M fun i : Fin n => s i.succ).symm ρ)) = _
  rw [mat_onRest]
  by_cases h : x = z
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- **The exchange of two adjacent slots**: its permutation diagram of the old words reads on the tuples as its
coherent exchange between the two orders. -/
theorem tmat_oldPermDiag_adj : ∀ (m : ℕ) (i : Fin (m + 1)) (w w' : Fin (m + 2) → σ)
    (hw : ∀ k, w' k = w ((swap i.castSucc i.succ)⁻¹ k)),
    tmat F G M (oldPermDiag F G M w w' (swap i.castSucc i.succ) hw) = F.orderMat w w' (swap i.castSucc i.succ)
  | m, ⟨0, h0⟩, w, w', hw => by
    have e01 : swap (Fin.castSucc (⟨0, h0⟩ : Fin (m + 1))) (Fin.succ ⟨0, h0⟩) = swap (0 : Fin (m + 2)) 1 := by
      congr 1
    obtain rfl : w' = frontSwap w := funext fun k => by
      rw [hw, e01]
      exact (CodeFamily.frontSwap_order w k).symm
    have hd : oldPermDiag F G M w (frontSwap w) _ hw = swapFront F G M w := by
      have hg : ∀ i, (Sum.inl (w 0) :: Sum.inl (w 1) :: oldWord τ fun i : Fin m => w i.succ.succ).get
          (swapTwo (Sum.inl (w 0)) (Sum.inl (w 1)) (oldWord τ fun i : Fin m => w i.succ.succ) i) =
          (Sum.inl (w 1) :: Sum.inl (w 0) :: oldWord τ fun i : Fin m => w i.succ.succ).get i := by
        intro i
        rcases i with ⟨i, hi⟩
        rcases i with _ | _ | i <;> rfl
      refine Eq.trans ?_ (onFirstTwo_sym_eq_permDiag (F.toFrob.sum G M) (Sum.inl (w 0)) (Sum.inl (w 1))
        (oldWord τ fun i : Fin m => w i.succ.succ) hg).symm
      refine permDiag_congr _ (Equiv.ext fun i => Fin.ext ?_) _ _
      rw [oldPerm_val, e01]
      refine Eq.trans ?_ (swapTwo_val _ _ _ i).symm
      rcases i with ⟨i, hi⟩
      simp only [Equiv.symm_swap, Fin.cast_mk]
      rw [Equiv.swap_apply_def]
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      split_ifs <;> simp_all
    rw [hd, tmat_swapFront, e01]
    rfl
  | m + 1, ⟨j + 1, hj⟩, w, w', hw => by
    set jj : Fin (m + 1) := ⟨j, by omega⟩ with hjj
    have es : swap (Fin.castSucc (⟨j + 1, hj⟩ : Fin (m + 2))) (Fin.succ ⟨j + 1, hj⟩) =
        swap jj.castSucc.succ jj.succ.succ := by
      congr 1
    set v' : Fin (m + 2) → σ := fun k => w ((swap jj.castSucc jj.succ)⁻¹ k).succ with hv'
    have hsucc : ∀ k : Fin (m + 2), (swap jj.castSucc.succ jj.succ.succ)⁻¹ k.succ =
        ((swap jj.castSucc jj.succ)⁻¹ k).succ := by
      intro k
      rw [swap_inv, swap_inv, (Fin.succ_injective _).swap_apply]
    have hzero : (swap jj.castSucc.succ jj.succ.succ)⁻¹ (0 : Fin (m + 3)) = 0 := by
      rw [swap_inv]
      exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    obtain rfl : w' = (Fin.cons (w 0) v' : Fin (m + 3) → σ) := funext fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [hw, es, hzero]
        rfl
      · rw [hw, es, hsucc]
        rfl
    have ih := tmat_oldPermDiag_adj m jj (fun k => w k.succ) v' (fun _ => rfl)
    have hd : oldPermDiag F G M w (Fin.cons (w 0) v') _ hw = (F.toFrob.sum G M).onRest (Sum.inl (w 0))
        (oldPermDiag F G M (fun k => w k.succ) v' (swap jj.castSucc jj.succ) fun _ => rfl) := by
      unfold oldPermDiag
      rw [onRest_permDiag]
      refine permDiag_congr _ (Equiv.ext fun i => Fin.ext ?_) _ _
      rw [oldPerm_val]
      refine Fin.cases ?_ (fun i => ?_) (i : Fin ((oldWord τ v').length + 1))
      · show ((swap (Fin.castSucc (⟨j + 1, hj⟩ : Fin (m + 2))) (Fin.succ ⟨j + 1, hj⟩)).symm 0 : ℕ) = 0
        rw [es]
        exact congrArg Fin.val hzero
      · show ((swap (Fin.castSucc (⟨j + 1, hj⟩ : Fin (m + 2))) (Fin.succ ⟨j + 1, hj⟩)).symm
          (Fin.cast (sortWord_length _) i).succ : ℕ) = ((oldPerm (τ := τ) (fun k => w k.succ) v'
            (swap jj.castSucc jj.succ) i : Fin _) : ℕ) + 1
        rw [es]
        rw [show (swap jj.castSucc.succ jj.succ.succ).symm (Fin.cast (sortWord_length _) i).succ =
          ((swap jj.castSucc jj.succ)⁻¹ (Fin.cast (sortWord_length _) i)).succ from hsucc _]
        rfl
    rw [hd, es]
    ext a b
    refine Fin.consCases (fun (x : F.X (w 0)) (ρ' : F.Tup v') => ?_) a
    refine Fin.consCases (fun (z : F.X (w 0)) (ρ : F.Tup fun k : Fin (m + 2) => w k.succ) => ?_) b
    rw [CodeFamily.orderMat_cons_succ, ← ih]
    exact tmat_onRest_apply F G M w v' _ x ρ' z ρ

/-- **The permutation diagram of the old words of a permutation of the slots reads on the tuples as its coherent
exchange between the two orders.** -/
theorem tmat_oldPermDiag {m : ℕ} (π : Perm (Fin (m + 2))) :
    ∀ (w w' : Fin (m + 2) → σ) (hw : ∀ k, w' k = w (π⁻¹ k)),
      tmat F G M (oldPermDiag F G M w w' π hw) = F.orderMat w w' π := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin (m + 1) => swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hπ using Submonoid.closure_induction_left with
  | one =>
    intro w w' hw
    obtain rfl : w = w' := funext fun k => by rw [hw]; rfl
    have hd : oldPermDiag F G M w w (1 : Perm (Fin (m + 2))) hw = 𝟙 _ := by
      unfold oldPermDiag
      rw [← permDiag_refl (F.toFrob.sum G M) (oldWord τ w) fun _ => rfl]
      exact permDiag_congr _ (Equiv.ext fun i => Fin.ext rfl) _ _
    rw [hd, tmat_id]
    unfold CodeFamily.orderMat
    rw [map_one, Matrix.mul_one, CodeFamily.sectorMat_iso]
  | mul_left x hx y _ ih =>
    intro w w' hw
    obtain ⟨i, rfl⟩ := hx
    set w₁ : Fin (m + 2) → σ := fun k => w (y⁻¹ k) with hw₁
    have hw' : ∀ k, w' k = w₁ ((swap i.castSucc i.succ)⁻¹ k) := fun k => by
      rw [hw, _root_.mul_inv_rev]
      rfl
    have hd : oldPermDiag F G M w w' _ hw =
        oldPermDiag F G M w w₁ y (fun _ => rfl) ≫ oldPermDiag F G M w₁ w' (swap i.castSucc i.succ) hw' := by
      unfold oldPermDiag
      rw [permDiag_comp]
      exact permDiag_congr _ (Equiv.ext fun k => Fin.ext (by
        simp only [Equiv.trans_apply, oldPerm_val]
        rfl)) _ _
    rw [hd, tmat_comp, ih w w₁ fun _ => rfl, tmat_oldPermDiag_adj, F.orderMat_mul fun _ => rfl]

end CopyFrame

end SymPlGH.Evaluation.Odd.Codes
