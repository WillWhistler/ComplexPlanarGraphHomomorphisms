module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusKeyGateInter

public import SymPlGH.Paper.Section14WrapCrossGateCupTyped
public import SymPlGH.Paper.Section14PlusWrapRawStages

/-! # The nested read cups at the letters of the outer band -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


variable (C) {S₀ : CouponSignature n} (f : Fin S₀.coupons → Fin S.coupons)
  (hi : ∀ k, S.input (f k) = S₀.input k) (ho : ∀ k, S.output (f k) = S₀.output k)
  {u v : List (Fin n)}

abbrev mapped (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v) : GateValue C :=
  eval C (Expr.mapSig f hi ho e) (Expr.labelsMap _ _ f hi ho e ℓ) (labOne_labelsMap f hi ho e ℓ h) hp

open Classical in
/-- A bounded part with one prescribed reader number. On unused numbers return the empty identity. -/
def readAt (e : Expr S₀ u v) (hp : wordPerm T.σ u = wordPerm T.σ v) (j : ℕ) : GateValue C :=
  if h : ∃ ℓ : Expr.Labels R.Perms C.readers e, LabOne e ℓ ∧ CrossAllReads j e ℓ then
    mapped C f hi ho e h.choose h.choose_spec.1 hp
  else ids C []

theorem mapped_eq_readAt (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms C.readers e)
    (h : LabOne e ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) {j : ℕ} (hj : CrossAllReads j e ℓ) :
    mapped C f hi ho e ℓ h hp = readAt C f hi ho e hp j := by
  have ex : ∃ ℓ : Expr.Labels R.Perms C.readers e, LabOne e ℓ ∧ CrossAllReads j e ℓ := ⟨ℓ,h,hj⟩
  rw [readAt,dite_eq_left ex]
  have h' := labOne_eq_of_readSlots e _ _ h ex.choose_spec.1
    (fun k hk => (hj k hk).trans (ex.choose_spec.2 k hk).symm)
  exact (by cases h'; rfl)

variable {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S₀ [] [fa x,fb x])
    (hr : ∀ x, wordPerm T.σ [] = wordPerm T.σ [fa x,fb x])

def cups : List ι → (ℕ → ℕ) → GateValue C
  | [], _ => ids C []
  | x :: xs, ns =>
    readAt C f hi ho (rc x) (hr x) (ns 0) ≫ₗ
      ids C [fa x] ⊠ₗ cups xs (fun k => ns (k+1)) ⊠ₗ ids C [fb x]

include hr in
theorem wp_cups : ∀ (xs : List ι), wordPerm T.σ [] = wordPerm T.σ (bandCupW fa fb xs)
  | [] => rfl
  | x :: xs => by
    rw [bandCupW,wordPerm_append,wordPerm_append,← wp_cups xs]
    exact (hr x).trans (by rw [show [fa x,fb x] = [fa x] ++ ([] ++ [fb x]) from rfl,
      wordPerm_append,wordPerm_append])


theorem mapped_comp {w : List (Fin n)} (a : Expr S₀ u v) (b : Expr S₀ v w)
    (ℓ : Expr.Labels R.Perms C.readers (a.comp b)) (h : LabOne _ ℓ)
    (ha : wordPerm T.σ u = wordPerm T.σ v) (hb : wordPerm T.σ v = wordPerm T.σ w) :
    mapped C f hi ho (a.comp b) ℓ h (ha.trans hb) =
    mapped C f hi ho a ℓ.2.1 h.2.1 ha ≫ₗ mapped C f hi ho b ℓ.2.2 h.2.2 hb :=
  eval_comp C (Expr.mapSig f hi ho a) (Expr.mapSig f hi ho b)
    (Expr.labelsMap _ _ f hi ho _ ℓ) (labOne_labelsMap f hi ho _ ℓ h) ha hb

theorem mapped_tensor {u' v' : List (Fin n)} (a : Expr S₀ u v) (b : Expr S₀ u' v')
    (ℓ : Expr.Labels R.Perms C.readers (a.tensor b)) (h : LabOne _ ℓ)
    (ha : wordPerm T.σ u = wordPerm T.σ v) (hb : wordPerm T.σ u' = wordPerm T.σ v') :
    mapped C f hi ho (a.tensor b) ℓ h (by rw [wordPerm_append,wordPerm_append,ha,hb]) =
    mapped C f hi ho a ℓ.2.1 h.2.1 ha ⊠ₗ mapped C f hi ho b ℓ.2.2 h.2.2 hb :=
  eval_tensor C (Expr.mapSig f hi ho a) (Expr.mapSig f hi ho b)
    (Expr.labelsMap _ _ f hi ho _ ℓ) (labOne_labelsMap f hi ho _ ℓ h) ha hb

theorem mapped_id (w : List (Fin n)) (ℓ : Expr.Labels R.Perms C.readers (.id (S := S₀) w))
    (h : LabOne (.id w) ℓ) : mapped C f hi ho (.id w) ℓ h rfl = ids C w := eval_id C w ℓ h

theorem readAt_tgt (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms C.readers e)
    (h : LabOne e ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) {j : ℕ} (hj : CrossAllReads j e ℓ) :
    (readAt C f hi ho e hp j).tgt = v := by rw [← mapped_eq_readAt C f hi ho e ℓ h hp hj]; rfl


theorem mapped_cups : ∀ (xs : List ι) (ns : ℕ → ℕ) (ℓ : Expr.Labels R.Perms C.readers (bandCupE rc xs))
    (h : LabOne (bandCupE rc xs) ℓ), BandCupsReads rc xs ns ℓ →
    mapped C f hi ho (bandCupE rc xs) ℓ h (wp_cups hr xs) = cups C f hi ho rc hr xs ns
  | [], _, ℓ, h, _ => mapped_id C f hi ho [] ℓ h
  | [x], ns, ℓ, h, hj => by
    change mapped C f hi ho (rc x) ℓ h (hr x) = _
    rw [cups, cups, ids_tensor_ids, ids_tensor_ids]
    have hv := mapped_eq_readAt C f hi ho (rc x) ℓ h (hr x) (j := ns 0) hj
    rw [← hv]
    exact (comp_ids _).symm
  | x :: x' :: xs, ns, ℓ, h, hj => by
    let l := [fa x]
    let r := [fb x]
    let es := bandCupE rc (x' :: xs)
    have hw := wp_cups hr (x' :: xs)
    have hwR : wordPerm T.σ ([] ++ r) = wordPerm T.σ (bandCupW fa fb (x' :: xs) ++ r) := by
      rw [wordPerm_append, wordPerm_append, ← hw]
    have hwL : wordPerm T.σ [fa x,fb x] = wordPerm T.σ (l ++ (bandCupW fa fb (x' :: xs) ++ r)) :=
      (hr x).symm.trans (wp_cups hr (x :: x' :: xs))
    change mapped C f hi ho (.comp (rc x) (.tensor (.id l) (.tensor es (.id r)))) ℓ h _ = _
    erw [mapped_comp _ _ _ _ _ _ _ _ (hr x) hwL, mapped_tensor _ _ _ _ _ _ _ _ rfl hwR,
      mapped_tensor _ _ _ _ _ _ _ _ hw rfl, mapped_id, mapped_id, cups]
    exact congrArg₂ (fun a b => a ≫ₗ ids C l ⊠ₗ b ⊠ₗ ids C r)
      (mapped_eq_readAt C f hi ho (rc x) _ _ _ hj.1)
      (mapped_cups (x' :: xs) (fun k => ns (k+1)) _ _ hj.2)


end GateValue
end SymPlGH.Paper.StepsDiscs
