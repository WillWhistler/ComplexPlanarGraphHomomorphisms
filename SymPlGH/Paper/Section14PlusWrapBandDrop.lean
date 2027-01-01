module

public import SymPlGH.Paper.Section14PlusWrapKeyVal
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands

/-!
# The expansion of a wrap by a band with the readers of the wrapped disc replaced (proof of Lemma 14.36, Rule 2)

The readers of the expansion of a wrap by a band (`bandX`) are those of its nested read cups and those of the wrapped
disc: the identities of the band carry none (`readSlots_idsE`). So when the coordinates `Q` miss the readers of the
cups, replacing the readers at `Q` replaces only readers of the wrapped disc, at the coordinates shifted by the offset
`bandOff` of the disc in the expansion (`dropReads_bandX`), and the labels read down are those of the expansion with
the labels of the wrapped disc read down (`bandDropLab`, `dropLab_bandX`, `bandInner_bandDropLab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Idents

variable {n : ℕ} {S : CouponSignature n}

/-- The identities of a word read nothing. -/
theorem readSlots_idsE : ∀ w : List (Fin n), readSlots (idsE (S := S) w) = []
  | [] => rfl
  | [_] => rfl
  | a :: a' :: w => by
      change (readSlots (Expr.id (S := S) [a])).map (· + 1) ++
        (readSlots (idsE (S := S) (a' :: w))).map (· + (1 + Expr.arity (Expr.id (S := S) [a]))) = []
      rw [readSlots_idsE (a' :: w)]
      rfl

/-- The expression with its source cast has its readers replaced as the expression. -/
theorem dropReads_castSource (P : ℕ → Bool) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    dropReads P (SymPlGH.Record.Direct.castSource h e) = SymPlGH.Record.Direct.castSource h (dropReads P e) := by
  subst h
  rfl

end Idents

section Band

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The offset of the wrapped disc in the expansion of a wrap by a band**: past the cups beside the empty identity,
the identities of the band and its dual, and the identities of the left letters. -/
abbrev bandOff (Xs : List ι) : ℕ :=
  1 + Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs)) +
    (1 + Expr.arity (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (S := S) (bandRightW fb Xs))) +
      (1 + Expr.arity (idsE (S := S) (bandLeftW fa Xs)) + 1))

/-- **The expansion of a wrap by a band with the readers at `Q` replaced**, when `Q` misses the readers of the cups:
the wrap by the band round the wrapped disc with its readers at the coordinates shifted by `bandOff` replaced. -/
theorem dropReads_bandX (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs)), Q (i + 1) = false) :
    dropReads Q (bandX rc Xs Y) = bandX rc Xs (dropReads (fun i => Q (i + bandOff rc Xs)) Y) := by
  change Expr.comp (dropReads _ _) (dropReads _ (SymPlGH.Record.Direct.castSource (bandW_eq fa fb Xs) _)) = _
  rw [dropReads_eq_self_of_readSlots _ _ hQ, dropReads_castSource]
  change Expr.comp _ (SymPlGH.Record.Direct.castSource _ (Expr.comp (dropReads _ _)
    (Expr.tensor (dropReads _ _) (Expr.tensor (dropReads _ Y) (dropReads _ _))))) = _
  have hB : ∀ (P : ℕ → Bool) (v : List (Fin n)), dropReads P (idsE (S := S) v) = idsE v := fun P v =>
    dropReads_eq_self_of_readSlots _ _ (by rw [readSlots_idsE]; intro p hp; cases hp)
  have hT : ∀ (P : ℕ → Bool), dropReads P (Expr.tensor (idsE (S := S) (bandLeftW fa Xs))
      (idsE (S := S) (bandRightW fb Xs))) = Expr.tensor (idsE (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)) :=
    fun P => dropReads_eq_self_of_readSlots _ _ (by
      intro p hp
      simp only [readSlots, readSlots_idsE, List.map_nil, List.append_nil, List.not_mem_nil] at hp)
  rw [hT, hB, hB]
  congr 5
  congr 1
  funext i
  show Q _ = Q (i + bandOff rc Xs)
  simp only [bandOff]
  generalize Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs)) = A
  generalize Expr.arity (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (S := S) (bandRightW fb Xs))) = B
  generalize Expr.arity (idsE (S := S) (bandLeftW fa Xs)) = C
  congr 1
  omega

/-- The labels of an expression with its source cast, read down, are those of the expression read down. -/
theorem dropLab_castSource_heq (P : ℕ → Bool) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e)) :
    HEq (dropLab P (SymPlGH.Record.Direct.castSource h e) ℓ) (dropLab P e (castSourceLabInv h e ℓ)) := by
  subst h
  rfl

/-- The labels read on an equal source word are the labels. -/
theorem castSourceLab_heq {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) : HEq (castSourceLab h e ℓ) ℓ := by
  subst h
  rfl

/-- **The labels of the wrap by a band round `Y` with the readers of `Y` at `Q` replaced**: the labels of the cups
and of the identities kept, those of `Y` read down. -/
def bandDropLab (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (Q : ℕ → Bool)
    (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) : Expr.Labels R.Perms readers (bandX rc Xs (dropReads Q Y)) :=
  (μ.1, μ.2.1, castSourceLab (bandW_eq fa fb Xs) _
    ((castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).1, (castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.1,
      ((castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.2.1, (castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.2.2.1,
        ((castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.2.2.2.1,
          dropLab Q Y (castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.2.2.2.2.1,
          (castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.2.2.2.2.2))))

set_option maxHeartbeats 4000000 in
/-- **The labels of the wrap by a band read down at `Q` are `bandDropLab`**, when `Q` misses the readers of the
cups. -/
theorem dropLab_bandX_heq (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs)), Q (i + 1) = false)
    (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) :
    HEq (dropLab Q (bandX rc Xs Y) μ) (bandDropLab rc Xs Y (fun i => Q (i + bandOff rc Xs)) μ) := by
  have hnil : ∀ (P : ℕ → Bool) {v : List (Fin n)} (ℓ : Expr.Labels R.Perms readers (idsE (S := S) v)),
      HEq (dropLab P (idsE (S := S) v) ℓ) ℓ := fun P {v} ℓ =>
    dropLab_heq_of_readSlots_false P _ ℓ (by rw [readSlots_idsE]; intro p hp; cases hp)
  refine heq_triple_mk μ.1 (dropLab_heq_of_readSlots_false _ _ μ.2.1 hQ) ?_
  refine (dropLab_castSource_heq _ _ _ μ.2.2).trans ((HEq.trans ?_ (castSourceLab_heq _ _ _).symm))
  refine heq_triple_mk _ ?_ (heq_triple_mk _ (hnil _ _) (heq_triple_mk _ (heq_dropLab_fun _ _ ?_) (hnil _ _)))
  · exact heq_triple_mk _ (hnil _ _) (hnil _ _)
  · funext i
    show Q _ = Q (i + bandOff rc Xs)
    simp only [bandOff]
    generalize Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs)) = A
    generalize Expr.arity (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (S := S) (bandRightW fb Xs))) = B
    generalize Expr.arity (idsE (S := S) (bandLeftW fa Xs)) = C
    congr 1
    omega

/-- **The labels of the wrapped disc read off `bandDropLab`** are those of the wrapped disc read down. -/
theorem bandInner_bandDropLab (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (Q : ℕ → Bool)
    (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) :
    bandInner rc Xs (dropReads Q Y) (bandDropLab rc Xs Y Q μ) = dropLab Q Y (bandInner rc Xs Y μ) := by
  unfold bandInner bandDropLab
  rw [castSourceLabInv_castSourceLab]

end Band

end SymPlGH.Paper.StepsDiscs
