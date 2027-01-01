module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftMapSig
public import SymPlGH.Evaluation.Odd.Record.LegCopies
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRigid
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq

/-!
# The rows of a node along a map of coupon types

Lemma 15.23 (the record of a closed expression depends on its coupons through their matrices),
read in the labelled frame of Lemmas 13.25 and 13.27 and at the rows of Lemma 15.23.

A map of coupon types keeping the words and the matrices of the coupons carries every labelling of a node to a labelling
of its image (`Expr.labelsMap`), and every labelling of the image is of this form (`Expr.exists_labelsMap`). The image
has the consistent labellings of the node (`LiftedLetters.cons_mapSig`), its output selected words when the outputs of
the coupons are kept (`LiftedLetters.outSelL_mapSig`), keeps the selected parts when the node does
(`LiftedLetters.keepsSelL_mapSig`) and has its full rows at lifts (`WordLines.fullRowOfL_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Labels along a map of coupon types -/

namespace Expr

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The cast coupon label is heterogeneously equal to the label. -/
theorem couponCastLabel_heq (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v)
    (g : G) : HEq (couponCastLabel (readers := readers) k hu hv g) g := by
  subst hu hv
  rfl

variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

/-- The label of a coupon carried along a map of coupon types is that of its retyped image. -/
theorem labelsMap_coupon (k : Fin S.coupons) (g : G) :
    labelsMap G readers f hin hout (coupon k) g = couponCastLabel (readers := readers) (f k) (hin k) (hout k) g :=
  eq_of_heq ((cast_heq _ _).trans (couponCastLabel_heq _ _ _ _).symm)

/-- **Every labelling of the image of an expression along a map of coupon types is the image of a labelling.** -/
theorem exists_labelsMap : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ' : Labels G readers (mapSig f hin hout e)),
    ∃ ℓ : Labels G readers e, labelsMap G readers f hin hout e ℓ = ℓ'
  | _, _, coupon k, ℓ' => ⟨cast (labels_cast G readers (hin k) (hout k) (coupon (f k))) ℓ',
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))⟩
  | _, _, id _, ℓ' => ⟨ℓ', rfl⟩
  | _, _, read _, ℓ' => ⟨ℓ', rfl⟩
  | _, _, comp e e', ℓ' => by
      obtain ⟨ℓ₁, h₁⟩ := exists_labelsMap e ℓ'.2.1
      obtain ⟨ℓ₂, h₂⟩ := exists_labelsMap e' ℓ'.2.2
      refine ⟨(ℓ'.1, ℓ₁, ℓ₂), ?_⟩
      change (ℓ'.1, labelsMap G readers f hin hout e ℓ₁, labelsMap G readers f hin hout e' ℓ₂) = ℓ'
      rw [h₁, h₂]
      rfl
  | _, _, tensor e e', ℓ' => by
      obtain ⟨ℓ₁, h₁⟩ := exists_labelsMap e ℓ'.2.1
      obtain ⟨ℓ₂, h₂⟩ := exists_labelsMap e' ℓ'.2.2
      refine ⟨(ℓ'.1, ℓ₁, ℓ₂), ?_⟩
      change (ℓ'.1, labelsMap G readers f hin hout e ℓ₁, labelsMap G readers f hin hout e' ℓ₂) = ℓ'
      rw [h₁, h₂]
      rfl

/-- The root label of the image of a labelling is its root label. -/
theorem top_labelsMap : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
    top (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ) = top e ℓ
  | _, _, coupon k, g => by
      rw [labelsMap_coupon]
      exact top_couponCastLabel (f k) (hin k) (hout k) g
  | _, _, id _, _ => rfl
  | _, _, read _, _ => rfl
  | _, _, comp _ _, _ => rfl
  | _, _, tensor _ _, _ => rfl

end Expr

/-! ## Consistent labellings, outputs and rows along a map of coupon types -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  (hmat : ∀ k, HEq (mat' (f k)) (mat k)) (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ}

include hin hout hmat in
/-- **The image of a labelling along a map of coupon types is consistent exactly when the labelling is.** -/
theorem cons_mapSig : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat' A act readers ρ (Expr.mapSig f hin hout e)
        (Expr.labelsMap R.Perms readers f hin hout e ℓ) ↔
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ
  | ρ, _, _, .coupon k, g => by
      rw [Expr.labelsMap_coupon]
      exact (T.cons_couponCast ρ (f k) (hin k) (hout k) g).trans
        (imp_congr_left (T.liftNatural_congr mat mat' ρ k (f k) (hin k) (hout k) (hmat k)))
  | _, _, _, .id _, _ => Iff.rfl
  | _, _, _, .read _, _ => Iff.rfl
  | ρ, _, _, .comp e₁ e₂, ℓ => by
      refine and_congr (cons_mapSig ρ e₁ ℓ.2.1) (and_congr (cons_mapSig ρ e₂ ℓ.2.2) ?_)
      change ℓ.1 = Expr.top (Expr.mapSig f hin hout e₂) (Expr.labelsMap R.Perms readers f hin hout e₂ ℓ.2.2) *
          act _ (Expr.top (Expr.mapSig f hin hout e₁) (Expr.labelsMap R.Perms readers f hin hout e₁ ℓ.2.1)) ↔ _
      rw [Expr.top_labelsMap, Expr.top_labelsMap]
  | ρ, _, _, .tensor (v' := v') e₁ e₂, ℓ => by
      refine and_congr (cons_mapSig (leftLift T.σ v' ρ) e₁ ℓ.2.1) (and_congr (cons_mapSig ρ e₂ ℓ.2.2) ?_)
      change ℓ.1 = Expr.top (Expr.mapSig f hin hout e₁) (Expr.labelsMap R.Perms readers f hin hout e₁ ℓ.2.1) *
          act _ (Expr.top (Expr.mapSig f hin hout e₂) (Expr.labelsMap R.Perms readers f hin hout e₂ ℓ.2.2)) ↔ _
      rw [Expr.top_labelsMap, Expr.top_labelsMap]

variable (readers) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The output of a retyped coupon is that of the coupon. -/
theorem outSelL_couponCast {S'' : CouponSignature n}
    (co : H → Fin S''.coupons → R.Perms → TSel readers → TSel readers) (ρ : H) (k : Fin S''.coupons)
    {u v : List (Fin n)} (hu : S''.input k = u) (hv : S''.output k = v) (g : R.Perms) (tu : TSel readers) :
    T.outSelL readers hreaders co ρ (Expr.couponCast k hu hv) (Expr.couponCastLabel (readers := readers) k hu hv g)
      tu = co ρ k g tu := by
  subst hu hv
  rfl

variable {readers} (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  (couponOutL' : H → Fin S'.coupons → R.Perms → TSel readers → TSel readers)
  (hco : ∀ ρ k g tu, couponOutL' ρ (f k) g tu = couponOutL ρ k g tu)

include hco in
/-- **The output selected words of the image of a node are those of the node**, when the outputs of the coupons are
kept. -/
theorem outSelL_mapSig : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (tu : TSel readers),
    T.outSelL readers hreaders couponOutL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ)
        tu = T.outSelL readers hreaders couponOutL ρ e ℓ tu
  | ρ, _, _, .coupon k, g, tu => by
      rw [Expr.labelsMap_coupon]
      exact (T.outSelL_couponCast readers hreaders couponOutL' ρ (f k) (hin k) (hout k) g tu).trans (hco ρ k g tu)
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | ρ, _, _, .comp e₁ e₂, ℓ, tu => by
      change T.outSelL readers hreaders couponOutL' ρ (Expr.mapSig f hin hout e₂)
          (Expr.labelsMap R.Perms readers f hin hout e₂ ℓ.2.2)
          (T.outSelL readers hreaders couponOutL' ρ (Expr.mapSig f hin hout e₁)
            (Expr.labelsMap R.Perms readers f hin hout e₁ ℓ.2.1) tu) = _
      rw [outSelL_mapSig ρ e₁ ℓ.2.1 tu, outSelL_mapSig ρ e₂ ℓ.2.2]
      rfl
  | ρ, _, _, .tensor (u := u) (v' := v') e₁ e₂, ℓ, tu => by
      change T.outSelL readers hreaders couponOutL' (leftLift T.σ v' ρ) (Expr.mapSig f hin hout e₁)
          (Expr.labelsMap R.Perms readers f hin hout e₁ ℓ.2.1)
          (T.moveSel readers hreaders (Expr.top (Expr.mapSig f hin hout e₂)
            (Expr.labelsMap R.Perms readers f hin hout e₂ ℓ.2.2)) (leftLift T.σ u (leftLift T.σ v' ρ))
            (tu.take u.length)) ++
        T.outSelL readers hreaders couponOutL' ρ (Expr.mapSig f hin hout e₂)
          (Expr.labelsMap R.Perms readers f hin hout e₂ ℓ.2.2) (tu.drop u.length) = _
      rw [outSelL_mapSig _ e₁ ℓ.2.1, outSelL_mapSig ρ e₂ ℓ.2.2, Expr.top_labelsMap]
      rfl

include hmat hco in
/-- **The image of a node keeping the selected parts keeps them**: every labelling of the image is the image of a
labelling, with its value at the unit, its consistency and its output. -/
theorem keepsSelL_mapSig {u v : List (Fin n)} (e : Expr S u v)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) :
    T.KeepsSelL readers hreaders couponOutL' laws mat' A act (Expr.mapSig f hin hout e) := by
  intro ρ ℓ' tu htu hc
  obtain ⟨ℓ, rfl⟩ := Expr.exists_labelsMap f hin hout e ℓ'
  rw [T.unitL_mapSig laws A hreaders f hin hout mat mat' hmat ρ e ℓ,
    T.outSelL_mapSig f hin hout hreaders couponOutL couponOutL' hco ρ e ℓ tu]
  exact hs ρ ℓ tu htu ((T.cons_mapSig f hin hout hmat A ρ e ℓ).mp hc)

end LiftedLetters

namespace WordLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S S' : CouponSignature n}
  (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  (hmat : ∀ k, HEq (mat' (f k)) (mat k)) (A : H → Matrix R.Reg R.Reg L.K)

include hmat in
/-- **The full rows at lifts of the image of a node are those of the node** at corresponding labellings. -/
theorem fullRowOfL_mapSig (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat' A hsize ρ (Expr.mapSig f hin hout e)
        (Expr.labelsMap R.Perms readers f hin hout e ℓ) h s tu tv eu ev c =
      W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c := by
  unfold WordLines.fullRowOfL WordLines.trueRowL
  rw [T.unitL_mapSig laws A hreaders f hin hout mat mat' hmat ρ e ℓ]

end WordLines

end SymPlGH.Evaluation.Odd.Record
