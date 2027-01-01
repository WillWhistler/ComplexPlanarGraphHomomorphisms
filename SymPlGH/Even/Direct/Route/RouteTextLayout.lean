module

public import SymPlGH.Even.Direct.ConsistentCompletion
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Evaluation.Odd.Record.TextLayout

/-!
# The occurrences of the text at their coupons, classes and twists

Lemmas 14.34 and 14.36, read in the labelled frame of Lemmas 14.24 and 14.35: the list of an occurrence of the text is
the label of a coupon of the expansion, read at the right lift of the occurrence, and it is permitted at the class of
its node.

* `Expr.coordCoupon_of_mem_couponLifts`: **a coupon of an expression with its lift sits at its coordinate**.
* `LiftedLetters.nodeClass_of_mem_couponAt`: **the class of the node of a coupon is the class at which the coupon is
  read** from the class at the root, a tensor product moving the class of its first arm by the output word of its
  second; `LiftedLetters.nodeClass_lift_of_mem_couponLifts`: so the class of the node of a coupon has the lift of the
  coupon.
* `map_fst_liftOffsets`, `liftVarKinds_getElem?_eq_perm_iff`, `getElem?_liftVarKinds_selectOf`: the variables of the
  kind of a slot permutation at the lifts are the occurrence variables, at the kinds of their coordinates.
* `occCoupon`, `occLift`, `occLifts_occIdx`, `coordCoupon_occIdx`, `nodeClassAt_occIdx_lift`: **the coupon and the
  right lift of every occurrence of the text**, the coupon at the coordinate of the occurrence and the lift of the class
  of its node.
* `occAt_classes_occIdx`: **the class of the node of every occurrence is read on the compressed text**, from the
  exterior class by the class functions of the output words (Lemmas 14.35 and 14.37).
* `occPermitted`, `occTwist`, `permitted_occIdx_of_twRecord`, `support_subset_occDomain`: **the permitted lists and the
  twist of every occurrence**, at the class of its node, and **the support of the record on the variables lies in the
  domain of the text** with these permitted lists and twists (Lemmas 14.35 and 14.36).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

namespace Expr

variable (σ : Fin n → H)

/-- **A coupon of an expression with its lift sits at its coordinate.** -/
theorem coordCoupon_of_mem_couponLifts : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    ∀ t ∈ couponLifts σ ρ e, coordCoupon e t.1 = some t.2.1
  | _, _, _, coupon _, t, ht => by
      simp only [couponLifts, List.mem_singleton] at ht
      subst ht
      rfl
  | _, _, _, id _, t, ht => by simp [couponLifts] at ht
  | _, _, _, read _, t, ht => by simp [couponLifts] at ht
  | ρ, _, _, comp f g, t, ht => by
      simp only [couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := (couponLifts_spec σ ρ f t' ht').1
        change (if t'.1 < arity f then coordCoupon f t'.1 else coordCoupon g (t'.1 - arity f)) = _
        rw [ite_eq_left h1]
        exact coordCoupon_of_mem_couponLifts ρ f t' ht'
      · have e : t'.1 + (1 + arity f) = (t'.1 + arity f) + 1 := by omega
        dsimp only
        rw [e]
        change (if t'.1 + arity f < arity f then coordCoupon f (t'.1 + arity f)
          else coordCoupon g (t'.1 + arity f - arity f)) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        exact coordCoupon_of_mem_couponLifts ρ g t' ht'
  | ρ, _, _, tensor (v' := v') f g, t, ht => by
      simp only [couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := (couponLifts_spec σ (leftLift σ v' ρ) f t' ht').1
        change (if t'.1 < arity f then coordCoupon f t'.1 else coordCoupon g (t'.1 - arity f)) = _
        rw [ite_eq_left h1]
        exact coordCoupon_of_mem_couponLifts (leftLift σ v' ρ) f t' ht'
      · have e : t'.1 + (1 + arity f) = (t'.1 + arity f) + 1 := by omega
        dsimp only
        rw [e]
        change (if t'.1 + arity f < arity f then coordCoupon f (t'.1 + arity f)
          else coordCoupon g (t'.1 + arity f - arity f)) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        exact coordCoupon_of_mem_couponLifts ρ g t' ht'

end Expr

namespace LiftedLetters

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (T : LiftedLetters R n H)
  {laws : R.Laws} (M : MoritaLines R laws)

/-- **The class of the node of a coupon is the class at which the coupon is read** from the class at the root: a
composite reads both arms at its class, a tensor product reads its first arm at the class of the left end of the output
word of its second arm (Lemma 14.35; the class functions are applied along the path). -/
theorem nodeClass_of_mem_couponAt : ∀ {u v : List (Fin n)} (e : Expr S u v) (β : T.ExtClass M),
    ∀ t ∈ Expr.couponAt ExtClass.word β e, T.nodeClass M e β t.1 = t.2.2
  | _, _, .coupon _, β, t, ht => by
      simp only [Expr.couponAt, List.mem_singleton] at ht
      subst ht
      rfl
  | _, _, .id _, _, t, ht => by simp [Expr.couponAt] at ht
  | _, _, .read _, _, t, ht => by simp [Expr.couponAt] at ht
  | _, _, .comp f g, β, t, ht => by
      simp only [Expr.couponAt, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := (Expr.couponAt_spec ExtClass.word β f t' ht').1
        change (if t'.1 < Expr.arity f then T.nodeClass M f β t'.1
          else T.nodeClass M g β (t'.1 - Expr.arity f)) = _
        rw [ite_eq_left h1]
        exact nodeClass_of_mem_couponAt f β t' ht'
      · have e : t'.1 + (1 + Expr.arity f) = (t'.1 + Expr.arity f) + 1 := by omega
        dsimp only
        rw [e]
        change (if t'.1 + Expr.arity f < Expr.arity f then T.nodeClass M f β (t'.1 + Expr.arity f)
          else T.nodeClass M g β (t'.1 + Expr.arity f - Expr.arity f)) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        exact nodeClass_of_mem_couponAt g β t' ht'
  | _, _, .tensor (v' := v') f g, β, t, ht => by
      simp only [Expr.couponAt, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := (Expr.couponAt_spec ExtClass.word (ExtClass.word v' β) f t' ht').1
        change (if t'.1 < Expr.arity f then T.nodeClass M f (ExtClass.word v' β) t'.1
          else T.nodeClass M g β (t'.1 - Expr.arity f)) = _
        rw [ite_eq_left h1]
        exact nodeClass_of_mem_couponAt f (ExtClass.word v' β) t' ht'
      · have e : t'.1 + (1 + Expr.arity f) = (t'.1 + Expr.arity f) + 1 := by omega
        dsimp only
        rw [e]
        change (if t'.1 + Expr.arity f < Expr.arity f then T.nodeClass M f (ExtClass.word v' β) (t'.1 + Expr.arity f)
          else T.nodeClass M g β (t'.1 + Expr.arity f - Expr.arity f)) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        exact nodeClass_of_mem_couponAt g β t' ht'

/-- **The class of the node of a coupon of a closed expression is the class at which the coupon is read** from the
exterior class. -/
theorem nodeClassAt_of_mem_couponAt (E : Expr S [] []) (t : ℕ × Fin S.coupons × T.ExtClass M)
    (ht : t ∈ Expr.couponAt ExtClass.word (ExtClass.root T M) E) : T.nodeClassAt M E t.1 = t.2.2 :=
  T.nodeClass_of_mem_couponAt M E (ExtClass.root T M) t ht

/-- **The class of the node of a coupon has the lift of the coupon**, read from the lift of the class at the root: the
lift carries the reading of the classes to the reading of the lifts (`ExtClass.lift_word`). -/
theorem nodeClass_lift_of_mem_couponLifts : ∀ {u v : List (Fin n)} (e : Expr S u v) (β : T.ExtClass M),
    ∀ t ∈ Expr.couponLifts T.σ β.lift e, (T.nodeClass M e β t.1).lift = t.2.2 := by
  intro u v e β t ht
  rw [Expr.couponLifts_eq_couponAt, Expr.couponAt_map ExtClass.word (leftLift T.σ) ExtClass.lift
    (fun w b => ExtClass.lift_word w b) β e] at ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact congrArg ExtClass.lift (T.nodeClass_of_mem_couponAt M e β t' ht')

/-- **The class of the node of a coupon of a closed expression has the lift of the coupon**, read from the lift `1`. -/
theorem nodeClassAt_lift_of_mem_couponLifts (E : Expr S [] []) (t : ℕ × Fin S.coupons × H)
    (ht : t ∈ Expr.couponLifts T.σ 1 E) : (T.nodeClassAt M E t.1).lift = t.2.2 :=
  T.nodeClass_lift_of_mem_couponLifts M E (ExtClass.root T M) t ht

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The occurrence variables at the lifts -/

section Kinds

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- The letters of the selected offsets are the letters. -/
theorem map_fst_selectOffsets : ∀ ls : List (Fin R.letters), (selectOffsets T ls).map Prod.fst = ls.map some
  | [] => rfl
  | a :: w => by simp only [selectOffsets, List.map_cons, map_fst_selectOffsets w]

/-- **The letters of the offsets of the variables are the kinds of the variables.** -/
theorem map_fst_liftOffsets : ∀ c : CExpr R.signature, (CExpr.liftOffsets T X ws c).map Prod.fst = CExpr.varKinds c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => map_fst_selectOffsets T ls
  | .comp f g => by
      simp only [CExpr.liftOffsets, CExpr.varKinds, List.map_append, map_fst_liftOffsets f, map_fst_liftOffsets g]
  | .tensor f g => by
      rw [CExpr.liftOffsets, List.map_append, List.map_map, CExpr.varKinds, ← map_fst_liftOffsets f,
        ← map_fst_liftOffsets g]
      rfl

/-- **A variable is of the kind of a slot permutation at the lifts exactly when it is an occurrence variable.** -/
theorem liftVarKinds_getElem?_eq_perm_iff (c : CExpr R.signature) (ρ : H) (j : ℕ) :
    (CExpr.liftVarKinds T X ws c ρ)[j]? = some .perm ↔ (CExpr.varKinds c)[j]? = some none := by
  rw [liftVarKinds_eq_offsets T X ws c ρ, List.getElem?_map, ← map_fst_liftOffsets T X ws c, List.getElem?_map]
  cases (CExpr.liftOffsets T X ws c)[j]? with
  | none => simp
  | some x =>
      obtain ⟨o, π⟩ := x
      cases o <;> simp [offsetKind]

/-- **The kind at the lifts of the coordinate of a variable is the kind of the variable at the lifts.** -/
theorem getElem?_liftVarKinds_selectOf {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H) (j : Fin ps.length) :
    (CExpr.liftVarKinds T X ws c ρ)[(j : ℕ)]? = some (T.liftKindAt ρ e (CExpr.selectOf X ws hE j)) := by
  have hk := liftKinds_vars T X ws c ρ hE
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hk
  have hj : (j : ℕ) < (CExpr.liftVarKinds T X ws c ρ).length := by rw [hlen]; exact j.isLt
  have hp := hget j hj j.isLt
  have e1 : (T.liftKinds ρ e)[((CExpr.selectOf X ws hE j : Fin _) : ℕ)]? =
      some (T.liftKindAt ρ e (CExpr.selectOf X ws hE j)) := by
    unfold LiftedLetters.liftKindAt
    rw [List.get_eq_getElem, List.getElem?_eq_getElem]
    rfl
  rw [List.getElem?_eq_getElem hj]
  have e2 : (T.liftKinds ρ e)[((CExpr.selectOf X ws hE j : Fin _) : ℕ)]? =
      some ((CExpr.liftVarKinds T X ws c ρ).get ⟨j, hj⟩) := hp
  rw [e1] at e2
  rw [List.get_eq_getElem] at e2
  exact e2.symm

end Kinds

/-! ## The coupons, lifts, permitted lists and twists of the occurrences -/

attribute [local instance] Classical.propDecidable

section Occurrences

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (outP : CExpr R.signature → H)
  (houtP : ∀ (g : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {qs : List ℕ},
    CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm T.σ E.2.1)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))

/-- Every occurrence of the text has a coupon and a right lift. -/
theorem exists_occLifts_occIdx (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    ∃ k ρ, (CExpr.occLifts outP 1 c)[(T.occIdx e (CExpr.selectOf X ws hE) f : ℕ)]? = some (some (k, ρ)) := by
  set j := T.occIdx e (CExpr.selectOf X ws hE) f with hj
  have hperm : (CExpr.liftVarKinds T X ws c 1)[(j : ℕ)]? = some .perm := by
    rw [getElem?_liftVarKinds_selectOf T X ws hE 1 j, hj, T.liftKindAt_occIdx e (CExpr.selectOf X ws hE) f]
  have hvk := (liftVarKinds_getElem?_eq_perm_iff T X ws c 1 j).mp hperm
  have hlt : (j : ℕ) < (CExpr.occLifts outP 1 c).length := by
    rw [CExpr.length_occLifts]
    exact (List.getElem?_eq_some_iff.mp hvk).1
  obtain ⟨o, ho⟩ : ∃ o, (CExpr.occLifts outP 1 c)[(j : ℕ)]? = some o := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hs := (CExpr.occLifts_isSome outP 1 c j o ho).mp hvk
  obtain ⟨⟨k, ρ⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨k, ρ, ho⟩

/-- **The coupon of an occurrence of the text.** -/
def occCoupon (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) : Fin R.signature.coupons :=
  Classical.choose (exists_occLifts_occIdx T X ws outP hE f)

/-- **The right lift of an occurrence of the text.** -/
def occLift (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) : H :=
  Classical.choose (Classical.choose_spec (exists_occLifts_occIdx T X ws outP hE f))

/-- The occurrence lift at the occurrence index is the occurrence coupon and its lift. -/
theorem occLifts_occIdx (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    (CExpr.occLifts outP 1 c)[(T.occIdx e (CExpr.selectOf X ws hE) f : ℕ)]? =
      some (some (occCoupon T X ws outP hE f, occLift T X ws outP hE f)) :=
  Classical.choose_spec (Classical.choose_spec (exists_occLifts_occIdx T X ws outP hE f))

include houtP in
/-- The occurrence sits at a coupon of the expansion with its lift. -/
theorem mem_couponLifts_occIdx (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    (((CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f)) : ℕ),
        occCoupon T X ws outP hE f, occLift T X ws outP hE f) ∈ Expr.couponLifts T.σ 1 e := by
  obtain ⟨p, hp, hmem⟩ := occLifts_couponLifts T.σ X ws outP houtP c hE 1 _ _ _ (occLifts_occIdx T X ws outP hE f)
  have hp' : ((CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f)) : ℕ) = p := by
    rw [CExpr.selectOf_apply, List.get_eq_getElem]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp)
  rw [hp']
  exact hmem

include houtP in
/-- **The coupon of an occurrence sits at the coordinate of the occurrence.** -/
theorem coordCoupon_occIdx (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    Expr.coordCoupon e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ) =
      some (occCoupon T X ws outP hE f) :=
  Expr.coordCoupon_of_mem_couponLifts T.σ 1 e _ (mem_couponLifts_occIdx T X ws outP houtP hE f)

include houtP in
/-- **The class of the node of an occurrence has the right lift of the occurrence.** -/
theorem nodeClassAt_occIdx_lift {laws : R'.Laws} (M : MoritaLines R' laws)
    (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    (T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ)).lift =
      occLift T X ws outP hE f :=
  T.nodeClassAt_lift_of_mem_couponLifts M e _ (mem_couponLifts_occIdx T X ws outP houtP hE f)

/-- **The classes of the occurrences on the compressed text** (Lemmas 14.35 and 14.37: the class functions are applied
along the path, giving the class `B_f`): reading from the exterior class the classes of the component of the exterior
pair, a tensor product moving the class of its first arm by the output word of its second arm, gives at the variable of
every occurrence its coupon and the class of its node. -/
theorem occAt_classes_occIdx {laws : R'.Laws} (M : MoritaLines R' laws)
    (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    (CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) (LiftedLetters.ExtClass.root T M) c)[
        (T.occIdx e (CExpr.selectOf X ws hE) f : ℕ)]? =
      some (some (occCoupon T X ws outP hE f,
        T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ))) := by
  have hvk : (CExpr.varKinds c)[(T.occIdx e (CExpr.selectOf X ws hE) f : ℕ)]? = some none :=
    (CExpr.occLifts_isSome outP 1 c _ _ (occLifts_occIdx T X ws outP hE f)).mpr rfl
  obtain ⟨k, β, hkβ⟩ := CExpr.exists_occAt_of_varKinds (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g))
    (LiftedLetters.ExtClass.root T M) c hvk
  have hk : k = occCoupon T X ws outP hE f := by
    have h2 := occLifts_occIdx T X ws outP hE f
    rw [CExpr.occLifts_eq_occAt] at h2
    exact CExpr.occAt_coupon_eq _ _ _ _ c hkβ h2
  obtain ⟨p, hp, hmem⟩ := occAt_couponAt X ws (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g))
    LiftedLetters.ExtClass.word (fun g _ _ hg => by rw [outLettersC_spec X ws g hg]) c hE
    (LiftedLetters.ExtClass.root T M) _ k β hkβ
  have hp' : ((CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f)) : ℕ) = p := by
    rw [CExpr.selectOf_apply, List.get_eq_getElem]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp)
  have hcl := T.nodeClassAt_of_mem_couponAt M e (p, k, β) hmem
  rw [hkβ, hk, hp']
  exact congrArg (fun b => some (some (occCoupon T X ws outP hE f, b))) hcl.symm

variable {laws : R'.Laws} (M : MoritaLines R' laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a)

/-- **The permitted lists of an occurrence** (`S_f`, Lemma 14.35): those of its coupon at the class of its node. -/
def occPermitted (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) : Set R'.Perms :=
  T.permitted M mat A readers (T.liftedReader readers hreaders) (occCoupon T X ws outP hE f)
    (T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ))

/-- **The twist of an occurrence** (Lemmas 14.24 and 14.35): the twist of its coupon at the lift of the class of its
node. -/
def occTwist (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) : H :=
  nodeTwist T.σ (R.signature.input (occCoupon T X ws outP hE f)) (R.signature.output (occCoupon T X ws outP hE f))
    (T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ)).lift

include houtP in
/-- **The twist of an occurrence is the twist of its coupon at the right lift of the occurrence.** -/
theorem occTwist_eq (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    occTwist T X ws outP hE M f =
      nodeTwist T.σ (R.signature.input (occCoupon T X ws outP hE f)) (R.signature.output (occCoupon T X ws outP hE f))
        (occLift T X ws outP hE f) := by
  unfold occTwist
  rw [nodeClassAt_occIdx_lift T X ws outP houtP hE M f]

include houtP in
/-- **At a labelling with a nonzero record the list of every occurrence is permitted** (the path
argument of Lemma 14.35 at
the coordinate of the occurrence). -/
theorem permitted_occIdx_of_twRecord {act : H → R'.Perms → R'.Perms} (hA : TwistLaws R' A act)
    (hT : TwistsLetters A T laws) {d : ℕ} (code : R'.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (ℓ : Expr.Labels R'.Perms readers e)
    (h : twRecord R' laws T mat A readers (T.liftedReader readers hreaders) e ℓ ≠ 0)
    (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    ∃ g ∈ occPermitted T X ws outP hE M mat A readers hreaders f,
      (Expr.encode code hr e ℓ)[(CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ)]? =
        some (code g) := by
  obtain ⟨g, hg, hmem⟩ := LiftedLetters.permitted_of_twRecord (T := T) (M := M) (mat := mat) (A := A)
    (readers := readers) (hreaders := hreaders) hA hT e ℓ h _ _ (coordCoupon_occIdx T X ws outP houtP hE f)
  exact ⟨g, hmem, Expr.encode_getElem?_of_coordPerm code hr e ℓ _ g hg⟩

end Occurrences

end SymPlGH.Record.Direct
