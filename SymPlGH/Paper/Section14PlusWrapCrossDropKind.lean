module

public import SymPlGH.Paper.Section14PlusWrapBandDrop
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesExpand
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Cross
public import SymPlGH.Paper.Section14PlusColourTurnKinds

/-!
# The readers of a crossing wrap replaced by the kind of their letter (proof of Lemma 14.36, Rule 2)

The value of the key of a wrap sums the colour summands, replacing the readers at the colour turns by identities
(`dropReads`). At the crossings `χ` of a wrap by one letter the colour turns are the reader slots of the colour letters
(`plusColourCoords_eq_colF`), so the readers replaced are those of a set `P` of letters, whatever their position: the
readers of `e` of the letters of `P` replaced by identities (`readDropK`, labels `readDropKLab`) are `dropReads Q e`
whenever `Q` agrees with `P` at the kind of every reader slot (`KindDrops`, `dropReads_eq_readDropK`,
`dropLab_heq_readDropKLab`). In particular the two copies of the colour passing the letter inside `chiX` are replaced
alike (`dropReads_chiX_of_kind`).

The expansion `wrapXE eP rc chiE ed` of a wrap by one letter has its readers at `Q` replaced part by part, at the
coordinates shifted by the offsets of the parts (`dropReads_wrapXE`, labels `wrapXEMap`, `dropLab_wrapXE_heq`); at
the crossings of a string crossing the branch these are replaced by kind (`dropReads_wrapXE_chiX`,
`dropLab_wrapXE_chiX_heq`). `plusWrapPE` is `wrapXE` (`plusWrapPE_eq_wrapXE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Readers replaced by the kind of their letter -/

section DropKind

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The expression with the readers of the letters of `P` replaced by identities.** -/
def readDropK (P : Fin n → Bool) : ∀ {u v : List (Fin n)}, Expr S u v → Expr S u v
  | _, _, .coupon k => .coupon k
  | _, _, .id w => .id w
  | _, _, .read a => readOrId (P a) a
  | _, _, .comp f g => .comp (readDropK P f) (readDropK P g)
  | _, _, .tensor f g => .tensor (readDropK P f) (readDropK P g)

/-- **The labels read down to the expression with the readers of the letters of `P` replaced**: such a reader keeps
its list and forgets its slot. -/
def readDropKLab (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e →
    Expr.Labels G readers (readDropK P e)
  | _, _, .coupon _, g => g
  | _, _, .id _, g => g
  | _, _, .read a, ℓ => readOrIdLab (P a) a ℓ
  | _, _, .comp f g, ℓ => (ℓ.1, readDropKLab P f ℓ.2.1, readDropKLab P g ℓ.2.2)
  | _, _, .tensor f g, ℓ => (ℓ.1, readDropKLab P f ℓ.2.1, readDropKLab P g ℓ.2.2)

/-- **The coordinates `Q` agree with the letters `P` at the kinds of an expression**: at every coordinate whose kind is
the reader of a letter `a`, `Q` is `P a`. -/
def KindDrops (Q : ℕ → Bool) (P : Fin n → Bool) {u v : List (Fin n)} (e : Expr S u v) : Prop :=
  ∀ (j : ℕ) (a : Fin n), (Expr.kindIdx e).getD j 0 = a.succ → Q j = P a

theorem lt_arity_of_kindIdx_succ {u v : List (Fin n)} (e : Expr S u v) {j : ℕ} {a : Fin n}
    (h : (Expr.kindIdx e).getD j 0 = a.succ) : j < Expr.arity e := by
  have := lt_of_getD_succ h
  rwa [Expr.length_kindIdx] at this

theorem KindDrops.comp_left {Q : ℕ → Bool} {P : Fin n → Bool} {u v w : List (Fin n)} {f : Expr S u v}
    {g : Expr S v w} (h : KindDrops Q P (Expr.comp f g)) : KindDrops (fun i => Q (i + 1)) P f :=
  fun j a hj => h (j + 1) a (by rw [kindIdx_comp_left f g (lt_arity_of_kindIdx_succ f hj)]; exact hj)

theorem KindDrops.comp_right {Q : ℕ → Bool} {P : Fin n → Bool} {u v w : List (Fin n)} {f : Expr S u v}
    {g : Expr S v w} (h : KindDrops Q P (Expr.comp f g)) :
    KindDrops (fun i => Q (i + (1 + Expr.arity f))) P g :=
  fun j a hj => h (j + (1 + Expr.arity f)) a (by rw [kindIdx_comp_right f g j]; exact hj)

theorem KindDrops.tensor_left {Q : ℕ → Bool} {P : Fin n → Bool} {u v u' v' : List (Fin n)} {f : Expr S u v}
    {g : Expr S u' v'} (h : KindDrops Q P (Expr.tensor f g)) : KindDrops (fun i => Q (i + 1)) P f :=
  fun j a hj => h (j + 1) a (by rw [kindIdx_tensor_left f g (lt_arity_of_kindIdx_succ f hj)]; exact hj)

theorem KindDrops.tensor_right {Q : ℕ → Bool} {P : Fin n → Bool} {u v u' v' : List (Fin n)} {f : Expr S u v}
    {g : Expr S u' v'} (h : KindDrops Q P (Expr.tensor f g)) :
    KindDrops (fun i => Q (i + (1 + Expr.arity f))) P g :=
  fun j a hj => h (j + (1 + Expr.arity f)) a (by rw [kindIdx_tensor_right f g j]; exact hj)

/-- **Readers replaced at coordinates agreeing with the kinds are readers replaced by kind.** -/
theorem dropReads_eq_readDropK : ∀ (Q : ℕ → Bool) (P : Fin n → Bool) {u v : List (Fin n)} (e : Expr S u v),
    KindDrops Q P e → dropReads Q e = readDropK P e
  | _, _, _, _, .coupon _, _ => rfl
  | _, _, _, _, .id _, _ => rfl
  | Q, P, _, _, .read a, h => by
      change readOrId (Q 1) a = readOrId (P a) a
      rw [h 1 a rfl]
  | Q, P, _, _, .comp f g, h => by
      rw [dropReads_comp, dropReads_eq_readDropK _ P f h.comp_left, dropReads_eq_readDropK _ P g h.comp_right]
      rfl
  | Q, P, _, _, .tensor f g, h => by
      rw [dropReads_tensor, dropReads_eq_readDropK _ P f h.tensor_left,
        dropReads_eq_readDropK _ P g h.tensor_right]
      rfl

/-- **The labels read down at coordinates agreeing with the kinds are the labels read down by kind.** -/
theorem dropLab_heq_readDropKLab : ∀ (Q : ℕ → Bool) (P : Fin n → Bool) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e), KindDrops Q P e → HEq (dropLab Q e ℓ) (readDropKLab P e ℓ)
  | _, _, _, _, .coupon _, _, _ => HEq.rfl
  | _, _, _, _, .id _, _, _ => HEq.rfl
  | Q, P, _, _, .read a, ℓ, h => by
      change HEq (readOrIdLab (Q 1) a ℓ) (readOrIdLab (P a) a ℓ)
      rw [h 1 a rfl]
  | Q, P, _, _, .comp f g, ℓ, h =>
      heq_triple_mk ℓ.1 (dropLab_heq_readDropKLab _ P f ℓ.2.1 h.comp_left)
        (dropLab_heq_readDropKLab _ P g ℓ.2.2 h.comp_right)
  | Q, P, _, _, .tensor f g, ℓ, h =>
      heq_triple_mk ℓ.1 (dropLab_heq_readDropKLab _ P f ℓ.2.1 h.tensor_left)
        (dropLab_heq_readDropKLab _ P g ℓ.2.2 h.tensor_right)

/-- The expression with its source cast has its readers replaced by kind as the expression. -/
theorem readDropK_castSource (P : Fin n → Bool) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    readDropK P (castSource h e) = castSource h (readDropK P e) := by
  subst h
  rfl

/-- **The crossings of a string crossing the branch with the readers replaced by kind**: the same replacement in the
two copies of the colour passing the letter. -/
theorem readDropK_chiX (P : Fin n → Bool) {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) :
    readDropK P (chiX XR XD) = chiX (readDropK P XR) (readDropK P XD) := rfl

/-- **The crossings of the colour wires of a side with the readers replaced by kind.** -/
theorem readDropK_sideChiX (P : Fin n → Bool) {a c c' : Fin n}
    (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) :
    readDropK P (sideChiX XR XD) = sideChiX (readDropK P XR) (readDropK P XD) := rfl

/-- **The crossings of a string crossing the branch with the readers at `Q` replaced**, when `Q` agrees with the
letters `P` at the kinds: both copies of the colour passing the letter become `readDropK P XR`. -/
theorem dropReads_chiX_of_kind (Q : ℕ → Bool) (P : Fin n → Bool) {a c c' : Fin n}
    (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c])) (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'])))
    (h : KindDrops Q P (chiX XR XD)) :
    dropReads Q (chiX XR XD) = chiX (readDropK P XR) (readDropK P XD) :=
  dropReads_eq_readDropK Q P _ h

/-- **The labels of the crossings of a string crossing the branch read down at `Q`** are those read down by kind. -/
theorem dropLab_chiX_heq (Q : ℕ → Bool) (P : Fin n → Bool) {a c c' : Fin n}
    (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c])) (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'])))
    (h : KindDrops Q P (chiX XR XD)) (μ : Expr.Labels G readers (chiX XR XD)) :
    HEq (dropLab Q (chiX XR XD) μ)
      (readDropKLab P (chiX XR XD) μ : Expr.Labels G readers (chiX (readDropK P XR) (readDropK P XD))) :=
  dropLab_heq_readDropKLab Q P _ μ h

end DropKind

/-! ## The expansion of a wrap by one letter, part by part -/

section Wrap

variable {n : ℕ} {S : CouponSignature n}

/-- The offset of the read cup of the letter in the expansion of a wrap by one letter. -/
abbrev wrapOffR {wP wP' : List (Fin n)} (eP : OExpr S wP wP') : ℕ := 2 + Expr.arity eP

/-- The offset of the crossings `χ` in the expansion of a wrap by one letter. -/
abbrev wrapOffC {wP wP' : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a']) : ℕ :=
  4 + Expr.arity eP + Expr.arity rc

/-- The offset of the wrapped disc in the expansion of a wrap by one letter. -/
abbrev wrapOffD {wP wP' up : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a'])
    (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) : ℕ :=
  8 + Expr.arity eP + Expr.arity rc + Expr.arity chiE

/-- **The expansion of a wrap by one letter with the readers at `Q` replaced**: the readers of each part replaced at
the coordinates shifted by the offset of the part. -/
theorem dropReads_wrapXE (Q : ℕ → Bool) {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP')
    (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd) :
    dropReads Q (wrapXE eP rc chiE ed) =
      wrapXE (dropReads (fun i => Q (i + 2)) eP) (dropReads (fun i => Q (i + wrapOffR eP)) rc)
        (dropReads (fun i => Q (i + wrapOffC eP rc)) chiE) (dropReads (fun i => Q (i + wrapOffD eP rc chiE)) ed) := by
  unfold wrapXE
  rw [dropReads_comp, dropReads_tensor, dropReads_castSource, dropReads_comp, dropReads_tensor, dropReads_castSource,
    dropReads_tensor, dropReads_tensor]
  simp only [Expr.arity, wrapOffR, wrapOffC, wrapOffD]
  congr 3 <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;>
    first
    | (funext i; congr 1; omega)
    | (congr 1; funext i; congr 1; omega)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {readers : Fin n → ℕ}

/-- **The labels of the expansion of a wrap by one letter, mapped part by part**: the labels of the identity of the
port, of the read cup, of the crossings and of the wrapped disc mapped by `fP`, `fR`, `fC`, `fD`, the others kept. -/
def wrapXEMap {wP wP' up vd : List (Fin n)} {a a' : Fin n} {eP eP₂ : OExpr S wP wP'} {rc rc₂ : OExpr S [] [a, a']}
    {chiE chiE₂ : OExpr S (wP' ++ [a]) ([a] ++ up)} {ed ed₂ : OExpr S up vd}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fR : Expr.Labels R.Perms readers rc → Expr.Labels R.Perms readers rc₂)
    (fC : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    (μ : Expr.Labels R.Perms readers (wrapXE eP rc chiE ed)) :
    Expr.Labels R.Perms readers (wrapXE eP₂ rc₂ chiE₂ ed₂) :=
  (μ.1, (μ.2.1.1, fP μ.2.1.2.1, fR μ.2.1.2.2), castSourceLab (List.append_assoc wP' [a] [a']) _
    ((castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).1,
      ((castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.1.1,
        fC (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.1.2.1,
        (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.1.2.2),
      castSourceLab (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a']) _
        ((castSourceLabInv (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a']) _
            (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.2).1,
          (castSourceLabInv (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a']) _
            (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.2).2.1,
          ((castSourceLabInv (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a']) _
              (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.2).2.2.1,
            fD (castSourceLabInv (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a']) _
              (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.2).2.2.2.1,
            (castSourceLabInv (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a']) _
              (castSourceLabInv (List.append_assoc wP' [a] [a']) _ μ.2.2).2.2).2.2.2.2))))

set_option maxHeartbeats 4000000 in
/-- **The labels of the expansion of a wrap by one letter read down at `Q`, part by part**: `wrapXEMap` of the labels
of the parts read down at the coordinates shifted by their offsets, whenever the maps of the parts are these. -/
theorem dropLab_wrapXE_heq_of (Q : ℕ → Bool) {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP')
    (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd)
    {eP₂ : OExpr S wP wP'} {rc₂ : OExpr S [] [a, a']} {chiE₂ : OExpr S (wP' ++ [a]) ([a] ++ up)} {ed₂ : OExpr S up vd}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fR : Expr.Labels R.Perms readers rc → Expr.Labels R.Perms readers rc₂)
    (fC : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    (hP : ∀ ℓ, HEq (dropLab (fun i => Q (i + 2)) eP ℓ) (fP ℓ))
    (hR : ∀ ℓ, HEq (dropLab (fun i => Q (i + wrapOffR eP)) rc ℓ) (fR ℓ))
    (hC : ∀ ℓ, HEq (dropLab (fun i => Q (i + wrapOffC eP rc)) chiE ℓ) (fC ℓ))
    (hD : ∀ ℓ, HEq (dropLab (fun i => Q (i + wrapOffD eP rc chiE)) ed ℓ) (fD ℓ))
    (μ : Expr.Labels R.Perms readers (wrapXE eP rc chiE ed)) :
    HEq (dropLab Q (wrapXE eP rc chiE ed) μ) (wrapXEMap fP fR fC fD μ) := by
  have hf : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) {Q₁ Q₂ : ℕ → Bool}
      {β : Type} {f : Expr.Labels R.Perms readers e → β},
      (∀ ℓ, HEq (dropLab Q₂ e ℓ) (f ℓ)) → (∀ i, Q₁ i = Q₂ i) → HEq (dropLab Q₁ e ℓ) (f ℓ) :=
    by intro u v e ℓ Q₁ Q₂ β f hfe hQ; exact (heq_dropLab_fun e ℓ (funext hQ)).trans (hfe ℓ)
  refine heq_triple_mk μ.1 (heq_triple_mk μ.2.1.1 (hf _ _ hP ?_) (hf _ _ hR ?_)) ?_
  rotate_left 2
  · refine (dropLab_castSource_heq _ _ _ μ.2.2).trans (HEq.trans ?_ (castSourceLab_heq _ _ _).symm)
    refine heq_triple_mk _ (heq_triple_mk _ (hf _ _ hC ?_) HEq.rfl) ?_
    · intro i
      simp only [wrapOffC, Expr.arity]
      congr 1
      omega
    refine (dropLab_castSource_heq _ _ _ _).trans (HEq.trans ?_ (castSourceLab_heq _ _ _).symm)
    refine heq_triple_mk _ HEq.rfl (heq_triple_mk _ (hf _ _ hD ?_) HEq.rfl)
    intro i
    simp only [wrapOffD, Expr.arity]
    congr 1
    omega
  · intro i
    rfl
  · intro i
    simp only [wrapOffR]
    congr 1
    omega

/-- **The labels of the expansion of a wrap by one letter read down at `Q`**: those of the parts read down at the
coordinates shifted by their offsets. -/
theorem dropLab_wrapXE_heq (Q : ℕ → Bool) {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP')
    (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd)
    (μ : Expr.Labels R.Perms readers (wrapXE eP rc chiE ed)) :
    HEq (dropLab Q (wrapXE eP rc chiE ed) μ)
      (wrapXEMap (dropLab (fun i => Q (i + 2)) eP) (dropLab (fun i => Q (i + wrapOffR eP)) rc)
        (dropLab (fun i => Q (i + wrapOffC eP rc)) chiE) (dropLab (fun i => Q (i + wrapOffD eP rc chiE)) ed) μ) :=
  dropLab_wrapXE_heq_of Q eP rc chiE ed _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun _ => HEq.rfl) μ

/-- The kind at the crossings of the expansion of a wrap by one letter is the kind in the crossings. -/
theorem kindIdx_wrapXE_chi {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP')
    (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd) {j : ℕ}
    (hj : j < Expr.arity chiE) :
    (Expr.kindIdx (wrapXE eP rc chiE ed)).getD (j + wrapOffC eP rc) 0 = (Expr.kindIdx chiE).getD j 0 := by
  have hc : ∀ {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v),
      Expr.kindIdx (castSource h e) = Expr.kindIdx e := by
    intro u u' v h e
    subst h
    rfl
  unfold wrapXE
  rw [show j + wrapOffC eP rc = (j + 1 + 1) + (1 + Expr.arity (Expr.tensor eP rc)) by
    simp only [wrapOffC, Expr.arity]; omega, kindIdx_comp_right, hc, kindIdx_comp_left _ _ (by
      simp only [Expr.arity]; omega), kindIdx_tensor_left _ _ hj]

/-- The kind at the wrapped disc of the expansion of a wrap by one letter is the kind in the wrapped disc. -/
theorem kindIdx_wrapXE_disc {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP')
    (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd) {j : ℕ}
    (hj : j < Expr.arity ed) :
    (Expr.kindIdx (wrapXE eP rc chiE ed)).getD (j + wrapOffD eP rc chiE) 0 = (Expr.kindIdx ed).getD j 0 := by
  have hc : ∀ {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v),
      Expr.kindIdx (castSource h e) = Expr.kindIdx e := by
    intro u u' v h e
    subst h
    rfl
  unfold wrapXE
  rw [show j + wrapOffD eP rc chiE = ((((j + 1) + (1 + Expr.arity (Expr.id (S := S) [a]))) +
      (1 + Expr.arity (Expr.tensor chiE (Expr.id (S := S) [a'])))) + (1 + Expr.arity (Expr.tensor eP rc))) by
    simp only [wrapOffD, Expr.arity]; omega, kindIdx_comp_right, hc, kindIdx_comp_right, hc, kindIdx_tensor_right,
    kindIdx_tensor_left _ _ hj]

/-- **The coordinates agree with the letters at the crossings of a wrap by one letter** when they do at the kinds of
the expansion at the crossings. -/
theorem KindDrops.wrapXE_chi {Q : ℕ → Bool} {P : Fin n → Bool} {wP wP' up vd : List (Fin n)} {a a' : Fin n}
    (eP : OExpr S wP wP') (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd)
    (h : ∀ (j : ℕ) (b : Fin n), j < Expr.arity chiE →
      (Expr.kindIdx (wrapXE eP rc chiE ed)).getD (j + wrapOffC eP rc) 0 = b.succ → Q (j + wrapOffC eP rc) = P b) :
    KindDrops (fun i => Q (i + wrapOffC eP rc)) P chiE := by
  intro j b hj
  have hlt := lt_arity_of_kindIdx_succ chiE hj
  refine h j b hlt ?_
  rw [kindIdx_wrapXE_chi eP rc chiE ed hlt]
  exact hj

/-! ## The crossings of a string crossing the branch, replaced by kind -/

/-- **The expansion of a wrap by a string of one letter crossing the branch with the readers at `Q` replaced** (the
key value of a crossing wrap, Lemma 14.36, Rule 2): when `Q` agrees with the letters `P` at the kinds of the crossings
`chiX XR XD`, the crossings have the readers of the letters of `P` replaced, the same in both copies of `XR`, and the
identity of the port, the read cup and the wrapped disc have their readers replaced at the shifted coordinates. -/
theorem dropReads_wrapXE_chiX (Q : ℕ → Bool) (P : Fin n → Bool) {wP vd : List (Fin n)} {a a' c c' : Fin n}
    (eP : OExpr S wP ([c'] ++ ([c] ++ [c]))) (rc : OExpr S [] [a, a'])
    (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c])) (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'])))
    (ed : OExpr S ([c'] ++ ([c] ++ [c])) vd)
    (h : KindDrops (fun i => Q (i + wrapOffC eP rc)) P (chiX XR XD)) :
    dropReads Q (wrapXE eP rc (chiX XR XD) ed) =
      wrapXE (dropReads (fun i => Q (i + 2)) eP) (dropReads (fun i => Q (i + wrapOffR eP)) rc)
        (chiX (readDropK P XR) (readDropK P XD))
        (dropReads (fun i => Q (i + wrapOffD eP rc (chiX XR XD))) ed) := by
  rw [dropReads_wrapXE, dropReads_chiX_of_kind _ P XR XD h]

/-- **The labels of the expansion of a wrap by a string of one letter crossing the branch read down at `Q`**: those of
the crossings read down by kind, the others at the shifted coordinates. -/
theorem dropLab_wrapXE_chiX_heq (Q : ℕ → Bool) (P : Fin n → Bool) {wP vd : List (Fin n)} {a a' c c' : Fin n}
    (eP : OExpr S wP ([c'] ++ ([c] ++ [c]))) (rc : OExpr S [] [a, a'])
    (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c])) (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'])))
    (ed : OExpr S ([c'] ++ ([c] ++ [c])) vd)
    (h : KindDrops (fun i => Q (i + wrapOffC eP rc)) P (chiX XR XD))
    (μ : Expr.Labels R.Perms readers (wrapXE eP rc (chiX XR XD) ed)) :
    HEq (dropLab Q (wrapXE eP rc (chiX XR XD) ed) μ)
      (wrapXEMap (chiE₂ := chiX (readDropK P XR) (readDropK P XD)) (dropLab (fun i => Q (i + 2)) eP)
        (dropLab (fun i => Q (i + wrapOffR eP)) rc) (readDropKLab P (chiX XR XD))
        (dropLab (fun i => Q (i + wrapOffD eP rc (chiX XR XD))) ed) μ) :=
  dropLab_wrapXE_heq_of Q eP rc _ ed _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun ℓ => dropLab_chiX_heq _ P XR XD h ℓ) (fun _ => HEq.rfl) μ

end Wrap

/-! ## At `D⁺` -/

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **`plusWrapPE` is the expansion `wrapXE` of a wrap by one letter.** -/
theorem plusWrapPE_eq_wrapXE {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    plusWrapPE X R ex x eP rc chiE ed = wrapXE eP rc chiE ed := rfl

end Plus

end SymPlGH.Paper.Section14Record
