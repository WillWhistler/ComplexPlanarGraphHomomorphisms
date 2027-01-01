module

public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.LabelledRouteKinds

/-!
# The lifts of the text and the kinds of its variables at the lifts

Lemma 14.35, read in the labelled frame of Lemma 14.34 (the propagation of the lifts: a composite keeps the common right
lift, in a tensor product the first arm is read at the left lift of the output of the second) and of Lemma 14.37 (the
lifts are computed from the permutations of the words, the common cut from the right child first), before any label is
assigned.

At a right lift `ρ` a reader of the letter `a` reads the typed letter of `a` at the left lift of `[a]`, a reader layer
reads every letter at the left lift of the rest of the layer, a composite passes `ρ` to both arms, and a tensor product
passes to its first arm the left lift of the output letters of its second (`outLettersC`). These are the kinds of the
variables of the text at the lifts (`CExpr.liftVarKinds`):

* `outLettersC_spec`: the output letters of the compressed expression are those of its expansion;
* `liftKinds_vars`: the kind at the lifts of the label of the expansion at the coordinate of every variable is the kind
  of the variable at the lifts;
* `ofFn_liftKindAt_textSelect`: on a closed expansion, the kinds at the lifts of the selected labels;
* `ofFn_labelledKindOf`: for the route, the kinds of the variables of the labelled record route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifts

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **The output letters of an expansion are the output letters of the compressed expression.** -/
theorem outLettersC_spec : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → E.2.1 = outLettersC X ws c
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at h with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hw := outLettersC_spec g hg
        exact hw
      · exact absurd h (by simp)
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change v ++ v' = outLettersC X ws f ++ outLettersC X ws g
        rw [← outLettersC_spec f hf, ← outLettersC_spec g hg]
      · exact absurd h (by simp)

/-- **The kinds at the lifts of the readers of a reader layer**: every letter is read at its typed letter at the left
lift of the rest of the layer from it on. -/
def selectLiftKinds : List (Fin R.letters) → H → List (LabShape R'.letters)
  | [], _ => []
  | a :: w, ρ => .reader (T.lo (leftLift T.σ (a :: w) ρ) a) :: selectLiftKinds w ρ

/-- **The kinds of the variables of a compressed expression at the lifts** from the right lift `ρ` (Lemma 14.34):
an occurrence is a slot permutation, a reader reads its typed letter at the left lift of its letter, a composite keeps
the right lift, and the first arm of a tensor product is read at the left lift of the output of the second. -/
def CExpr.liftVarKinds : CExpr R.signature → H → List (LabShape R'.letters)
  | .occ _, _ => [.perm]
  | .read a, ρ => [.reader (T.lo (leftLift T.σ [a] ρ) a)]
  | .select ls, ρ => selectLiftKinds T ls ρ
  | .comp f g, ρ => CExpr.liftVarKinds f ρ ++ CExpr.liftVarKinds g ρ
  | .tensor f g, ρ => CExpr.liftVarKinds f (leftLift T.σ (outLettersC X ws g) ρ) ++ CExpr.liftVarKinds g ρ
  | _, _ => []

/-- Casting the source does not change the lifted kinds. -/
theorem liftKinds_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v) (ρ : H) :
    T.liftKinds ρ (castSource h e) = T.liftKinds ρ e := by
  subst h
  rfl

/-- The kinds at the lifts of the readers of a reader layer, at the reader slots of the layer. -/
theorem liftKinds_readsOn : ∀ (ls : List (Fin R.letters)) (ρ : H),
    List.Forall₂ (fun k p => (T.liftKinds ρ (readsOn (S := R.signature) ls))[p]? = some k)
      (selectLiftKinds T ls ρ) (readsSlots ls)
  | [], _ => List.Forall₂.nil
  | a :: w, ρ => by
      have hk : T.liftKinds ρ (readsOn (S := R.signature) (a :: w)) =
          .perm :: ([.perm, .reader (T.lo (leftLift T.σ [a] (leftLift T.σ w ρ)) a)] ++
            T.liftKinds ρ (readsOn (S := R.signature) w)) := by
        simp only [readsOn, liftKinds_castSource]
        rfl
      have hl : leftLift T.σ [a] (leftLift T.σ w ρ) = leftLift T.σ (a :: w) ρ :=
        (leftLift_append T.σ [a] w ρ).symm
      change List.Forall₂ _ (_ :: selectLiftKinds T w ρ) (2 :: (readsSlots w).map (· + 3))
      refine List.Forall₂.cons ?_ ?_
      · rw [hk, hl]
        rfl
      · refine List.forall₂_map_right_iff.mpr ((liftKinds_readsOn w ρ).imp ?_)
        intro k p hp
        rw [hk, show p + 3 = (2 + p) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp)]
        simpa using hp

/-- The left part of the labels of a composite or tensor product: a label of the first arm, shifted past the root. -/
theorem forall₂_liftKinds_left {α : Type} {ks : List α} {pf : List ℕ} {A B : List α} (a : α)
    (h : List.Forall₂ (fun k p => A[p]? = some k) ks pf) :
    List.Forall₂ (fun k p => (a :: (A ++ B))[p]? = some k) ks (pf.map (· + 1)) := by
  refine List.forall₂_map_right_iff.mpr (h.imp ?_)
  intro k p hp
  have hlt : p < A.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hp
    exact absurd hp (by simp)
  rw [getElem?_kindIdx_append_left _ _ _ hlt]
  exact hp

/-- The right part of the labels of a composite or tensor product: a label of the second arm, shifted past the root
and the first arm. -/
theorem forall₂_liftKinds_right {α : Type} {ks : List α} {pg : List ℕ} {A B : List α} (a : α) {m : ℕ}
    (hm : A.length = m) (h : List.Forall₂ (fun k p => B[p]? = some k) ks pg) :
    List.Forall₂ (fun k p => (a :: (A ++ B))[p]? = some k) ks (pg.map (· + (1 + m))) := by
  refine List.forall₂_map_right_iff.mpr (h.imp ?_)
  intro k p hp
  rw [← hm, getElem?_kindIdx_append_right]
  exact hp

/-- **The kind at the lifts of the label at the coordinate of every variable is the kind of the variable at the
lifts.** -/
theorem liftKinds_vars : ∀ (c : CExpr R.signature) (ρ : H) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) →
      List.Forall₂ (fun k p => (T.liftKinds ρ E.2.2)[p]? = some k) (CExpr.liftVarKinds T X ws c ρ) ps
  | .occ k, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.cons rfl List.Forall₂.nil
  | .read a, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.cons rfl List.Forall₂.nil
  | .table l s t, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .identity w, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .cup w, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .cap w, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .select ls, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact liftKinds_readsOn T ls ρ
  | .comp f g, ρ, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at h with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change List.Forall₂ (fun k p => (.perm :: (T.liftKinds ρ e ++ T.liftKinds ρ (castSource rfl e')))[p]? = some k)
          (CExpr.liftVarKinds T X ws f ρ ++ CExpr.liftVarKinds T X ws g ρ) _
        exact List.rel_append (forall₂_liftKinds_left _ (liftKinds_vars f ρ hf))
          (forall₂_liftKinds_right _ (T.length_liftKinds ρ e) (liftKinds_vars g ρ hg))
      · exact absurd h (by simp)
  | .tensor f g, ρ, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv : outLettersC X ws g = v' := (outLettersC_spec X ws g hg).symm
        change List.Forall₂
          (fun k p => (.perm :: (T.liftKinds (leftLift T.σ v' ρ) e ++ T.liftKinds ρ e'))[p]? = some k)
          (CExpr.liftVarKinds T X ws f (leftLift T.σ (outLettersC X ws g) ρ) ++ CExpr.liftVarKinds T X ws g ρ) _
        rw [hv]
        exact List.rel_append (forall₂_liftKinds_left _ (liftKinds_vars f (leftLift T.σ v' ρ) hf))
          (forall₂_liftKinds_right _ (T.length_liftKinds _ e) (liftKinds_vars g ρ hg))
      · exact absurd h (by simp)

/-- **The kinds at the lifts of the selected labels are the kinds of the variables at the lifts** (closed
expansion). -/
theorem ofFn_liftKindAt_textSelect {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H) :
    List.ofFn (fun j => T.liftKindAt ρ (closedOf (CExpr.expandVars X ws c)) (CExpr.textSelect X ws c j)) =
      CExpr.liftVarKinds T X ws c ρ := by
  have hk := liftKinds_vars T X ws c ρ h
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hk
  have hv : CExpr.textVars X ws c = ps := CExpr.textVars_eq X ws h
  have key : ∀ (j : Fin (CExpr.textVars X ws c).length) (hj : j.val < (CExpr.liftVarKinds T X ws c ρ).length),
      T.liftKindAt ρ (closedOf (CExpr.expandVars X ws c)) (CExpr.textSelect X ws c j) =
        (CExpr.liftVarKinds T X ws c ρ)[j.val] := by
    intro j hj
    have hjp : j.val < ps.length := by rw [← hv]; exact j.isLt
    have hp := hget j.val hj hjp
    simp only [List.get_eq_getElem] at hp
    have hsel : (CExpr.textSelect X ws c j).val = ps[j.val] := by
      rw [CExpr.textSelect_val]
      simp only [List.get_eq_getElem]
      congr 1
    unfold LiftedLetters.liftKindAt
    have hcl : closedOf (CExpr.expandVars X ws c) = e := by simp only [h, closedOf]
    revert hsel
    generalize CExpr.textSelect X ws c j = t
    revert t
    rw [hcl]
    intro t hsel
    simp only [List.get_eq_getElem, Fin.val_cast]
    rw [← hsel, List.getElem?_eq_getElem (by rw [T.length_liftKinds]; exact t.isLt)] at hp
    exact Option.some.inj hp
  apply List.ext_getElem
  · simp [hv, hlen]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact key _ (by simpa using h2)

/-! ## The offsets of the lifts and the tokens -/

/-- **The offsets of the readers of a reader layer**: every letter with the inverse permutation of the layer from it
on, its typed letter being read at that offset times the right lift. -/
def selectOffsets : List (Fin R.letters) → List (Option (Fin R.letters) × H)
  | [] => []
  | a :: w => (some a, (wordPerm T.σ (a :: w))⁻¹) :: selectOffsets w

/-- **The offsets of the variables of a compressed expression**: every variable with its letter (none at an
occurrence) and the element `π` such that, from the right lift `ρ`, its typed letter is read at `π * ρ`. -/
def CExpr.liftOffsets : CExpr R.signature → List (Option (Fin R.letters) × H)
  | .occ _ => [(none, 1)]
  | .read a => [(some a, (T.σ a)⁻¹)]
  | .select ls => selectOffsets T ls
  | .comp f g => CExpr.liftOffsets f ++ CExpr.liftOffsets g
  | .tensor f g => (CExpr.liftOffsets f).map (fun x => (x.1, x.2 * (wordPerm T.σ (outLettersC X ws g))⁻¹)) ++
      CExpr.liftOffsets g
  | _ => []

/-- The kind at the lifts of a variable with its offset, from the right lift `ρ`. -/
def offsetKind (ρ : H) : Option (Fin R.letters) × H → LabShape R'.letters
  | (none, _) => .perm
  | (some a, π) => .reader (T.lo (π * ρ) a)

/-- The selected lift kinds are the offset kinds of the selected offsets. -/
theorem selectLiftKinds_eq_offsets : ∀ (ls : List (Fin R.letters)) (ρ : H),
    selectLiftKinds T ls ρ = (selectOffsets T ls).map (offsetKind T ρ)
  | [], _ => rfl
  | a :: w, ρ => by
      simp only [selectLiftKinds, selectOffsets, List.map_cons, offsetKind, selectLiftKinds_eq_offsets w ρ]
      rfl

/-- **The kinds of the variables at the lifts are read off their offsets.** -/
theorem liftVarKinds_eq_offsets : ∀ (c : CExpr R.signature) (ρ : H),
    CExpr.liftVarKinds T X ws c ρ = (CExpr.liftOffsets T X ws c).map (offsetKind T ρ)
  | .occ _, _ => rfl
  | .read a, ρ => by
      simp [CExpr.liftVarKinds, CExpr.liftOffsets, offsetKind, leftLift]
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select ls, ρ => selectLiftKinds_eq_offsets T ls ρ
  | .comp f g, ρ => by
      simp only [CExpr.liftVarKinds, CExpr.liftOffsets, List.map_append, liftVarKinds_eq_offsets f ρ,
        liftVarKinds_eq_offsets g ρ]
  | .tensor f g, ρ => by
      simp only [CExpr.liftVarKinds, CExpr.liftOffsets, List.map_append, List.map_map,
        liftVarKinds_eq_offsets f, liftVarKinds_eq_offsets g ρ]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      obtain ⟨o, π⟩ := x
      cases o <;> simp [offsetKind, leftLift, mul_assoc]

/-- The permutation of the word at an oriented address. -/
def portWordPerm (q : ℕ × Bool) : H := wordPerm T.σ ((portWordAt ws q).map X.letterOf)

/-- The permutation of the dual of the word at an oriented address. -/
def dualPortPerm (q : ℕ × Bool) : H := wordPerm T.σ ((WordNode.dualWord (portWordAt ws q)).map X.letterOf)

/-- The letter of a token number, when it is a letter. -/
def tokenLetter (a : ℕ) : Option (Fin R.letters) := if h : a < R.letters then some ⟨a, h⟩ else none

/-- **The permutation of a token**: of the output word of its node; of its letter at a reader and at a letter of a
selection. -/
def tokenPerm (t : CToken) : H :=
  if t.1 = 0 then (if h : t.2.1 < R.signature.coupons then wordPerm T.σ (R.signature.output ⟨t.2.1, h⟩) else 1)
  else if t.1 = 1 ∨ t.1 = 7 then ((tokenLetter (R := R) t.2.1).map T.σ).getD 1
  else if t.1 = 2 then portWordPerm T X ws t.2.2.2
  else if t.1 = 3 then portWordPerm T X ws t.2.2.1
  else if t.1 = 4 then dualPortPerm T X ws t.2.2.1 * portWordPerm T X ws t.2.2.1
  else 1

/-- **One token of the stack reading of the offsets**: a node pushes the permutation of its output word with the
offsets of its variables; a letter of a selection extends the selection on top; a composite joins the offsets of its
two arms, and a tensor product moves the offsets of its first arm past the output of its second. -/
def liftOffsetStep (st : List (H × List (Option (Fin R.letters) × H))) (tp : CToken × H) :
    List (H × List (Option (Fin R.letters) × H)) :=
  if tp.1.1 = 8 then ((st[0]?.getD (1, [])).1, (st[1]?.getD (1, [])).2 ++ (st[0]?.getD (1, [])).2) :: st.drop 2
  else if tp.1.1 = 9 then
    ((st[0]?.getD (1, [])).1 * (st[1]?.getD (1, [])).1,
      (st[1]?.getD (1, [])).2.map (fun x => (x.1, x.2 * (st[0]?.getD (1, [])).1⁻¹)) ++ (st[0]?.getD (1, [])).2) ::
      st.drop 2
  else if tp.1.1 = 7 then
    (tp.2 * (st[0]?.getD (1, [])).1, (st[0]?.getD (1, [])).2.map (fun x => (x.1, x.2 * tp.2⁻¹)) ++
      [(tokenLetter (R := R) tp.1.2.1, tp.2⁻¹)]) :: st.drop 1
  else if tp.1.1 = 0 then (tp.2, [(none, 1)]) :: st
  else if tp.1.1 = 1 then (tp.2, [(tokenLetter (R := R) tp.1.2.1, tp.2⁻¹)]) :: st
  else if tp.1.1 = 6 then (1, []) :: st
  else (tp.2, []) :: st

/-- Appending a letter `b` multiplies the lifts of the earlier selected offsets by the inverse of
    `σ b` and adds the entry `(some b, (σ b)⁻¹)`. -/
theorem selectOffsets_append_singleton : ∀ (ls : List (Fin R.letters)) (b : Fin R.letters),
    selectOffsets T (ls ++ [b]) =
      (selectOffsets T ls).map (fun x => (x.1, x.2 * (T.σ b)⁻¹)) ++ [(some b, (T.σ b)⁻¹)]
  | [], b => by simp [selectOffsets]
  | a :: w, b => by
      simp only [List.cons_append, selectOffsets, List.map_cons, selectOffsets_append_singleton w b]
      congr 2
      rw [← List.cons_append, wordPerm_append]
      simp [mul_inv_rev]

/-- The letters of a selection extend the selection on top of the stack. -/
theorem foldl_liftOffsetStep_letters (rest : List (CToken × H)) (st : List (H × List (Option (Fin R.letters) × H))) :
    ∀ (ls' ls : List (Fin R.letters)),
      ((ls'.map fun a => (CExpr.letterTok a, tokenPerm T X ws (CExpr.letterTok a))) ++ rest).foldl liftOffsetStep
          ((wordPerm T.σ ls, selectOffsets T ls) :: st) =
        rest.foldl liftOffsetStep ((wordPerm T.σ (ls ++ ls'), selectOffsets T (ls ++ ls')) :: st)
  | [], ls => by simp
  | b :: ls', ls => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have hb : tokenPerm T X ws (CExpr.letterTok b) = T.σ b := by
        simp [tokenPerm, tokenLetter, b.isLt]
      have hstep : liftOffsetStep ((wordPerm T.σ ls, selectOffsets T ls) :: st)
          (CExpr.letterTok b, tokenPerm T X ws (CExpr.letterTok b)) =
          (wordPerm T.σ (ls ++ [b]), selectOffsets T (ls ++ [b])) :: st := by
        rw [hb, selectOffsets_append_singleton, wordPerm_append]
        simp [liftOffsetStep, tokenLetter, b.isLt]
      rw [hstep, foldl_liftOffsetStep_letters rest st ls' (ls ++ [b])]
      simp

/-- **The stack reading of the tokens of a compressed expression pushes the permutation of its output letters with
the offsets of its variables.** -/
theorem foldl_liftOffsetStep_tokens : ∀ (c : CExpr R.signature) (rest : List (CToken × H))
    (st : List (H × List (Option (Fin R.letters) × H))),
    ((c.tokens.map fun t => (t, tokenPerm T X ws t)) ++ rest).foldl liftOffsetStep st =
      rest.foldl liftOffsetStep ((wordPerm T.σ (outLettersC X ws c), CExpr.liftOffsets T X ws c) :: st)
  | .occ k, rest, st => by
      simp [CExpr.tokens, liftOffsetStep, tokenPerm, k.isLt, outLettersC, CExpr.liftOffsets]
  | .read a, rest, st => by
      simp [CExpr.tokens, liftOffsetStep, tokenPerm, tokenLetter, a.isLt, outLettersC, CExpr.liftOffsets]
  | .table l s t, rest, st => by
      simp [CExpr.tokens, liftOffsetStep, tokenPerm, outLettersC, CExpr.liftOffsets, portWordPerm]
  | .identity w, rest, st => by
      simp [CExpr.tokens, liftOffsetStep, tokenPerm, outLettersC, CExpr.liftOffsets, portWordPerm]
  | .cup w, rest, st => by
      simp [CExpr.tokens, liftOffsetStep, tokenPerm, outLettersC, CExpr.liftOffsets, portWordPerm, dualPortPerm,
        wordPerm_append]
  | .cap w, rest, st => by
      simp [CExpr.tokens, liftOffsetStep, tokenPerm, outLettersC, CExpr.liftOffsets]
  | .select ls, rest, st => by
      simp only [CExpr.tokens, List.map_cons, List.cons_append, List.foldl_cons]
      have h6 : liftOffsetStep st ((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false))) =
          (wordPerm T.σ [], selectOffsets T []) :: st := by
        simp [liftOffsetStep, selectOffsets]
      rw [h6, List.map_map]
      have := foldl_liftOffsetStep_letters T X ws rest st ls []
      simpa [Function.comp_def, outLettersC, CExpr.liftOffsets] using this
  | .comp f g, rest, st => by
      simp only [CExpr.tokens, List.map_append, List.append_assoc]
      rw [foldl_liftOffsetStep_tokens f, foldl_liftOffsetStep_tokens g]
      simp [liftOffsetStep, outLettersC, CExpr.liftOffsets]
  | .tensor f g, rest, st => by
      simp only [CExpr.tokens, List.map_append, List.append_assoc]
      rw [foldl_liftOffsetStep_tokens f, foldl_liftOffsetStep_tokens g]
      simp [liftOffsetStep, outLettersC, CExpr.liftOffsets, wordPerm_append]

/-- **The kinds of the variables at the lifts from the root lift, read from the tokens.** -/
theorem liftKinds_of_tokens (c : CExpr R.signature) :
    (((c.tokens.map fun t => (t, tokenPerm T X ws t)).foldl liftOffsetStep [])[0]?.getD (1, [])).2.map
        (fun x => (offsetKind T 1 x).kindIndex) =
      (CExpr.liftVarKinds T X ws c 1).map LabShape.kindIndex := by
  have h := foldl_liftOffsetStep_tokens T X ws c [] []
  rw [List.append_nil] at h
  rw [h, liftVarKinds_eq_offsets, List.map_map]
  rfl

end Lifts

/-! ## The route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (C : EvenDatumCore K' e names dimOf) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature)

end Route

end SymPlGH.Record.Direct
