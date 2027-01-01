module

public import SymPlGH.Even.Direct.LiftSelTypedProg
public import SymPlGH.Evaluation.Odd.Record.LiftedIdRows

/-!
# The identity at a label and a twist, memoised over the typed program

Lemma 14.37, at the lifts of the letters. The handle of a block at the lifts
splits off its label and twist as the row of the identity of its input word at `(h, s)` (`idRowL`). The row of the
identity of a concatenation is the tensor step of the row of the first part, read at the right lift after the second and
at the label `act 1 h`, with the row of the second (`idRowL_append`): the identity of a concatenation is the tensor
product of the identities (`unitL_id_append`). So the rows of the identities of the words of the typed decorated
program are memoised by node, orientation, accumulated member, label, twist and right lift (`idMemo`; Lemma 14.37: the
twist and the lift are finite gate data), and the identity of a typed term is the tensor step along its pieces
(`idTermCol`). Where the letters of the word are lines, the memo and the column represent the rows of the identities
(`idMemo_rep`, `idTermCol_rep`).

The memo is a pass over the nodes of the program, one table per node over the keys (`idTabsUpToL`, `idPassLP`), and the
column of a term is a capped fold over its annotated tokens at their right lifts (`rightLifts`, `idStepL`,
`idStepL_tokens`, `idFoldLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}

/-- Full rows of identities at lifts along equal words. -/
theorem fullRowOfL_id_cast (hsize : ∀ b, 0 < M.size b) (ρ : H) {u u' : List (Fin n)} (hu : u = u')
    (ℓ : Expr.Labels R.Perms readers (Expr.id (S := S) u)) (ℓ' : Expr.Labels R.Perms readers (Expr.id (S := S) u'))
    (hℓ : ℓ = 1) (hℓ' : ℓ' = 1) (h : R.Perms) (s : H) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = u) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id (S := S) u) ℓ h s tu tv eu ev c =
      W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id (S := S) u') ℓ' h s tu tv (eu.trans hu) (ev.trans hu)
        c := by
  subst hu hℓ hℓ'
  rfl

/-- **The row of the identity of a concatenation is the tensor step of the row of the first part with the row of the
second** (Lemma 14.37 at lifts): the first part read at the right lift after the second and at the label `act 1 h`, the
identity of a concatenation being the tensor product of the identities (`unitL_id_append`). -/
theorem idRowL_append (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act) (ρ : H)
    (tu₁ tu₂ : TSel readers) (hline : ∀ (l : H) (a : Fin n), a ∈ TSel.letters (tu₁ ++ tu₂) → M.isLine (T.lo l a))
    (h : R.Perms) (s : H) (c : Fin M.blocks) :
    W.idRowL T readers hreaders S mat A hsize ρ h s (tu₁ ++ tu₂) c =
      ∑ c₁, M.tensMap hsize c₁
        (W.idRowL T readers hreaders S mat A hsize (leftLift T.σ tu₂.letters ρ) (act 1 h) s tu₁ c₁)
        (W.idRowL T readers hreaders S mat A hsize ρ h s tu₂ c) := by
  let co : H → Fin S.coupons → R.Perms → TSel readers → TSel readers := fun _ _ _ tw => tw
  have eu : TSel.letters (tu₁ ++ tu₂) = tu₁.letters ++ tu₂.letters := TSel.letters_append tu₁ tu₂
  have hlen : tu₁.letters.length = tu₁.length := List.length_map _
  have htake : (tu₁ ++ tu₂).take tu₁.letters.length = tu₁ := by rw [hlen]; exact List.take_left' rfl
  have hdrop : (tu₁ ++ tu₂).drop tu₁.letters.length = tu₂ := by rw [hlen]; exact List.drop_left' rfl
  have e₁ : TSel.letters ((tu₁ ++ tu₂).take tu₁.letters.length) = tu₁.letters := by rw [htake]
  have e₂ : TSel.letters ((tu₁ ++ tu₂).drop tu₁.letters.length) = tu₂.letters := by rw [hdrop]
  have hout : T.outSelL readers hreaders co ρ (Expr.tensor (Expr.id (S := S) tu₁.letters) (Expr.id tu₂.letters))
      (idTensorLabelsL T readers S act ρ tu₁.letters tu₂.letters)
      (T.moveSel readers hreaders h (leftLift T.σ (tu₁.letters ++ tu₂.letters) ρ) (tu₁ ++ tu₂)) =
      T.moveSel readers hreaders h (leftLift T.σ (tu₁.letters ++ tu₂.letters) ρ) (tu₁ ++ tu₂) := by
    simp only [LiftedLetters.outSelL, idTensorLabelsL, Expr.top, T.moveSel_one readers hreaders]
    exact List.take_append_drop _ _
  have ev : (T.outSelL readers hreaders co ρ (Expr.tensor (Expr.id (S := S) tu₁.letters) (Expr.id tu₂.letters))
      (idTensorLabelsL T readers S act ρ tu₁.letters tu₂.letters)
      (T.moveSel readers hreaders h (leftLift T.σ (tu₁.letters ++ tu₂.letters) ρ) (tu₁ ++ tu₂))).letters =
      tu₁.letters ++ tu₂.letters := by
    rw [hout, T.letters_moveSel readers hreaders, eu]
  have hl₁ : ∀ a ∈ tu₁.letters, ∀ l, M.isLine (T.lo l a) :=
    fun a ha l => hline l a (by rw [eu]; exact List.mem_append_left _ ha)
  have hl₂ : ∀ a ∈ tu₂.letters, ∀ l, M.isLine (T.lo l a) :=
    fun a ha l => hline l a (by rw [eu]; exact List.mem_append_right _ ha)
  have hh : (1 : R.Perms) * act (nodeTwist T.σ tu₂.letters tu₂.letters ρ) h = act 1 h := by
    rw [nodeTwist_self, one_mul]
  have key := W.fullRowOfL_tensor T readers hreaders (mat := mat) (couponOutL := co) hsize hA hT hR hS ρ
    (Expr.id (S := S) tu₁.letters) (Expr.id tu₂.letters) (idTensorLabelsL T readers S act ρ tu₁.letters tu₂.letters)
    (consistent_idTensorL T readers ρ tu₁.letters tu₂.letters) (T.keepsSelL_id (mat := mat) hA _)
    (T.keepsSelL_id (mat := mat) hA _) h s (tu₁ ++ tu₂) eu e₁ e₂
    ((T.letters_moveSel readers hreaders _ _ _).trans e₁) ((T.letters_moveSel readers hreaders _ _ _).trans e₂) ev
    (fun y hy => T.lines_selWord readers hreaders hl₁ _ _ e₁ y hy)
    (fun y hy => T.lines_selWord readers hreaders hl₁ _ _ ((T.letters_moveSel readers hreaders _ _ _).trans e₁) y hy)
    (fun y hy => T.lines_selWord readers hreaders hl₂ _ _ ((T.letters_moveSel readers hreaders _ _ _).trans e₂) y hy)
    c
  unfold idRowL
  rw [W.fullRowOfL_id_cast T readers hreaders mat A hsize ρ eu 1 1 rfl rfl h s (tu₁ ++ tu₂) _ rfl
      (T.letters_moveSel readers hreaders h _ _) c]
  rw [W.fullRowOfL_args T readers hreaders mat A hsize ρ (Expr.id (S := S) (tu₁.letters ++ tu₂.letters)) 1 rfl rfl rfl
      (show T.moveSel readers hreaders h (leftLift T.σ (TSel.letters (tu₁ ++ tu₂)) ρ) (tu₁ ++ tu₂) =
        T.outSelL readers hreaders co ρ (Expr.tensor (Expr.id (S := S) tu₁.letters) (Expr.id tu₂.letters))
          (idTensorLabelsL T readers S act ρ tu₁.letters tu₂.letters)
          (T.moveSel readers hreaders h (leftLift T.σ (tu₁.letters ++ tu₂.letters) ρ) (tu₁ ++ tu₂)) by
        rw [hout, eu]) _ _ eu ev c]
  refine ((W.fullRowOfL_congr T readers hreaders mat A hsize ρ
    (unitL_id_append T readers hreaders hA hT ρ tu₁.letters tu₂.letters) h s (tu₁ ++ tu₂) _ eu ev c).trans
      key).trans (Finset.sum_congr rfl fun c₁ _ => congrArg₂ (M.tensMap hsize c₁) ?_ ?_)
  · refine W.fullRowOfL_args T readers hreaders mat A hsize _ _ _ hh ?_ htake ?_ _ _ _ _ c₁
    · rw [nodeTwist_self, one_mul]
    · simp only [LiftedLetters.outSelL, idTensorLabelsL, Expr.top]
      rw [htake, hh]
  · refine W.fullRowOfL_args T readers hreaders mat A hsize _ _ _ rfl rfl hdrop ?_ _ _ _ _ c
    simp only [LiftedLetters.outSelL]
    rw [hdrop]

end WordLines

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open scoped BigOperators

/-! ## The memo of the identity rows over a decorated program -/

section Memo

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry) (PT : DecoProgram) (DT : DecoReading RT)

/-- The untyped letters of a reference of the program. -/
abbrev refLetters (a : ℕ) (b : Bool) : List (Fin n) :=
  TSel.letters (untypeSel readers un hun (DecoSel.den PT DT (.ref a 1 b)))

/-- **The column of the identity of a reference at a label, a twist and a right lift, memoised over the program**
(Lemma 14.37 at lifts): a letter by its column (`idColL`), a concatenation by the tensor step of its parts,
the first read at the right lift after the second and at the label `act 1 h`, in the reverse order for the genuine
dual, a dual by its child in the other orientation, a decoration by its child under the composed member. -/
def idMemo (a : ℕ) (b : Bool) (m h : RT.Perms) (s ρ : H) : Fin M.blocks → Tb.Entry :=
  match PT.node a with
  | .letter _ => EvenProg.idColL Tb T readers act letE emptyE ρ h s
      (untypeSel readers un hun (DecoSel.den PT DT (.ref a m b)))
  | .cat j k =>
      if _hj : j < a then
        if _hk : k < a then
          if b then fun col => Tb.tensE (idMemo j true m (act 1 h) s
              (leftLift T.σ (refLetters readers un hun PT DT k true) ρ)) (idMemo k true m h s ρ col)
          else fun col => Tb.tensE (idMemo k false m (act 1 h) s
              (leftLift T.σ (refLetters readers un hun PT DT j false) ρ)) (idMemo j false m h s ρ col)
        else idMemo j b m h s ρ
      else if _hk : k < a then idMemo k b m h s ρ else emptyE ρ h s
  | .dual j => if _hj : j < a then idMemo j (!b) m h s ρ else emptyE ρ h s
  | .deco h' j => if _hj : j < a then idMemo j b (m * DT.decoVal h') h s ρ else emptyE ρ h s
  | .empty => emptyE ρ h s
termination_by a
decreasing_by all_goals assumption

/-- The untyped letters of a reference do not depend on its member. -/
theorem refLetters_member (a : ℕ) (b : Bool) (m : RT.Perms) :
    TSel.letters (untypeSel readers un hun (DecoSel.den PT DT (.ref a m b))) = refLetters readers un hun PT DT a b := by
  unfold refLetters
  rw [letters_untypeSel, letters_untypeSel, letters_den_ref, letters_den_ref]

/-- **The column of the identity of a typed term at a label, a twist and a right lift** (Lemma 14.37 at lifts): an
explicit word by its column (`idColL`), a reference by the memo of its node (`idMemo`), a concatenation by the tensor
step of its parts, the first read at the right lift after the second and at the label `act 1 h`. -/
def idTermCol : DecoSel RT RT.Perms → RT.Perms → H → H → Fin M.blocks → Tb.Entry
  | .lit w, h, s, ρ => EvenProg.idColL Tb T readers act letE emptyE ρ h s (untypeSel readers un hun w)
  | .ref a m b, h, s, ρ => idMemo Tb T readers un hun act letE emptyE PT DT a b m h s ρ
  | .cat x y, h, s, ρ => EvenProg.tensCol Tb
      (idTermCol x (act 1 h) s (leftLift T.σ (TSel.letters (untypeSel readers un hun (DecoSel.den PT DT y))) ρ))
      (idTermCol y h s ρ)
  | .dupRef _ _ _ _, h, s, ρ => emptyE ρ h s

/-- **The step of the memo of the identities at a node** (Lemma 14.37): `idMemo` at the node `a`, reading the columns of
the nodes before it through `look`. -/
def idMemoStep (look : ℕ → Bool → RT.Perms → RT.Perms → H → H → Fin M.blocks → Tb.Entry) (a : ℕ) (b : Bool)
    (m h : RT.Perms) (s ρ : H) : Fin M.blocks → Tb.Entry :=
  match PT.node a with
  | .letter _ => EvenProg.idColL Tb T readers act letE emptyE ρ h s
      (untypeSel readers un hun (DecoSel.den PT DT (.ref a m b)))
  | .cat j k =>
      if j < a then
        if k < a then
          if b then EvenProg.tensCol Tb
              (look j true m (act 1 h) s (leftLift T.σ (refLetters readers un hun PT DT k true) ρ))
              (look k true m h s ρ)
          else EvenProg.tensCol Tb
              (look k false m (act 1 h) s (leftLift T.σ (refLetters readers un hun PT DT j false) ρ))
              (look j false m h s ρ)
        else look j b m h s ρ
      else if k < a then look k b m h s ρ else emptyE ρ h s
  | .dual j => if j < a then look j (!b) m h s ρ else emptyE ρ h s
  | .deco h' j => if j < a then look j b (m * DT.decoVal h') h s ρ else emptyE ρ h s
  | .empty => emptyE ρ h s

/-- The memoised identity is one memo step. -/
theorem idMemo_eq_step (a : ℕ) (b : Bool) (m h : RT.Perms) (s ρ : H) :
    idMemo Tb T readers un hun act letE emptyE PT DT a b m h s ρ =
      idMemoStep Tb T readers un hun act letE emptyE PT DT
        (fun j b m h s ρ => idMemo Tb T readers un hun act letE emptyE PT DT j b m h s ρ) a b m h s ρ := by
  rw [idMemo]
  rfl

/-- The step reads `look` only at the nodes before `a`. -/
theorem idMemoStep_congr {look look' : ℕ → Bool → RT.Perms → RT.Perms → H → H → Fin M.blocks → Tb.Entry} (a : ℕ)
    (hag : ∀ j, j < a → look j = look' j) (b : Bool) (m h : RT.Perms) (s ρ : H) :
    idMemoStep Tb T readers un hun act letE emptyE PT DT look a b m h s ρ =
      idMemoStep Tb T readers un hun act letE emptyE PT DT look' a b m h s ρ := by
  unfold idMemoStep
  split <;> (try split_ifs) <;> simp_all

end Memo

/-! ## The tables of the memo, node by node -/

section MemoTables

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry) (PT : DecoProgram) (DT : DecoReading RT)

variable (RT H) in
/-- **The keys of the memo at a node**: the orientation, the accumulated member, the label, the twist and the right
lift (Lemma 14.37: finite gate data). -/
abbrev IdKeyL := Bool × RT.Perms × RT.Perms × H × H

variable (RT H) in
/-- The number of keys of the memo at a node. -/
abbrev idKeyLCard : ℕ := Fintype.card (IdKeyL RT H)

variable (RT H) in
/-- The keys of the memo at a node, enumerated. -/
def idKeyLEquiv : IdKeyL RT H ≃ Fin (idKeyLCard RT H) := Fintype.equivFin _

/-- The column of the memo of the node `j` at a key, read from the tables of the nodes. -/
def lookColL (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H))) (j : ℕ) (b : Bool) (m h : RT.Perms) (s ρ : H) :
    Fin M.blocks → Tb.Entry :=
  (tabs.getD j fun _ => EvenProg.noneCol Tb) (idKeyLEquiv RT H (b, m, h, s, ρ))

/-- The table of the memo of the node `a` from the tables of the nodes before it. -/
def idTabOfL (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H))) (a : ℕ) : EvenProg.Tab Tb (idKeyLCard RT H) :=
  fun k col => idMemoStep Tb T readers un hun act letE emptyE PT DT
    (fun j b m h s ρ => lookColL Tb tabs j b m h s ρ) a ((idKeyLEquiv RT H).symm k).1
    ((idKeyLEquiv RT H).symm k).2.1 ((idKeyLEquiv RT H).symm k).2.2.1 ((idKeyLEquiv RT H).symm k).2.2.2.1
    ((idKeyLEquiv RT H).symm k).2.2.2.2 col

/-- **The tables of the memo of the first `m` nodes.** -/
def idTabsUpToL : ℕ → List (EvenProg.Tab Tb (idKeyLCard RT H))
  | 0 => []
  | m + 1 => idTabsUpToL m ++ [idTabOfL Tb T readers un hun act letE emptyE PT DT (idTabsUpToL m) m]

omit [Group H] in
/-- Looking up an earlier column in an extended table gives the old column. -/
theorem lookColL_append (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H))) (x : EvenProg.Tab Tb (idKeyLCard RT H))
    {i : ℕ} (hi : i < tabs.length) (b : Bool) (m h : RT.Perms) (s ρ : H) :
    lookColL Tb (tabs ++ [x]) i b m h s ρ = lookColL Tb tabs i b m h s ρ := by
  simp only [lookColL, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

omit [Group H] in
/-- Looking up the last column of an extended table gives the new entry. -/
theorem lookColL_last (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H))) (x : EvenProg.Tab Tb (idKeyLCard RT H))
    (b : Bool) (m h : RT.Perms) (s ρ : H) :
    lookColL Tb (tabs ++ [x]) tabs.length b m h s ρ = x (idKeyLEquiv RT H (b, m, h, s, ρ)) := by
  simp [lookColL, List.getD_eq_getElem?_getD]

/-- **The tables give the memo of the nodes** (Lemma 14.37). -/
theorem idTabsUpToL_spec : ∀ m : ℕ, (idTabsUpToL Tb T readers un hun act letE emptyE PT DT m).length = m ∧
    ∀ i, i < m → ∀ b g h s ρ, lookColL Tb (idTabsUpToL Tb T readers un hun act letE emptyE PT DT m) i b g h s ρ =
      idMemo Tb T readers un hun act letE emptyE PT DT i b g h s ρ
  | 0 => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => by
      obtain ⟨hlen, hval⟩ := idTabsUpToL_spec m
      refine ⟨by simp [idTabsUpToL, hlen], fun i hi b g h s ρ => ?_⟩
      simp only [idTabsUpToL]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [lookColL_append Tb _ _ (by omega)]
        exact hval i hi b g h s ρ
      · have hl2 := lookColL_last Tb (idTabsUpToL Tb T readers un hun act letE emptyE PT DT i)
          (idTabOfL Tb T readers un hun act letE emptyE PT DT (idTabsUpToL Tb T readers un hun act letE emptyE PT DT i)
            i) b g h s ρ
        rw [hlen] at hl2
        rw [hl2]
        funext col
        simp only [idTabOfL, Equiv.symm_apply_apply]
        rw [idMemo_eq_step]
        exact congrFun (idMemoStep_congr Tb T readers un hun act letE emptyE PT DT i
          (fun j hj => by funext b' g' h' s' ρ'; rw [hval j hj b' g' h' s' ρ']) b g h s ρ) col

/-- **The entry of the memo of the next node at a key and a block**, read from the tables of the nodes before it, the
values of the decorations, the slot data and the permutations of the words of the nodes (the model of the program). -/
def idEntryRawL (vals : List RT.Perms) (sl : List (EvenProg.NodeSlots RT)) (tab : List (H × H))
    (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H))) (nd : DecoNode) (b : Bool) (m h : RT.Perms) (s ρ : H)
    (col : Fin M.blocks) : Tb.Entry :=
  match nd with
  | .letter _ => EvenProg.idColL Tb T readers act letE emptyE ρ h s
      (untypeSel readers un hun (EvenProg.denToks sl [(1, [], tabs.length, m, b)])) col
  | .cat j k =>
      if j < tabs.length then
        if k < tabs.length then
          if b then Tb.tensE
              (lookColL Tb tabs j true m (act 1 h) s ((tokPermA T un tab (EvenProg.refTok k 1 true))⁻¹ * ρ))
              (lookColL Tb tabs k true m h s ρ col)
          else Tb.tensE
              (lookColL Tb tabs k false m (act 1 h) s ((tokPermA T un tab (EvenProg.refTok j 1 false))⁻¹ * ρ))
              (lookColL Tb tabs j false m h s ρ col)
        else lookColL Tb tabs j b m h s ρ col
      else if k < tabs.length then lookColL Tb tabs k b m h s ρ col else emptyE ρ h s col
  | .dual j => if j < tabs.length then lookColL Tb tabs j (!b) m h s ρ col else emptyE ρ h s col
  | .deco h' j => if j < tabs.length then lookColL Tb tabs j b (m * vals.getD h' 1) h s ρ col else emptyE ρ h s col
  | .empty => emptyE ρ h s col

/-- **The model of the program is the step of the memo** at the node after the tables, where the values, the slot data
and the table of the permutations read the program. -/
theorem idEntryRawL_eq {K : ℕ} (hK : 1 ≤ K) (vals : List RT.Perms) (hvals : ∀ k, DT.decoVal k = vals.getD k 1)
    (sl : List (EvenProg.NodeSlots RT)) (hsl : ∀ j, sl.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j))
    (tab : List (H × H)) (htab : TabReads T un PT DT tab) (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H)))
    (b : Bool) (m h : RT.Perms) (s ρ : H) (col : Fin M.blocks) :
    idEntryRawL Tb T readers un hun act letE emptyE vals sl tab tabs (PT.node tabs.length) b m h s ρ col =
      idMemoStep Tb T readers un hun act letE emptyE PT DT (fun j b m h s ρ => lookColL Tb tabs j b m h s ρ)
        tabs.length b m h s ρ col := by
  have hperm : ∀ (k : ℕ) (b' : Bool),
      (tokPermA T un tab (EvenProg.refTok k 1 b'))⁻¹ * ρ = leftLift T.σ (refLetters readers un hun PT DT k b') ρ := by
    intro k b'
    rw [htab k 1 b', selPerm_eq_letters T readers un hun]
    rfl
  have hlate := EvenProg.len_le_one_of_late PT tabs.length
  unfold idEntryRawL idMemoStep
  revert hlate
  cases hn : PT.node tabs.length with
  | empty => intro _; rfl
  | letter p =>
      intro hlate
      have hden : EvenProg.denToks sl [(1, [], tabs.length, m, b)] = DecoSel.den PT DT (.ref tabs.length m b) :=
        EvenProg.denToks_tokens K PT DT sl hsl (.ref tabs.length m b) (show PT.len tabs.length ≤ K by
          have := hlate trivial
          omega)
      rw [hden]
  | cat j k =>
      intro _
      by_cases h1 : j < tabs.length <;> by_cases h2 : k < tabs.length
      · cases b
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, hperm]
          rfl
        · simp only [h1, h2, ↓reduceIte, hperm]
          rfl
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  | dual i =>
      intro _
      by_cases h1 : i < tabs.length <;> simp [h1]
  | deco k i =>
      intro _
      by_cases h1 : i < tabs.length <;> simp [h1, hvals]

end MemoTables

section MemoRep

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  (W : WordLines M) {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) {act : H → RT.Perms → RT.Perms}
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x))
  (letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry) (PT : DecoProgram) (DT : DecoReading RT)

/-- Untyping the denotation of a reference is untyping its selected decorated word. -/
theorem untypeSel_den_ref (i : ℕ) (g : RT.Perms) (b : Bool) :
    untypeSel readers un hun (DecoSel.den PT DT (.ref i g b)) =
      untypeSel readers un hun ((decoWordAt PT i b).map (DT.selOf g)) := rfl

/-- **The tensor step of the entries of two parts represents the row of the identity of their concatenation**
(Lemma 14.37 at lifts, `idRowL_append`): the first part at the right lift after the second and at the label `act 1 h`,
where the letters of the concatenation are lines and its row is in the lines. -/
theorem tensE_rep_append (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act)
    (ρ : H) (h : RT.Perms) (s : H) (tu₁ tu₂ : TSel readers)
    (hl : ∀ (l : H) (a : Fin n), a ∈ TSel.letters (tu₁ ++ tu₂) → M.isLine (T.lo l a))
    (x : Fin M.blocks → Tb.Entry) (y : Tb.Entry) (c : Fin M.blocks)
    (hx : ∀ c₁, Tb.Represents (x c₁)
      (W.idRowL T readers hreaders S mat A hsize (leftLift T.σ tu₂.letters ρ) (act 1 h) s tu₁ c₁))
    (hy : Tb.Represents y (W.idRowL T readers hreaders S mat A hsize ρ h s tu₂ c))
    (hin : InLines Tb.rep (W.idRowL T readers hreaders S mat A hsize ρ h s (tu₁ ++ tu₂) c)) :
    Tb.Represents (Tb.tensE x y) (W.idRowL T readers hreaders S mat A hsize ρ h s (tu₁ ++ tu₂) c) := by
  have e := W.idRowL_append T readers hreaders mat A hsize hA hT hR hS ρ tu₁ tu₂ hl h s c
  rw [e]
  exact Tb.tensE_spec hx hy (by rw [← e]; exact hin)

/-- The letters of a reference to a concatenation of two earlier nodes are those of the two references, in the order
of the orientation. -/
theorem refLetters_cat {a j k : ℕ} (hn : PT.node a = .cat j k) (hj : j < a) (hk : k < a) (b : Bool) :
    refLetters readers un hun PT DT a b = if b then refLetters readers un hun PT DT j true ++
      refLetters readers un hun PT DT k true else refLetters readers un hun PT DT k false ++
      refLetters readers un hun PT DT j false := by
  unfold refLetters
  simp only [untypeSel_den_ref, decoWordAt_cat hn hj hk]
  cases b <;> simp [List.map_append, untypeSel_append]

/-- The letters of a reference to a concatenation with one earlier node are those of the reference to it. -/
theorem refLetters_cat_left {a j k : ℕ} (hn : PT.node a = .cat j k) (hj : j < a) (hk : ¬ k < a) (b : Bool) :
    refLetters readers un hun PT DT a b = refLetters readers un hun PT DT j b := by
  unfold refLetters
  simp only [untypeSel_den_ref, decoWordAt_cat_left hn hj hk]

/-- The reference letters of a concatenation node with only a later right child are those of the
right child. -/
theorem refLetters_cat_right {a j k : ℕ} (hn : PT.node a = .cat j k) (hj : ¬ j < a) (hk : k < a) (b : Bool) :
    refLetters readers un hun PT DT a b = refLetters readers un hun PT DT k b := by
  unfold refLetters
  simp only [untypeSel_den_ref, decoWordAt_cat_right hn hj hk]

/-- The letters of a reference to a dual are those of the reference to its child in the other orientation. -/
theorem refLetters_dual {a j : ℕ} (hn : PT.node a = .dual j) (hj : j < a) (b : Bool) :
    refLetters readers un hun PT DT a b = refLetters readers un hun PT DT j (!b) := by
  unfold refLetters
  simp only [untypeSel_den_ref, decoWordAt_dual hn hj]

/-- The letters of a reference to a decoration are those of the reference to its child. -/
theorem refLetters_deco {a h' j : ℕ} (hn : PT.node a = .deco h' j) (hj : j < a) (b : Bool) :
    refLetters readers un hun PT DT a b = refLetters readers un hun PT DT j b := by
  rw [← refLetters_member readers un hun PT DT j b (1 * DT.decoVal h')]
  unfold refLetters
  rw [untypeSel_den_ref, untypeSel_den_ref, map_decoWordAt_deco DT hn hj]

omit [Group H] in
/-- The letter of a member is a letter of the selection. -/
theorem fst_mem_letters {tu : TSel readers} {x : Σ a : Fin n, Fin (readers a)} (hx : x ∈ tu) :
    x.1 ∈ TSel.letters tu :=
  List.mem_map_of_mem hx

omit [Group H] in
/-- A letter of a suffix is a letter of the selection. -/
theorem mem_letters_of_mem_drop {tu : TSel readers} {k : ℕ} {z : Fin n} (hz : z ∈ TSel.letters (tu.drop k)) :
    z ∈ TSel.letters tu := by
  unfold TSel.letters at hz ⊢
  rw [List.map_drop] at hz
  exact List.mem_of_mem_drop hz

/-- **The memoised column of the identity of a reference represents its row** (Lemma 14.37, at the lifts): at a
reference whose letters are lines, where the entries of the letters of lines and of the empty word represent their
rows and the rows of the identities of the words of lines are in the lines (`idRowL_append`, `tensE_spec`). -/
theorem idMemo_rep (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (hS : T.ActsOnSorts readers hreaders act)
    (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) (c : Fin M.blocks),
      (∀ l' : H, M.isLine (T.lo l' x.1)) →
      Tb.Represents (letE l g s x c) (W.idRowL T readers hreaders S mat A hsize l g s [x] c))
    (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks),
      Tb.Represents (emptyE l g s c) (W.idRowL T readers hreaders S mat A hsize l g s [] c))
    (hin : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks),
      (∀ (l' : H) (a : Fin n), a ∈ TSel.letters tu → M.isLine (T.lo l' a)) →
      InLines Tb.rep (W.idRowL T readers hreaders S mat A hsize l g s tu c)) :
    ∀ (a : ℕ) (b : Bool),
      (∀ (l : H) (x : Fin n), x ∈ refLetters readers un hun PT DT a b → M.isLine (T.lo l x)) →
      ∀ (m h : RT.Perms) (s ρ : H) (c : Fin M.blocks),
      Tb.Represents (idMemo Tb T readers un hun act letE emptyE PT DT a b m h s ρ c)
        (W.idRowL T readers hreaders S mat A hsize ρ h s
          (untypeSel readers un hun (DecoSel.den PT DT (.ref a m b))) c) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b hlA m h s ρ c
  have hlw : ∀ (l : H) (x : Fin n), x ∈ TSel.letters (untypeSel readers un hun (DecoSel.den PT DT (.ref a m b))) →
      M.isLine (T.lo l x) := by
    rw [refLetters_member]
    exact hlA
  have hnil : ∀ (w : List DecoLetter), w = [] → ∀ (g : RT.Perms),
      Tb.Represents (emptyE ρ h s c) (W.idRowL T readers hreaders S mat A hsize ρ h s
        (untypeSel readers un hun (w.map (DT.selOf g))) c) := by
    intro w hw g
    subst hw
    exact hemp ρ h s c
  have happ : ∀ (w₁ w₂ : List DecoLetter) (g : RT.Perms) (x : Fin M.blocks → Tb.Entry) (y : Tb.Entry),
      (∀ (l : H) (z : Fin n), z ∈ TSel.letters (untypeSel readers un hun ((w₁ ++ w₂).map (DT.selOf g))) →
        M.isLine (T.lo l z)) →
      (∀ c₁, Tb.Represents (x c₁) (W.idRowL T readers hreaders S mat A hsize
        (leftLift T.σ (TSel.letters (untypeSel readers un hun (w₂.map (DT.selOf g)))) ρ) (act 1 h) s
        (untypeSel readers un hun (w₁.map (DT.selOf g))) c₁)) →
      Tb.Represents y (W.idRowL T readers hreaders S mat A hsize ρ h s
        (untypeSel readers un hun (w₂.map (DT.selOf g))) c) →
      Tb.Represents (Tb.tensE x y) (W.idRowL T readers hreaders S mat A hsize ρ h s
        (untypeSel readers un hun ((w₁ ++ w₂).map (DT.selOf g))) c) := by
    intro w₁ w₂ g x y hl hx hy
    rw [List.map_append, untypeSel_append] at hl ⊢
    exact tensE_rep_append W Tb T readers hreaders mat A hA hT hR hS ρ h s _ _ hl x y c hx hy (hin ρ h s _ c hl)
  rw [idMemo]
  rcases hn : PT.node a with _ | p | ⟨j, k⟩ | j | ⟨h', j⟩
  · exact hnil _ (decoWordAt_empty hn b) m
  · exact W.idColL_rep T readers hreaders mat A Tb hA hT hR hS letE emptyE ρ h s _ hlw
      (fun l x hx c₁ => hlet l (act 1 h) s x c₁ (fun l' => hlw l' x.1 (fst_mem_letters readers hx)))
      (fun c' => hemp ρ h s c')
      (fun k c' => hin ρ h s _ c' (fun l' z hz => hlw l' z (mem_letters_of_mem_drop readers hz))) c
  · by_cases hj : j < a
    · by_cases hk : k < a
      · simp only [hj, hk, ↓reduceDIte]
        have hcat := refLetters_cat readers un hun PT DT hn hj hk b
        rw [untypeSel_den_ref, decoWordAt_cat hn hj hk] at hlw ⊢
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hlw hcat ⊢
          have hlk : ∀ (l : H) (x : Fin n), x ∈ refLetters readers un hun PT DT k false → M.isLine (T.lo l x) :=
            fun l x hx => hlA l x (by rw [hcat]; exact List.mem_append_left _ hx)
          have hlj : ∀ (l : H) (x : Fin n), x ∈ refLetters readers un hun PT DT j false → M.isLine (T.lo l x) :=
            fun l x hx => hlA l x (by rw [hcat]; exact List.mem_append_right _ hx)
          refine happ _ _ m _ _ hlw (fun c₁ => ?_) (ih j hj false hlj m h s ρ c)
          rw [show TSel.letters (untypeSel readers un hun ((decoWordAt PT j false).map (DT.selOf m))) =
            refLetters readers un hun PT DT j false from refLetters_member readers un hun PT DT j false m]
          exact ih k hk false hlk m (act 1 h) s (leftLift T.σ (refLetters readers un hun PT DT j false) ρ) c₁
        · simp only [↓reduceIte] at hlw hcat ⊢
          have hlj : ∀ (l : H) (x : Fin n), x ∈ refLetters readers un hun PT DT j true → M.isLine (T.lo l x) :=
            fun l x hx => hlA l x (by rw [hcat]; exact List.mem_append_left _ hx)
          have hlk : ∀ (l : H) (x : Fin n), x ∈ refLetters readers un hun PT DT k true → M.isLine (T.lo l x) :=
            fun l x hx => hlA l x (by rw [hcat]; exact List.mem_append_right _ hx)
          refine happ _ _ m _ _ hlw (fun c₁ => ?_) (ih k hk true hlk m h s ρ c)
          rw [show TSel.letters (untypeSel readers un hun ((decoWordAt PT k true).map (DT.selOf m))) =
            refLetters readers un hun PT DT k true from refLetters_member readers un hun PT DT k true m]
          exact ih j hj true hlj m (act 1 h) s (leftLift T.σ (refLetters readers un hun PT DT k true) ρ) c₁
      · simp only [hj, hk, ↓reduceDIte]
        rw [untypeSel_den_ref, decoWordAt_cat_left hn hj hk]
        exact ih j hj b (by rw [← refLetters_cat_left readers un hun PT DT hn hj hk b]; exact hlA) m h s ρ c
    · by_cases hk : k < a
      · simp only [hj, hk, ↓reduceDIte]
        rw [untypeSel_den_ref, decoWordAt_cat_right hn hj hk]
        exact ih k hk b (by rw [← refLetters_cat_right readers un hun PT DT hn hj hk b]; exact hlA) m h s ρ c
      · simp only [hj, hk, ↓reduceDIte]
        exact hnil _ (decoWordAt_cat_none hn hj hk b) m
  · by_cases hj : j < a
    · simp only [hj, ↓reduceDIte]
      rw [untypeSel_den_ref, decoWordAt_dual hn hj]
      exact ih j hj (!b) (by rw [← refLetters_dual readers un hun PT DT hn hj b]; exact hlA) m h s ρ c
    · simp only [hj, ↓reduceDIte]
      exact hnil _ (decoWordAt_dual_none hn hj b) m
  · by_cases hj : j < a
    · simp only [hj, ↓reduceDIte]
      rw [untypeSel_den_ref, map_decoWordAt_deco DT hn hj]
      exact ih j hj b (by rw [← refLetters_deco readers un hun PT DT hn hj b]; exact hlA) (m * DT.decoVal h') h s ρ c
    · simp only [hj, ↓reduceDIte]
      exact hnil _ (decoWordAt_deco_none hn hj b) m

/-- **The column of the identity of a typed term represents its row** (Lemma 14.37, at the lifts) on the terms
without duplicated references whose letters are lines, under the hypotheses of `idMemo_rep`. -/
theorem idTermCol_rep (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act)
    (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) (c : Fin M.blocks),
      (∀ l' : H, M.isLine (T.lo l' x.1)) →
      Tb.Represents (letE l g s x c) (W.idRowL T readers hreaders S mat A hsize l g s [x] c))
    (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks),
      Tb.Represents (emptyE l g s c) (W.idRowL T readers hreaders S mat A hsize l g s [] c))
    (hin : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks),
      (∀ (l' : H) (a : Fin n), a ∈ TSel.letters tu → M.isLine (T.lo l' a)) →
      InLines Tb.rep (W.idRowL T readers hreaders S mat A hsize l g s tu c)) :
    ∀ σ : DecoSel RT RT.Perms, NoDupRef σ →
      (∀ (l : H) (x : Fin n), x ∈ TSel.letters (untypeSel readers un hun (DecoSel.den PT DT σ)) →
        M.isLine (T.lo l x)) →
      ∀ (h : RT.Perms) (s ρ : H) (c : Fin M.blocks),
      Tb.Represents (idTermCol Tb T readers un hun act letE emptyE PT DT σ h s ρ c)
        (W.idRowL T readers hreaders S mat A hsize ρ h s (untypeSel readers un hun (DecoSel.den PT DT σ)) c)
  | .lit _, _, hl, h, s, ρ, c => W.idColL_rep T readers hreaders mat A Tb hA hT hR hS letE emptyE ρ h s _ hl
      (fun l x hx c₁ => hlet l (act 1 h) s x c₁ (fun l' => hl l' x.1 (fst_mem_letters readers hx)))
      (fun c' => hemp ρ h s c')
      (fun _ c' => hin ρ h s _ c' (fun l' z hz => hl l' z (mem_letters_of_mem_drop readers hz))) c
  | .ref a m b, _, hl, h, s, ρ, c =>
      idMemo_rep W Tb T readers hreaders mat A un hun letE emptyE PT DT hA hT hR hS hlet hemp hin a b
        (by rw [← refLetters_member readers un hun PT DT a b m]; exact hl) m h s ρ c
  | .cat x y, hxy, hl, h, s, ρ, c => by
      obtain ⟨hx, hy⟩ := hxy
      have hl' : ∀ (l : H) (z : Fin n), z ∈ TSel.letters (untypeSel readers un hun (DecoSel.den PT DT x) ++
          untypeSel readers un hun (DecoSel.den PT DT y)) → M.isLine (T.lo l z) := by
        rw [DecoSel.den_cat, untypeSel_append] at hl
        exact hl
      show Tb.Represents (Tb.tensE _ _) _
      rw [DecoSel.den_cat, untypeSel_append]
      exact tensE_rep_append W Tb T readers hreaders mat A hA hT hR hS ρ h s _ _ hl' _ _ c
        (fun c₁ => idTermCol_rep hA hT hR hS hlet hemp hin x hx
          (fun l z hz => hl' l z (by rw [TSel.letters_append]; exact List.mem_append_left _ hz)) (act 1 h) s _ c₁)
        (idTermCol_rep hA hT hR hS hlet hemp hin y hy
          (fun l z hz => hl' l z (by rw [TSel.letters_append]; exact List.mem_append_right _ hz)) h s ρ c)
        (hin ρ h s _ c hl')
  | .dupRef _ _ _ _, hσ, _, _, _, _, _ => hσ.elim

end MemoRep

/-! ## The memo as a program -/

section MemoProgram

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tab tabBits CellIn cellInBits colBits eBits noneCol NodeSlots
  nodeSlotsBits mkTok mkTok_run singleProgram singleProgram_run denToksProgram denToksProgram_run tensEP tensEP_run permMulProgram permMulProgram_run
  idColLetterBits idColLP idColLP_run permsBits getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)

variable (RT H) in
/-- The encoding of a key of the memo. -/
abbrev idKeyLBits : BitEncoding (IdKeyL RT H) :=
  prodBitEncoding BB (prodBitEncoding permsBits (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (liftBits H))))

variable (RT H) in
/-- The context of the pass of the memo: the values of the decorations, the slot data, and the permutations of the
words of the nodes. -/
abbrev CtxL := (List RT.Perms × List (NodeSlots RT)) × List (H × H)

variable (RT H) in
/-- The encoding of the context of the pass of the memo. -/
abbrev ctxLBits : BitEncoding (CtxL RT H) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding permsBits) (listBitEncoding nodeSlotsBits)) (liftTableBits H)

/-- **The column of the memo of a node at a key, read from the tables, as a program.** -/
def lookColLP : Program (List (Tab Tb (idKeyLCard RT H)) × (ℕ × IdKeyL RT H)) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) (prodBitEncoding NB (idKeyLBits RT H)))
    (colBits Tb LB) :=
  let I := prodBitEncoding (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) (prodBitEncoding NB (idKeyLBits RT H))
  let q : Program _ _ I (prodBitEncoding NB (idKeyLBits RT H)) := projectSecond _ _
  let tab : Program _ (Tab Tb (idKeyLCard RT H)) I (tabBits Tb LB (idKeyLCard RT H)) :=
    getDP ((projectFirst NB _).comp q) (projectFirst _ _) (fun _ => noneCol Tb)
  let key : Program _ (Fin (idKeyLCard RT H)) I (finBitEncoding (idKeyLCard RT H)) :=
    (ofFiniteDomain (idKeyLBits RT H) (finBitEncoding (idKeyLCard RT H)) (fun k => idKeyLEquiv RT H k)).comp
      ((projectSecond NB _).comp q)
  (selectFiniteProgram (finBitEncoding (idKeyLCard RT H)) (tabBits Tb LB (idKeyLCard RT H)) (colBits Tb LB)
    (fun i => finitePiGet (fun _ => colBits Tb LB) i) (noneCol Tb)).comp (key.fanout tab)

omit [Group H] in
/-- Running the program `lookColLP Tb LB` on `(tabs, (j, k))` returns `lookColL Tb tabs j k.1 k.2.1
k.2.2.1 k.2.2.2.1 k.2.2.2.2`. -/
@[simp] theorem lookColLP_run (tabs : List (Tab Tb (idKeyLCard RT H))) (j : ℕ) (k : IdKeyL RT H) :
    (lookColLP Tb LB).run (tabs, (j, k)) = lookColL Tb tabs j k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 := by
  simp [lookColLP, lookColL]

/-- The untyped selected letters of a typed selected word, as a program. -/
def untypeProgram : Program (SelWord RT) (TSel readers) (EvenProg.swBits (R := RT))
    (listBitEncoding (idColLetterBits readers)) :=
  mapFramedList (ofFiniteDomain (EvenProg.slotBits (R := RT)) (idColLetterBits readers)
    fun x => (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin n, Fin (readers a)))

/-- Running the program `untypeProgram readers un hun` on `s` returns `untypeSel readers un hun s`. -/
@[simp] theorem untypeProgram_run (s : SelWord RT) : (untypeProgram readers un hun).run s = untypeSel readers un hun s := by
  simp [untypeProgram, untypeSel, mapFramedList_run]

variable (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin n, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LK : ℕ)

/-- **The entry of the memo of the next node at a key and a block, as a program** (`idEntryRawL`). -/
def idEntryPL (key : IdKeyL RT H) (col : Fin M.blocks) :
    Program (CellIn (CtxL RT H) DecoNode Tb (idKeyLCard RT H)) Tb.Entry
      (cellInBits Tb LB (ctxLBits RT H) decoNodeBits (idKeyLCard RT H)) (eBits Tb LB) :=
  let X := cellInBits Tb LB (ctxLBits RT H) decoNodeBits (idKeyLCard RT H)
  let ctx : Program _ (CtxL RT H) X (ctxLBits RT H) := (projectFirst _ _).comp (projectFirst _ _)
  let vals : Program _ (List RT.Perms) X (listBitEncoding permsBits) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ctx)
  let sl : Program _ (List (NodeSlots RT)) X (listBitEncoding nodeSlotsBits) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp ctx)
  let tab : Program _ (List (H × H)) X (liftTableBits H) := (projectSecond _ _).comp ctx
  let tabs : Program _ (List (Tab Tb (idKeyLCard RT H))) X (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let jj : Program _ ℕ X NB := (lengthFramedList _).comp tabs
  let node : Program _ DecoNode X decoNodeBits := projectSecond _ _
  let code := decoCodeProgram.comp node
  let tag : Program _ ℕ X NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ X NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ X NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let mC : Program _ RT.Perms X permsBits := constant _ _ key.2.1
  let ρC : Program _ H X (liftBits H) := constant _ _ key.2.2.2.2
  let keyP (bb : Bool) (mm : Program _ RT.Perms X permsBits) (hh : RT.Perms) (ρρ : Program _ H X (liftBits H)) :
      Program _ (IdKeyL RT H) X (idKeyLBits RT H) :=
    (constant _ BB bb).fanout (mm.fanout ((constant _ permsBits hh).fanout
      ((constant _ (liftBits H) key.2.2.2.1).fanout ρρ)))
  let colAt (i : Program _ ℕ X NB) (k : Program _ (IdKeyL RT H) X (idKeyLBits RT H)) :
      Program _ (Fin M.blocks → Tb.Entry) X (colBits Tb LB) :=
    (lookColLP Tb LB).comp (tabs.fanout (i.fanout k))
  let entryAt (i : Program _ ℕ X NB) (k : Program _ (IdKeyL RT H) X (idKeyLBits RT H)) :
      Program _ Tb.Entry X (eBits Tb LB) :=
    (finitePiGet (fun _ => eBits Tb LB) col).comp (colAt i k)
  let permAt (i : Program _ ℕ X NB) (bb : Bool) : Program _ H X (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((annTokProgram T un).comp
      ((mkTok (constant _ NB 1) (constant _ _ []) i (constant _ permsBits 1) (constant _ BB bb)).fanout tab)))
  let leftAt (i : Program _ ℕ X NB) (bb : Bool) : Program _ H X (liftBits H) :=
    mulHProgram.comp ((invHProgram.comp (permAt i bb)).fanout ρC)
  let hsC : Program _ (H × RT.Perms × H) X (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) :=
    constant _ _ (key.2.2.2.2, key.2.2.1, key.2.2.2.1)
  let emptyAt : Program _ Tb.Entry X (eBits Tb LB) := (finitePiGet (fun _ => eBits Tb LB) col).comp (emptyP.comp hsC)
  let letterAt : Program _ Tb.Entry X (eBits Tb LB) :=
    (finitePiGet (fun _ => eBits Tb LB) col).comp ((idColLP Tb T readers act LB letProgram emptyP LK).comp
      (hsC.fanout ((untypeProgram readers un hun).comp (denToksProgram.comp
        ((singleProgram (mkTok (constant _ NB 1) (constant _ _ []) jj mC (constant _ BB key.1))).fanout sl)))))
  let catBoth : Program _ Tb.Entry X (eBits Tb LB) :=
    if key.1 then (tensEP Tb LB).comp ((colAt a1 (keyP true mC (act 1 key.2.2.1) (leftAt a2 true))).fanout
        (entryAt a2 (keyP true mC key.2.2.1 ρC)))
    else (tensEP Tb LB).comp ((colAt a2 (keyP false mC (act 1 key.2.2.1) (leftAt a1 false))).fanout
        (entryAt a1 (keyP false mC key.2.2.1 ρC)))
  ifProgram (isNatProgram tag 2)
    (ifProgram (ltP a1 jj) (ifProgram (ltP a2 jj) catBoth (entryAt a1 (keyP key.1 mC key.2.2.1 ρC)))
      (ifProgram (ltP a2 jj) (entryAt a2 (keyP key.1 mC key.2.2.1 ρC)) emptyAt))
    (ifProgram (isNatProgram tag 3) (ifProgram (ltP a1 jj) (entryAt a1 (keyP (!key.1) mC key.2.2.1 ρC)) emptyAt)
      (ifProgram (isNatProgram tag 4)
        (ifProgram (ltP a2 jj) (entryAt a2 (keyP key.1 (permMulProgram.comp (mC.fanout (getDP a1 vals 1))) key.2.2.1 ρC))
          emptyAt)
        (ifProgram (isNatProgram tag 1) letterAt emptyAt)))

variable {letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}

/-- **The program of the entry of the memo computes its model** (`idEntryRawL`), where the programs of the letters and
of the empty word compute their columns, of weight at most `LK`. -/
theorem idEntryPL_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK)
    (vals : List RT.Perms) (sl : List (NodeSlots RT)) (tab : List (H × H)) (tabs : List (Tab Tb (idKeyLCard RT H)))
    (nd : DecoNode) (key : IdKeyL RT H) (col : Fin M.blocks) :
    (idEntryPL Tb LB T readers un hun act letProgram emptyP LK key col).run ((((vals, sl), tab), tabs), nd) =
      idEntryRawL Tb T readers un hun act letE emptyE vals sl tab tabs nd key.1 key.2.1 key.2.2.1 key.2.2.2.1
        key.2.2.2.2 col := by
  obtain ⟨b, m, h, s, ρ⟩ := key
  have hl : ∀ x, (lengthFramedList (tabBits Tb LB (idKeyLCard RT H))).run x = x.length := fun x =>
    lengthFramedList_run _ x
  have hcol := EvenProg.idColLP_run Tb T readers act letE emptyE LB letProgram emptyP hletP hempP hletW hempW
  cases nd with
  | empty => simp [idEntryPL, idEntryRawL, decoNodeCode, hempP]
  | letter p =>
      obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
      simp [idEntryPL, idEntryRawL, decoNodeCode, hcol]
  | cat j k =>
      simp only [idEntryPL, idEntryRawL, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, ltP_run, hl, Program.fanout_run, constant_run, lookColLP_run,
        finitePiGet_run, decide_true, ↓reduceIte]
      by_cases h1 : j < tabs.length <;> by_cases h2 : k < tabs.length <;> cases b <;>
        simp [h1, h2, decoNodeCode, tensEP_run, annTokProgram_run, annTok, mulHProgram, invHProgram, EvenProg.refTok, hempP]
  | dual i =>
      simp only [idEntryPL, idEntryRawL, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, ltP_run, hl, Program.fanout_run, constant_run, lookColLP_run,
        finitePiGet_run]
      by_cases h1 : i < tabs.length <;> simp [h1, hempP]
  | deco k i =>
      simp only [idEntryPL, idEntryRawL, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, ltP_run, hl, Program.fanout_run, constant_run, lookColLP_run,
        finitePiGet_run, getDP_run, permMulProgram_run]
      by_cases h1 : i < tabs.length <;> simp [h1, hempP]

/-- **The pass of the memo as a program**: one table per node, one program per key and block. -/
def idPassLP (A : ℕ) : Program (CtxL RT H × List DecoNode) (List (Tab Tb (idKeyLCard RT H)))
    (prodBitEncoding (ctxLBits RT H) (listBitEncoding decoNodeBits))
    (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) :=
  EvenProg.tablePassProgram Tb LB (ctxLBits RT H) decoNodeBits (idKeyLCard RT H)
    (fun k col => idEntryPL Tb LB T readers un hun act letProgram emptyP LK ((idKeyLEquiv RT H).symm k) col) (([], []), [])
    A

variable (PT : DecoProgram) (DT : DecoReading RT)

/-- **The steps of the pass give the tables of the memo** of the first nodes. -/
theorem idPassL_foldl (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) {K : ℕ} (hK : 1 ≤ K)
    (vals : List RT.Perms) (hvals : ∀ k, DT.decoVal k = vals.getD k 1) (sl : List (NodeSlots RT))
    (hsl : ∀ j, sl.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j)) (tab : List (H × H))
    (htab : TabReads T un PT DT tab) :
    ∀ m, m ≤ PT.length → (List.take m PT).foldl (EvenProg.passModel Tb LB (ctxLBits RT H) decoNodeBits
      (idKeyLCard RT H) (fun k col => idEntryPL Tb LB T readers un hun act letProgram emptyP LK ((idKeyLEquiv RT H).symm k)
        col) ((vals, sl), tab)) [] = idTabsUpToL Tb T readers un hun act letE emptyE PT DT m
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.take_add_one, List.foldl_append,
        idPassL_foldl hletP hempP hletW hempW hK vals hvals sl hsl tab htab m (by omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, EvenProg.passModel, idTabsUpToL]
      congr 1
      refine congrArg (fun x => [x]) ?_
      have hlen := (idTabsUpToL_spec Tb T readers un hun act letE emptyE PT DT m).1
      have hnode : PT[m]'(by omega) = PT.node (idTabsUpToL Tb T readers un hun act letE emptyE PT DT m).length := by
        rw [hlen]
        simp [DecoProgram.node, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < PT.length by omega)]
      funext k col
      rw [hnode, idEntryPL_run Tb LB T readers un hun act letProgram emptyP LK hletP hempP hletW hempW,
        idEntryRawL_eq Tb T readers un hun act letE emptyE PT DT hK vals hvals sl hsl tab htab]
      simp only [idTabOfL, hlen]

omit [Group H] in
/-- Looking up a column of bounded tables gives a bounded column. -/
theorem cw_lookColL_W {W : ℕ} {tabs : List (Tab Tb (idKeyLCard RT H))}
    (htabs : EvenProg.TabsW Tb LB (idKeyLCard RT H) W tabs) (j : ℕ) (b : Bool) (m h : RT.Perms) (s ρ : H) :
    EvenProg.cw Tb LB (lookColL Tb tabs j b m h s ρ) ≤ W := by
  unfold lookColL
  by_cases hj : j < tabs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact EvenProg.cw_le Tb LB fun col => htabs _ (List.getElem_mem hj) _ col
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [EvenProg.cw_noneCol]

omit [Fintype H] in
/-- The column of the identity of a selected word at lifts adds at most two per letter to the weights of the columns of
the letters and of the empty word and the tensor table. -/
theorem cw_idColL (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) (ρ : H) (h : RT.Perms) (s : H) (tu : TSel readers) :
    EvenProg.cw Tb LB (EvenProg.idColL Tb T readers act letE emptyE ρ h s tu) ≤
      LK + EvenProg.tensW Tb LB + 2 * tu.length := by
  have e := EvenProg.foldl_idColStep Tb T readers act letE emptyE ρ h s tu
  have hinv := EvenProg.idColStep_inv Tb T readers act letE LB hletW tu.reverse ((h, s), ρ, emptyE ρ h s) 0
    (by have := hempW ρ h s; simp only; omega)
  rw [e, List.length_reverse] at hinv
  simpa using hinv.2

/-- **The entries of the pass of the memo weigh at most two more than the entries they read, or a base linear in the
input.** -/
theorem ew_idEntryRawL (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) (vals : List RT.Perms) (sl : List (NodeSlots RT))
    (tab : List (H × H)) (tabs : List (Tab Tb (idKeyLCard RT H))) (nd : DecoNode) (W : ℕ)
    (htabs : EvenProg.TabsW Tb LB (idKeyLCard RT H) W tabs) (b : Bool) (m h : RT.Perms) (s ρ : H)
    (col : Fin M.blocks) :
    EvenProg.ew Tb LB (idEntryRawL Tb T readers un hun act letE emptyE vals sl tab tabs nd b m h s ρ col) ≤
      max W ((LK + EvenProg.tensW Tb LB + 2) * ((ctxLBits RT H).size ((vals, sl), tab) + decoNodeBits.size nd + 1)) +
        2 := by
  set A := LK + EvenProg.tensW Tb LB + 2 with hA
  set Z := (ctxLBits RT H).size ((vals, sl), tab) + decoNodeBits.size nd + 1 with hZ
  have hsl : (listBitEncoding nodeSlotsBits).size sl ≤ (ctxLBits RT H).size ((vals, sl), tab) := by
    simp only [ctxLBits, prodBitEncoding_size]
    omega
  have hAZ : A ≤ A * Z := Nat.le_mul_of_pos_right _ (by omega)
  have hbase : LK + EvenProg.tensW Tb LB + 2 * (listBitEncoding nodeSlotsBits).size sl ≤ A * Z := by
    have h1 : A * Z = A * ((ctxLBits RT H).size ((vals, sl), tab) + decoNodeBits.size nd) + A := by
      rw [hZ, Nat.mul_add, Nat.mul_one]
    have h2 : 2 * (listBitEncoding nodeSlotsBits).size sl ≤
        A * ((ctxLBits RT H).size ((vals, sl), tab) + decoNodeBits.size nd) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hlook : ∀ j b' m' h' s' ρ' c', EvenProg.ew Tb LB (lookColL Tb tabs j b' m' h' s' ρ' c') ≤ W :=
    fun j b' m' h' s' ρ' c' => (EvenProg.ew_le_cw Tb LB _ c').trans (cw_lookColL_W Tb LB htabs j b' m' h' s' ρ')
  have hemp : EvenProg.ew Tb LB (emptyE ρ h s col) ≤ A * Z :=
    ((EvenProg.ew_le_cw Tb LB _ col).trans (hempW ρ h s)).trans (by omega)
  have htens : ∀ (x : Fin M.blocks → Tb.Entry) (y : Tb.Entry), EvenProg.cw Tb LB x ≤ W → EvenProg.ew Tb LB y ≤ W →
      EvenProg.ew Tb LB (Tb.tensE x y) ≤ max W (A * Z) + 2 := by
    intro x y hx hy
    have := EvenProg.ew_tensE Tb LB x y
    have ht : EvenProg.tensW Tb LB ≤ A * Z := by omega
    omega
  unfold idEntryRawL
  cases nd with
  | letter p =>
      have hl := EvenProg.denToks_ref_length_le sl tabs.length m b
      have hw := (EvenProg.ew_le_cw Tb LB _ col).trans (cw_idColL Tb LB T readers act LK hletW hempW ρ h s
        (untypeSel readers un hun (EvenProg.denToks sl [(1, [], tabs.length, m, b)])))
      have hlen : (untypeSel readers un hun (EvenProg.denToks sl [(1, [], tabs.length, m, b)])).length ≤
          (listBitEncoding nodeSlotsBits).size sl := by
        rw [untypeSel, List.length_map]
        exact hl
      dsimp only
      omega
  | cat j k =>
      dsimp only
      split_ifs
      · exact htens _ _ (cw_lookColL_W Tb LB htabs _ _ _ _ _ _) (hlook _ _ _ _ _ _ _)
      · exact htens _ _ (cw_lookColL_W Tb LB htabs _ _ _ _ _ _) (hlook _ _ _ _ _ _ _)
      · have := hlook j b m h s ρ col; omega
      · have := hlook k b m h s ρ col; omega
      · omega
  | dual i =>
      dsimp only
      split_ifs
      · have := hlook i (!b) m h s ρ col; omega
      · omega
  | deco k i =>
      dsimp only
      split_ifs
      · have := hlook i b (m * vals.getD k 1) h s ρ col; omega
      · omega
  | empty => dsimp only; omega

/-- **The pass of the memo as a program gives the tables of the memo of the nodes** (Lemma 14.37), where the programs of
the letters and of the empty word compute their columns of weight at most `LK`. -/
theorem idPassLP_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) {K : ℕ} (hK : 1 ≤ K)
    (vals : List RT.Perms) (hvals : ∀ k, DT.decoVal k = vals.getD k 1) (sl : List (NodeSlots RT))
    (hsl : ∀ j, sl.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j)) (tab : List (H × H))
    (htab : TabReads T un PT DT tab) :
    (idPassLP Tb LB T readers un hun act letProgram emptyP LK (LK + EvenProg.tensW Tb LB + 2)).run (((vals, sl), tab), PT) =
      idTabsUpToL Tb T readers un hun act letE emptyE PT DT PT.length := by
  rw [idPassLP, EvenProg.tablePassProgram_run]
  · have e := idPassL_foldl Tb LB T readers un hun act letProgram emptyP LK PT DT hletP hempP hletW hempW hK vals hvals sl
      hsl tab htab PT.length le_rfl
    rwa [List.take_length] at e
  · intro c tabs e W htabs k col
    obtain ⟨⟨vals', sl'⟩, tab'⟩ := c
    rw [idEntryPL_run Tb LB T readers un hun act letProgram emptyP LK hletP hempP hletW hempW]
    exact ew_idEntryRawL Tb LB T readers un hun act LK hletW hempW vals' sl' tab' tabs e W htabs _ _ _ _ _ col

end MemoProgram

/-! ## The identity along a typed term as a fold over its tokens -/

section TermFold

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)

/-- **The right lifts of the tokens of a word**, from its right lift and the permutations of the tokens: every token at
the lift after the tokens that follow it. -/
def rightLifts (ρ : H) (πs : List H) : List H :=
  List.zipWith (fun l π => π * l) (runLifts ((listPerm πs)⁻¹ * ρ) πs) πs

omit [Fintype H] in
/-- There is one right lift per permutation. -/
theorem length_rightLifts (ρ : H) (πs : List H) : (rightLifts ρ πs).length = πs.length := by
  simp [rightLifts, length_runLifts]

omit [Fintype H] in
/-- The right lifts of a concatenation: the first part at the lift before the second. -/
theorem rightLifts_append (ρ : H) (πs πs' : List H) :
    rightLifts ρ (πs ++ πs') = rightLifts ((listPerm πs')⁻¹ * ρ) πs ++ rightLifts ρ πs' := by
  unfold rightLifts
  rw [runLifts_append, List.zipWith_append (by rw [length_runLifts])]
  congr 2
  · rw [listPerm_append, mul_inv_rev, mul_assoc]
  · rw [listPerm_append, mul_inv_rev, mul_assoc, ← mul_assoc (listPerm πs), mul_inv_cancel, one_mul]

/-- **One step of the identity along the tokens of a term at their right lifts**, on a stack of columns, at a label and
a twist: a concatenation replaces the two top columns by their tensor column, a reference reads its column in the
tables of the memo (the empty word past the tables), an explicit word pushes its column. -/
def idStepL (tabs : List (EvenProg.Tab Tb (idKeyLCard RT H))) (h : RT.Perms) (s : H)
    (st : List (Fin M.blocks → Tb.Entry)) (x : EvenProg.Tok RT × H) : List (Fin M.blocks → Tb.Entry) :=
  if x.1.1 = 2 then EvenProg.tensCol Tb (st.getD 1 (EvenProg.noneCol Tb)) (st.getD 0 (EvenProg.noneCol Tb)) :: st.drop 2
  else if x.1.1 = 1 then
    (if x.1.2.2.1 < tabs.length then lookColL Tb tabs x.1.2.2.1 x.1.2.2.2.2 x.1.2.2.2.1 h s x.2
      else emptyE x.2 h s) :: st
  else if x.1.1 = 0 then
    EvenProg.idColL Tb T readers act letE emptyE x.2 h s (untypeSel readers un hun x.1.2.1) :: st
  else emptyE x.2 h s :: st

variable (PT : DecoProgram) (DT : DecoReading RT)

/-- **The fold pushes the column of the identity of the term** at the right lifts of its tokens, the lifts acting
trivially on the labels at the identity and the tables being the memo of the program. -/
theorem idStepL_tokens (hact : ∀ g, act 1 g = g) (tab : List (H × H)) (htab : TabReads T un PT DT tab)
    (h : RT.Perms) (s : H) :
    ∀ σ : DecoSel RT RT.Perms, NoDupRef σ → ∀ (ρ : H) (st : List (Fin M.blocks → Tb.Entry)),
      (σ.tokens.zip (rightLifts ρ ((encTyped T un tab σ).map fun x => x.2.1))).foldl
          (idStepL Tb T readers un hun act letE emptyE
            (idTabsUpToL Tb T readers un hun act letE emptyE PT DT PT.length) h s) st =
        idTermCol Tb T readers un hun act letE emptyE PT DT σ h s ρ :: st
  | .lit w, _, ρ, st => by
      simp only [DecoSel.tokens, encTyped, annTok, List.map_cons, List.map_nil, rightLifts, listPerm, runLifts,
        List.zipWith_cons_cons, List.zipWith_nil_left, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
        List.foldl_nil, idStepL]
      simp only [show (0 : ℕ) ≠ 2 from by decide, show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte]
      rw [one_mul, mul_inv_cancel_left]
      rfl
  | .ref a m b, _, ρ, st => by
      have hlen := (idTabsUpToL_spec Tb T readers un hun act letE emptyE PT DT PT.length).1
      simp only [DecoSel.tokens, encTyped, annTok, List.map_cons, List.map_nil, rightLifts, listPerm, runLifts,
        List.zipWith_cons_cons, List.zipWith_nil_left, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
        List.foldl_nil, idStepL]
      simp only [show (1 : ℕ) ≠ 2 from by decide, ↓reduceIte]
      rw [one_mul, mul_inv_cancel_left]
      congr 1
      by_cases ha : a < PT.length
      · rw [hlen, ite_eq_left ha]
        exact (idTabsUpToL_spec Tb T readers un hun act letE emptyE PT DT PT.length).2 a ha b m h s ρ
      · rw [hlen, ite_eq_right ha]
        unfold idTermCol
        rw [idMemo]
        have hn : PT.node a = .empty := by
          unfold DecoProgram.node
          exact List.getD_eq_default _ _ (by omega)
        simp only [hn]
  | .cat x y, hxy, ρ, st => by
      obtain ⟨hx, hy⟩ := hxy
      have hpy : listPerm ((encTyped T un tab y).map fun x => x.2.1) = selPerm T un (DecoSel.den PT DT y) :=
        listPerm_encTyped T un PT DT htab y hy
      have hR : rightLifts ρ ((encTyped T un tab (.cat x y)).map fun x => x.2.1) =
          rightLifts ((selPerm T un (DecoSel.den PT DT y))⁻¹ * ρ) ((encTyped T un tab x).map fun x => x.2.1) ++
            rightLifts ρ ((encTyped T un tab y).map fun x => x.2.1) ++ [ρ] := by
        rw [encTyped_cat, List.map_append, List.map_append, rightLifts_append, rightLifts_append, hpy]
        simp [rightLifts, listPerm, runLifts]
      have hlx : x.tokens.length = (rightLifts ((selPerm T un (DecoSel.den PT DT y))⁻¹ * ρ)
          ((encTyped T un tab x).map fun x => x.2.1)).length := by
        rw [length_rightLifts, List.length_map, encTyped, List.length_map]
      have hly : y.tokens.length = (rightLifts ρ ((encTyped T un tab y).map fun x => x.2.1)).length := by
        rw [length_rightLifts, List.length_map, encTyped, List.length_map]
      rw [hR, show (DecoSel.cat x y).tokens = x.tokens ++ y.tokens ++ [(2, [], 0, default, false)] from rfl,
        List.zip_append (by simp only [List.length_append, hlx, hly]), List.zip_append hlx, List.foldl_append,
        List.foldl_append, idStepL_tokens hact tab htab h s x hx _ st, idStepL_tokens hact tab htab h s y hy ρ _]
      simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, idStepL, ↓reduceIte,
        List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
      congr 1
      show _ = EvenProg.tensCol Tb (idTermCol Tb T readers un hun act letE emptyE PT DT x (act 1 h) s
        (leftLift T.σ (TSel.letters (untypeSel readers un hun (DecoSel.den PT DT y))) ρ))
        (idTermCol Tb T readers un hun act letE emptyE PT DT y h s ρ)
      rw [hact]
      unfold leftLift
      rw [← selPerm_eq_letters T readers un hun]
  | .dupRef _ _ _ _, hσ, _, _ => hσ.elim

end TermFold

/-! ## The fold as a program -/

section FoldProgram

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tab tabBits colBits noneCol idColLetterBits idColLP
  idColLP_run Tok tokBits tokTag tokTag_run tokNode tokNode_run tokMember tokMember_run tokOrient tokOrient_run tokSel
  tokSel_run consP consP_run tensColProgram tensColProgram_run permsBits getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run
  boundedFold boundedFold_run)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin n, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LK : ℕ)

variable (H) in
/-- The environment of the fold: the tables of the memo, the label and the twist. -/
abbrev IdEnvL := List (Tab Tb (idKeyLCard RT H)) × RT.Perms × H

/-- The encoding of the environment of the fold. -/
abbrev idEnvLBits : BitEncoding (IdEnvL Tb H) :=
  prodBitEncoding (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) (prodBitEncoding permsBits (liftBits H))

/-- The encoding of the state of the fold: the environment and the stack of columns. -/
abbrev idStateLBits : BitEncoding (IdEnvL Tb H × List (Fin M.blocks → Tb.Entry)) :=
  prodBitEncoding (idEnvLBits Tb LB) (EvenProg.stackBits Tb LB)

/-- **One step of the identity along the tokens of a term at their right lifts, as a program** (`idStepL`). -/
def idStepLP : Program ((IdEnvL Tb H × List (Fin M.blocks → Tb.Entry)) × (Tok RT × H))
    (IdEnvL Tb H × List (Fin M.blocks → Tb.Entry))
    (prodBitEncoding (idStateLBits Tb LB) (prodBitEncoding (tokBits RT) (liftBits H))) (idStateLBits Tb LB) :=
  let X := prodBitEncoding (idStateLBits Tb LB) (prodBitEncoding (tokBits RT) (liftBits H))
  let s : Program _ _ X (idStateLBits Tb LB) := projectFirst _ _
  let env : Program _ (IdEnvL Tb H) X (idEnvLBits Tb LB) := (projectFirst _ _).comp s
  let tabs : Program _ (List (Tab Tb (idKeyLCard RT H))) X (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) :=
    (projectFirst _ _).comp env
  let hh : Program _ RT.Perms X permsBits := (projectFirst _ _).comp ((projectSecond _ _).comp env)
  let ss : Program _ H X (liftBits H) := (projectSecond _ _).comp ((projectSecond _ _).comp env)
  let st : Program _ (List (Fin M.blocks → Tb.Entry)) X (EvenProg.stackBits Tb LB) := (projectSecond _ _).comp s
  let x : Program _ (Tok RT × H) X (prodBitEncoding (tokBits RT) (liftBits H)) := projectSecond _ _
  let t : Program _ (Tok RT) X (tokBits RT) := (projectFirst _ _).comp x
  let ρ : Program _ H X (liftBits H) := (projectSecond _ _).comp x
  let hsρ : Program _ (H × RT.Perms × H) X (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) :=
    ρ.fanout (hh.fanout ss)
  let catB : Program _ (List (Fin M.blocks → Tb.Entry)) X (EvenProg.stackBits Tb LB) :=
    consP ((tensColProgram Tb LB).comp ((getDP (constant _ NB 1) st (noneCol Tb)).fanout
      (getDP (constant _ NB 0) st (noneCol Tb))))
      ((dropVariableFramedList (colBits Tb LB)).comp ((constant _ NB 2).fanout st))
  let refB : Program _ (List (Fin M.blocks → Tb.Entry)) X (EvenProg.stackBits Tb LB) :=
    consP (ifProgram (ltP (tokNode t) ((lengthFramedList (tabBits Tb LB (idKeyLCard RT H))).comp tabs))
      ((lookColLP Tb LB).comp (tabs.fanout ((tokNode t).fanout
        ((tokOrient t).fanout ((tokMember t).fanout (hh.fanout (ss.fanout ρ)))))))
      (emptyP.comp hsρ)) st
  let litB : Program _ (List (Fin M.blocks → Tb.Entry)) X (EvenProg.stackBits Tb LB) :=
    consP ((idColLP Tb T readers act LB letProgram emptyP LK).comp (hsρ.fanout ((untypeProgram readers un hun).comp (tokSel t))))
      st
  let othB : Program _ (List (Fin M.blocks → Tb.Entry)) X (EvenProg.stackBits Tb LB) := consP (emptyP.comp hsρ) st
  env.fanout (ifProgram (isNatProgram (tokTag t) 2) catB (ifProgram (isNatProgram (tokTag t) 1) refB (ifProgram (isNatProgram (tokTag t) 0) litB othB)))

variable {letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}

/-- Running the memo step program returns the memo step. -/
theorem idStepLP_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) (env : IdEnvL Tb H)
    (st : List (Fin M.blocks → Tb.Entry)) (x : Tok RT × H) :
    (idStepLP Tb LB T readers un hun act letProgram emptyP LK).run ((env, st), x) =
      (env, idStepL Tb T readers un hun act letE emptyE env.1 env.2.1 env.2.2 st x) := by
  obtain ⟨tabs, h, s⟩ := env
  have hcol := idColLP_run Tb T readers act letE emptyE LB letProgram emptyP hletP hempP hletW hempW
  simp only [idStepLP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run,
    isNatProgram_run, tokTag_run, consP_run, getDP_run, constant_run, tensColProgram_run, dropVariableFramedList_run, ltP_run,
    tokNode_run, lengthFramedList_run, lookColLP_run, tokMember_run, tokOrient_run, tokSel_run, hempP, hcol,
    untypeProgram_run, idStepL]
  by_cases h2 : x.1.1 = 2
  · simp [h2]
  · by_cases h1 : x.1.1 = 1
    · by_cases hl : x.1.2.2.1 < tabs.length <;> simp [h1, hl]
    · by_cases h0 : x.1.1 = 0
      · simp [h0]
      · simp [h2, h1, h0]

/-- Folding the memo step program is folding the memo step. -/
theorem idStepLP_foldl (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) :
    ∀ (xs : List (Tok RT × H)) (env : IdEnvL Tb H) (st : List (Fin M.blocks → Tb.Entry)),
      xs.foldl (fun s x => (idStepLP Tb LB T readers un hun act letProgram emptyP LK).run (s, x)) (env, st) =
        (env, xs.foldl (idStepL Tb T readers un hun act letE emptyE env.1 env.2.1 env.2.2) st)
  | [], _, _ => rfl
  | x :: xs, env, st => by
      rw [List.foldl_cons, idStepLP_run Tb LB T readers un hun act letProgram emptyP LK hletP hempP hletW hempW,
        idStepLP_foldl hletP hempP hletW hempW xs env, List.foldl_cons]

omit [Group H] in
/-- A looked-up column is bounded by the size of the tables. -/
theorem cw_lookColL_le (tabs : List (Tab Tb (idKeyLCard RT H))) (j : ℕ) (b : Bool) (m h : RT.Perms) (s ρ : H) :
    EvenProg.cw Tb LB (lookColL Tb tabs j b m h s ρ) ≤
      (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs := by
  unfold lookColL
  by_cases hj : j < tabs.length
  · rw [List.getD_eq_getElem _ _ hj]
    refine (EvenProg.cw_le_size Tb LB _).trans
      ((finitePiBitEncoding_entry_size_le (fun _ => colBits Tb LB) _ _).trans ?_)
    exact elementSize_le_listBitEncodingSize (tabBits Tb LB (idKeyLCard RT H)) (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [EvenProg.cw_noneCol]

/-- **One step keeps the invariant of the stack** with one more step: at most one more column, each of weight at most
two more, when the tables, the columns of the explicit words of the tokens, the empty word and the tensor table weigh at
most `W`. -/
theorem idStepL_inv (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) {tabs : List (Tab Tb (idKeyLCard RT H))} {h : RT.Perms}
    {s : H} {n W m : ℕ} (htabs : (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs ≤ W)
    (hW : LK + EvenProg.tensW Tb LB + 2 * n ≤ W) {st : List (Fin M.blocks → Tb.Entry)}
    (hst : EvenProg.IdInv Tb LB W m st) {x : Tok RT × H} (hx : (tokBits RT).size x.1 ≤ n) :
    EvenProg.IdInv Tb LB W (m + 1) (idStepL Tb T readers un hun act letE emptyE tabs h s st x) := by
  obtain ⟨hlen, hw⟩ := hst
  have hget : ∀ i, EvenProg.cw Tb LB (st.getD i (noneCol Tb)) ≤ W + 2 * m := by
    intro i
    by_cases hi : i < st.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hw _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega), EvenProg.cw_noneCol]
      omega
  have hemp : EvenProg.cw Tb LB (emptyE x.2 h s) ≤ W := (hempW x.2 h s).trans (by omega)
  unfold idStepL
  split_ifs with h2 h1 hj h0
  · refine ⟨by simp only [List.length_cons, List.length_drop]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := EvenProg.cw_tensCol Tb LB (st.getD 1 (noneCol Tb)) (st.getD 0 (noneCol Tb))
      have := hget 1
      have := hget 0
      omega
    · have := hw c (List.mem_of_mem_drop hc)
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := cw_lookColL_le Tb LB tabs x.1.2.2.1 x.1.2.2.2.2 x.1.2.2.2.1 h s x.2
      omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have h1 := cw_idColL Tb LB T readers act LK hletW hempW x.2 h s (untypeSel readers un hun x.1.2.1)
      have h2 : (untypeSel readers un hun x.1.2.1).length ≤ n := by
        rw [untypeSel, List.length_map]
        exact (length_le_listBitEncodingSize _ _).trans ((EvenProg.swBits_tok_le x.1).trans hx)
      omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hw c hc
      omega

/-- Folding the memo step keeps the tables bounded. -/
theorem idFoldL_inv (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) (tabs : List (Tab Tb (idKeyLCard RT H)))
    (h : RT.Perms) (s : H) {n W : ℕ} (htabs : (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs ≤ W)
    (hW : LK + EvenProg.tensW Tb LB + 2 * n ≤ W) :
    ∀ (xs : List (Tok RT × H)), (∀ x ∈ xs, (tokBits RT).size x.1 ≤ n) → ∀ (m : ℕ) (st : List (Fin M.blocks → Tb.Entry)),
      EvenProg.IdInv Tb LB W m st →
        EvenProg.IdInv Tb LB W (m + xs.length) (xs.foldl (idStepL Tb T readers un hun act letE emptyE tabs h s) st)
  | [], _, m, st, hst => hst
  | x :: xs, hxs, m, st, hst => by
      rw [List.foldl_cons, List.length_cons, show m + (xs.length + 1) = m + 1 + xs.length by omega]
      exact idFoldL_inv hletW hempW tabs h s htabs hW xs (fun x' hx' => hxs x' (List.mem_cons_of_mem x hx'))
        (m + 1) _ (idStepL_inv Tb LB T readers un hun act LK hletW hempW htabs hW hst (hxs x List.mem_cons_self))

/-- The reset state of the cap of the fold. -/
def idResetL : IdEnvL Tb H × List (Fin M.blocks → Tb.Entry) := (([], 1, 1), [])

/-- The constant of the cap of the fold. -/
def idCapL : ℕ :=
  16 * ((M.blocks + 1) * (LB.sizeK + 1) * (3 * (LK + 2) + EvenProg.tensW Tb LB + EvenProg.finK Tb + 8))

/-- **The identity along the tokens of a term at their right lifts, as a program**: a capped fold with one step per
token, the top of the stack. -/
def idFoldLP : Program (IdEnvL Tb H × List (Tok RT × H)) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (idEnvLBits Tb LB) (listBitEncoding (prodBitEncoding (tokBits RT) (liftBits H))))
    (colBits Tb LB) :=
  let top : Program (IdEnvL Tb H × List (Fin M.blocks → Tb.Entry)) (Fin M.blocks → Tb.Entry) (idStateLBits Tb LB)
      (colBits Tb LB) :=
    getDP (constant _ NB 0) (projectSecond (idEnvLBits Tb LB) (EvenProg.stackBits Tb LB)) (noneCol Tb)
  top.comp ((boundedFold (idStateLBits Tb LB) (prodBitEncoding (tokBits RT) (liftBits H))
    (idStepLP Tb LB T readers un hun act letProgram emptyP LK) (idResetL Tb) (idCapL Tb LB LK) 2).comp
      (((projectFirst (idEnvLBits Tb LB) _).fanout (constant _ (EvenProg.stackBits Tb LB) [])).fanout (projectSecond _ _)))

/-- **The fold program is the fold** on every input. -/
theorem idFoldLP_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) (env : IdEnvL Tb H) (xs : List (Tok RT × H)) :
    (idFoldLP Tb LB T readers un hun act letProgram emptyP LK).run (env, xs) =
      (xs.foldl (idStepL Tb T readers un hun act letE emptyE env.1 env.2.1 env.2.2) []).getD 0 (noneCol Tb) := by
  have e1 : (idFoldLP Tb LB T readers un hun act letProgram emptyP LK).run (env, xs) =
      (((boundedFold (idStateLBits Tb LB) (prodBitEncoding (tokBits RT) (liftBits H))
        (idStepLP Tb LB T readers un hun act letProgram emptyP LK) (idResetL Tb) (idCapL Tb LB LK) 2).run
          ((env, []), xs)).2).getD 0 (noneCol Tb) := rfl
  rw [e1, boundedFold_run, idStepLP_foldl Tb LB T readers un hun act letProgram emptyP LK hletP hempP hletW hempW]
  intro consumed remaining hsplit
  obtain ⟨tabs, h, s⟩ := env
  set n := (prodBitEncoding (idStateLBits Tb LB) (listBitEncoding (prodBitEncoding (tokBits RT) (liftBits H)))).size
    (((tabs, h, s), []), xs)
  have hst := idStepLP_foldl Tb LB T readers un hun act letProgram emptyP LK hletP hempP hletW hempW consumed (tabs, h, s) []
  rw [show stateAfter (idStepLP Tb LB T readers un hun act letProgram emptyP LK).run ((tabs, h, s), []) consumed =
    consumed.foldl (fun s x => (idStepLP Tb LB T readers un hun act letProgram emptyP LK).run (s, x)) ((tabs, h, s), [])
    from rfl, hst]
  have en : n = 2 * (2 * (2 * (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs + 1 +
      (2 * (permsBits (R := RT)).size h + 1 + (liftBits H).size s)) + 1 + (EvenProg.stackBits Tb LB).size []) + 1 +
      (listBitEncoding (prodBitEncoding (tokBits RT) (liftBits H))).size xs := by
    simp only [n, prodBitEncoding_size]
  have htabs : (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs ≤ n := by omega
  have hxsn : (listBitEncoding (prodBitEncoding (tokBits RT) (liftBits H))).size xs ≤ n := by omega
  have hxs : ∀ x ∈ xs, (tokBits RT).size x.1 ≤ n := fun x hx =>
    ((show (tokBits RT).size x.1 ≤ (prodBitEncoding (tokBits RT) (liftBits H)).size x by
      simp only [prodBitEncoding_size]; omega).trans (elementSize_le_listBitEncodingSize _ hx)).trans hxsn
  have hlen : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize (prodBitEncoding (tokBits RT) (liftBits H)) xs
    omega
  have hcons : ∀ x ∈ consumed, (tokBits RT).size x.1 ≤ n := fun x hx =>
    hxs x (by rw [hsplit]; exact List.mem_append_left _ hx)
  have hLK : LK ≤ LK * (n + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have inv := idFoldL_inv Tb LB T readers un hun act LK (W := LK * (n + 3) + 2 * n + EvenProg.tensW Tb LB) hletW
    hempW tabs h s (by omega) (by omega) consumed hcons 0 [] ⟨by simp, by simp⟩
  rw [Nat.zero_add] at inv
  obtain ⟨hl, hw⟩ := inv
  generalize consumed.foldl (idStepL Tb T readers un hun act letE emptyE tabs h s) [] = stk at hl hw
  have hcol : ∀ c ∈ stk, (colBits Tb LB).size c ≤ 2 * (M.blocks * (2 * (LB.sizeK *
      ((LK * (n + 3) + 2 * n + EvenProg.tensW Tb LB + 2 * n) + 1)) + EvenProg.finK Tb + 4) + 1) := by
    intro c hc
    refine (EvenProg.col_size_le Tb LB c).trans ?_
    have h1 := hw c hc
    have h2 : LB.sizeK * (EvenProg.cw Tb LB c + 1) ≤
        LB.sizeK * ((LK * (n + 3) + 2 * n + EvenProg.tensW Tb LB + 2 * n) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 := Nat.mul_le_mul_left M.blocks (show 2 * (LB.sizeK * (EvenProg.cw Tb LB c + 1)) + EvenProg.finK Tb + 4 ≤
      2 * (LB.sizeK * ((LK * (n + 3) + 2 * n + EvenProg.tensW Tb LB + 2 * n) + 1)) + EvenProg.finK Tb + 4 by omega)
    omega
  have hstk := listBitEncoding_size_le (colBits Tb LB) stk _ hcol
  have esz : (idStateLBits Tb LB).size ((tabs, h, s), stk) = 2 * (2 *
      (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs + 1 +
      (2 * (permsBits (R := RT)).size h + 1 + (liftBits H).size s)) + 1 + (EvenProg.stackBits Tb LB).size stk := by
    simp only [prodBitEncoding_size]
  have henv : 2 * (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))).size tabs + 1 +
      (2 * (permsBits (R := RT)).size h + 1 + (liftBits H).size s) ≤ n := by omega
  rw [esz]
  have e2 : (LK + 2) * (n + 3) = LK * (n + 3) + 2 * n + 6 := by ring
  exact EvenProg.idCap_arith (LK := LK + 2) (hl.trans hlen) (by omega) henv hstk

end FoldProgram

end SymPlGH.Record.Direct
