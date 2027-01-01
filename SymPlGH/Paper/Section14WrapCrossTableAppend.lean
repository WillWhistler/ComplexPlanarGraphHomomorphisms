module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusKeyGateGrid
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop
public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The crossing of a colour with an appended word (Lemma 14.36, crossing wraps)

The crossing of a colour entering from the right with the word `P ++ Q` passes `Q` first and then `P`: at labels
whose lists are all `1` its gate value is `(1_P ⊗ E_Q) ; (E_P ⊗ 1_Q)` (`eval_crossWordR_append`). The read crossing
of a colour with its colour reader replaced by an identity has the gate value of the crossing
(`eval_readDropK_crossReadR`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.StepsDiscs.GateValue
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Expressions without readers -/

section NoReads

variable {n : ℕ} {S : CouponSignature n}

/-- **The labels with all lists `1` of an expression without readers are unique.** -/
theorem labOne_unique_of_readLetters {G : Type} [One G] {readers : Fin n → ℕ} :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ ℓ' : Expr.Labels G readers e), readLettersOf e = [] →
      LabOne e ℓ → LabOne e ℓ' → ℓ = ℓ'
  | _, _, .coupon _, ℓ, ℓ', _, h, h' => h.trans h'.symm
  | _, _, .id _, ℓ, ℓ', _, h, h' => h.trans h'.symm
  | _, _, .read _, _, _, hr, _, _ => absurd hr (List.cons_ne_nil _ _)
  | _, _, .comp f g, ℓ, ℓ', hr, h, h' => by
      have hf : readLettersOf f = [] := (List.append_eq_nil_iff.mp hr).1
      have hg : readLettersOf g = [] := (List.append_eq_nil_iff.mp hr).2
      obtain ⟨a, b, c⟩ := ℓ
      obtain ⟨a', b', c'⟩ := ℓ'
      obtain ⟨h₁, h₂, h₃⟩ := h
      obtain ⟨h₁', h₂', h₃'⟩ := h'
      have e₁ : a = a' := h₁.trans h₁'.symm
      rw [e₁, labOne_unique_of_readLetters f b b' hf h₂ h₂', labOne_unique_of_readLetters g c c' hg h₃ h₃']
  | _, _, .tensor f g, ℓ, ℓ', hr, h, h' => by
      have hf : readLettersOf f = [] := (List.append_eq_nil_iff.mp hr).1
      have hg : readLettersOf g = [] := (List.append_eq_nil_iff.mp hr).2
      obtain ⟨a, b, c⟩ := ℓ
      obtain ⟨a', b', c'⟩ := ℓ'
      obtain ⟨h₁, h₂, h₃⟩ := h
      obtain ⟨h₁', h₂', h₃'⟩ := h'
      have e₁ : a = a' := h₁.trans h₁'.symm
      rw [e₁, labOne_unique_of_readLetters f b b' hf h₂ h₂', labOne_unique_of_readLetters g c c' hg h₃ h₃']

theorem untwisted_castSource_iff {H : Type} [Group H] (σ : Fin n → H) {u u' v : List (Fin n)} (h : u = u')
    (e : Expr S u v) : Expr.Untwisted σ (castSource h e) ↔ Expr.Untwisted σ e := by
  subst h; rfl

theorem untwisted_castTarget_iff {H : Type} [Group H] (σ : Fin n → H) {u v v' : List (Fin n)} (h : v = v')
    (e : Expr S u v) : Expr.Untwisted σ (SymPlGH.Record.Direct.castTarget h e) ↔ Expr.Untwisted σ e := by
  subst h; rfl

/-- **An expression without readers has labels with all lists `1`.** -/
theorem labOne_exists_of_readLetters {G : Type} [One G] {readers : Fin n → ℕ} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), readLettersOf e = [] → ∃ ℓ : Expr.Labels G readers e, LabOne e ℓ
  | _, _, .coupon _, _ => ⟨(1 : G), rfl⟩
  | _, _, .id _, _ => ⟨(1 : G), rfl⟩
  | _, _, .read _, hr => absurd hr (List.cons_ne_nil _ _)
  | _, _, .comp f g, hr => by
      obtain ⟨a, ha⟩ := labOne_exists_of_readLetters (G := G) (readers := readers) f (List.append_eq_nil_iff.mp hr).1
      obtain ⟨b, hb⟩ := labOne_exists_of_readLetters (G := G) (readers := readers) g (List.append_eq_nil_iff.mp hr).2
      exact ⟨((1 : G), a, b), rfl, ha, hb⟩
  | _, _, .tensor f g, hr => by
      obtain ⟨a, ha⟩ := labOne_exists_of_readLetters (G := G) (readers := readers) f (List.append_eq_nil_iff.mp hr).1
      obtain ⟨b, hb⟩ := labOne_exists_of_readLetters (G := G) (readers := readers) g (List.append_eq_nil_iff.mp hr).2
      exact ⟨((1 : G), a, b), rfl, ha, hb⟩

end NoReads

/-! ## Gate values of expressions without readers -/

section Gate

variable {L' : ExactFieldPresentation} {RD : RecordDatum L'}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters RD n H} {S : CouponSignature n}
  (C : GateData T S)

/-- **The gate value of an expression without readers does not depend on its labels with all lists `1`.** -/
theorem eval_noReads {u v : List (Fin n)} (e : Expr S u v) (hr : readLettersOf e = [])
    (ℓ ℓ' : Expr.Labels RD.Perms C.readers e) (h : LabOne e ℓ) (h' : LabOne e ℓ')
    (hp hp' : wordPerm T.σ u = wordPerm T.σ v) : eval C e ℓ h hp = eval C e ℓ' h' hp' := by
  obtain rfl := labOne_unique_of_readLetters e ℓ ℓ' hr h h'
  rfl

theorem comp_ids_of {a : GateValue C} {w : List (Fin n)} (h : a.tgt = w) : a ≫ₗ ids C w = a := by
  subst h; exact comp_ids a

/-- **One step of a crossing from the right**: the crossing of the rest of the word beside the identity of the
letter, then the crossing of the letter beside the identity of the rest. -/
theorem eval_crossStep {a : Fin n} {u₂ v₂ p₁ q₁ W U V : List (Fin n)} (e₂ : Expr S u₂ v₂) (e₁ : Expr S p₁ q₁)
    (h₃ : p₁ ++ W = [a] ++ v₂) (h₂ : q₁ ++ W = V) (h₁ : [a] ++ u₂ = U)
    (hr₁ : readLettersOf e₁ = []) (hr₂ : readLettersOf e₂ = [])
    (ℓ : Expr.Labels RD.Perms C.readers (castSource h₁ (SymPlGH.Record.Direct.castTarget h₂ (Expr.comp
      (Expr.tensor (Expr.id [a]) e₂) (castSource h₃ (Expr.tensor e₁ (Expr.id W)))))))
    (h : LabOne _ ℓ) (hp : wordPerm T.σ U = wordPerm T.σ V)
    (ℓ₁ : Expr.Labels RD.Perms C.readers e₁) (h₁' : LabOne e₁ ℓ₁) (hp₁ : wordPerm T.σ p₁ = wordPerm T.σ q₁)
    (ℓ₂ : Expr.Labels RD.Perms C.readers e₂) (h₂' : LabOne e₂ ℓ₂) (hp₂ : wordPerm T.σ u₂ = wordPerm T.σ v₂) :
    eval C _ ℓ h hp = (ids C [a] ⊠ₗ eval C e₂ ℓ₂ h₂' hp₂) ≫ₗ (eval C e₁ ℓ₁ h₁' hp₁ ⊠ₗ ids C W) := by
  subst h₁ h₂
  have pa : wordPerm T.σ ([a] ++ u₂) = wordPerm T.σ ([a] ++ v₂) := by
    rw [wordPerm_append, wordPerm_append, hp₂]
  have pt : wordPerm T.σ (p₁ ++ W) = wordPerm T.σ (q₁ ++ W) := by
    rw [wordPerm_append, wordPerm_append, hp₁]
  have pb : wordPerm T.σ ([a] ++ v₂) = wordPerm T.σ (q₁ ++ W) := (congrArg (wordPerm T.σ) h₃).symm.trans pt
  rw [eval_castSource, eval_castTarget, eval_comp C _ _ _ _ pa pb, eval_castSource,
    eval_tensor C _ _ _ _ rfl hp₂, eval_tensor C _ _ _ _ hp₁ rfl, eval_id, eval_id,
    eval_noReads C e₂ hr₂ _ ℓ₂ _ h₂' hp₂ hp₂, eval_noReads C e₁ hr₁ _ ℓ₁ _ h₁' hp₁ hp₁]

/-- **The gate algebra of a crossing with an appended word**, one letter at a time. -/
theorem crossAppend_layers (a c : Fin n) (Pm Qm W : List (Fin n)) (EQ EP E₁ : GateValue C)
    (tQ : EQ.tgt = [c] ++ Qm) (sP : EP.src = Pm ++ [c]) (tP : EP.tgt = [c] ++ Pm)
    (s₁ : E₁.src = [a] ++ [c]) (hW : W = Pm ++ Qm) :
    (ids C [a] ⊠ₗ ((ids C Pm ⊠ₗ EQ) ≫ₗ (EP ⊠ₗ ids C Qm))) ≫ₗ (E₁ ⊠ₗ ids C W) =
      (ids C ([a] ++ Pm) ⊠ₗ EQ) ≫ₗ (((ids C [a] ⊠ₗ EP) ≫ₗ (E₁ ⊠ₗ ids C Pm)) ⊠ₗ ids C Qm) := by
  subst hW
  have h₁ : (ids C Pm ⊠ₗ EQ).tgt = (EP ⊠ₗ ids C Qm).src := by simp [tQ, sP]
  have h₂ : (ids C [a] ⊠ₗ EP).tgt = (E₁ ⊠ₗ ids C Pm).src := by simp [tP, s₁]
  rw [ids_tensor_steps _ _ _ h₁, steps_tensor_ids _ _ _ h₂,
    comp_assoc _ _ _ (by simp [tQ, sP]) (by simp [tP, s₁])]
  have y₁ : ids C ([a] ++ Pm) ⊠ₗ EQ = ids C [a] ⊠ₗ (ids C Pm ⊠ₗ EQ) := by
    rw [← ids_tensor_ids C [a] Pm, tensor_assoc]
  have y₂ : (ids C [a] ⊠ₗ EP) ⊠ₗ ids C Qm = ids C [a] ⊠ₗ (EP ⊠ₗ ids C Qm) := tensor_assoc _ _ _
  have y₃ : (E₁ ⊠ₗ ids C Pm) ⊠ₗ ids C Qm = E₁ ⊠ₗ ids C (Pm ++ Qm) := by
    rw [tensor_assoc, ids_tensor_ids]
  rw [y₁, y₂, y₃]

/-- Equal expressions without readers have equal gate values at their labels with all lists `1`. -/
theorem eval_eq_of_eq_noReads {u v : List (Fin n)} {e₀ e₀' : Expr S u v} (hE : e₀ = e₀')
    (hr : readLettersOf e₀' = []) (ℓ : Expr.Labels RD.Perms C.readers e₀) (ℓ' : Expr.Labels RD.Perms C.readers e₀')
    (h : LabOne e₀ ℓ) (h' : LabOne e₀' ℓ') (hp hp' : wordPerm T.σ u = wordPerm T.σ v) :
    eval C e₀ ℓ h hp = eval C e₀' ℓ' h' hp' := by
  subst hE
  exact eval_noReads C e₀ hr ℓ ℓ' h h' hp hp'

/-- **The bounded read with its reader replaced has the gate value of the identity.** -/
theorem eval_readDropK_boundedRead (P : Fin n → Bool) {a : Fin n} (ha : P a = true)
    (ℓ : Expr.Labels RD.Perms C.readers (readDropK P (boundedRead (S := S) a))) (h : LabOne _ ℓ) :
    eval C (readDropK P (boundedRead (S := S) a)) ℓ h rfl = ids C [a] := by
  have hE : readDropK P (boundedRead (S := S) a) = Expr.comp (Expr.id [a]) (Expr.id [a]) := by
    show Expr.comp (Expr.id [a]) (readOrId (P a) a) = _
    rw [ha]
    rfl
  obtain ⟨ℓ', h'⟩ := labOne_exists_of_readLetters (G := RD.Perms) (readers := C.readers)
    (Expr.comp (S := S) (Expr.id [a]) (Expr.id [a])) rfl
  rw [eval_eq_of_eq_noReads C hE rfl ℓ ℓ' h h' rfl rfl, eval_comp C _ _ ℓ' h' rfl rfl, eval_id, eval_id]
  exact ids_comp (ids C [a])

end Gate

/-! ## The crossing of a colour from the right with an appended word -/

section Append

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

theorem readLettersOf_crossOneR (s c inv : Bool) (y : Letter) {e₁ : OExpr (plusRD X R ex).signature _ _}
    (h : crossOneR X R ex s c inv y = some e₁) : readLettersOf e₁ = [] := by
  unfold crossOneR at h
  split at h
  · obtain rfl := Option.some.inj h
    simp only [readLettersOf_castSource, readLettersOf_castTarget, keyExpr]
    rfl
  · exact absurd h (by simp)

/-- **A crossing of a colour from the right with a word, at a letter and the rest.** -/
theorem crossWordR_cons (s c inv : Bool) (y : Letter) (Y : Word) {e : OExpr (plusRD X R ex).signature _ _}
    (h : crossWordR X R ex s c inv (y :: Y) = some e) :
    ∃ e₁ e₂, crossOneR X R ex s c inv y = some e₁ ∧ crossWordR X R ex s c inv Y = some e₂ ∧
      e = castSource (by simp) (SymPlGH.Record.Direct.castTarget (by simp)
          (Expr.comp (Expr.tensor (Expr.id [plusLo X R ex y]) e₂)
            (castSource (by simp) (Expr.tensor e₁ (Expr.id (Y.map (plusLo X R ex))))))) := by
  simp only [crossWordR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := h
  exact ⟨e₁, e₂, h₁, h₂, rfl⟩

theorem readLettersOf_crossWordR (s c inv : Bool) :
    ∀ (Y : Word) {e : OExpr (plusRD X R ex).signature _ _}, crossWordR X R ex s c inv Y = some e →
      readLettersOf e = []
  | [], e, h => by
      obtain rfl := (Option.some.inj h).symm
      simp only [readLettersOf_castSource]
      rfl
  | y :: Y, e, h => by
      obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := crossWordR_cons X R ex s c inv y Y h
      simp only [readLettersOf_castSource, readLettersOf_castTarget]
      show [] ++ readLettersOf e₂ ++ (readLettersOf e₁ ++ []) = []
      rw [readLettersOf_crossWordR s c inv Y h₂, readLettersOf_crossOneR X R ex s c inv y h₁]
      rfl

/-- **A crossing of a colour from the right with a word is untwisted exactly when its crossings with the letters
are.** -/
theorem untwisted_crossWordR_iff {H : Type} [Group H] (σ : Fin (plusRD X R ex).letters → H) (s c inv : Bool) :
    ∀ (Y : Word) {e : OExpr (plusRD X R ex).signature _ _}, crossWordR X R ex s c inv Y = some e →
      (Expr.Untwisted σ e ↔ ∀ y ∈ Y, ∀ e₁, crossOneR X R ex s c inv y = some e₁ → Expr.Untwisted σ e₁)
  | [], e, h => by
      obtain rfl := (Option.some.inj h).symm
      rw [untwisted_castSource_iff]
      exact ⟨fun _ y hy => absurd hy List.not_mem_nil, fun _ => trivial⟩
  | y :: Y, e, h => by
      obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := crossWordR_cons X R ex s c inv y Y h
      rw [untwisted_castSource_iff, untwisted_castTarget_iff]
      show (True ∧ Expr.Untwisted σ e₂) ∧ Expr.Untwisted σ (castSource _ (Expr.tensor e₁ (Expr.id _))) ↔ _
      rw [untwisted_castSource_iff, untwisted_crossWordR_iff σ s c inv Y h₂]
      show (True ∧ _) ∧ (Expr.Untwisted σ e₁ ∧ True) ↔ _
      constructor
      · rintro ⟨⟨-, hY⟩, h₁', -⟩ z hz e' he'
        rcases List.mem_cons.mp hz with rfl | hz
        · obtain rfl := Option.some.inj (h₁.symm.trans he')
          exact h₁'
        · exact hY z hz e' he'
      · intro hall
        exact ⟨⟨trivial, fun z hz e' he' => hall z (List.mem_cons_of_mem _ hz) e' he'⟩,
          hall y (List.mem_cons_self ..) e₁ h₁, trivial⟩

/-- **The gate value of the crossing of a colour from the right with an appended word** (Lemma 14.36, crossing
wraps): the colour passes `Q` and then `P`, `(1_P ⊗ E_Q) ; (E_P ⊗ 1_Q)`, at all labels with all lists `1`, when the
crossings with the letters are untwisted. -/
theorem eval_crossWordR_append_of {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H]
    {TL : LiftedLetters RD (plusRD X R ex).letters H} (Cg : GateData TL (plusRD X R ex).signature)
    (s c inv : Bool) :
    ∀ (P Q : Word) {e : OExpr (plusRD X R ex).signature _ _} {eP : OExpr (plusRD X R ex).signature _ _}
      {eQ : OExpr (plusRD X R ex).signature _ _},
      crossWordR X R ex s c inv (P ++ Q) = some e → crossWordR X R ex s c inv P = some eP →
      crossWordR X R ex s c inv Q = some eQ →
      (∀ y ∈ P ++ Q, ∀ e₁, crossOneR X R ex s c inv y = some e₁ → Expr.Untwisted TL.σ e₁) →
      ∀ (ℓ : Expr.Labels RD.Perms Cg.readers e) (h : LabOne e ℓ)
        (hp : wordPerm TL.σ (((P ++ Q) ++ [colourAt X R s c]).map (plusLo X R ex)) =
          wordPerm TL.σ ((colourAt X R s c :: (P ++ Q)).map (plusLo X R ex)))
        (ℓP : Expr.Labels RD.Perms Cg.readers eP) (hP : LabOne eP ℓP)
        (hpP : wordPerm TL.σ ((P ++ [colourAt X R s c]).map (plusLo X R ex)) =
          wordPerm TL.σ ((colourAt X R s c :: P).map (plusLo X R ex)))
        (ℓQ : Expr.Labels RD.Perms Cg.readers eQ) (hQ : LabOne eQ ℓQ)
        (hpQ : wordPerm TL.σ ((Q ++ [colourAt X R s c]).map (plusLo X R ex)) =
          wordPerm TL.σ ((colourAt X R s c :: Q).map (plusLo X R ex))),
      eval Cg e ℓ h hp = (ids Cg (P.map (plusLo X R ex)) ⊠ₗ eval Cg eQ ℓQ hQ hpQ) ≫ₗ
        (eval Cg eP ℓP hP hpP ⊠ₗ ids Cg (Q.map (plusLo X R ex)))
  | [], Q, e, eP, eQ, he, hP', hQ', _, ℓ, h, hp, ℓP, hP, hpP, ℓQ, hQ, hpQ => by
      have he' : crossWordR X R ex s c inv Q = some e := he
      obtain rfl := Option.some.inj (he'.symm.trans hQ')
      obtain rfl := (Option.some.inj hP').symm
      rw [eval_noReads Cg e (readLettersOf_crossWordR X R ex s c inv Q hQ') ℓ ℓQ h hQ hp hpQ,
        show ids Cg (([] : Word).map (plusLo X R ex)) = ids Cg [] from rfl, ids_nil_tensor, eval_castSource,
        eval_id, ids_tensor_ids]
      exact (comp_ids_of Cg rfl).symm
  | y :: P', Q, e, eP, eQ, he, hP', hQ', hU, ℓ, h, hp, ℓP, hP, hpP, ℓQ, hQ, hpQ => by
      obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := crossWordR_cons X R ex s c inv y (P' ++ Q) he
      obtain ⟨e₁', eP', h₁', hP'', rfl⟩ := crossWordR_cons X R ex s c inv y P' hP'
      obtain rfl := Option.some.inj (h₁.symm.trans h₁')
      have hU' : ∀ z ∈ P' ++ Q, ∀ e', crossOneR X R ex s c inv z = some e' → Expr.Untwisted TL.σ e' :=
        fun z hz => hU z (List.mem_cons_of_mem _ hz)
      have hU₁ := hU y (List.mem_cons_self ..) e₁ h₁
      have hU₂ := (untwisted_crossWordR_iff X R ex TL.σ s c inv (P' ++ Q) h₂).mpr hU'
      have hUP := (untwisted_crossWordR_iff X R ex TL.σ s c inv P' hP'').mpr
        fun z hz => hU' z (List.mem_append_left _ hz)
      have r₁ := readLettersOf_crossOneR X R ex s c inv y h₁
      have r₂ := readLettersOf_crossWordR X R ex s c inv (P' ++ Q) h₂
      have rP := readLettersOf_crossWordR X R ex s c inv P' hP''
      obtain ⟨ℓ₁, o₁⟩ := labOne_exists_of_readLetters (G := RD.Perms) (readers := Cg.readers) e₁ r₁
      obtain ⟨ℓ₂, o₂⟩ := labOne_exists_of_readLetters (G := RD.Perms) (readers := Cg.readers) e₂ r₂
      obtain ⟨ℓP', oP'⟩ := labOne_exists_of_readLetters (G := RD.Perms) (readers := Cg.readers) eP' rP
      have p₁ := wordPerm_eq_of_untwisted e₁ hU₁
      have p₂ := wordPerm_eq_of_untwisted e₂ hU₂
      have pP := wordPerm_eq_of_untwisted eP' hUP
      rw [eval_crossStep Cg e₂ e₁ _ _ _ r₁ r₂ ℓ h hp ℓ₁ o₁ p₁ ℓ₂ o₂ p₂,
        eval_crossStep Cg eP' e₁ _ _ _ r₁ rP ℓP hP hpP ℓ₁ o₁ p₁ ℓP' oP' pP,
        eval_crossWordR_append_of Cg s c inv P' Q h₂ hP'' hQ' hU' ℓ₂ o₂ p₂ ℓP' oP' pP ℓQ hQ hpQ]
      exact crossAppend_layers Cg _ _ _ _ _ _ _ _ rfl (by simp) rfl rfl (by simp)

/-- **The crossing of a colour from the right with an appended word** (Lemma 14.36, crossing wraps): it is defined
exactly when the crossings with the two parts are, and its gate value is `(1_P ⊗ E_Q) ; (E_P ⊗ 1_Q)` at all labels
with all lists `1`, when it is untwisted. -/
theorem crossWordR_append (s c inv : Bool) (P Q : Word) {e : OExpr (plusRD X R ex).signature _ _}
    (he : crossWordR X R ex s c inv (P ++ Q) = some e) :
    ∃ eP eQ, crossWordR X R ex s c inv P = some eP ∧ crossWordR X R ex s c inv Q = some eQ ∧
      ∀ {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H]
        {TL : LiftedLetters RD (plusRD X R ex).letters H} (Cg : GateData TL (plusRD X R ex).signature),
        Expr.Untwisted TL.σ e →
        ∀ (ℓ : Expr.Labels RD.Perms Cg.readers e) (h : LabOne e ℓ)
          (hp : wordPerm TL.σ (((P ++ Q) ++ [colourAt X R s c]).map (plusLo X R ex)) =
            wordPerm TL.σ ((colourAt X R s c :: (P ++ Q)).map (plusLo X R ex)))
          (ℓP : Expr.Labels RD.Perms Cg.readers eP) (hP : LabOne eP ℓP)
          (hpP : wordPerm TL.σ ((P ++ [colourAt X R s c]).map (plusLo X R ex)) =
            wordPerm TL.σ ((colourAt X R s c :: P).map (plusLo X R ex)))
          (ℓQ : Expr.Labels RD.Perms Cg.readers eQ) (hQ : LabOne eQ ℓQ)
          (hpQ : wordPerm TL.σ ((Q ++ [colourAt X R s c]).map (plusLo X R ex)) =
            wordPerm TL.σ ((colourAt X R s c :: Q).map (plusLo X R ex))),
        eval Cg e ℓ h hp = (ids Cg (P.map (plusLo X R ex)) ⊠ₗ eval Cg eQ ℓQ hQ hpQ) ≫ₗ
          (eval Cg eP ℓP hP hpP ⊠ₗ ids Cg (Q.map (plusLo X R ex))) := by
  have hex : ∀ (P : Word) {e : OExpr (plusRD X R ex).signature _ _},
      crossWordR X R ex s c inv (P ++ Q) = some e →
      ∃ eP eQ, crossWordR X R ex s c inv P = some eP ∧ crossWordR X R ex s c inv Q = some eQ := by
    intro P
    induction P with
    | nil => exact fun {e} he => ⟨_, e, rfl, he⟩
    | cons y P' ih =>
        intro e he
        obtain ⟨e₁, e₂, h₁, h₂, -⟩ := crossWordR_cons X R ex s c inv y (P' ++ Q) he
        obtain ⟨eP', eQ, hP', hQ'⟩ := ih h₂
        have hs : (crossWordR X R ex s c inv (y :: P')).isSome := by
          show ((crossOneR X R ex s c inv y).bind _).isSome
          rw [h₁, Option.bind_some, Option.isSome_map, hP']
          rfl
        obtain ⟨eP, hP⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨eP, eQ, hP, hQ'⟩
  obtain ⟨eP, eQ, hP', hQ'⟩ := hex P he
  refine ⟨eP, eQ, hP', hQ', fun {L'} {RD} {H} _ {TL} Cg hU => ?_⟩
  exact eval_crossWordR_append_of X R ex Cg s c inv P Q he hP' hQ'
    ((untwisted_crossWordR_iff X R ex TL.σ s c inv (P ++ Q) he).mp hU)

/-- **The gate value of the crossing of a colour from the right with an appended word**, at the given crossings with
the two parts (Lemma 14.36, crossing wraps). -/
theorem eval_crossWordR_append {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H]
    {TL : LiftedLetters RD (plusRD X R ex).letters H} (Cg : GateData TL (plusRD X R ex).signature)
    (s c inv : Bool) (P Q : Word) {e : OExpr (plusRD X R ex).signature _ _}
    {eP : OExpr (plusRD X R ex).signature _ _} {eQ : OExpr (plusRD X R ex).signature _ _}
    (he : crossWordR X R ex s c inv (P ++ Q) = some e) (hP' : crossWordR X R ex s c inv P = some eP)
    (hQ' : crossWordR X R ex s c inv Q = some eQ) (hU : Expr.Untwisted TL.σ e)
    (ℓ : Expr.Labels RD.Perms Cg.readers e) (h : LabOne e ℓ)
    (hp : wordPerm TL.σ (((P ++ Q) ++ [colourAt X R s c]).map (plusLo X R ex)) =
      wordPerm TL.σ ((colourAt X R s c :: (P ++ Q)).map (plusLo X R ex)))
    (ℓP : Expr.Labels RD.Perms Cg.readers eP) (hP : LabOne eP ℓP)
    (hpP : wordPerm TL.σ ((P ++ [colourAt X R s c]).map (plusLo X R ex)) =
      wordPerm TL.σ ((colourAt X R s c :: P).map (plusLo X R ex)))
    (ℓQ : Expr.Labels RD.Perms Cg.readers eQ) (hQ : LabOne eQ ℓQ)
    (hpQ : wordPerm TL.σ ((Q ++ [colourAt X R s c]).map (plusLo X R ex)) =
      wordPerm TL.σ ((colourAt X R s c :: Q).map (plusLo X R ex))) :
    eval Cg e ℓ h hp = (ids Cg (P.map (plusLo X R ex)) ⊠ₗ eval Cg eQ ℓQ hQ hpQ) ≫ₗ
      (eval Cg eP ℓP hP hpP ⊠ₗ ids Cg (Q.map (plusLo X R ex))) :=
  eval_crossWordR_append_of X R ex Cg s c inv P Q he hP' hQ'
    ((untwisted_crossWordR_iff X R ex TL.σ s c inv (P ++ Q) he).mp hU) ℓ h hp ℓP hP hpP ℓQ hQ hpQ

/-! ## The read crossing with its colour reader replaced -/

/-- **The read crossing is the crossing followed by the bounded read of the colour beside the identity.** -/
theorem crossReadR_eq (s : Bool) (Y : Word) {e' : OExpr (plusRD X R ex).signature _ _}
    (h : crossReadR X R ex s Y = some e') :
    ∃ e, crossWordR X R ex s false false Y = some e ∧
      e' = Expr.comp e (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
        (Expr.id (Y.map (plusLo X R ex)))) := by
  simp only [crossReadR, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, rfl⟩

/-- **The read crossing with its colour reader replaced** (Lemma 14.36, crossing wraps): the crossing, which has no
readers, followed by identities. -/
theorem readDropK_crossReadR (P : Fin (plusRD X R ex).letters → Bool) (s : Bool) (Y : Word)
    (hc : P (plusLo X R ex (colourAt X R s false)) = true) {e e' : OExpr (plusRD X R ex).signature _ _}
    (he : crossWordR X R ex s false false Y = some e) (he' : crossReadR X R ex s Y = some e') :
    readDropK P e' = Expr.comp (readDropK P e)
      (Expr.tensor (Expr.comp (Expr.id [plusLo X R ex (colourAt X R s false)])
        (Expr.id [plusLo X R ex (colourAt X R s false)])) (Expr.id (Y.map (plusLo X R ex)))) ∧
    readDropK P e = e := by
  obtain ⟨e₀, he₀, rfl⟩ := crossReadR_eq X R ex s Y he'
  obtain rfl := Option.some.inj (he₀.symm.trans he)
  refine ⟨?_, readDropK_eq_self P e₀ fun a ha => ?_⟩
  · show Expr.comp (readDropK P e₀) (Expr.tensor (Expr.comp (Expr.id _)
      (readOrId (P (plusLo X R ex (colourAt X R s false))) _)) (Expr.id _)) = _
    rw [hc]
    rfl
  · rw [readLettersOf_crossWordR X R ex s false false Y he₀] at ha
    exact absurd ha List.not_mem_nil

/-- **The gate value of the read crossing with its colour reader replaced is the gate value of the crossing**, at
labels with all lists `1` (Lemma 14.36, crossing wraps). -/
theorem eval_readDropK_crossReadR {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H]
    {TL : LiftedLetters RD (plusRD X R ex).letters H} (Cg : GateData TL (plusRD X R ex).signature)
    (P : Fin (plusRD X R ex).letters → Bool) (s : Bool) (Y : Word)
    (hc : P (plusLo X R ex (colourAt X R s false)) = true) {e e' : OExpr (plusRD X R ex).signature _ _}
    (he : crossWordR X R ex s false false Y = some e) (he' : crossReadR X R ex s Y = some e')
    (ℓ' : Expr.Labels RD.Perms Cg.readers (readDropK P e')) (h' : LabOne _ ℓ')
    (ℓ : Expr.Labels RD.Perms Cg.readers e) (h : LabOne e ℓ)
    (hp hp' : wordPerm TL.σ ((Y ++ [colourAt X R s false]).map (plusLo X R ex)) =
      wordPerm TL.σ ((colourAt X R s false :: Y).map (plusLo X R ex))) :
    eval Cg (readDropK P e') ℓ' h' hp' = eval Cg e ℓ h hp := by
  obtain ⟨e₀, he₀, rfl⟩ := crossReadR_eq X R ex s Y he'
  obtain rfl := Option.some.inj (he₀.symm.trans he)
  have hd := (readDropK_crossReadR X R ex P s Y hc he₀ he').2
  have hr := readLettersOf_crossWordR X R ex s false false Y he₀
  revert ℓ' h'
  show ∀ (ℓ' : Expr.Labels RD.Perms Cg.readers
      (Expr.comp (readDropK P e₀) (Expr.tensor (readDropK P (boundedRead _)) (Expr.id (Y.map (plusLo X R ex))))))
    (h' : LabOne _ ℓ'), eval Cg _ ℓ' h' (hp'.trans rfl) = _
  intro ℓ' h'
  rw [eval_comp Cg _ _ _ _ hp' rfl, eval_tensor Cg _ _ _ _ rfl rfl, eval_readDropK_boundedRead Cg P hc,
    eval_id, ids_tensor_ids]
  exact (comp_ids_of Cg rfl).trans (eval_eq_of_eq_noReads Cg hd hr _ ℓ _ h hp' hp)

end Append

end SymPlGH.Paper.Section14Record
