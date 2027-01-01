module

public import SymPlGH.Decision.Even.Exist.NativeE
public import SymPlGH.Decision.Even.Exist.CouponNF

@[expose] public section

attribute [local simp] Function.swap

/-!
# The recipes over the old coupons are native

Section 42 (every transition is native) with Section 14 (every old label is an actual state on its word; the
completed coupons; the recipes of the
owners). An old coupon of the replay table read from a word `U` to a word `V` is the actual state
of its label when `U` is empty and `V` is the word of the label, and zero otherwise (`nativeE_oldCoupon`). A recipe
over old coupons, identities, cups and caps, composed and tensored along equal words, is therefore a native map from
its input word to its output word (`nativeE_eval`). In particular the map `J` of an owner `J (ω_B ⊗ ω_A)` in normal
form is native, and so is its image in the certificate with the scales of the vacua (`nativeE_nfJ`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
open scoped Matrix BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}

/-- The old labels of the replay table read the old coupon table. -/
theorem replay_old_coupon {l : ℕ} (hl : l ∈ (I.replayTable FD typing).oldLabels) :
    (I.replayTable FD typing).alphabet.coupon l = (I.replayTable FD typing).old.coupon l := by
  have hS : l ≠ (I.replayTable FD typing).strip false := fun h =>
    ((I.replayTable FD typing).stripDistinct.2 false).2.2.2 (h ▸ hl)
  have hS' : l ≠ (I.replayTable FD typing).strip true := fun h =>
    ((I.replayTable FD typing).stripDistinct.2 true).2.2.2 (h ▸ hl)
  have hc : l ≠ (I.replayTable FD typing).L.copy := fun h => (I.replayTable FD typing).physicalLabels.1 (h ▸ hl)
  have hP : l ≠ (I.replayTable FD typing).L.cornerP := fun h => (I.replayTable FD typing).physicalLabels.2.1 (h ▸ hl)
  have hQ : l ≠ (I.replayTable FD typing).L.cornerQ := fun h => (I.replayTable FD typing).physicalLabels.2.2 (h ▸ hl)
  rw [ReplayTable.alphabet_coupon_physical _ hS hS']
  funext U V o i
  simp only [physicalAlphabet, hc, hP, hQ, ↓reduceIte]

/-- **An old coupon is native** (Theorem 14.1 and Lemma 14.20): from the empty word to the word of
its label it is the actual
state of the label, and otherwise it vanishes. -/
theorem nativeE_oldCoupon {l : ℕ} (hl : l ∈ (I.replayTable FD typing).oldLabels) (U V : Word) :
    NativeE E U V (fun o i => E.K.complexEmbedding ((I.replayTable FD typing).alphabet.coupon l U V o i)) := by
  rw [replay_old_coupon hl]
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  change NativeE E U V (fun o i => E.K.complexEmbedding (I.tableCoupon (TableLabel.number x) U V o i))
  simp only [I.tableCoupon_number, I.tableEntry_old x hx]
  by_cases h : U = [] ∧ V = oldWord (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR)
      I.catalogue.prod I.catalogue.word x
  · obtain ⟨rfl, rfl⟩ := h
    refine (NativeE.state (I.catalogue.actual x hx)).congr fun o i _ vi => ?_
    rw [valid_nil_eq vi, ite_eq_left ⟨rfl, rfl, rfl⟩]
  · refine (NativeE.zero U V).congr fun o i _ _ => ?_
    rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), map_zero]

/-- The words of a recipe within a program of old words are old. -/
theorem Expr.words_old (ws : WordProgram) (hws : ∀ w < ws.length, ∀ a ∈ ws.word w, a.1 ∈ E.oldLetters) :
    ∀ J : Expr, J.Within ws.length → (∀ a ∈ J.src ws, a.1 ∈ E.oldLetters) ∧ (∀ a ∈ J.tgt ws, a.1 ∈ E.oldLetters)
  | .coupon _ s t, hw => ⟨hws s hw.1, hws t hw.2⟩
  | .identity w, hw => ⟨hws w hw, hws w hw⟩
  | .cup w, hw => by
    refine ⟨fun a ha => absurd ha List.not_mem_nil, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hws w hw a ha
    · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hws w hw b hb
  | .cap w, hw => by
    refine ⟨fun a ha => ?_, fun a ha => absurd ha List.not_mem_nil⟩
    rcases List.mem_append.1 ha with ha | ha
    · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hws w hw b hb
    · exact hws w hw a ha
  | .comp f g, hw => ⟨(Expr.words_old ws hws f hw.1).1, (Expr.words_old ws hws g hw.2).2⟩
  | .tensor f g, hw => by
    have hf := Expr.words_old ws hws f hw.1
    have hg := Expr.words_old ws hws g hw.2
    exact ⟨fun a ha => (List.mem_append.1 ha).elim (hf.1 a) (hg.1 a),
      fun a ha => (List.mem_append.1 ha).elim (hf.2 a) (hg.2 a)⟩

/-- The dual word has the length of the word. -/
theorem length_dualWord'' (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

/-- **A recipe over old coupons is native** (Section 14): coupons, identities, cups and caps, composed along
equal words and tensored, read in the replay alphabet. -/
theorem nativeE_eval (Mi : MirrorData D.residuePalette) (ws : WordProgram)
    (hws : ∀ w < ws.length, ∀ a ∈ ws.word w, a.1 ∈ E.oldLetters) :
    ∀ J : Expr, J.Within ws.length → (∀ l ∈ J.labels, l ∈ (I.replayTable FD typing).oldLabels) → J.Typed ws →
      NativeE E (J.src ws) (J.tgt ws)
        (fun o i => E.K.complexEmbedding (J.eval (I.replayTable FD typing).alphabet ws o i))
  | .coupon l s t, _, hl, _ => nativeE_oldCoupon (hl l (by simp [Expr.labels])) _ _
  | .identity w, _, _, _ => by
    refine (NativeE.id (ws.word w)).congr fun o i _ _ => ?_
    simp only [Expr.eval]
    split_ifs <;> simp
  | .cup w, _, _, _ => by
    have h := NativeE.cup (E := E) (WordNode.dualWord (ws.word w))
    rw [dualWord_dualWord] at h
    show NativeE E [] (ws.word w ++ WordNode.dualWord (ws.word w)) _
    refine h.congr fun o i _ vi => ?_
    simp only [Expr.eval, valid_nil_eq vi, true_and, length_dualWord'']
    split_ifs <;> simp
  | .cap w, _, _, _ => by
    have h := (NativeE.cup (E := E) (ws.word w)).adj Mi
    show NativeE E (WordNode.dualWord (ws.word w) ++ ws.word w) [] _
    refine h.congr fun o i vo _ => ?_
    simp only [Expr.eval, valid_nil_eq vo, true_and]
    split_ifs <;> simp
  | .comp f g, hw, hl, ht => by
    obtain ⟨htf, htg, hfg⟩ := ht
    have hf := nativeE_eval Mi ws hws f hw.1 (fun l h => hl l (List.mem_append_left _ h)) htf
    have hg := nativeE_eval Mi ws hws g hw.2 (fun l h => hl l (List.mem_append_right _ h)) htg
    rw [← hfg] at hg
    have hold := (Expr.words_old ws hws f hw.1).2
    show NativeE E (f.src ws) (g.tgt ws) _
    refine (hf.comp hg).congr fun o i _ _ => ?_
    simp only [Expr.eval]
    rw [ite_eq_left hfg, map_sumOver, sumOver_dim_congr (f.tgt ws)
      (fun a ha => (replay_dim (I := I) (FD := FD) (typing := typing) a.1 (hold a ha)).symm)]
    simp only [map_mul]
  | .tensor f g, hw, hl, ht => by
    have hf := nativeE_eval Mi ws hws f hw.1 (fun l h => hl l (List.mem_append_left _ h)) ht.1
    have hg := nativeE_eval Mi ws hws g hw.2 (fun l h => hl l (List.mem_append_right _ h)) ht.2
    show NativeE E (f.src ws ++ g.src ws) (f.tgt ws ++ g.tgt ws) _
    refine (hf.tensor Mi hg).congr fun o i _ _ => ?_
    simp only [Expr.eval, map_mul]

variable (I FD typing) in
/-- **The map of an owner in normal form is native**, with its scales in the certificate (Lemmas 14.20 and 14.23). -/
theorem nativeE_nfJ (Mi : MirrorData D.residuePalette) (ws : WordProgram)
    (hws : ∀ w < ws.length, ∀ a ∈ ws.word w, a.1 ∈ E.oldLetters) {r : Expr} (hw : r.Within ws.length)
    (hl : ∀ l ∈ r.labels, l ∈ (I.replayTable FD typing).oldLabels) (ht : r.Typed ws)
    (hnf : (I.replayTable FD typing).OwnerNormalForm ws r) (κ : ℂ) :
    NativeE E ((nfParts r).2.2.src ws) ((nfParts r).2.2.tgt ws) (fun o i => nfJ I FD typing ws r κ o i) := by
  obtain ⟨vb, va, J, rfl, -, -, -⟩ := hnf
  have hJ := nativeE_eval (I := I) (FD := FD) (typing := typing) Mi ws hws J hw.2
    (fun l h => hl l (List.mem_append_right _ h)) ht.2.1
  refine (hJ.smul (κ * factorScale (E := E) St Cat ws true vb * factorScale (E := E) St Cat ws false va)).congr
    fun o i _ _ => ?_
  rfl

end SymPlGH.Decision.Even.Exist
