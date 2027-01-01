module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripFlat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandNodes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle
public import SymPlGH.Evaluation.Odd.Record.TransportTensor
public import SymPlGH.Evaluation.Odd.Record.TransportRow

/-!
# Word subdivisions read at their far and dual words

Lemma 14.37 (a word subdivision, a node of the third kind, has the child `t : Q → Y`, a bent disk
whose old legs are read at their positions).

The gate of a letter creates the far letter and the dual letter by a coevaluation, so a word subdivision keeps the
selected parts only when its far and dual words are read at their positions. The entry of a subdivision is therefore
the gate of its word followed by the readers of the far word and of the dual word, the inner port unread (`readFold`):
its reader slots are twice the length of the word (`length_readSlots_readFold`).

The output selected word of a read subdivision read from an input selected word has on its far part the reader slots
moved by the top label of the child (`outSel_readComp`); the selected inner port is carried across the letters
(`innerPortSel`, `outSel_readFold`). Two maps with the same selected values at an output selected word have the same
probe rows there (`MultLines.prow_absorb`). The probe rows of a read subdivision are those of the nested subdivision at
every right lift (`LiftedLetters.mrow_readStrip_eq_nest_of_sel`), over the datum at the trivial lifts
(`prow_readStrip_eq_nest_of_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (castTarget castSource readsOn readsPos readsSlots length_readsSlots readsOn_topLabel
  forced_topLabel)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open RecordDatum

section Fold

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The read gate of a word subdivision** (Lemma 14.37): the gate of the word, then the readers of
the far word and of the
dual word, the inner port unread. -/
def readFold (W Q : List (Fin R.letters)) :
    Expr R.signature Q (W.map far ++ (innerPort nextPort W Q ++ (W.map dualL).reverse)) :=
  Expr.comp (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q))
    (Expr.tensor (readsOn (W.map far))
      (Expr.tensor (Expr.id (innerPort nextPort W Q)) (readsOn (W.map dualL).reverse)))

/-- The gates without readers give a gate fold without readers. -/
theorem readSlots_gateFold (hgR : ∀ a Q, readSlots (gate a Q) = []) :
    ∀ W Q : List (Fin R.letters), readSlots (gateFold far dualL nextPort gate W Q) = []
  | [], _ => rfl
  | a :: W, Q => by
      have ih := readSlots_gateFold hgR W (nextPort a Q)
      simp only [gateFold, readSlots, hgR a Q, List.map_nil, List.nil_append, List.append_nil]
      simp only [List.map_eq_nil_iff]
      exact ih

/-- **The reader slots of a read gate are twice the length of the word** (the far slots, then the dual slots). -/
theorem length_readSlots_readFold (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R.letters)) :
    (readSlots (readFold far dualL nextPort gate W Q)).length = 2 * W.length := by
  simp only [readFold, readSlots, readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR, readSlots_readsOn,
    List.map_nil, List.nil_append, List.length_map, List.length_append, SymPlGH.Record.Direct.length_readsSlots,
    List.length_reverse]
  omega

end Fold

section Opened

variable (laws)

/-- Two reader layers at agreeing positions compose to one. -/
theorem ocomp_oreadsAt_agree (u : List (Fin R.letters)) {p q : ℕ → ℕ} (h : R.Agree u p q) :
    ocomp laws (oreadsAt laws u p) (oreadsAt laws u q) = oreadsAt laws u p := by
  classical
  refine eq_of_atUnit laws (obimod_ocomp (obimod_oreadsAt laws u p) (obimod_oreadsAt laws u q)).1
    (obimod_oreadsAt laws u p).1 ?_
  rw [ocomp, atUnit_compNode, atUnit_oreadsAt, atUnit_oreadsAt, selAt_mul]
  simp [h]

end Opened

section Sel

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- Moving a selected word keeps its length. -/
theorem length_move_sel (t : R.Perms) (x : SelWord R) : (SelWord.move t x).length = x.length := by
  have h := congrArg List.length (SelWord.letters_move t x)
  simpa [SelWord.letters] using h

/-- The output of a reader layer on the empty word has the letters of the layer. -/
theorem letters_outSel_readsOn_nil : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    (outSel couponOut (readsOn ls) ℓ []).letters = ls
  | [], _ => rfl
  | a :: ls, ℓ => by
      change SelWord.letters (([⟨a, ℓ.2.1.2⟩] : SelWord R) ++
        outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [a].length)) = a :: ls
      rw [List.drop_nil, SelWord.letters_append, letters_outSel_readsOn_nil ls ℓ.2.2]
      rfl

/-- **A reader layer whose slots are those of a selected word with its letters outputs that word.** -/
theorem outSel_readsOn_of_agrees {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    ∀ (ls : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
      (sw : SelWord R), sw.letters = ls → Agrees code hr (readsOn ls) ℓ (readsSlots ls) (selTurns hr sw) →
      outSel couponOut (readsOn ls) ℓ [] = sw
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, hl, _ => by simp [SelWord.letters] at hl
  | _ :: _, _, [], hl, _ => by simp [SelWord.letters] at hl
  | a :: ls, ℓ, ⟨b, i⟩ :: sw, hl, hy => by
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at hl
      obtain ⟨hab, hls⟩ := hl
      subst hab
      obtain ⟨h1, h2⟩ := agrees_arms code hr (pf := [1]) (pg := readsSlots ls)
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Nat.lt_succ_self 1) hy
      have hslot : ℓ.2.1.2 = i := by
        unfold Agrees at h1
        simp [selTurns, Expr.encode, Expr.readerLetter, Fin.ext_iff] at h1
        exact Fin.ext h1
      have hrest := outSel_readsOn_of_agrees code hr ls ℓ.2.2 sw hls h2
      change (([⟨b, ℓ.2.1.2⟩] : SelWord R) ++
        outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [b].length)) = _
      rw [List.drop_nil, hrest, hslot]
      rfl

/-- **The slots of the reader layers of a read composite** (Lemma 14.34): a node without readers followed by readers on
the outer words of its output; the labels at its reader slots are those of the two reader layers in turn. -/
theorem agrees_readComp_readers {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    {Q u₁ u₂ u₃ : List (Fin R.letters)} (G : Expr R.signature Q (u₁ ++ (u₂ ++ u₃))) (hG : readSlots G = [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃))))) (T : List (Fin d))
    (hy : Agrees code hr (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))) ℓ
      (readSlots (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))) T) :
    Agrees code hr (readsOn u₁) ℓ.2.2.2.1 (readsSlots u₁) (T.take u₁.length) ∧
      Agrees code hr (readsOn u₃) ℓ.2.2.2.2.2.2 (readsSlots u₃) (T.drop u₁.length) := by
  have e1 : readSlots (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))) =
      ([] : List ℕ).map (· + 1) ++ (readSlots (Expr.tensor (readsOn (S := R.signature) u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))).map (· + (1 + Expr.arity G)) := by
    change (readSlots G).map (· + 1) ++ _ = _
    rw [hG]
  rw [e1] at hy
  obtain ⟨-, hRd⟩ := agrees_arms code hr (pf := []) (fun p hp => by simp at hp) hy
  have e2 : readSlots (Expr.tensor (readsOn (S := R.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) =
      (readsSlots u₁).map (· + 1) ++ (readSlots (Expr.tensor (Expr.id (S := R.signature) u₂) (readsOn u₃))).map
        (· + (1 + Expr.arity (readsOn (S := R.signature) u₁))) := by
    change (readSlots (readsOn (S := R.signature) u₁)).map (· + 1) ++ _ = _
    rw [readSlots_readsOn]
  rw [e2] at hRd
  obtain ⟨h₁, hR⟩ := agrees_arms code hr (pf := readsSlots u₁) (fun p hp => by
    rw [← readSlots_readsOn (S := R.signature)] at hp; exact readSlots_lt _ p hp) hRd
  have e3 : readSlots (Expr.tensor (Expr.id (S := R.signature) u₂) (readsOn u₃)) =
      ([] : List ℕ).map (· + 1) ++ (readsSlots u₃).map (· + (1 + Expr.arity (Expr.id (S := R.signature) u₂))) := by
    change ([] : List ℕ).map (· + 1) ++ (readSlots (readsOn (S := R.signature) u₃)).map _ = _
    rw [readSlots_readsOn]
  rw [e3] at hR
  obtain ⟨-, h₃⟩ := agrees_arms code hr (pf := []) (fun p hp => by simp at hp) hR
  simp only [List.length_nil, List.drop_zero, length_readsSlots] at h₁ h₃
  exact ⟨h₁, h₃⟩

/-- **The output selected word of a read composite** (Lemmas 14.34 and 14.37): a node followed by reader layers on
the outer words of its output and then by the identities of those words around a child outputs the slots of the first
reader layer moved by the top label of the child, the child's output on the inner part of the node's output, and the
slots of the second reader layer. -/
theorem outSel_readComp (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {Q u₁ u₂ u₃ Y : List (Fin R.letters)} (G : Expr R.signature Q (u₁ ++ (u₂ ++ u₃))) (C : Expr R.signature u₂ Y)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))
    (hc : R.ConsistentNode laws (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ)
    (su : SelWord R) (hsu : su.letters = Q) :
    outSel couponOut (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
        (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ su =
      SelWord.move (R.topLabel (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2) (outSel couponOut (readsOn u₁) ℓ.2.1.2.2.2.1 []) ++
        (outSel couponOut C ℓ.2.2.2.2.2.1 (((outSel couponOut G ℓ.2.1.2.1 su).drop u₁.length).take u₂.length) ++
          outSel couponOut (readsOn u₃) ℓ.2.1.2.2.2.2.2.2 []) := by
  have hx := letters_outSel couponLetters G ℓ.2.1.2.1 su hsu
  have t₃ : R.topLabel (readsOn (S := R.signature) u₃) ℓ.2.1.2.2.2.2.2.2 = 1 :=
    readsOn_topLabel u₃ _ hc.1.2.1.2.1.2.1
  have t₄ : R.topLabel (Expr.id (S := R.signature) u₃) ℓ.2.2.2.2.2.2 = 1 :=
    forced_topLabel (Expr.id u₃) trivial _ hc.2.1.2.1.2.1
  have e₀ : outSel couponOut (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂)
        (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ su =
      SelWord.move (R.topLabel (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2)
          ((outSel couponOut (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ.2.1.2.2
            (outSel couponOut G ℓ.2.1.2.1 su)).take u₁.length) ++
        (outSel couponOut C ℓ.2.2.2.2.2.1 (SelWord.move (R.topLabel (Expr.id (S := R.signature) u₃) ℓ.2.2.2.2.2.2)
            (((outSel couponOut (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ.2.1.2.2
              (outSel couponOut G ℓ.2.1.2.1 su)).drop u₁.length).take u₂.length)) ++
          ((outSel couponOut (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ.2.1.2.2
              (outSel couponOut G ℓ.2.1.2.1 su)).drop u₁.length).drop u₂.length) := rfl
  have e₁ : ∀ x : SelWord R, outSel couponOut (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))
      ℓ.2.1.2.2 x = outSel couponOut (readsOn u₁) ℓ.2.1.2.2.2.1 (SelWord.move (R.topLabel (Expr.tensor
        (Expr.id (S := R.signature) u₂) (readsOn u₃)) ℓ.2.1.2.2.2.2) (x.take u₁.length)) ++
        (SelWord.move (R.topLabel (readsOn (S := R.signature) u₃) ℓ.2.1.2.2.2.2.2.2) ((x.drop u₁.length).take u₂.length) ++
          outSel couponOut (readsOn u₃) ℓ.2.1.2.2.2.2.2.2 ((x.drop u₁.length).drop u₂.length)) := fun _ => rfl
  rw [e₀, e₁, t₃, t₄]
  simp only [SelWord.move_one]
  generalize outSel couponOut G ℓ.2.1.2.1 su = x at hx ⊢
  have hlx : x.length = u₁.length + (u₂.length + u₃.length) := by
    have := congrArg List.length hx
    simpa [SelWord.letters] using this
  have hR₁ : outSel couponOut (readsOn u₁) ℓ.2.1.2.2.2.1 (SelWord.move (R.topLabel (Expr.tensor
      (Expr.id (S := R.signature) u₂) (readsOn u₃)) ℓ.2.1.2.2.2.2) (x.take u₁.length)) =
      outSel couponOut (readsOn u₁) ℓ.2.1.2.2.2.1 [] := by
    rw [outSel_readsOn_append, List.drop_eq_nil_of_le (by rw [length_move_sel]; exact List.length_take_le _ _),
      List.append_nil]
  have hR₃ : outSel couponOut (readsOn u₃) ℓ.2.1.2.2.2.2.2.2 ((x.drop u₁.length).drop u₂.length) =
      outSel couponOut (readsOn u₃) ℓ.2.1.2.2.2.2.2.2 [] := by
    rw [outSel_readsOn_append, List.drop_eq_nil_of_le (by simp only [List.length_drop]; omega), List.append_nil]
  rw [hR₁, hR₃]
  have hl₁ := length_outSel_readsOn_nil couponOut u₁ ℓ.2.1.2.2.2.1
  have hlm : ((x.drop u₁.length).take u₂.length).length = u₂.length := by
    simp only [List.length_take, List.length_drop]
    omega
  rw [List.take_left' hl₁, List.drop_left' hl₁, List.take_left' hlm, List.drop_left' hlm]

end Sel

section PortSel

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (nextPortSel : Fin R.letters → SelWord R → SelWord R)

/-- The middle part of a word with one letter in front. -/
theorem mid_of_append {α : Type} (F I D : List α) (n m : ℕ) (hF : F.length = 1) (hI : n + m ≤ I.length) :
    ((F ++ (I ++ D)).drop (n + 1)).take m = (I.drop n).take m := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hF, Nat.add_sub_cancel,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- The labels of a cast expression, with its output selected words and its consistency. -/
theorem outSel_castTarget_eq {u v v' : List (Fin R.letters)} (h : v = v') (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (castTarget h e)) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount e,
      (∀ su, outSel couponOut (castTarget h e) ℓ su = outSel couponOut e ℓ' su) ∧
        (R.ConsistentNode laws (castTarget h e) ℓ → R.ConsistentNode laws e ℓ') := by
  subst h
  exact ⟨ℓ, fun _ => rfl, id⟩

/-- **The output selected word of two reader layers around an identity**: the slots of the first layer, the middle
part of the input, the slots of the second layer. -/
theorem outSel_readLayers {u₁ u₂ u₃ : List (Fin R.letters)}
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (readsOn (S := R.signature) u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃))))
    (hc : R.ConsistentNode laws (Expr.tensor (readsOn (S := R.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ)
    (x : SelWord R) (hx : x.letters = u₁ ++ (u₂ ++ u₃)) :
    outSel couponOut (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ x =
      outSel couponOut (readsOn u₁) ℓ.2.1 [] ++
        ((x.drop u₁.length).take u₂.length ++ outSel couponOut (readsOn u₃) ℓ.2.2.2.2 []) := by
  have t₃ : R.topLabel (readsOn (S := R.signature) u₃) ℓ.2.2.2.2 = 1 := readsOn_topLabel u₃ _ hc.2.1.2.1
  have e₁ : outSel couponOut (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ x =
      outSel couponOut (readsOn u₁) ℓ.2.1 (SelWord.move (R.topLabel (Expr.tensor (Expr.id (S := R.signature) u₂)
        (readsOn u₃)) ℓ.2.2) (x.take u₁.length)) ++
        (SelWord.move (R.topLabel (readsOn (S := R.signature) u₃) ℓ.2.2.2.2) ((x.drop u₁.length).take u₂.length) ++
          outSel couponOut (readsOn u₃) ℓ.2.2.2.2 ((x.drop u₁.length).drop u₂.length)) := rfl
  have hlx : x.length = u₁.length + (u₂.length + u₃.length) := by
    have := congrArg List.length hx
    simpa [SelWord.letters] using this
  have d₁ : (SelWord.move (R.topLabel (Expr.tensor (Expr.id (S := R.signature) u₂) (readsOn u₃)) ℓ.2.2)
      (x.take u₁.length)).drop u₁.length = [] :=
    List.drop_eq_nil_of_le (by rw [length_move_sel]; exact List.length_take_le _ _)
  have d₃ : ((x.drop u₁.length).drop u₂.length).drop u₃.length = [] :=
    List.drop_eq_nil_of_le (by simp only [List.length_drop]; omega)
  rw [e₁, t₃, SelWord.move_one,
    outSel_readsOn_append couponOut u₁ ℓ.2.1 (SelWord.move _ (x.take u₁.length)), d₁, List.append_nil,
    outSel_readsOn_append couponOut u₃ ℓ.2.2.2.2 ((x.drop u₁.length).drop u₂.length), d₃, List.append_nil]

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

end PortSel

section Absorb

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **Two maps with the same selected values at an output selected word have the same probe rows there.** -/
theorem MultLines.prow_absorb {u v : List (Fin R.letters)} (e e' : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (ℓ' : Expr.Labels R.Perms R.readerCount e') (sv : SelWord R)
    (hsel : ∀ y, R.selAt laws v (R.posOf sv) *ᵥ (R.unitOf laws e ℓ *ᵥ y) =
      R.selAt laws v (R.posOf sv) *ᵥ (R.unitOf laws e' ℓ' *ᵥ y))
    (h : R.Perms) (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c = ML.prow e' ℓ' h sv ev c := by
  funext p o q
  unfold MultLines.prow
  split_ifs with hu hq hb
  · subst hu
    unfold MultLines.trow MultLines.basisRow MultLines.basisCoef
    simp only
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsel]
  · rfl
  · rfl
  · rfl

end Absorb

end SymPlGH.Evaluation.Odd.Record
