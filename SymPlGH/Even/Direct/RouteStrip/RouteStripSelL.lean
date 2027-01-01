module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The selections at the ends of a strip node at the lifts

See Lemma 14.37, at the lifts of the letters (Lemmas 13.19, 13.25 and 14.37).

A strip coupon expands to the read gate of its word `W` (`readFold`): the gates of the letters, then the readers of the
far word and of the reversed dual word. At a labelling whose selected labels at the word coordinates are the turns of
the oracle, the reader layers output the untyped selected words of the two runs of the oracle value
(`outSelL_readsOn_of_agreesL`, `agrees_readComp_readersL`). At a strip node `f ∘ (i₁ ⊗ (C ⊗ i₂))` on its far and dual
words (`StripWords`), the output selected word at the lifts read from any input selected word therefore carries at its
first `|W|` letters the far run moved by the top label of the child at the left lift of the output word, and at its last
`|W|` letters the second run. When a label moves the far selections of a node at a lift by multiplying its member by
the label carried to the start lift of the node (as a typed reference moves, `den_moveTyped`) and the oracle value is a
node of the decorated program followed by its genuine dual, the two ends are the far selections of the node under the
moved member and the dual selections of the dual (`stripSel_of_oracleL`): the hypothesis `hsel` of
`ProbeHypsL.toDeco`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget readsOn readsSlots length_readsSlots
  WordProgram Word DecoProgram DecoLetter)

/-! ## The reader layers at the lifts -/

section Readers

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)

/-- **The slots of the reader layers of a read composite at the lifts** (Lemma 14.34): a node
without readers followed by
readers on the outer words of its output; the labels at its reader slots are those of the two reader layers in turn. -/
theorem agrees_readComp_readersL {Q u₁ u₂ u₃ : List (Fin n)} (G : Expr S Q (u₁ ++ (u₂ ++ u₃)))
    (hG : readSlots G = [])
    (ℓ : Expr.Labels R.Perms readers (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃))))) (τ : List (Fin d))
    (hy : Agrees code hrL (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))) ℓ
      (readSlots (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))) τ) :
    Agrees code hrL (readsOn u₁) ℓ.2.2.2.1 (readsSlots u₁) (τ.take u₁.length) ∧
      Agrees code hrL (readsOn u₃) ℓ.2.2.2.2.2.2 (readsSlots u₃) (τ.drop u₁.length) := by
  have e1 : readSlots (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))) =
      ([] : List ℕ).map (· + 1) ++ (readSlots (Expr.tensor (readsOn (S := S) u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))).map (· + (1 + Expr.arity G)) := by
    change (readSlots G).map (· + 1) ++ _ = _
    rw [hG]
  rw [e1] at hy
  obtain ⟨-, hRd⟩ := agrees_arms code hrL (pf := []) (fun p hp => by simp at hp) hy
  have e2 : readSlots (Expr.tensor (readsOn (S := S) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) =
      (readsSlots u₁).map (· + 1) ++ (readSlots (Expr.tensor (Expr.id (S := S) u₂) (readsOn u₃))).map
        (· + (1 + Expr.arity (readsOn (S := S) u₁))) := by
    change (readSlots (readsOn (S := S) u₁)).map (· + 1) ++ _ = _
    rw [readSlots_readsOn]
  rw [e2] at hRd
  obtain ⟨h₁, hR⟩ := agrees_arms code hrL (pf := readsSlots u₁) (fun p hp => by
    rw [← readSlots_readsOn (S := S)] at hp; exact readSlots_lt _ p hp) hRd
  have e3 : readSlots (Expr.tensor (Expr.id (S := S) u₂) (readsOn u₃)) =
      ([] : List ℕ).map (· + 1) ++ (readsSlots u₃).map (· + (1 + Expr.arity (Expr.id (S := S) u₂))) := by
    change ([] : List ℕ).map (· + 1) ++ (readSlots (readsOn (S := S) u₃)).map _ = _
    rw [readSlots_readsOn]
  rw [e3] at hR
  obtain ⟨-, h₃⟩ := agrees_arms code hrL (pf := []) (fun p hp => by simp at hp) hR
  simp only [List.length_nil, List.drop_zero, length_readsSlots] at h₁ h₃
  exact ⟨h₁, h₃⟩

variable {H : Type} [Group H] {RT : RecordDatum L} (T : LiftedLetters RT n H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (sF : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin n, Fin (readers b)))
  (couponOutL : H → Fin S.coupons → RT.Perms → TSel readers → TSel readers)

/-- **A reader layer at the lifts whose slots are those of a selected word of the typed datum outputs its untyped
selected word** (every letter read through `sF`, keeping its slot), when that word has the letters of the layer. -/
theorem outSelL_readsOn_of_agreesL (hsF : ∀ x, (sF x).2.val = x.2.val) (code : RT.Perms ↪ Fin d)
    (hr : ∀ a, RT.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (ρ : H) :
    ∀ (ls : List (Fin n)) (ℓ : Expr.Labels RT.Perms readers (readsOn (S := S) ls)) (sw : SelWord RT)
      (tw : TSel readers), TSel.letters (sw.map sF) = ls → tw.letters = ls →
      Agrees code hrL (readsOn ls) ℓ (readsSlots ls) (selTurns hr sw) →
      T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tw = sw.map sF
  | [], _, [], tw, _, htw, _ => List.map_eq_nil_iff.mp htw
  | [], _, _ :: _, _, hl, _, _ => by simp [TSel.letters] at hl
  | _ :: _, _, [], _, hl, _, _ => by simp [TSel.letters] at hl
  | a :: ls, ℓ, x :: sw, tw, hl, htw, hy => by
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at hl
      obtain ⟨hab, hls⟩ := hl
      obtain ⟨h1, h2⟩ := agrees_arms code hrL (pf := [1]) (pg := readsSlots ls)
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Nat.lt_succ_self 1) hy
      have hslot : ℓ.2.1.2.val = x.2.val := by
        unfold Agrees at h1
        simp [selTurns, Expr.encode, Expr.readerLetter, Fin.ext_iff] at h1
        exact h1
      have htw' : TSel.letters (tw.drop 1) = ls := by
        rw [TSel.letters_drop, htw]
        rfl
      have hrest := outSelL_readsOn_of_agreesL hsF code hr hrL ρ ls ℓ.2.2 sw (tw.drop 1) hls htw'
        (by simpa [selTurns] using h2)
      change (([⟨a, ℓ.2.1.2⟩] : TSel readers) ++
        T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ.2.2 (tw.drop [a].length)) = _
      rw [show [a].length = 1 from rfl, hrest, List.map_cons]
      refine congrArg (· :: sw.map sF) ?_
      subst hab
      exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (hslot.trans (hsF x).symm))

/-- **The output selected word of a read composite at the lifts** (Lemma 14.37): a node without readers followed
by reader layers on the outer words of its output, at a labelling whose reader slots carry the slots of two selected
words of the typed datum with the letters of the outer words, outputs the first word, a selected word of the length of
the inner part, and the second word, every letter read through `sF`. -/
theorem outSelL_readComp_endsL (hsF : ∀ x, (sF x).2.val = x.2.val) (code : RT.Perms ↪ Fin d)
    (hr : ∀ a, RT.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (ρ : H)
    {Q u₁ u₂ u₃ : List (Fin n)} (G : Expr S Q (u₁ ++ (u₂ ++ u₃))) (hG : readSlots G = [])
    (ℓ : Expr.Labels RT.Perms readers (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃))))) (sw₁ sw₃ : SelWord RT)
    (h₁ : TSel.letters (sw₁.map sF) = u₁) (h₃ : TSel.letters (sw₃.map sF) = u₃)
    (hy : Agrees code hrL (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))) ℓ
      (readSlots (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))))
      (selTurns hr (sw₁ ++ sw₃)))
    (tw : TSel readers) (htw : tw.letters = Q) :
    ∃ m : TSel readers, m.length = u₂.length ∧
      T.outSelL readers hreaders couponOutL ρ
          (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃)))) ℓ tw =
        sw₁.map sF ++ (m ++ sw₃.map sF) := by
  obtain ⟨hR₁, hR₃⟩ := agrees_readComp_readersL code hrL G hG ℓ _ hy
  have hl₁ : sw₁.length = u₁.length := by
    have := congrArg List.length h₁
    simpa [TSel.letters] using this
  rw [selTurns_append, List.take_left' (by simp [hl₁])] at hR₁
  rw [selTurns_append, List.drop_left' (by simp [hl₁])] at hR₃
  have hZ0 : TSel.letters (T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw) = u₁ ++ (u₂ ++ u₃) :=
    T.letters_outSelL couponLetters ρ G ℓ.2.1 tw htw
  have hinF : TSel.letters (T.moveSel readers hreaders (Expr.top (Expr.tensor (Expr.id (S := S) u₂) (readsOn u₃))
      ℓ.2.2.2.2) (leftLift T.σ u₁ (leftLift T.σ (u₂ ++ u₃) ρ))
      ((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).take u₁.length)) = u₁ := by
    rw [T.letters_moveSel, TSel.letters_take, hZ0, List.take_left' rfl]
  have hinD : TSel.letters (((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).drop u₁.length).drop
      u₂.length) = u₃ := by
    rw [TSel.letters_drop, TSel.letters_drop, hZ0, List.drop_left' rfl, List.drop_left' rfl]
  refine ⟨T.moveSel readers hreaders (Expr.top (readsOn (S := S) u₃) ℓ.2.2.2.2.2.2)
    (leftLift T.σ u₂ (leftLift T.σ u₃ ρ))
    (((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).drop u₁.length).take u₂.length), ?_, ?_⟩
  · have hm := congrArg List.length (T.letters_moveSel readers hreaders (Expr.top (readsOn (S := S) u₃)
      ℓ.2.2.2.2.2.2) (leftLift T.σ u₂ (leftLift T.σ u₃ ρ))
      (((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).drop u₁.length).take u₂.length))
    have hz := congrArg List.length hZ0
    simp only [TSel.letters, List.length_map, List.length_append, List.length_take, List.length_drop] at hm hz ⊢
    omega
  · change T.outSelL readers hreaders couponOutL (leftLift T.σ (u₂ ++ u₃) ρ) (readsOn u₁) ℓ.2.2.2.1
        (T.moveSel readers hreaders (Expr.top (Expr.tensor (Expr.id (S := S) u₂) (readsOn u₃)) ℓ.2.2.2.2)
          (leftLift T.σ u₁ (leftLift T.σ (u₂ ++ u₃) ρ))
          ((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).take u₁.length)) ++
        (T.moveSel readers hreaders (Expr.top (readsOn (S := S) u₃) ℓ.2.2.2.2.2.2)
            (leftLift T.σ u₂ (leftLift T.σ u₃ ρ))
            (((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).drop u₁.length).take u₂.length) ++
          T.outSelL readers hreaders couponOutL ρ (readsOn u₃) ℓ.2.2.2.2.2.2
            (((T.outSelL readers hreaders couponOutL ρ G ℓ.2.1 tw).drop u₁.length).drop u₂.length)) = _
    rw [outSelL_readsOn_of_agreesL T hreaders sF couponOutL hsF code hr hrL _ u₁ _ sw₁ _ h₁ hinF hR₁,
      outSelL_readsOn_of_agreesL T hreaders sF couponOutL hsF code hr hrL _ u₃ _ sw₃ _ h₃ hinD hR₃]

end Readers

/-! ## The two ends of a strip node -/

section Ends

/-- The dual selections read from the end are the selections of the genuine dual of the node. -/
theorem map_decoWordAt_not_reverse {β : Type} (PD : DecoProgram) (j : ℕ) (b : Bool) (f : DecoLetter → β) :
    ((decoWordAt PD j (!b)).map f).reverse = (decoWordAt PD j b).map fun t => f (DecoLetter.dual t) := by
  unfold decoWordAt
  cases b <;> simp [List.map_reverse, List.map_map, Function.comp_def, decoLetter_dual_dual]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers)
  (PD : DecoProgram) (D : DecoReading R)
  (sF : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (refL : ℕ → Bool → H)

end Ends

end SymPlGH.Evaluation.Odd.Record
