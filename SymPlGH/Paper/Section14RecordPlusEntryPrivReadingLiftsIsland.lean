module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLifts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLNodes

/-!
# The start data of the private copies of the readers at a detached tree (Section 14.10; Lemma 14.37)

At a detached tree the island sites keep the start data of the readers (`LiftRel`): the readers on the targets of a
listed readout and the reads of its decoder in the island core have the same letters and lifts (`liftRel_leaf`, the
colour letters twisting trivially); a crossing of the tree and its strip keep them (`liftRel_strip`); and so does the
product node of two trees (`liftRel_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

section Rel

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws ws' : WordProgram) {d : ℕ}
  (fc : Fin R₀.signature.coupons → Bool) (c₁ : Fin d)

/-- **A tree and an enlarged tree keep the start data of the readers on their island sites**, the listed readouts
being as many as the decoders. -/
def LiftRel (F e : CExpr R₀.signature) : Prop :=
  PairLifts T X ws ws' F e (islandSites fc c₁ F e) ∧
    (readoutUnits fc 0 (wrapUnits F)).length = (decoderUnits e).length

/-- **A tree with its variables in its local tensors.** -/
def TreeVarsL (F : CExpr R₀.signature) : Prop := ((wrapUnits F).map WrapUnit.nVars).sum = nVars F

end Rel

section Chain

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (wsP ws' : WordProgram) {d : ℕ}

/-- **A chain of legs read by one reader layer keeps the start data of its readers** (`chainSrc`): the reader of the
layer at the output `k` has the letter and the lift of the reader on the leg `k`, every leg a reader, a selection of
one letter or an identity, with the letter of its leg as its output. -/
theorem pairLifts_legChain (lg : ℕ → Letter → CExpr P.R.signature)
    (Sl : Letter → Prop) (pE : ℕ × Bool)
    (hlg : ∀ o a, Sl a → LegOne (lg o a) ∧ outLettersC P.X wsP (lg o a) = [P.X.letterOf a])
    (hemp : portWordAt wsP pE = []) :
    ∀ (o : ℕ) (w : Word), (∀ a ∈ w, Sl a) → PairLifts T P.X wsP ws' (legChain lg (.identity pE) o w) (.select (w.map P.X.letterOf))
      ((chainSrc (legChain lg (.identity pE) o w), chainForced (legChain lg (.identity pE) o w)) :
        List (Option ℕ) × List (Option (Fin d)))
  | o, [], _ => by
      refine ⟨rfl, rfl, by simp [legChain, chainSrc], ?_, fun j i a hj => by
        simp [legChain, chainSrc] at hj⟩
      simp [legChain, outLettersC, hemp]
  | o, a :: rest, hw => by
      have ih := pairLifts_legChain lg Sl pE hlg hemp (o + 1) rest (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      obtain ⟨⟨hp, hn⟩, hout⟩ := hlg o a (hw a List.mem_cons_self)
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      set Rr := legChain lg (.identity pE) (o + 1) rest with hRr
      have hR : legChain lg (.identity pE) o (a :: rest) = .tensor (lg o a) Rr := rfl
      have hlr : outLettersC P.X wsP Rr = rest.map P.X.letterOf := by rw [← i4]; rfl
      rw [hR]
      have hO : outLettersC P.X ws' (CExpr.select ((a :: rest).map P.X.letterOf)) =
          outLettersC P.X wsP (CExpr.tensor (lg o a) Rr) := by
        simp only [outLettersC, hout, hlr, List.map_cons, List.singleton_append]
      cases hl : lg o a with
      | read b =>
          rw [hl] at hout
          simp only [outLettersC, List.cons.injEq, and_true] at hout
          subst hout
          have hs : ((chainSrc (CExpr.tensor (.read (P.X.letterOf a)) Rr),
              chainForced (CExpr.tensor (.read (P.X.letterOf a)) Rr)) : List (Option ℕ) × List (Option (Fin d))) =
              (some 0 :: shiftSrc 1 (chainSrc Rr), none :: chainForced Rr) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          refine ⟨by simp [i1, nVars, CExpr.varKinds], by simp [shiftSrc, i2, nVars, CExpr.varKinds], ?_,
            by rw [← hl]; exact hO, ?_⟩
          · intro x hx i hi
            simp only [List.mem_cons, shiftSrc, List.mem_map] at hx
            rcases hx with rfl | ⟨x', hx', rfl⟩
            · simp only [Option.mem_def, Option.some.injEq] at hi; subst hi; simp [nVars, CExpr.varKinds]
            · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
              have := i3 x' hx' i' hi'; simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢; simp; omega
          · intro j i a' hj hi
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                simp only [CExpr.varKinds, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                refine ⟨by simp [CExpr.varKinds], fun ρ => ?_⟩
                rw [List.map_cons, varLifts_select_zero]
                simp only [varLifts, List.singleton_append, List.getElem?_cons_zero, permLift, outPC, outLettersC,
                  wordPerm_cons, wordPerm_nil, one_mul, hlr]
            | succ j =>
                simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at hj
                cases hsj : (chainSrc Rr)[j]? with
                | none => rw [hsj] at hj; cases hj
                | some x =>
                    rw [hsj] at hj
                    cases x with
                    | none => cases hj
                    | some i₀ =>
                        simp only [Option.map_some, Option.some.injEq] at hj
                        subst hj
                        simp only [CExpr.varKinds, List.singleton_append, List.getElem?_cons_succ] at hi
                        obtain ⟨k1, k2⟩ := i5 j i₀ a' hsj hi
                        refine ⟨by simpa [CExpr.varKinds] using k1, fun ρ => ?_⟩
                        rw [List.map_cons, varLifts_select_succ]
                        simp only [varLifts, List.singleton_append, List.getElem?_cons_succ]
                        exact k2 ρ
      | select ls =>
          have hls : ls.length = 1 := by
            have := hn; rw [hl] at this; simpa [nVars, CExpr.varKinds, isReadLeg] using this
          obtain ⟨b, rfl⟩ : ∃ b, ls = [b] := by
            match ls, hls with
            | [b], _ => exact ⟨b, rfl⟩
          rw [hl] at hout
          simp only [outLettersC, List.cons.injEq, and_true] at hout
          subst hout
          have hs : ((chainSrc (CExpr.tensor (.select [P.X.letterOf a]) Rr),
              chainForced (CExpr.tensor (.select [P.X.letterOf a]) Rr)) : List (Option ℕ) × List (Option (Fin d))) =
              (some 0 :: shiftSrc 1 (chainSrc Rr), none :: chainForced Rr) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          refine ⟨by simp [i1, nVars, CExpr.varKinds], by simp [shiftSrc, i2, nVars, CExpr.varKinds], ?_,
            by rw [← hl]; exact hO, ?_⟩
          · intro x hx i hi
            simp only [List.mem_cons, shiftSrc, List.mem_map] at hx
            rcases hx with rfl | ⟨x', hx', rfl⟩
            · simp only [Option.mem_def, Option.some.injEq] at hi; subst hi; simp [nVars, CExpr.varKinds]
            · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
              have := i3 x' hx' i' hi'; simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢; simp; omega
          · intro j i a' hj hi
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                simp only [CExpr.varKinds, List.map_cons, List.map_nil, List.singleton_append,
                  List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                refine ⟨by simp [CExpr.varKinds], fun ρ => ?_⟩
                rw [List.map_cons, varLifts_select_zero]
                simp [varLifts, permLift, outPC, outLettersC, hlr]
            | succ j =>
                simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at hj
                cases hsj : (chainSrc Rr)[j]? with
                | none => rw [hsj] at hj; cases hj
                | some x =>
                    rw [hsj] at hj
                    cases x with
                    | none => cases hj
                    | some i₀ =>
                        simp only [Option.map_some, Option.some.injEq] at hj
                        subst hj
                        simp only [CExpr.varKinds, List.map_cons, List.map_nil, List.singleton_append,
                          List.getElem?_cons_succ] at hi
                        obtain ⟨k1, k2⟩ := i5 j i₀ a' hsj hi
                        refine ⟨by simpa [CExpr.varKinds] using k1, fun ρ => ?_⟩
                        rw [List.map_cons, varLifts_select_succ]
                        simp only [varLifts, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
                          List.singleton_append, List.getElem?_cons_succ]
                        exact k2 ρ
      | identity q =>
          have hs : ((chainSrc (CExpr.tensor (.identity q) Rr),
              chainForced (CExpr.tensor (.identity q) Rr)) : List (Option ℕ) × List (Option (Fin d))) =
              (none :: chainSrc Rr, chainForced Rr) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          refine ⟨by simp [i1, nVars, CExpr.varKinds], by simp [i2, nVars, CExpr.varKinds],
            fun x hx i hi => ?_, by rw [← hl]; exact hO, ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp at hi
            · have := i3 x hx i hi; simpa [nVars, CExpr.varKinds] using this
          · intro j i a' hj hi
            cases j with
            | zero => simp at hj
            | succ j =>
                simp only [List.getElem?_cons_succ] at hj
                simp only [CExpr.varKinds, List.nil_append] at hi
                obtain ⟨k1, k2⟩ := i5 j i a' hj hi
                refine ⟨by simpa [CExpr.varKinds] using k1, fun ρ => ?_⟩
                rw [List.map_cons, varLifts_select_succ]
                simp only [varLifts, List.nil_append]
                exact k2 ρ
      | _ => rw [hl] at hp; simp [legPiece] at hp

end Chain

/-! ## The leaf -/

section Leaf

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

theorem chainForced_eq_replicate : ∀ c : CExpr S,
    chainForced (d := d) c = List.replicate ((chainFlags c).count true) none
  | .tensor l rest => by
      simp only [chainForced, chainFlags, chainForced_eq_replicate rest, List.count_cons]
      cases isReadLeg l <;> simp [List.replicate_succ]
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp _ _ => rfl

end Leaf

section LeafLifts

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (ws ws' : WordProgram) {d : ℕ}
  (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- **The leaf**: the readers on the targets of a listed readout with no absorbed crossing and the reads of its decoder
in the enlarged leaf have the same letters and lifts, the colour letters `Aᵛ`, `A` twisting trivially. -/
theorem liftRel_leaf (lg : ℕ → Letter → CExpr P.R.signature) (Zw : Word) (kr kd : Fin P.R.signature.coupons)
    (pA pE pV pw pe p₁ p₀ : ℕ × Bool) (pa l : ℕ) (aV a : Fin P.R.letters) (hσv : T.σ aV = 1) (hσa : T.σ a = 1)
    (hpE : portWordAt ws pE = [])
    (hlg : ∀ o a', a' ∈ Zw → LegOne (lg o a') ∧ outLettersC P.X ws (lg o a') = [P.X.letterOf a'])
    (hfr : fc kr = false)
    (hpV : (portWordAt ws' pV).map P.X.letterOf = [aV]) (hpa : (portWordAt ws' (pa, false)).map P.X.letterOf = [a])
    (hkdi : P.R.signature.input kd = []) (hkdo : P.R.signature.output kd = Zw.map P.X.letterOf ++ [a])
    (hp₀ : (portWordAt ws' p₀).map P.X.letterOf = Zw.map P.X.letterOf) :
    LiftRel T P.X ws ws' fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀) := by
  set LC := legChain lg (.identity pE) 1 Zw with hLC
  have hpiece : ∀ o a', a' ∈ Zw → legPiece (lg o a') = true := fun o a' h => (hlg o a' h).1.1
  have hZs : ((P.R.signature.output kd).dropLast).length = Zw.length := by rw [hkdo]; simp
  have hdl : (P.R.signature.output kd).dropLast = Zw.map P.X.letterOf := by rw [hkdo]; simp
  have hS := islandSites_leaf (d := d) fc c₁ pA pE kr kd lg Zw pV pw pe pa l p₁ p₀ hpiece hfr hZs
  have hC := pairLifts_legChain (d := d) T ws ws' lg (fun a' => a' ∈ Zw) pE hlg hpE 1 Zw (fun _ h => h)
  rw [← hLC] at hS hC
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  have hF : chainForced (d := d) LC = List.replicate ((chainFlags LC).count true) none := chainForced_eq_replicate LC
  -- the kinds and lifts of the two leaves
  have hkP : CExpr.varKinds (readoutLeafC pA pE kr lg Zw) = none :: CExpr.varKinds LC := by
    simp [readoutLeafC, CExpr.varKinds, hLC]
  have hlP : ∀ ρ, varLifts T (outPC T P.X ws) ρ (readoutLeafC pA pE kr lg Zw) =
      none :: varLifts T (outPC T P.X ws) ρ LC := by
    intro ρ; simp [readoutLeafC, varLifts, hLC]
  have hkQ : CExpr.varKinds (decoderLeafC (S := P.R.signature) kd pV pw pe pa l p₁ p₀) =
      none :: CExpr.varKinds (CExpr.select (S := P.R.signature) (Zw.map P.X.letterOf)) := by
    simp [decoderLeafC, decoderExpr, CExpr.varKinds, hkdi, hdl]
  have hlQ : ∀ ρ, varLifts T (outPC T P.X ws') ρ (decoderLeafC (S := P.R.signature) kd pV pw pe pa l p₁ p₀) =
      none :: varLifts T (outPC T P.X ws') ρ (CExpr.select (S := P.R.signature) (Zw.map P.X.letterOf)) := by
    intro ρ
    simp [decoderLeafC, decoderExpr, varLifts, permLift, outPC, outLettersC, hpa, hpV, hkdi, hdl, hσa, hσv]
  have nP : nVars (readoutLeafC pA pE kr lg Zw) = 1 + nVars LC := by
    simp only [nVars, hkP, List.length_cons]; omega
  have nQ : nVars (decoderLeafC (S := P.R.signature) kd pV pw pe pa l p₁ p₀) =
      1 + nVars (CExpr.select (S := P.R.signature) (Zw.map P.X.letterOf)) := by
    simp only [nVars, hkQ, List.length_cons]; omega
  refine ⟨?_, ?_⟩
  · rw [hS]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate, nP, ← c1, hF]; omega
    · simp only [List.length_cons, shiftSrc, List.length_map, nQ, ← c2]; omega
    · intro x hx i hi
      simp only [List.mem_cons, shiftSrc, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp only [Option.mem_def, Option.some.injEq] at hi; omega
      · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
        have := c3 x' hx' i' hi'; omega
    · simp only [decoderLeafC, readoutLeafC, outLettersC]
      rw [hp₀, ← c4]; rfl
    · intro j i a' hj hi
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          rw [hkP] at hi; simp at hi
      | succ j =>
          simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at hj
          cases hsj : (chainSrc LC)[j]? with
          | none => rw [hsj] at hj; cases hj
          | some x =>
              rw [hsj] at hj
              cases x with
              | none => cases hj
              | some i₀ =>
                  simp only [Option.map_some, Option.some.injEq] at hj
                  subst hj
                  rw [hkP, List.getElem?_cons_succ] at hi
                  obtain ⟨k1, k2⟩ := c5 j i₀ a' hsj hi
                  refine ⟨by rw [hkQ, List.getElem?_cons_succ]; exact k1, fun ρ => ?_⟩
                  rw [hlQ, hlP, List.getElem?_cons_succ, List.getElem?_cons_succ]
                  exact k2 ρ
  · rw [wrapUnits_readoutLeafC pA pE kr lg Zw hpiece, decoderUnits_decoderLeafC]
    simp [readoutUnits, hfr]

end LeafLifts

/-! ## The crossing node and the product node -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram} {d : ℕ}
  {fc : Fin R₀.signature.coupons → Bool} {c₁ : Fin d}

theorem varKinds_nil_of_noVars (c : CExpr R₀.signature) (h : cexprNoVars c = true) : CExpr.varKinds c = [] :=
  List.eq_nil_of_length_eq_zero (nVars_of_cexprNoVars c h)

theorem varLifts_nil_of_kinds (outP : CExpr R₀.signature → H) (ρ : H) (c : CExpr R₀.signature)
    (h : CExpr.varKinds c = []) : varLifts T outP ρ c = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_varLifts, h]; rfl)

/-- **The crossing node**: the crossing of the colour wire with the string `Y` after the cup of `Y`, followed by a
tree between the identities of `Y` and `Yd`, and the enlarged strip followed by an enlarged tree between the
identities of the words `w₀` and `w₁` of the same letters, keep the start data of the readers when the trees do. -/
theorem liftRel_strip {cj e : CExpr R₀.signature} (CR : CExpr R₀.signature) (hCR : cexprNoVars CR = true)
    (cA Y Yd : ℕ × Bool) (l : ℕ) (pl w₂ w₀ w₁ : ℕ × Bool)
    (hw₀ : (portWordAt ws' w₀).map X.letterOf = (portWordAt ws Y).map X.letterOf)
    (hw₁ : (portWordAt ws' w₁).map X.letterOf = (portWordAt ws Yd).map X.letterOf)
    (h : LiftRel T X ws ws' fc c₁ cj e) :
    LiftRel T X ws ws' fc c₁
      (.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
        (.tensor (.identity Y) (.tensor cj (.identity Yd)))))
      (.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) := by
  obtain ⟨hP, hrd⟩ := h
  have hW : wrapUnits (CExpr.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
      (.tensor (.identity Y) (.tensor cj (.identity Yd))))) = wrapUnits cj := by
    simp [wrapUnits, wrapUnits_noVars CR hCR]
  have hD : decoderUnits (CExpr.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) =
      decoderUnits e := by
    simp [decoderUnits]
  have hS : islandSites fc c₁ (CExpr.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
      (.tensor (.identity Y) (.tensor cj (.identity Yd)))))
      (CExpr.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) = islandSites fc c₁ cj e := by
    rw [islandSites_eq_U, islandSites_eq_U, hW, hD]
  refine ⟨?_, by rw [hW, hD]; exact hrd⟩
  rw [hS]
  have hT : PairLifts T X ws ws' (.tensor (.identity Y) (.tensor cj (.identity Yd)))
      (.tensor (.identity w₀) (.tensor e (.identity w₁))) (islandSites fc c₁ cj e) := by
    have := pairLifts_tensor (pairLifts_nil (d := d) (T := T) (X := X) (ws := ws) (ws' := ws') (c := .identity Y)
      (c' := .identity w₀) rfl rfl (by simp only [outLettersC, hw₀]))
      (pairLifts_tensor hP (pairLifts_nil (d := d) (T := T) (X := X) (ws := ws) (ws' := ws') (c := .identity Yd)
        (c' := .identity w₁) rfl rfl (by simp only [outLettersC, hw₁])))
    simpa using this
  have hkCR := varKinds_nil_of_noVars CR hCR
  refine pairLifts_congr hT ?_ ?_ ?_ ?_ ?_
  · simp [CExpr.varKinds, hkCR]
  · simp [CExpr.varKinds]
  · simp only [outLettersC, hP.2.2.2.1, hw₀, hw₁]
  · intro ρ
    simp [varLifts, varLifts_nil_of_kinds _ _ CR hkCR]
  · intro ρ
    simp [varLifts]

/-- **The product node**: the equality tensor of three legs after two trees side by side, and the split of the
enlarged COPY after the two enlarged trees side by side, keep the start data of the readers when the two pairs do. -/
theorem liftRel_prod {Fa Fb ea eb : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupK : CExpr.varKinds dupC = [none])
    (l : ℕ) (pl ql : ℕ × Bool) (hA : LiftRel T X ws ws' fc c₁ Fa ea) (hB : LiftRel T X ws ws' fc c₁ Fb eb) :
    LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp (.table l pl ql) (.tensor ea eb)) := by
  obtain ⟨hPA, hrda⟩ := hA
  obtain ⟨hPB, hrdb⟩ := hB
  have hW : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hD : decoderUnits (CExpr.comp (.table l pl ql) (.tensor ea eb)) = [] ++ (decoderUnits ea ++ decoderUnits eb) := by
    simp [decoderUnits]
  have hR1 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hS : islandSites fc c₁ (CExpr.comp dupC (.tensor Fa Fb)) (CExpr.comp (.table l pl ql) (.tensor ea eb)) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ Fa ea) (islandSites fc c₁ Fb eb)) := by
    rw [islandSites_eq_U, hW, hD, islandSitesU_append _ _ _ _ _ _ hR1, hU1,
      islandSitesU_append _ _ _ _ _ _ hrda]
    rfl
  have hRo : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor Fa Fb)))).length =
      (readoutUnits fc 0 (wrapUnits Fa)).length + (readoutUnits fc 0 (wrapUnits Fb)).length := by
    rw [hW, readoutUnits_append, readoutUnits_append, List.length_append, List.length_append,
      length_readoutUnits_off fc _ (wrapUnits Fa), length_readoutUnits_off fc _ (wrapUnits Fb)]
    simp [readoutUnits, hfd]
  refine ⟨?_, by rw [hRo, hD, hrda, hrdb]; simp⟩
  rw [hS]
  have hdv : PairVars T X ws ws' dupC (.table l pl ql) (([], [some c₁]) : List (Option ℕ) × List (Option (Fin d))) :=
    ⟨by simp [nVars, hdupK], by simp [nVars, CExpr.varKinds], by simp, fun j i a hj => by simp at hj⟩
  exact pairLifts_comp_vars hdv (pairLifts_tensor hPA hPB)

end Nodes

end SymPlGH.Paper.Section14Record
