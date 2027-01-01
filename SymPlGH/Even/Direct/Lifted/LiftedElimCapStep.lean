module

public import SymPlGH.Even.Direct.Lifted.LiftedElimCap

/-!
# The cap step at the lifts

Lemmas 14.23 and 14.34, read at the lifts: the two
runs of a read pair give the letters of the first port one slot at its running lift (`readPair_slotsL`), the cap keeps
the fit at the lifts (`fitOK_capNodeWL`) and the invariant at the lifts (`stateOK_capNodeWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section ReadPairL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} {P : DecoProgram} {mr : MemberReading R₀ RT}
  {outP : CExpr R₀.signature → H} {Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ} (ent : ℕ × Bool → List Bool)
  {cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- **The two runs of a read pair give its letter one slot at the lifts** (Lemma 14.34): at a pair of runs of
a cap with a read entry, whose carried positions hold at the right lift `ρ` of the state, the entering
and the leaving run give the letter of the run of the first port one slot at its running lift, the second port ending
at the left lift of the identity of the rest of the row. -/
theorem readPair_slotsL (hD : mr.DualLaw) (hS : mr.StepDual) (hPL : PortLiftsL P mr outP pl segs addr)
    (hCrSlot : CarriedPairsL P mr cl Cr) {p' : ℕ × Bool} {x : NodeWG R₀.signature R₀}
    (ρ : H) (row : List (ℕ × Bool)) (hcancel : CapCancelL P mr outP Adm pl segs addr ent cl ρ row p' x)
    (c : CExpr R₀.signature) (y : List (Fin d)) (leaf fr : ℕ → mr.M)
    (hA : Adm ρ x.1 leaf fr)
    (hCr : ∀ e ∈ x.2.2.2 ++ readEntries segs ent p' x, Cr ρ c y e.2.1 e.2.2 (e.1.eval leaf fr))
    {i : ℕ} (hi : i < (x.2.1.headD []).length) (hn1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length)
    (hi' : i < (segs p'.1).length) (hsome : (readEntry segs ent p' x i).isSome)
    (hone : P.len ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1 = 1) :
    ∀ u ∈ decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
        ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2,
      ((mr.sel (runLiftL P mr pl segs (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ))
          (p'.1, !p'.2) i) (((x.2.1.headD []).getD i .one).eval leaf fr) u).2 : ℕ) =
        (mr.sel (runLiftL P mr pl segs (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ))
          (p'.1, !p'.2) i) ((((x.2.1.drop 1).headD []).reverse.getD i .one).eval leaf fr) u).2 := by
  intro u hu
  set lam := permLift (rowPermL outP addr row) ρ with hlam
  have hpw := portSegsW_pair segs p' hi'
  set sP := (portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false) with hsP
  simp only [hpw] at hu hone
  obtain ⟨w, hw⟩ : ∃ w, decoWordAt P sP.1 (!sP.2) = [w] := by
    have hl : (decoWordAt P sP.1 (!sP.2)).length = 1 := by rw [length_decoWordAt]; exact hone
    exact List.length_eq_one_iff.mp hl
  rw [hw, List.mem_singleton] at hu
  subst hu
  have hwP : decoWordAt P sP.1 sP.2 = [DecoLetter.dual u] := by
    have := decoWordAt_not (P := P) sP.1 (!sP.2)
    rw [Bool.not_not, hw] at this
    simpa using this
  have lF : (decoWordAt P (runLetterW segs (p'.1, !p'.2) i).1 (runLetterW segs (p'.1, !p'.2) i).2.2)[
      (runLetterW segs (p'.1, !p'.2) i).2.1]? = some u := by
    simp only [runLetterW, hpw, hw, List.getElem?_cons_zero]
  have lProgram : (decoWordAt P (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)).1
      (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)).2.2)[
      (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)).2.1]? = some (DecoLetter.dual u) := by
    rw [hn1]
    show (decoWordAt P sP.1 sP.2)[0]? = some _
    rw [hwP, List.getElem?_cons_zero]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
  have he0 := he
  have hcan := hcancel i hi hsome
  have hlift : runLiftL P mr pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i =
      mr.step (runLiftL P mr pl segs lam p' ((segs p'.1).length - 1 - i)) (mr.lo (DecoLetter.dual u).1) := by
    rw [runLiftL_flip hS hPL lam p' i hi'.le]
    unfold runLiftL
    have hlen : (portSegsW segs p').length = (segs p'.1).length := by
      unfold portSegsW; split_ifs <;> simp
    have hlt : (segs p'.1).length - 1 - i < (portSegsW segs p').length := by
      rw [hlen]; omega
    rw [show (segs p'.1).length - i = ((segs p'.1).length - 1 - i) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, mr.afterSegs_append]
    have hsg : (portSegsW segs p')[(segs p'.1).length - 1 - i] = sP := by
      rw [hsP, List.getD_eq_getElem _ _ hlt]
    rw [hsg]
    simp only [MemberReading.afterSegs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, MemberReading.segLettersR, hwP, List.map_cons, List.map_nil]
    rfl
  cases hf : (ent (p'.1, !p'.2)).getD i false with
  | true =>
      simp only [hf, ↓reduceIte] at hcan
      unfold readEntry at he
      simp only [hf, ↓reduceIte] at he
      split_ifs at he with hfr
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
      have hp0 := List.find?_some ht
      have hp := beq_iff_eq.mp hp0
      have htm := List.mem_of_find?_eq_some ht
      have cOld := hCr t (List.mem_append_left _ htm)
      have cNew := hCr _ (List.mem_append_right _ (mem_readEntries segs ent hi he0))
      rw [hp] at cOld
      have hpre := hCrSlot _ _ _ _ _ _ _ _ _ _ cOld cNew lF lProgram
      have hc := hcan t htm hp leaf fr hA u (DecoLetter.dual u) lF lProgram hpre
      rw [hc]
      exact hD _ _ u
  | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcan
      unfold readEntry at he
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at he
      split_ifs at he with hfr
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
      have hp0 := List.find?_some ht
      have hp := beq_iff_eq.mp hp0
      have htm := List.mem_of_find?_eq_some ht
      have cOld := hCr t (List.mem_append_left _ htm)
      have cNew := hCr _ (List.mem_append_right _ (mem_readEntries segs ent hi he0))
      rw [hp] at cOld
      have hpre := hCrSlot _ _ _ _ _ _ _ _ _ _ cOld cNew lProgram lF
      have hc := hcan t htm hp leaf fr hA (DecoLetter.dual u) u lProgram lF hpre
      rw [hn1] at hc
      have hdu := hD (runLiftL P mr pl segs lam p' ((segs p'.1).length - 1 - i))
        ((((x.2.1.drop 1).headD []).reverse.getD i .one).eval leaf fr) (DecoLetter.dual u)
      rw [decoLetter_dual_dual, ← hlift] at hdu
      rw [hdu, hc, hlift]

end ReadPairL

section CapStepL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  {P : DecoProgram} {mr : MemberReading R₀ RT}
  {Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} (e0 : ℕ) {addr : ℕ → ℕ} (ent : ℕ × Bool → List Bool)
  {cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- Lifting by a product is lifting by the factors in order. -/
theorem permLift_mul (a b ρ : H) : permLift (a * b) ρ = permLift b (permLift a ρ) := by
  simp only [permLift, mul_inv_rev, mul_assoc]

/-- **The cap keeps the fit at the lifts**, from the fit of the state, the letters of the runs, the lifts of the
ports and admissibility passing back through the cap, the state read at the lift of the capped state. -/
theorem fitOK_capNodeWL (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr) (hPL : PortLiftsL P mr outP pl segs addr)
    (hWL : WordLiftsL P mr outP wv pl addr) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    {ρ : H} {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}
    (hAdmCap : ∀ (leaf fr fr' : ℕ → mr.M), Adm ρ (capNode e0 addr p' row x.1) leaf fr →
      (∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') → Adm ρ x.1 leaf fr')
    (hcap : nTurns X ws letterCup (.cap (portAt addr p')) =
      (portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length)
    (hx : ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs ρ ((p'.1, !p'.2) :: p' :: row) x) :
    ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs ρ row (capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨lx, kx, Fx⟩ := hx
  obtain ⟨ms0, t, hm0, ht, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  obtain ⟨ms1, rest, hm1, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp ht
  have hm0 : ms0.length = (segs p'.1).length := hm0
  have hm1 : ms1.length = (segs p'.1).length := hm1
  have h0 : x.2.1.headD [] = ms0 := by rw [hxm]; rfl
  have h1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hxm]; rfl
  refine ⟨?_, keysOK_capNodeW segs e0 addr ent p' row x kx, fun leaf fr hA => ?_⟩
  · show List.Forall₂ _ row ((x.2.1.drop 2).map (List.map _))
    rw [hxm]
    exact forall₂_map_runs segs _ hrest
  obtain ⟨fr', hfr⟩ := capSubst_eval leaf _ (capPairs ent p' x) le_rfl fr
  have hfr2 : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr' := hfr
  have hA' := hAdmCap leaf fr fr' hA hfr2
  have hS := nodeOL_cap_wc (e0 := e0) ent hWL hPL ρ leaf fr fr' p' row x hfr2 kx h0 h1 hm0
  have hLf : (portWordAt ws (portAt addr (p'.1, !p'.2))).length = (portWordAt ws (portAt addr p')).length := by
    show (portWordAt ws (addr p'.1, !p'.2)).length = _
    rw [portWordAt_flip, length_dualWord]; rfl
  refine ⟨(oracleFitsL_congr outP _ x.1 0 fun k _ hk =>
    nodeOL_cap_lt mr outP wv segs e0 addr ent ρ leaf fr fr' p' row x hfr2
      (by rw [← nWord_eq_wordCount]; omega)).mpr (Fx leaf fr' hA'), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · show (nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x) (0 + nWord x.1)).length = _
    rw [zero_add, nWord_eq_wordCount, hS, List.length_append, length_den_runSelL HL _ (p'.1, !p'.2) ms0 _ hm0,
      length_den_runSelL HL _ p' ms1 _ hm1, hLf, length_turnCoords_cap (hcap := hcap)]
  · show TurnLettersL T inProgram outP X ws letterCup _ _
      (nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x) (0 + nWord x.1))
    rw [zero_add, nWord_eq_wordCount, hS]
    exact letters_capL (P := P) (addr := addr) hin hout HL _ p' ms0 ms1 _ hm0 hm1
  · exact oracleFitsL_idRow e0 addr (outP := outP) _ (fun _ => rfl) (fun _ _ _ => trivial) ρ row _ fun k hk =>
      nodeOL_cap_high mr outP wv segs e0 addr ent hw0 ρ leaf fr p' row x kx
        (by rw [nWord_eq_wordCount] at hk; simp only [nWord] at hk; omega)

end CapStepL

end SymPlGH.Record.Direct
