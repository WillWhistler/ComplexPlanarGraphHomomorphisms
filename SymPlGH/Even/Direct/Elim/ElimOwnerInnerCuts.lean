module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerTransports

/-!
# The first ends of the cuts of an owner are typed

Lemmas 14.34, 14.36 and 14.37, at the typed datum (Lemma 14.37).

The letters of a cap of a recipe are read in the compiled cap at the right lift of the cap (`endLift_cap_atom`,
`varLifts_cap_atom`), and read forward at their first ends (`endDual_cap_atom`). The cut `i` of a cap has a carried
position reading the segment of its letter at the variable `i` of the cap, a start (`cutEntry_atomVar`); the reader of
the cut reads its letter at the lift of the first end of its letter (`readerLift_cut`), so the first end of a cut
letter is typed by the unit when the start readers read the starts of the node (`endTyped_cutReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Caps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}

omit [Group H] in
/-- **The letters of a cap of a recipe are read forward at their first ends.** -/
theorem endDual_cap_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ w ∈ Expr.capAddrs r, ∀ e : (ℕ × ℕ) × Bool,
    e.1.1 = w → endDual r e = e.2
  | .cap _, _, _, _, _, _ => rfl
  | .coupon _ _ _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .identity _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .cup _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .comp f g, hnd, w, hw, e, he => by
      rcases List.mem_append.mp hw with h | h
      · have hf := Expr.capAddrs_sub f w h
        simp only [endDual, he, hf, ↓reduceIte]
        exact endDual_cap_atom f (List.nodup_append.mp hnd).1 w h e he
      · have hnf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        simp only [endDual, he, hnf, ↓reduceIte]
        exact endDual_cap_atom g (List.nodup_append.mp hnd).2.1 w h e he
  | .tensor f g, hnd, w, hw, e, he => by
      rcases List.mem_append.mp hw with h | h
      · have hf := Expr.capAddrs_sub f w h
        simp only [endDual, he, hf, ↓reduceIte]
        exact endDual_cap_atom f (List.nodup_append.mp hnd).1 w h e he
      · have hnf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        simp only [endDual, he, hnf, ↓reduceIte]
        exact endDual_cap_atom g (List.nodup_append.mp hnd).2.1 w h e he

/-- **An end of a letter of a cap of a recipe is read in the cap at the right lift of the cap.** -/
theorem endLift_cap_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ w ∈ Expr.capAddrs r, ∀ (ρ : H)
    (e : (ℕ × ℕ) × Bool), e.1.1 = w →
      endLift T X ws NT ra cutsAt r ρ e = endLift T X ws NT ra cutsAt (.cap w) (atomLift T X ws NT ra cutsAt r ρ w) e
  | .cap _, _, w, hw, _, _, _ => by
      simp only [Expr.capAddrs, List.mem_singleton] at hw
      subst hw
      rfl
  | .coupon _ _ _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .identity _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .cup _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .comp f g, hnd, w, hw, ρ, e, he => by
      rcases List.mem_append.mp hw with h | h
      · have hf := Expr.capAddrs_sub f w h
        simp only [endLift, atomLift, he, hf, ↓reduceIte]
        exact endLift_cap_atom f (List.nodup_append.mp hnd).1 w h ρ e he
      · have hnf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        simp only [endLift, atomLift, he, hnf, ↓reduceIte]
        exact endLift_cap_atom g (List.nodup_append.mp hnd).2.1 w h ρ e he
  | .tensor f g, hnd, w, hw, ρ, e, he => by
      rcases List.mem_append.mp hw with h | h
      · have hf := Expr.capAddrs_sub f w h
        simp only [endLift, atomLift, he, hf, ↓reduceIte]
        exact endLift_cap_atom f (List.nodup_append.mp hnd).1 w h _ e he
      · have hnf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        simp only [endLift, atomLift, he, hnf, ↓reduceIte]
        exact endLift_cap_atom g (List.nodup_append.mp hnd).2.1 w h ρ e he

/-- **The variables of a cap of a recipe are read in the compiled cap at the right lift of the cap**, from the first
variable of the cap on. -/
theorem varLifts_cap_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ w ∈ Expr.capAddrs r, ∀ (ρ : H) (j : ℕ),
    j < nVars (recipeC NT ws ra cutsAt (.cap w)) →
      (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[atomVar ws NT ra cutsAt r w + j]? =
        (varLifts T X ws (recipeC NT ws ra cutsAt (.cap w)) (atomLift T X ws NT ra cutsAt r ρ w))[j]?
  | .cap _, _, w, hw, ρ, j, _ => by
      simp only [Expr.capAddrs, List.mem_singleton] at hw
      subst hw
      simp [atomVar, atomLift]
  | .coupon _ _ _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .identity _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .cup _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .comp f g, hnd, w, hw, ρ, j, hj => by
      have hrc : recipeC NT ws ra cutsAt (.comp f g) = .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) :=
        rfl
      rcases List.mem_append.mp hw with h | h
      · have hf := Expr.capAddrs_sub f w h
        have ih := varLifts_cap_atom f (List.nodup_append.mp hnd).1 w h ρ j hj
        have hlt : atomVar ws NT ra cutsAt f w + j < (varLifts T X ws (recipeC NT ws ra cutsAt f) ρ).length := by
          have hs : ((varLifts T X ws (recipeC NT ws ra cutsAt (.cap w))
              (atomLift T X ws NT ra cutsAt f ρ w))[j]?).isSome := by
            simpa [length_varLifts, length_liftVarKinds, nVars] using hj
          rw [← ih] at hs
          simpa using hs
        simp only [atomVar, atomLift, hf, ↓reduceIte, hrc, varLifts_comp]
        rw [List.getElem?_append_left hlt, ih]
      · have hnf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        have ih := varLifts_cap_atom g (List.nodup_append.mp hnd).2.1 w h ρ j hj
        simp only [atomVar, atomLift, hnf, ↓reduceIte, hrc, varLifts_comp]
        rw [List.getElem?_append_right (by rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega)]
        rw [show nVars (recipeC NT ws ra cutsAt f) + atomVar ws NT ra cutsAt g w + j -
          (varLifts T X ws (recipeC NT ws ra cutsAt f) ρ).length = atomVar ws NT ra cutsAt g w + j by
          rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega]
        exact ih
  | .tensor f g, hnd, w, hw, ρ, j, hj => by
      have hrc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rcases List.mem_append.mp hw with h | h
      · have hf := Expr.capAddrs_sub f w h
        have ih := varLifts_cap_atom f (List.nodup_append.mp hnd).1 w h
          (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) j hj
        have hlt : atomVar ws NT ra cutsAt f w + j < (varLifts T X ws (recipeC NT ws ra cutsAt f)
            (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ)).length := by
          have hs : ((varLifts T X ws (recipeC NT ws ra cutsAt (.cap w))
              (atomLift T X ws NT ra cutsAt f (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ)
                w))[j]?).isSome := by
            simpa [length_varLifts, length_liftVarKinds, nVars] using hj
          rw [← ih] at hs
          simpa using hs
        simp only [atomVar, atomLift, hf, ↓reduceIte, hrc, varLifts_tensor]
        rw [List.getElem?_append_left hlt, ih]
      · have hnf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        have ih := varLifts_cap_atom g (List.nodup_append.mp hnd).2.1 w h ρ j hj
        simp only [atomVar, atomLift, hnf, ↓reduceIte, hrc, varLifts_tensor]
        rw [List.getElem?_append_right (by rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega)]
        rw [show nVars (recipeC NT ws ra cutsAt f) + atomVar ws NT ra cutsAt g w + j -
          (varLifts T X ws (recipeC NT ws ra cutsAt f)
            (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ)).length =
            atomVar ws NT ra cutsAt g w + j by
          rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega]
        exact ih

variable {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- **The reader of a cut reads its letter at the lift of the first end of its letter** (Section 12): the
read layer of the cut `i` of a cap reads the letter at the cut index of the cap word, at the left lift of the rest of
the word from it. -/
theorem readerLift_cut (hrl : ∀ a, NT.readLetter a = X.letterOf a) {w i : ℕ} (hi : i < (cutsAt w).length)
    (hlet : (ws.word ((cutsAt w)[i]).2.2.1).length = 1)
    (hdrop : (ws.word (ra w)).drop ((cutsAt w)[i]).1 =
      ws.word ((cutsAt w)[i]).2.2.1 ++ ws.word ((cutsAt w)[i]).2.2.2) (ρ : H) :
    (varLifts T X ws (recipeC NT ws ra cutsAt (.cap w)) ρ)[i]? =
      some (some (X.letterOf ((ws.word (ra w)).getD ((cutsAt w)[i]).1 (0, false))),
        endLift T X ws NT ra cutsAt (.cap w) ρ ((w, ((cutsAt w)[i]).1), false)) := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlet
  have hrc : recipeC NT ws ra cutsAt (.cap w) =
      (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) : CExpr R₀.signature) := rfl
  have hi' : i < ((cutsAt w).map Prod.snd).length := by rw [List.length_map]; exact hi
  rw [hrc, varLifts_cutCap T X ws (readLetterAt NT ws) (ra w) ρ _ i hi']
  have hget : (ws.word (ra w)).getD ((cutsAt w)[i]).1 (0, false) = a := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hdrop, ha]
    rfl
  rw [hget]
  simp only [List.getElem_map, readLetterAt, portWordAt, Bool.false_eq_true, ↓reduceIte, ha, List.headD_cons, hrl]
  simp only [endLift, Bool.false_eq_true, ↓reduceIte, placeLift_eq_drop, inLettersC, portWordAt, List.map_append]
  have hd : List.drop ((ws.word (ra w)).length + ((cutsAt w)[i]).1)
      ((WordNode.dualWord (ws.word (ra w))).map X.letterOf ++ (ws.word (ra w)).map X.letterOf) =
      X.letterOf a :: (ws.word ((cutsAt w)[i]).2.2.2).map X.letterOf := by
    have hl : ((WordNode.dualWord (ws.word (ra w))).map X.letterOf).length = (ws.word (ra w)).length := by
      simp [WordNode.dualWord]
    rw [← hl, List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append, Nat.add_sub_cancel_left,
      ← List.map_drop, hdrop, ha]
    rfl
  rw [hd]

/-- **The first end of a cut letter is typed by the unit** Lemmas 14.34, 14.36 and 14.37: the variable of
the carried position reading the segment of the cut, a start mark of the node, reads the cut letter at the lift of its
first end, and the segment is a letter node. -/
theorem endTyped_cutReader
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    {r : Recipe} (hnd : r.addresses.Nodup) {w : ℕ} (hw : w ∈ Expr.capAddrs r) {j : ℕ} (ρ : H) {mk : StartMarks}
    {cn : CExpr R₀.signature}
    (hcn : ∀ k < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length,
      (varLifts T X ws cn ρ)[k]? = (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[k]?)
    (hreads : ReadsAt T X ws st mk cn ρ) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (hmark : (carriedLabel P e, e.2.2) ∈ mk.1)
    (hseg : e.2.1 = segRef segs ra (w, j)) {i : ℕ} (hvar : e.2.2 = atomVar ws NT ra cutsAt r w + i)
    (hi : i < nVars (recipeC NT ws ra cutsAt (.cap w))) {p : Letter × (ℕ × ℕ)}
    (hn : P.node ((segs (ra w)).getD j (0, false, false, 0)).1 = .letter p) {d : DecoLetter}
    (hdeco : decoWordAt P ((segs (ra w)).getD j (0, false, false, 0)).1
      ((segs (ra w)).getD j (0, false, false, 0)).2.1 = [d])
    (hlift : (varLifts T X ws (recipeC NT ws ra cutsAt (.cap w)) (atomLift T X ws NT ra cutsAt r ρ w))[i]? =
      some (some (X.letterOf d.1),
        endLift T X ws NT ra cutsAt (.cap w) (atomLift T X ws NT ra cutsAt r ρ w) ((w, j), false))) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ 1 ((w, j), false) := by
  have hv : (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[e.2.2]? =
      some (some (X.letterOf d.1), endLift T X ws NT ra cutsAt r ρ ((w, j), false)) := by
    rw [hvar, varLifts_cap_atom r hnd w hw ρ i hi, hlift, endLift_cap_atom r hnd w hw ρ ((w, j), false) rfl]
  have hlt : e.2.2 < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length :=
    (List.getElem?_eq_some_iff.mp hv).1
  have hst := hreads _ hmark _ _ ((hcn _ hlt).trans hv)
  have hlab : carriedLabel P e = d.2.1 := by
    unfold carriedLabel
    rw [hseg]
    simp only [segRef]
    rw [hdeco]
    rfl
  rw [hlab] at hst
  exact endTyped_of_start hdual (endDual_cap_atom r hnd w hw ((w, j), false) rfl) ρ hn hdeco hst

end Caps

/-! ## The carried positions of the readers of the cuts -/

section CutEntries

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The cut `i` of a cap of a recipe has a carried position reading the segment of its letter**
(Section 12): at the variable `i` of the cap, after the variables of the atoms before it, a start. -/
theorem cutEntry_atomVar : ∀ (r : Recipe) (offW vb : ℕ) (ms : List AccTerm),
    r.addresses.Nodup → WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW vb ms → ms.length = (r.segSrc segs ra).length →
    ∀ w ∈ Expr.capAddrs r, ∀ i (hi : i < (cutsAt w).length),
      ∃ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW vb ms,
        e.2.2 = vb + atomVar ws NT ra cutsAt r w + i ∧ recipeStartF NT ws ra cutsAt segs r vb e.2.2 = true ∧
        e.2.1 = segRef segs ra (w, ((cutsAt w)[i]).1)
  | .cap _, _, vb, _, _, _, _, _, w, hw, i, hi => by
      simp only [Expr.capAddrs, List.mem_singleton] at hw
      subst hw
      refine ⟨_, List.mem_map.mpr ⟨((cutsAt w)[i], i),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩, ?_, ?_, rfl⟩
      · simp [atomVar]
      · simp [recipeStartF, hi]
  | .coupon _ _ _, _, _, _, _, _, _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .identity _, _, _, _, _, _, _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .cup _, _, _, _, _, _, _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .comp f g, offW, vb, ms, hnd, hW, hA, hl, w, hw, i, hi => by
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW vb ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW vb ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨e, he, hv, h1, h2⟩ := cutEntry_atomVar f offW vb ms (List.nodup_append.mp hnd).1 hW.1 hA.1 hl w h i hi
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb ms e he)
        have hwf := Expr.capAddrs_sub f w h
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, ?_, h2⟩
        · rw [hv]
          simp [atomVar, hwf]
        · simp only [recipeStartF]
          rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
          exact h1
      · obtain ⟨e, he, hv, h1, h2⟩ := cutEntry_atomVar g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
          (List.nodup_append.mp hnd).2.1 hW.2.1 hA.2 hlg w h i hi
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hwf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, ?_, h2⟩
        · rw [hv]
          simp only [atomVar, hwf, ↓reduceIte]
          omega
        · simp only [recipeStartF]
          rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
          exact h1
  | .tensor f g, offW, vb, ms, hnd, hW, hA, hl, w, hw, i, hi => by
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g vb ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨e, he, hv, h1, h2⟩ := cutEntry_atomVar f offW vb _ (List.nodup_append.mp hnd).1 hW.1 hA.1 hlf w h i hi
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb _ e he)
        have hwf := Expr.capAddrs_sub f w h
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, ?_, h2⟩
        · rw [hv]
          simp [atomVar, hwf]
        · simp only [recipeStartF]
          rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
          exact h1
      · obtain ⟨e, he, hv, h1, h2⟩ := cutEntry_atomVar g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
          (List.nodup_append.mp hnd).2.1 hW.2 hA.2 hlg w h i hi
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hwf : w ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (Expr.capAddrs_sub g w h)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, ?_, h2⟩
        · rw [hv]
          simp only [atomVar, hwf, ↓reduceIte]
          omega
        · simp only [recipeStartF]
          rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
          exact h1

end CutEntries

end SymPlGH.Record.Direct
