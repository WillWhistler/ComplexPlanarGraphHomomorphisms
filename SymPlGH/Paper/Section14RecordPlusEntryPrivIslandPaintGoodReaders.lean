module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandReadoutFrontier
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGood

/-!
# The readers of the tree of a detached node (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

When the legs on the colour letter read nothing, every reader of the tree of a detached node is the reader on an
output leg of a listed readout on the frontier of the tree (`varLetters_treeMap`): the letter `1` of the leg of the
output `ol`, three leaves after the first leaf of the readout.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Readers

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram) {H : Type} [Group H]
  (outP : CExpr Q.R.signature → H) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (s : Bool)

/-- The readers of legs of one letter are their letters `1`. -/
theorem varLetters_readsAt_one (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (w : Word) (off vb o : ℕ), (∀ o' a, a ∈ w → PaintLegOne ws (lg o' a)) →
      ∀ (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters (Cat.readsAt ws₀ lg off w) vb o →
        ∃ ol < w.length, x = (o + ol, 1)
  | [], _, _, _, _, x, v, h => by simp [PlusCatalogue.readsAt, varLetters] at h
  | a :: rest, off, vb, o, hw, x, v, h => by
      simp only [PlusCatalogue.readsAt, varLetters, List.mem_append] at h
      have ha := hw off a List.mem_cons_self
      have hlc : leafCount (lg off a) = 1 := by
        rcases ha with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨p, hb, -⟩ <;> rw [hb] <;> rfl
      rcases h with h | h
      · refine ⟨0, by simp, ?_⟩
        rcases ha with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨p, hb, -⟩ <;> rw [hb] at h
        · simp [varLetters] at h; simp [h.1]
        · simp [varLetters] at h; simp [h.1]
        · simp [varLetters] at h
      · obtain ⟨ol, hol, rfl⟩ := varLetters_readsAt_one lg rest (off + 1) _ _
          (fun o' a' h' => hw o' a' (List.mem_cons_of_mem _ h')) x v h
        refine ⟨ol + 1, by simp; omega, ?_⟩
        rw [hlc]; simp; omega

variable (hleg : ∀ i j o a, a ∈ Cat.letters → PaintLegOne ws (leg i j o a))
  (hcol : ∀ (jj o vb o' : ℕ), varLetters (leg i jj o (Cat.colourLetter s false)) vb o' = [])

include hleg hcol in
/-- The readers of a local tensor on the colour letter with its legs are the readers on its outputs. -/
theorem varLetters_wrapOcc_colour {jj : ℕ} {k : Fin Q.R.signature.coupons} {v : Word}
    (hv : ∀ a ∈ v, a ∈ Cat.letters) (vb o : ℕ) (x : ℕ × ℕ) (w : ℕ)
    (h : (x, w) ∈ varLetters (Cat.wrapOcc ws₀ (leg i jj) k [Cat.colourLetter s false] v) vb o) :
    ∃ ol < v.length, x = (o + 3 + ol, 1) := by
  simp only [PlusCatalogue.wrapOcc, varLetters, List.mem_append, PlusCatalogue.readsAt, hcol, List.nil_append,
    List.not_mem_nil, false_or] at h
  obtain ⟨ol, hol, rfl⟩ := varLetters_readsAt_one Cat ws₀ ws (leg i jj) v _ _ _
    (fun o' a ha => hleg i jj o' a (hv a ha)) x w h
  have hlc0 : leafCount (leg i jj 0 (Cat.colourLetter s false)) = 1 := by
    rcases hleg i jj 0 _ (Cat.colourLetter_mem s false) with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨p, hb, -⟩ <;> rw [hb] <;> rfl
  exact ⟨ol, hol, by simp [leafCount, hlc0]⟩

end Readers

theorem varLetters_eq_nil_noVars {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S), cexprNoVars c = true → ∀ vb o, varLetters c vb o = []
  | .identity _, _, _, _ | .cup _, _, _, _ | .cap _, _, _, _ | .table _ _ _, _, _, _ => rfl
  | .comp f g, h, vb, o | .tensor f g, h, vb, o => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      simp only [varLetters, varLetters_eq_nil_noVars f h.1, varLetters_eq_nil_noVars g h.2, List.append_nil]
  | .occ _, h, _, _ | .read _, h, _, _ | .select _, h, _, _ => by simp [cexprNoVars] at h

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram) {H : Type} [Group H]
  (outP : CExpr Q.R.signature → H) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (s : Bool)
  (hleg : ∀ i j o a, a ∈ Cat.letters → PaintLegOne ws (leg i j o a))
  (hcol : ∀ (jj o vb o' : ℕ), varLetters (leg i jj o (Cat.colourLetter s false)) vb o' = [])

/-- The readers of a crossing node are those of its subtree. -/
theorem varLetters_crossNodeC (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (vb o : ℕ) (x : ℕ × ℕ) (w : ℕ)
    (h : (x, w) ∈ varLetters (Cat.crossNodeC ws₀ s Y Yd cj) vb o) :
    (x, w) ∈ varLetters cj (vb + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false))
      (.cup Y)) + nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
        nVars (CExpr.identity (S := Q.R.signature) Y))
      (o + leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        leafCount (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
          leafCount (CExpr.identity (S := Q.R.signature) Y)) := by
  unfold PlusCatalogue.crossNodeC at h
  simp only [varLetters, List.mem_append,
    varLetters_eq_nil_noVars _ (cexprNoVars_crossRight Cat ws₀ s false [Y])] at h
  simpa [varLetters] using h

include hleg hcol

/-- **The readers of a listed readout with its absorbed crossings are on the outputs of its readout.** -/
theorem varLetters_readoutMap (k : ℕ) : ∀ (dd p j : ℕ) (e : CExpr Q.R.signature),
    Cat.readoutMap ws₀ leg i s k dd p j = some e → ∀ (ρ : H) (vb o : ℕ) (x : ℕ × ℕ) (w : ℕ),
      (x, w) ∈ varLetters e vb o → ∃ (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR ol : ℕ),
        TgtIn ws outP e ρ (Cat.wrapOcc ws₀ (leg i j) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR ∧ ol < (Cat.wl (Cat.readoutWire s k)).length ∧ x = (o + oR + 3 + ol, 1)
  | 0, p, j, e, he, ρ, vb, o, x, w, h => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at he
      obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨ol, hol, rfl⟩ := varLetters_wrapOcc_colour Cat ws₀ ws leg i s hleg hcol
        (fun a ha => Cat.wl_listed _ a ha) vb o x w h
      exact ⟨kk, 0, 0, 0, ρ, 0, ol, .refl, hol, by simp⟩
  | dd + 1, p, j, e, he, ρ, vb, o, x, w, h => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨xa, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          have h' := varLetters_crossNodeC Cat ws₀ s _ _ inner vb o x w h
          obtain ⟨kk, oR, iR, vbR, ρR, pR, ol, hT, hol, rfl⟩ := varLetters_readoutMap k dd z j inner hinner
            (permLift (outP (.identity (Cat.flatAddr ws₀ xa, !true))) ρ) _ _ x w h'
          refine ⟨kk, _, _, _, ρR, _, ol, (TgtIn.compR (TgtIn.compR (TgtIn.tens_r (TgtIn.tens_l hT))) :
            TgtIn ws outP (Cat.crossNodeC ws₀ s (Cat.flatAddr ws₀ xa, true) (Cat.flatAddr ws₀ xa, !true) inner) ρ _ _ _ _
              ρR _), hol, ?_⟩
          simp only [leafCount, Prod.mk.injEq, and_true]
          omega

mutual
/-- **The readers of the tree of a detached node are on the outputs of its listed readouts on its frontier.** -/
theorem varLetters_treeMap : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → ∀ (ρ : H) (vb o : ℕ) (x : ℕ × ℕ) (w : ℕ),
      (x, w) ∈ varLetters tm vb o → ∃ (jj k : ℕ) (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR ol : ℕ),
        TgtIn ws outP tm ρ (Cat.wrapOcc ws₀ (leg i jj) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR ∧ ol < (Cat.wl (Cat.readoutWire s k)).length ∧ x = (o + oR + 3 + ol, 1)
  | .equality cs, j, tm, j', h, ρ, vb, o, x, w, hx => by
      rw [PlusCatalogue.treeMap] at h
      exact varLetters_forestMap cs j tm j' h ρ vb o x w hx
  | .crossing key p inv c, j, tm, j', h, ρ, vb, o, x, w, hx => by
      rw [treeMap_crossing] at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have h' := varLetters_crossNodeC Cat ws₀ s _ _ cj.1 vb o x w hx
      obtain ⟨jj, k, kk, oR, iR, vbR, ρR, pR, ol, hT, hol, rfl⟩ := varLetters_treeMap c j cj.1 cj.2 hcj
        (permLift (outP (.identity (Cat.flatAddr ws₀ p, !!inv))) ρ) _ _ x w h'
      refine ⟨jj, k, kk, _, _, _, ρR, _, ol, (TgtIn.compR (TgtIn.compR (TgtIn.tens_r (TgtIn.tens_l hT))) :
        TgtIn ws outP (Cat.crossNodeC ws₀ s (Cat.flatAddr ws₀ p, !inv) (Cat.flatAddr ws₀ p, !!inv) cj.1) ρ _ _ _ _
          ρR _), hol, ?_⟩
      simp only [leafCount, Prod.mk.injEq, and_true]
      omega
  | .readout _ k p dd, j, tm, j', h, ρ, vb, o, x, w, hx => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      obtain ⟨kk, oR, iR, vbR, ρR, pR, ol, hT, hol, rfl⟩ :=
        varLetters_readoutMap Cat ws₀ ws outP leg i s hleg hcol k dd p j e he ρ vb o x w hx
      exact ⟨j, k, kk, oR, iR, vbR, ρR, pR, ol, hT, hol, rfl⟩
  | .corner _, j, tm, j', h, _, _, _, _, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The readers of the further legs of an equality tensor are on the outputs of listed readouts.** -/
theorem varLetters_forestMap : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → ∀ (ρ : H) (vb o : ℕ) (x : ℕ × ℕ) (w : ℕ),
      (x, w) ∈ varLetters tm vb o → ∃ (jj k : ℕ) (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR ol : ℕ),
        TgtIn ws outP tm ρ (Cat.wrapOcc ws₀ (leg i jj) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR ∧ ol < (Cat.wl (Cat.readoutWire s k)).length ∧ x = (o + oR + 3 + ol, 1)
  | .nil, j, tm, j', h, _, _, _, _, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, ρ, vb, o, x, w, hx => by
      rw [PlusCatalogue.forestMap] at h
      exact varLetters_treeMap t j tm j' h ρ vb o x w hx
  | .cons t (.cons t' rest), j, tm, j', h, ρ, vb, o, x, w, hx => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold PlusCatalogue.occAt at hdup
      obtain ⟨kd, -, rfl⟩ := Option.map_eq_some_iff.mp hdup
      have hdupV : varLetters (Cat.wrapOcc ws₀ (leg i j) kd [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false]) vb o = [] := by
        simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, varLetters, hcol]
      simp only [varLetters, List.mem_append] at hx
      rw [hdupV] at hx
      rcases hx with hx | hx | hx
      · cases hx
      · obtain ⟨jj, k, kk, oR, iR, vbR, ρR, pR, ol, hT, hol, rfl⟩ := varLetters_forestMap (.cons t' rest) tj.2 rj.1 rj.2
          hrj (permLift (outP tj.1) ρ) _ _ x w hx
        refine ⟨jj, k, kk, _, _, _, ρR, _, ol, TgtIn.compR (TgtIn.tens_l hT), hol, ?_⟩
        simp only [leafCount, Prod.mk.injEq, and_true]
        omega
      · obtain ⟨jj, k, kk, oR, iR, vbR, ρR, pR, ol, hT, hol, rfl⟩ := varLetters_treeMap t (j + 1) tj.1 tj.2 htj ρ _ _ x w
          hx
        refine ⟨jj, k, kk, _, _, _, ρR, _, ol, TgtIn.compR (TgtIn.tens_r hT), hol, ?_⟩
        simp only [leafCount, Prod.mk.injEq, and_true]
        omega
end

end Tree

end SymPlGH.Paper.Section14Record
