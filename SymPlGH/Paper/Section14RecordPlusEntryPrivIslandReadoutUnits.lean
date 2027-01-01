module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandUnitPos
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandReadoutFrontier

/-!
# The local tensors of the tree of a detached node at their places (Section 14.10, Lemma 14.47; Lemma 14.37)

Every local tensor of the tree of a detached node (`unitsPos`) is an equality tensor of three legs, forced, or a listed
readout, unforced, on the frontier of the tree at the place of the local tensor (`unitsPos_treeMap`), each with the
number of its local tensor among the local tensors of the tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem unitsPos_noOcc {c : CExpr S} (h : NoOcc c) (vb o : ℕ) : unitsPos c vb o = [] := by
  have := length_unitsPos c vb o
  rw [wrapUnits_noOcc h] at this
  exact List.eq_nil_of_length_eq_zero this

end Generic

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram) {H : Type} [Group H]
  (outP : CExpr Q.R.signature → H) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (s : Bool)
  (fc : Fin Q.R.signature.coupons → Bool)

theorem unitsPos_wrapOcc {lg : ℕ → Letter → CExpr Q.R.signature} (hl : ∀ o a, legPiece (lg o a) = true)
    (k : Fin Q.R.signature.coupons) (u v : Word) (vb o : ℕ) :
    unitsPos (Cat.wrapOcc ws₀ lg k u v) vb o =
      [(o, vb, (k, chainFlags (Cat.readsAt ws₀ lg 0 u), chainFlags (Cat.readsAt ws₀ lg u.length v)))] := by
  simp only [PlusCatalogue.wrapOcc, unitsPos_comp_occ, isLegChain_readsAt Cat ws₀ lg hl, Bool.and_self, ↓reduceIte]

theorem unitsPos_crossNodeC (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (vb o : ℕ) :
    unitsPos (Cat.crossNodeC ws₀ s Y Yd cj) vb o =
      unitsPos cj (vb + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
          nVars (CExpr.identity (S := Q.R.signature) Y))
        (o + leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
          leafCount (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
            leafCount (CExpr.identity (S := Q.R.signature) Y)) := by
  unfold PlusCatalogue.crossNodeC
  rw [unitsPos_comp_of_not (fun k g e => by cases e), unitsPos_comp_of_not (fun k g e => by cases e)]
  simp only [unitsPos_tensor, unitsPos_noOcc (noOccLeaves_crossRight Cat ws₀ s false [Y]), unitsPos]
  simp only [List.nil_append, List.append_nil, Nat.add_assoc]

variable (hpiece : ∀ j o a, legPiece (leg i j o a) = true)
  (hfcR : ∀ k kk, Cat.readout s k = some kk → fc kk = false)
  (hfcD : ∀ kd, Cat.eqDup s = some kd → fc kd = true)

include hpiece hfcR in
/-- **The local tensor of a listed readout with its absorbed crossings** is its readout, unforced, on its frontier. -/
theorem unitsPos_readoutMap (k : ℕ) : ∀ (dd p j : ℕ) (e : CExpr Q.R.signature),
    Cat.readoutMap ws₀ leg i s k dd p j = some e → ∀ (ρ : H) (vb o : ℕ), ∀ x ∈ unitsPos e vb o,
      ∃ (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ), Cat.readout s k = some kk ∧
        fc x.2.2.1 = false ∧
        TgtIn ws outP e ρ (Cat.wrapOcc ws₀ (leg i j) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR ∧ x.1 = o + oR ∧ x.2.1 = vb + vbR ∧
        x.2.2 = (kk, chainFlags (Cat.readsAt ws₀ (leg i j) 0 [Cat.colourLetter s false]),
          chainFlags (Cat.readsAt ws₀ (leg i j) 1 (Cat.wl (Cat.readoutWire s k))))
  | 0, p, j, e, he, ρ, vb, o, x, hx => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at he
      obtain ⟨kk, hkk, rfl⟩ := Option.map_eq_some_iff.mp he
      rw [unitsPos_wrapOcc Cat ws₀ (hpiece j), List.mem_singleton] at hx
      subst hx
      exact ⟨kk, 0, 0, 0, ρ, 0, hkk, hfcR k kk hkk, .refl, by simp, by simp, rfl⟩
  | dd + 1, p, j, e, he, ρ, vb, o, x, hx => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨xa, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          rw [unitsPos_crossNodeC] at hx
          obtain ⟨kk, oR, iR, vbR, ρR, pR, hk, hf, hT, h1, h2, h3⟩ := unitsPos_readoutMap k dd z j inner hinner
            (permLift (outP (.identity (Cat.flatAddr ws₀ xa, !true))) ρ) _ _ x hx
          refine ⟨kk, _, _, _, ρR, _, hk, hf, (TgtIn.compR (TgtIn.compR (TgtIn.tens_r (TgtIn.tens_l hT))) :
            TgtIn ws outP (Cat.crossNodeC ws₀ s (Cat.flatAddr ws₀ xa, true) (Cat.flatAddr ws₀ xa, !true) inner) ρ _ _ _ _
              ρR _), ?_, ?_, h3⟩
          · rw [h1]; (try simp only [leafCount]); omega
          · rw [h2]; omega

include hpiece hfcR hfcD in
mutual
/-- **Every local tensor of the tree of a detached node** is an equality tensor of three legs of the tree, forced, or a
listed readout of the tree, unforced, on its frontier at the place of the local tensor. -/
theorem unitsPos_treeMap : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → ∀ (ρ : H) (vb o : ℕ), ∀ x ∈ unitsPos tm vb o,
      (fc x.2.2.1 = true ∧ ∃ jj, (jj, [Cat.colourLetter s false],
          [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ (RTree.localWords Cat s t j).1 ∧
        x.2.2 = (x.2.2.1, chainFlags (Cat.readsAt ws₀ (leg i jj) 0 [Cat.colourLetter s false]),
          chainFlags (Cat.readsAt ws₀ (leg i jj) 1 [Cat.colourLetter s false, Cat.colourLetter s false]))) ∨
      (fc x.2.2.1 = false ∧ ∃ (jj k : ℕ) (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ),
        Cat.readout s k = some kk ∧
        (jj, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ (RTree.localWords Cat s t j).1 ∧
        TgtIn ws outP tm ρ (Cat.wrapOcc ws₀ (leg i jj) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR ∧ x.1 = o + oR ∧ x.2.1 = vb + vbR ∧
        x.2.2 = (kk, chainFlags (Cat.readsAt ws₀ (leg i jj) 0 [Cat.colourLetter s false]),
          chainFlags (Cat.readsAt ws₀ (leg i jj) 1 (Cat.wl (Cat.readoutWire s k)))))
  | .equality cs, j, tm, j', h, ρ, vb, o, x, hx => by
      rw [PlusCatalogue.treeMap] at h
      simpa [RTree.localWords] using unitsPos_forestMap cs j tm j' h ρ vb o x hx
  | .crossing key p inv c, j, tm, j', h, ρ, vb, o, x, hx => by
      rw [treeMap_crossing] at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [unitsPos_crossNodeC] at hx
      rcases unitsPos_treeMap c j cj.1 cj.2 hcj
          (permLift (outP (.identity (Cat.flatAddr ws₀ p, !!inv))) ρ) _ _ x hx with hd | hr
      · exact Or.inl (by simpa [RTree.localWords] using hd)
      · obtain ⟨hf, jj, k, kk, oR, iR, vbR, ρR, pR, hk, hmem, hT, h1, h2, h3⟩ := hr
        refine Or.inr ⟨hf, jj, k, kk, _, _, _, ρR, _, hk, by simpa [RTree.localWords] using hmem,
          (TgtIn.compR (TgtIn.compR (TgtIn.tens_r (TgtIn.tens_l hT))) :
            TgtIn ws outP (Cat.crossNodeC ws₀ s (Cat.flatAddr ws₀ p, !inv) (Cat.flatAddr ws₀ p, !!inv) cj.1) ρ _ _ _ _
              ρR _), ?_, ?_, h3⟩
        · rw [h1]; (try simp only [leafCount]); omega
        · rw [h2]; omega
  | .readout _ k p dd, j, tm, j', h, ρ, vb, o, x, hx => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      obtain ⟨kk, oR, iR, vbR, ρR, pR, hk, hf, hT, h1, h2, h3⟩ :=
        unitsPos_readoutMap Cat ws₀ ws outP leg i s fc hpiece hfcR k dd p j e he ρ vb o x hx
      exact Or.inr ⟨hf, j, k, kk, oR, iR, vbR, ρR, pR, hk, by simp [RTree.localWords], hT, h1, h2, h3⟩
  | .corner _, j, tm, j', h, _, _, _, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **Every local tensor of the further legs of an equality tensor** is an equality tensor of three legs, forced, or a
listed readout, unforced, on the frontier. -/
theorem unitsPos_forestMap : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → ∀ (ρ : H) (vb o : ℕ), ∀ x ∈ unitsPos tm vb o,
      (fc x.2.2.1 = true ∧ ∃ jj, (jj, [Cat.colourLetter s false],
          [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ (RForest.localWords Cat s cs j).1 ∧
        x.2.2 = (x.2.2.1, chainFlags (Cat.readsAt ws₀ (leg i jj) 0 [Cat.colourLetter s false]),
          chainFlags (Cat.readsAt ws₀ (leg i jj) 1 [Cat.colourLetter s false, Cat.colourLetter s false]))) ∨
      (fc x.2.2.1 = false ∧ ∃ (jj k : ℕ) (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ),
        Cat.readout s k = some kk ∧
        (jj, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ (RForest.localWords Cat s cs j).1 ∧
        TgtIn ws outP tm ρ (Cat.wrapOcc ws₀ (leg i jj) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR ∧ x.1 = o + oR ∧ x.2.1 = vb + vbR ∧
        x.2.2 = (kk, chainFlags (Cat.readsAt ws₀ (leg i jj) 0 [Cat.colourLetter s false]),
          chainFlags (Cat.readsAt ws₀ (leg i jj) 1 (Cat.wl (Cat.readoutWire s k)))))
  | .nil, j, tm, j', h, _, _, _, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, ρ, vb, o, x, hx => by
      rw [PlusCatalogue.forestMap] at h
      simpa [RForest.localWords] using unitsPos_treeMap t j tm j' h ρ vb o x hx
  | .cons t (.cons t' rest), j, tm, j', h, ρ, vb, o, x, hx => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold PlusCatalogue.occAt at hdup
      obtain ⟨kd, hkd, rfl⟩ := Option.map_eq_some_iff.mp hdup
      have hs1 := treeMap_snd (leg := leg) (i := i) Cat ws₀ s t (j + 1) tj htj
      rw [unitsPos_comp_of_not (fun k g e => by cases e), unitsPos_wrapOcc Cat ws₀ (hpiece j), unitsPos_tensor] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | hx
      · exact Or.inl ⟨hfcD kd hkd, j, by simp [RForest.localWords], rfl⟩
      · rw [hs1] at hrj
        rcases unitsPos_forestMap (.cons t' rest) _ rj.1 rj.2 hrj (permLift (outP tj.1) ρ) _ _ x hx with hd | hr
        · obtain ⟨hf, jj, hmem, h3⟩ := hd
          exact Or.inl ⟨hf, jj, by simp [RForest.localWords, hmem], h3⟩
        · obtain ⟨hf, jj, k, kk, oR, iR, vbR, ρR, pR, hk, hmem, hT, h1, h2, h3⟩ := hr
          refine Or.inr ⟨hf, jj, k, kk, _, _, _, ρR, _, hk, by simp [RForest.localWords, hmem],
            TgtIn.compR (TgtIn.tens_l hT), ?_, ?_, h3⟩
          · rw [h1]; (try simp only [leafCount]); omega
          · rw [h2]; omega
      · rcases unitsPos_treeMap t (j + 1) tj.1 tj.2 htj ρ _ _ x hx with hd | hr
        · obtain ⟨hf, jj, hmem, h3⟩ := hd
          exact Or.inl ⟨hf, jj, by simp [RForest.localWords, hmem], h3⟩
        · obtain ⟨hf, jj, k, kk, oR, iR, vbR, ρR, pR, hk, hmem, hT, h1, h2, h3⟩ := hr
          refine Or.inr ⟨hf, jj, k, kk, _, _, _, ρR, _, hk, by simp [RForest.localWords, hmem],
            TgtIn.compR (TgtIn.tens_r hT), ?_, ?_, h3⟩
          · rw [h1]; (try simp only [leafCount]); omega
          · rw [h2]; (try simp only [nVars_tensor_add]); omega
end

end Tree

end SymPlGH.Paper.Section14Record
