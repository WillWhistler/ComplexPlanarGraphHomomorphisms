module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripFrontier
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs

/-!
# The listed readouts on the frontier of the tree of a detached node (Section 14.10, Lemma 14.47; Lemma 14.37)

Every listed readout of a detached tree, with the number of its local tensor (`RTree.readoutLegs`), is a local tensor
on the frontier of the tree of the node (`readout_tgtIn_treeMap`): the readout of `readoutMap` sits in the subtree of
its absorbed crossings, the subtree of a crossing node and the further legs of an equality tensor are on the frontier.
Its target letters are thus target letters of the tree, at the place of its first target letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Frontier

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws ws₁ : WordProgram) {H : Type} [Group H]
  (outP : CExpr Q.R.signature → H) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (s : Bool)

/-- **The readout of a listed readout with its absorbed crossings is on its frontier.** -/
theorem readout_tgtIn_readoutMap (k : ℕ) : ∀ (dd p j : ℕ) (e : CExpr Q.R.signature),
    Cat.readoutMap ws₀ leg i s k dd p j = some e → ∀ ρ : H,
      ∃ (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ), Cat.readout s k = some kk ∧
        TgtIn ws outP e ρ (Cat.wrapOcc ws₀ (leg i j) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR
  | 0, p, j, e, he, ρ => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at he
      obtain ⟨kk, hk, rfl⟩ := Option.map_eq_some_iff.mp he
      exact ⟨kk, 0, 0, 0, ρ, 0, hk, .refl⟩
  | dd + 1, p, j, e, he, ρ => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨x, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          have h1 : TgtIn ws outP (Cat.crossNodeC ws₀ s (Cat.flatAddr ws₀ x, true) (Cat.flatAddr ws₀ x, !true) inner)
              ρ inner _ _ _ (permLift (outP (.identity (Cat.flatAddr ws₀ x, !true))) ρ) _ :=
            .compR (.compR (.tens_r (.tens_l .refl)))
          obtain ⟨kk, oR, iR, vbR, ρR, pR, hk, h2⟩ := readout_tgtIn_readoutMap k dd z j inner hinner
            (permLift (outP (.identity (Cat.flatAddr ws₀ x, !true))) ρ)
          exact ⟨kk, _, _, _, ρR, _, hk, h1.trans h2⟩

mutual
/-- **Every listed readout of a detached tree is a local tensor on the frontier of its tree**, with the number of its
local tensor and the words of a listed readout. -/
theorem readout_tgtIn_treeMap : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → ∀ (ρ : H) (jp : ℕ × ℕ), jp ∈ (RTree.readoutLegs ws₁ t j).1 →
      ∃ (k : ℕ) (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ), Cat.readout s k = some kk ∧
        TgtIn ws outP tm ρ (Cat.wrapOcc ws₀ (leg i jp.1) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR
  | .equality cs, j, tm, j', h, ρ, jp, hjp => by
      rw [PlusCatalogue.treeMap] at h
      rw [RTree.readoutLegs] at hjp
      exact readout_tgtIn_forestMap cs j tm j' h ρ jp hjp
  | .crossing key p inv c, j, tm, j', h, ρ, jp, hjp => by
      rw [treeMap_crossing] at h
      rw [RTree.readoutLegs] at hjp
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have h1 : TgtIn ws outP (Cat.crossNodeC ws₀ s (Cat.flatAddr ws₀ p, !inv) (Cat.flatAddr ws₀ p, !!inv) cj.1)
          ρ cj.1 _ _ _ (permLift (outP (.identity (Cat.flatAddr ws₀ p, !!inv))) ρ) _ :=
        .compR (.compR (.tens_r (.tens_l .refl)))
      obtain ⟨k, kk, oR, iR, vbR, ρR, pR, hk, h2⟩ := readout_tgtIn_treeMap c j cj.1 cj.2 hcj
        (permLift (outP (.identity (Cat.flatAddr ws₀ p, !!inv))) ρ) jp hjp
      exact ⟨k, kk, _, _, _, ρR, _, hk, h1.trans h2⟩
  | .readout _ k p dd, j, tm, j', h, ρ, jp, hjp => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      simp only [RTree.readoutLegs, List.mem_singleton] at hjp
      subst hjp
      obtain ⟨kk, oR, iR, vbR, ρR, pR, hk, h2⟩ := readout_tgtIn_readoutMap Cat ws₀ ws outP leg i s k dd p j e he ρ
      exact ⟨k, kk, oR, iR, vbR, ρR, pR, hk, h2⟩
  | .corner _, j, tm, j', h, _, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **Every listed readout of the further legs of an equality tensor is a local tensor on their frontier.** -/
theorem readout_tgtIn_forestMap : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → ∀ (ρ : H) (jp : ℕ × ℕ), jp ∈ (RForest.readoutLegs ws₁ cs j).1 →
      ∃ (k : ℕ) (kk : Fin Q.R.signature.coupons) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ), Cat.readout s k = some kk ∧
        TgtIn ws outP tm ρ (Cat.wrapOcc ws₀ (leg i jp.1) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
          oR iR vbR ρR pR
  | .nil, j, tm, j', h, _, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, ρ, jp, hjp => by
      rw [PlusCatalogue.forestMap] at h
      rw [RForest.readoutLegs] at hjp
      exact readout_tgtIn_treeMap t j tm j' h ρ jp hjp
  | .cons t (.cons t' rest), j, tm, j', h, ρ, jp, hjp => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [RForest.readoutLegs] at hjp
      simp only [List.mem_append] at hjp
      rcases hjp with hjp | hjp
      · have h1 : TgtIn ws outP (.comp dup (.tensor rj.1 tj.1)) ρ tj.1 (leafCount dup + (leafCount rj.1 + 0))
            (1 + nComp dup + (nComp rj.1 + 0)) (nVars dup + (nVars rj.1 + 0)) ρ ((runTgt ws rj.1 0).length + 0) :=
          .compR (.tens_r .refl)
        obtain ⟨k, kk, oR, iR, vbR, ρR, pR, hk, h2⟩ := readout_tgtIn_treeMap t (j + 1) tj.1 tj.2 htj ρ jp hjp
        exact ⟨k, kk, _, _, _, ρR, _, hk, h1.trans h2⟩
      · have hsnd : (RTree.readoutLegs ws₁ t (j + 1)).2 = tj.2 := by
          rw [readoutLegs_snd_eq_localWords Cat ws₁ s t (j + 1),
            treeMap_snd_eq_localWords Cat ws₀ leg i s t (j + 1) tj.1 tj.2 htj]
        rw [hsnd] at hjp
        have h1 : TgtIn ws outP (.comp dup (.tensor rj.1 tj.1)) ρ rj.1 (leafCount dup + 0) (1 + nComp dup + 0)
            (nVars dup + 0) (permLift (outP tj.1) ρ) 0 := .compR (.tens_l .refl)
        obtain ⟨k, kk, oR, iR, vbR, ρR, pR, hk, h2⟩ := readout_tgtIn_forestMap (.cons t' rest) tj.2 rj.1 rj.2 hrj
          (permLift (outP tj.1) ρ) jp hjp
        exact ⟨k, kk, _, _, _, ρR, _, hk, h1.trans h2⟩
end

end Frontier

end SymPlGH.Paper.Section14Record
