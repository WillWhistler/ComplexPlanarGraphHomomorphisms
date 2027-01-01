module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedLen

/-!
# The front relation through the pruned family (Lemma 14.36)

The front relation passes through every member of the pruned family of a disc (`frontVarsOf_frontFeeds`) and of a
body, where the front of the left arm is dropped before the right arm is read (`bodyFrontVarsOf_frontFeeds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

open SymPlGH.Even.Record

variable {D : PlusData} (Cat : PlusCatalogue D) (ws : WordProgram) (P : ℕ × ℕ → ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Section14Composite.Piece D)
local notation "𝔹" => Body Letter (Section14Composite.Piece D)
local notation "𝕂" => plusKinds Cat ws
local notation "𝕎" => Cat.plusProgram ws
local notation "𝔽" => flatten Cat ws

section Propagation

variable (root : CExpr D.R.signature) (leaf : 𝔻 → Bool) (capV : List Step → 𝔻 → List ℕ)
  (Δ : 𝔻) {dimE : ℕ → ℕ} (h : PieceHyps Cat ws dimE)
  (hc : FrontFeedCapLens 𝕂 capV Δ) (hp : FrontFeedPair Cat ws P root capV Δ)

include h hc hp

set_option maxHeartbeats 4000000 in
mutual
/-- Propagate the front relation through every member of a disc's pruned family. -/
theorem frontVarsOf_frontFeeds : ∀ (p : List Step) (fr : List ℕ) (δ : 𝔻),
    FrontFeedSub Δ p δ.family → compressedSub root p = some (𝔽 (δ.term 𝕂)) →
    δ.Valid 𝕂 → PartsDen Cat ws (δ.term 𝕂) → dFrontLen List.length δ ≤ fr.length →
    FrontFeeds 𝕎 P (𝔽 (δ.term 𝕂)) (compressedBase root p 0) fr →
    List.Forall₂ (fun e d => FrontFeeds 𝕎 P (𝔽 (d.1.term 𝕂)) (compressedBase root e.1 0) e.2)
      (frontVarsOf List.length leaf capV p fr δ) (discPrunedFamily leaf δ)
  | p, fr, .local q none b, hm, hs, hv, hd, hl, hf => by
      have hf' := hf.take (frontFeed_disc_length Cat ws h _ hv hd _)
      refine List.Forall₂.cons hf' ?_
      refine bodyFrontVarsOf_frontFeeds p _ b (fun e he => hm e (List.mem_cons_of_mem _ he)) hs hv.1 hd ?_ hf'
      simp only [dFrontLen] at hl
      rw [List.length_take]; omega
  | p, fr, .local q (some l) b, hm, hs, hv, hd, hl, hf => by
      have hf' := hf.take (frontFeed_disc_length Cat ws h _ hv hd _)
      refine List.Forall₂.cons hf' ?_
      rw [List.forall₂_map_right_iff]
      rw [Disc.term] at hd
      refine bodyFrontVarsOf_frontFeeds (p ++ [Step.compR]) _ b
        (hm.sub [Step.compR] fun e he => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        ?_ hv.1 (partsDen_comp_iff.mp hd).2 ?_ ?_
      · rw [compressedSub_append _ hs]; simp only [Disc.term, flatten, compressedSub]
      · simp only [dFrontLen] at hl
        rw [List.length_take]; omega
      · rw [compressedBase_append_at _ hs]
        simp only [Disc.term, flatten, compressedBase, dFrontLen] at hf' ⊢
        exact hf'.comp_right
  | p, fr, .wrap q X chi d, hm, hs, hv, hd, hl, hf => by
      have hf' := hf.take (frontFeed_disc_length Cat ws h _ hv hd _)
      refine List.Forall₂.cons hf' ?_
      rw [List.forall₂_map_right_iff]
      rw [Disc.term] at hd
      obtain ⟨hw, hd'⟩ := partsDen_tensor_iff.mp (partsDen_comp_iff.mp (partsDen_comp_iff.mp hd).2).2
      refine frontVarsOf_frontFeeds (p ++ wrapSteps) _ d
        (hm.sub wrapSteps fun e he => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        ?_ hv.1 (partsDen_tensor_iff.mp hd').1 ?_ ?_
      · rw [compressedSub_append _ hs]; simp only [Disc.term, flatten, wrapSteps, compressedSub]
      · simp only [List.length_drop, List.length_take, dFrontLen] at hl ⊢; omega
      · rw [compressedBase_append_at _ hs]
        simp only [Disc.term, flatten, wrapSteps, compressedBase] at hf' ⊢
        exact (hf'.comp_right.comp_right.tensor_right (frontFeed_id_length Cat ws h X hw _)).tensor_left
  | p, fr, .bend X, hm, hs, hv, hd, hl, hf =>
      List.Forall₂.cons (hf.take (frontFeed_disc_length Cat ws h _ hv hd _)) List.Forall₂.nil
  | p, fr, .pairing d L Y R a, hm, hs, hv, hd, hl, hf => by
      have hf' := hf.take (frontFeed_disc_length Cat ws h _ hv hd _)
      refine List.Forall₂.cons hf' ?_
      have hl' : (fr.take (dFrontLen List.length (.pairing d L Y R a))).length =
          (Disc.front 𝕂 (.pairing d L Y R a)).length := by
        rw [List.length_take, Nat.min_eq_left hl, dFrontLen_length 𝕂]
      have hmem := hm.head
      have hpair := hp p _ d L Y R a _ hmem rfl hs hv hl' hf'
      have hpairlen := frontFeed_pairLength 𝕂 capV hc hmem hv hl'
      rw [Disc.term] at hd
      have ih := frontVarsOf_frontFeeds (p ++ [Step.compL]) _ d
        (hm.sub [Step.compL] fun e he => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        (by rw [compressedSub_append _ hs]; simp only [Disc.term, flatten, compressedSub])
        hv.1 (partsDen_comp_iff.mp hd).1 hpairlen (by
          rw [compressedBase_append_at _ hs]; simpa only [Disc.term, flatten, compressedBase] using hpair)
      split_ifs
      · rw [List.forall₂_map_right_iff]; exact forall₂_tail ih
      · rw [List.forall₂_map_right_iff]; exact ih
  | p, fr, .bendFront q d X, hm, hs, hv, hd, hl, hf => by
      have hf' := hf.take (frontFeed_disc_length Cat ws h _ hv hd _)
      refine List.Forall₂.cons hf' ?_
      rw [List.forall₂_map_right_iff]
      rw [Disc.term] at hd
      refine frontVarsOf_frontFeeds (p ++ bendFrontSteps) _ d
        (hm.sub bendFrontSteps fun e he => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        ?_ hv.1 (partsDen_tensor_iff.mp (partsDen_comp_iff.mp hd).2).1 ?_ ?_
      · rw [compressedSub_append _ hs]; simp only [Disc.term, flatten, bendFrontSteps, compressedSub]
      · simp only [List.length_take, dFrontLen] at hl ⊢; omega
      · rw [compressedBase_append_at _ hs]
        simp only [Disc.term, flatten, bendFrontSteps, compressedBase] at hf' ⊢
        exact hf'.comp_right.tensor_left

/-- The same propagation over a body, dropping the left arm's front before reading the right arm. -/
theorem bodyFrontVarsOf_frontFeeds : ∀ (p : List Step) (fr : List ℕ) (b : 𝔹),
    FrontFeedSub Δ p b.family → compressedSub root p = some (𝔽 (b.term 𝕂)) →
    b.Valid 𝕂 → PartsDen Cat ws (b.term 𝕂) → bFrontLen List.length b ≤ fr.length →
    FrontFeeds 𝕎 P (𝔽 (b.term 𝕂)) (compressedBase root p 0) fr →
    List.Forall₂ (fun e d => FrontFeeds 𝕎 P (𝔽 (d.1.term 𝕂)) (compressedBase root e.1 0) e.2)
      (bodyFrontVarsOf List.length leaf capV p fr b) (bodyPrunedFamily leaf b)
  | p, fr, .nil, _, _, _, _, _, _ => List.Forall₂.nil
  | p, fr, .disc d r, hm, hs, hv, hd, hl, hf => by
      rw [Body.term] at hd
      obtain ⟨hd₁,hd₂⟩ := partsDen_tensor_iff.mp hd
      simp only [bFrontLen] at hl
      simp only [Body.term, flatten] at hf
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_right_iff]
        refine frontVarsOf_frontFeeds (p ++ [Step.tens_l]) fr d
          (hm.sub [Step.tens_l] fun e he => List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
          ?_ hv.1 hd₁ (by omega) ?_
        · rw [compressedSub_append _ hs]; simp only [Body.term, flatten, compressedSub]
        · rw [compressedBase_append_at _ hs]
          simpa only [Body.term, flatten, compressedBase] using hf.tensor_left
      · rw [List.forall₂_map_right_iff]
        refine bodyFrontVarsOf_frontFeeds (p ++ [Step.tens_r]) _ r
          (hm.sub [Step.tens_r] fun e he => List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
          ?_ hv.2 hd₂ (by rw [List.length_drop]; omega) ?_
        · rw [compressedSub_append _ hs]; simp only [Body.term, flatten, compressedSub]
        · rw [compressedBase_append_at _ hs]
          simpa only [Body.term, flatten, compressedBase] using
            hf.tensor_right (frontFeed_disc_length Cat ws h d hv.1 hd₁ _)
  | p, fr, .leg w r, hm, hs, hv, hd, hl, hf => by
      rw [Body.term] at hd
      obtain ⟨hw,hd₂⟩ := partsDen_tensor_iff.mp hd
      simp only [bFrontLen] at hl
      simp only [Body.term, flatten] at hf
      simp only [bodyFrontVarsOf, bodyPrunedFamily]
      rw [List.forall₂_map_right_iff]
      refine bodyFrontVarsOf_frontFeeds (p ++ [Step.tens_r]) _ r
        (hm.sub [Step.tens_r] fun e he => List.mem_map.mpr ⟨e, he, rfl⟩)
        ?_ hv hd₂ (by rw [List.length_drop]; omega) ?_
      · rw [compressedSub_append _ hs]; simp only [Body.term, flatten, compressedSub]
      · rw [compressedBase_append_at _ hs]
        simpa only [Body.term, flatten, compressedBase] using hf.tensor_right (frontFeed_id_length Cat ws h w hw _)
end

end Propagation


end SymPlGH.Paper.Section14Record
