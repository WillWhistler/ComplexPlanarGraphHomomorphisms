module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodCross
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintFixed

/-!
# Colourings of the tree of a detached node with colours of a set (Section 14.10, Lemma 14.47; proof of Lemma
14.23)

The colourings of `paintOK_wrapOcc`, `paintOK_crossNodeC` and `paintOK_treeMap` with every colour in a set `P` of
colours containing the empty colour, when the colours given at the ends lie in `P`: a local tensor with legs of one
letter (`paintOK_wrapOcc_pal`), a crossing node (`paintOK_crossNodeC_pal`) and the tree of a detached node
(`paintOK_treeMap_pal`), whose legs at the letters of the catalogue have one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Wrap

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)} {P : SiteColour → Prop}

/-- **A local tensor with legs of one letter takes any colours of `P` at its two ends**, with colours of `P`. -/
theorem paintOK_wrapOcc_pal (hactOne : ∀ t, act t 1 = 1) (lg : ℕ → Letter → CExpr Q.R.signature)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) (hbot : P SiteColour.bot)
    (k : Fin Q.R.signature.coupons) (u v : Word) (hu : ∀ o a, a ∈ u → PaintLegOne ws (lg o a))
    (hv : ∀ o a, a ∈ v → PaintLegOne ws (lg o a)) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour)
    (hS : ∀ j, P (S j)) (hT : ∀ j, P (Tg j)) :
    PaintOK T code act inProgram outP X ws passes y (fun _ C => P C) ρ (Cat.wrapOcc ws₀ lg k u v) vb o S Tg := by
  have hM1 : ∀ j, movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg 0 u) vb y j) = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne _ (occFree_readsAt_one Cat ws₀ lg u 0 hu) ρ vb y j
  have hM2 : ∀ j, movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg u.length v)
      (vb + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := Q.R.signature) k)) y j) = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne _ (occFree_readsAt_one Cat ws₀ lg v _ hv) ρ _ y j
  exact paintOK_wrapOcc_good Cat ws₀ lg hemp (fun _ => hbot) k u v hu hv ρ vb o S Tg
    (fun j a _ => by
      rw [hM1, SiteColour.push_one]
      exact ⟨hS j, fun _ => hS j⟩)
    (fun p _ => by rw [hM1, SiteColour.push_one]; exact hS p)
    (fun p _ => by rw [hM2, inv_one, SiteColour.push_one]; exact hT p)
    (fun j a _ => ⟨hT j, fun _ => hT j⟩)

end Wrap

section Node

variable {Q : PlusData} {Cat : PlusCatalogue Q} {ws₀ : WordProgram} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)} {P : SiteColour → Prop}

set_option hygiene false in
local notation "𝐏𝐏" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ C => P C)

variable (hbot : P SiteColour.bot)

include hbot in
/-- **A crossing node takes any colour of `P` at its source and `L ++ C ++ R` at its target**, with colours of `P`,
when its subtree takes any colour of `P` at its source and `C` at its target, and the colour of the letter `k` of `Y`
is that of the letter `m - 1 - k` of `Yd` pushed by the move of the identity of `Y` past the subtree. -/
theorem paintOK_crossNodeC_pal (hactOne : ∀ t, act t 1 = 1) (s : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
    (hd : (portWordAt ws (Y.1, !Y.2)).length = (portWordAt ws Y).length)
    (hs : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false true, false)).length = (portWordAt ws Y).length + 1)
    (ht : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false false, false)).length = (portWordAt ws Y).length + 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hYd : (portWordAt ws Yd).length = (portWordAt ws Y).length) (hcjin : inLen ws cj = 1)
    (ρ : H) (vb o : ℕ) (L C R : ℕ → SiteColour) (hLP : ∀ j, P (L j)) (hRP : ∀ j, P (R j))
    (hcj : ∀ S' : ℕ → SiteColour, (∀ j, P (S' j)) → 𝐏𝐏 (permLift (outP (.identity Yd)) ρ) cj vb (o + 16) S' C)
    (hLR : ∀ k < (portWordAt ws Y).length, L k = SiteColour.push
      (armMove T code act inProgram outP X ws (.identity Y) (.tensor cj (.identity Yd)) ρ y vb k)
      (R ((portWordAt ws Y).length - 1 - k)))
    (S : ℕ → SiteColour) (hSP : ∀ j, P (S j)) :
    𝐏𝐏 ρ (Cat.crossNodeC ws₀ s Y Yd cj) vb o S
      (vcat (portWordAt ws Y).length L (vcat (runTgt ws cj 0).length C R)) := by
  set m := (portWordAt ws Y).length with hm
  let U : ℕ → SiteColour := fun j => R (m - 1 - j)
  have hU : ∀ j, P (U j) := fun j => hRP _
  let a : SiteColour := S 0
  let b : SiteColour := SiteColour.bot
  let W₁ : ℕ → SiteColour := vcat 1 (vone a) (vcat m U R)
  let W₂ : ℕ → SiteColour := vcat m U (vcat 1 (vone b) R)
  have hW₁ : ∀ j, P (W₁ j) := P_vcat (fun _ => hSP 0) (P_vcat hU hRP)
  have hW₂ : ∀ j, P (W₂ j) := P_vcat hU (P_vcat (fun _ => hbot) hRP)
  unfold PlusCatalogue.crossNodeC
  -- the identity of the colour beside the cup
  have h₁ : 𝐏𝐏 ρ (.tensor (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) vb o S W₁ := by
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .cup Y) hactOne rfl
        (paintOK_identity_pal hbot (Tg := vone a) (fun j hj => by
            rw [hcol] at hj
            obtain rfl : j = 0 := by omega
            rfl) hSP)
        (paintOK_cup (Tg := vcat m U R) (fun i hi => by
            have hi' : i < m := hi
            simp only [vcat, U]; vtac) (fun j _ => P_vcat hU hRP j) (fun _ => hbot)))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, hcol] at hj ⊢
    simp only [W₁, vcat, vone]
    vtac
  -- the crossing of the colour beside the identity of `Yd`
  have hinC : inLen ws (Cat.crossRight ws₀ s false [Y]) = m + 1 := by
    simp [inLen, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      hcol, hm, hemp, Nat.add_comm]
  have h₂ : ∀ vb' o', 𝐏𝐏 ρ (.tensor (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) vb' o' W₁ W₂ := by
    intro vb' o'
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity Yd) hactOne rfl
        (paintOK_congr_vec_good (fun _ _ => rfl) (fun j hj => by rw [hinC] at hj; simp only [W₁, vcat]; vtac)
          (paintOK_crossRightY_pal (Cat := Cat) hbot hactOne s Y hcol hd hs ht hemp _ vb' o' a b U (hSP 0) hbot hU))
        (paintOK_identity_pal hbot (Tg := R) (fun j hj => by
            rw [hinC]
            simp only [W₁, vcat]; vtac) (fun j => hW₁ _)))
    have : (runTgt ws (Cat.crossRight ws₀ s false [Y]) o').length = m + 1 := by
      simp [runTgt, PlusCatalogue.crossRight, lettersAt, hcol, hm]
    rw [this]
    simp only [W₂, vcat, vone]
    vtac
  -- the identity of `Y`, the subtree and the identity of `Yd`
  have hv : vb + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
      nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) = vb := by
    have := nVars_crossRightY (Cat := Cat) (ws₀ := ws₀) s Y
    simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢
    simp [this]
  have h₃ : 𝐏𝐏 ρ (.tensor (.identity Y) (.tensor cj (.identity Yd)))
      (vb + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)))
      (o + leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        leafCount (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)))
      W₂ (vcat m L (vcat (runTgt ws cj 0).length C R)) := by
    rw [hv]
    have hlc : o + leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        leafCount (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) = o + 15 := by
      simp only [leafCount, leafCount_crossRightY]
    rw [hlc]
    have hin : 𝐏𝐏 ρ (.tensor cj (.identity Yd)) (vb + nVars (CExpr.identity (S := Q.R.signature) Y))
        (o + 15 + leafCount (CExpr.identity (S := Q.R.signature) Y))
        (fun j => W₂ (inLen ws (CExpr.identity (S := Q.R.signature) Y) + j))
        (vcat (runTgt ws cj (o + 15 + leafCount (CExpr.identity (S := Q.R.signature) Y))).length C R) :=
      paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity Yd) hactOne rfl
        (by
          have := hcj (fun j => W₂ (inLen ws (CExpr.identity (S := Q.R.signature) Y) + j)) (fun j => hW₂ _)
          simpa [nVars, CExpr.varKinds, leafCount, show o + 15 + 1 = o + 16 by omega] using this)
        (paintOK_identity_pal hbot (Tg := R) (fun j hj => by
            rw [hcjin]
            simp only [W₂, vcat, inLen, ← hm]; vtac) (fun j => hW₂ _))
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor (Sf := fun j => SiteColour.push (armMove T code act inProgram outP X ws (.identity Y)
          (.tensor cj (.identity Yd)) ρ y vb j) (W₂ j)) (Tf := L)
        (paintOK_identity (fun j hj => by
            have hj' : j < m := hj
            rw [hLR j hj']
            simp only [W₂, vcat, U]
            rw [if_pos hj']) (fun j hj => by
            have hj' : j < m := hj
            have hW : W₂ j = R (m - 1 - j) := by simp only [W₂, vcat, U, if_pos hj']
            show P (SiteColour.push _ (W₂ j))
            rw [hW, ← hLR j hj']
            exact hLP j) (fun _ => hbot)) hin
        (Tg := vcat (runTgt ws (CExpr.identity (S := Q.R.signature) Y) (o + 15)).length L
          (vcat (runTgt ws cj (o + 15 + leafCount (CExpr.identity (S := Q.R.signature) Y))).length C R))
        (fun j hj => vcat_lt _ _ hj) (fun j => vcat_add _ _ _ _) (fun j _ => rfl) (fun j => rfl))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, ← hm]
    rw [length_runTgt_any cj _ 0]
  exact paintOK_comp h₁ (paintOK_comp (h₂ _ _) h₃)

end Node

section Tree

variable {Q : PlusData} {Cat : PlusCatalogue Q} {ws₀ : WordProgram} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)} {s : Bool} {P : SiteColour → Prop}

set_option hygiene false in
local notation "𝐏𝐏" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ C => P C)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (hleg : ∀ i j o a, a ∈ Cat.letters → PaintLegOne ws (leg i j o a))
  (hactOne : ∀ t, act t 1 = 1)
  (hcol : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
  (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
  (hbot : P SiteColour.bot)

include hleg hactOne hemp hbot in
/-- **A local tensor of the tree on letters of the catalogue with its legs takes any colours of `P`.** -/
theorem paintOK_occAt_pal {i j : ℕ} {k : Option (Fin Q.R.signature.coupons)} {u v : Word} {e : CExpr Q.R.signature}
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (he : Cat.occAt ws₀ leg i j k u v = some e) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour)
    (hS : ∀ j, P (S j)) (hT : ∀ j, P (Tg j)) : 𝐏𝐏 ρ e vb o S Tg := by
  unfold PlusCatalogue.occAt at he
  obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp he
  exact paintOK_wrapOcc_pal Cat ws₀ hactOne (leg i j) hemp hbot kk u v (fun o a ha => hleg i j o a (hu a ha))
    (fun o a ha => hleg i j o a (hv a ha)) ρ vb o S Tg hS hT

include hactOne hcol hemp hbot in
/-- **A crossing node of the tree is coloured with colours of `P`** from its subtree and its target equation. -/
theorem paintOK_crossNode_tree_pal {Y Yd : ℕ × Bool} {cj : CExpr Q.R.signature} {ρ : H} {vb o : ℕ}
    {Tg : ℕ → SiteColour} (hTP : ∀ j, P (Tg j))
    (hok : CrossOK Cat ws₀ outP ws s (Cat.crossNodeC ws₀ s Y Yd cj) ρ)
    (heq : TreeEqs Cat ws₀ T code act inProgram outP X ws y s (Cat.crossNodeC ws₀ s Y Yd cj) ρ vb Tg)
    (hcj : ∀ (vb' o' : ℕ) (Tg' : ℕ → SiteColour) (S' : ℕ → SiteColour), (∀ j, P (S' j)) → (∀ j, P (Tg' j)) →
      CrossOK Cat ws₀ outP ws s cj (permLift (outP (.identity Yd)) ρ) →
      TreeEqs Cat ws₀ T code act inProgram outP X ws y s cj (permLift (outP (.identity Yd)) ρ) vb' Tg' →
      𝐏𝐏 (permLift (outP (.identity Yd)) ρ) cj vb' o' S' Tg')
    (S : ℕ → SiteColour) (hSP : ∀ j, P (S j)) : 𝐏𝐏 ρ (Cat.crossNodeC ws₀ s Y Yd cj) vb o S Tg := by
  obtain ⟨hs, ht, hYd, hin⟩ := hok Y Yd cj 0 0 0 ρ 0 .refl
  have hYdl : (portWordAt ws Yd).length = (portWordAt ws Y).length := by
    rw [hYd]; exact length_portWordAt_flip ws Y.1 Y.2
  have hsub : TgtIn ws outP (Cat.crossNodeC ws₀ s Y Yd cj) ρ cj
      (leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        (leafCount (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
          (leafCount (CExpr.identity (S := Q.R.signature) Y) + 0)))
      _ (nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        (nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
          (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)))
      (permLift (outP (.identity Yd)) ρ) ((runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length + 0) :=
    .compR (.compR (.tens_r (.tens_l .refl)))
  have hv0 : nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
      (nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
        (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)) = 0 := by
    have := nVars_crossRightY (Cat := Cat) (ws₀ := ws₀) s Y
    simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢
    simp [this]
  have hm0 : (runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length + 0 = (portWordAt ws Y).length := by
    simp [runTgt, lettersAt]
  have hcjP := hcj vb (o + 16) (fun j => Tg ((portWordAt ws Y).length + j))
  have hc1 := hok.sub hsub
  have hc2 := heq.sub hsub
  rw [hv0, Nat.add_zero, hm0] at hc2
  have key := paintOK_crossNodeC_pal (Cat := Cat) (ws₀ := ws₀) hbot hactOne s Y Yd cj hcol
    (length_portWordAt_flip ws Y.1 Y.2) hs ht hemp hYdl hin ρ vb o Tg
    (fun j => Tg ((portWordAt ws Y).length + j))
    (fun j => Tg ((portWordAt ws Y).length + (runTgt ws cj 0).length + j)) hTP (fun j => hTP _)
    (fun S' hS' => hcjP S' hS' (fun j => hTP _) hc1 hc2)
    (fun k hk => by
      have := heq Y Yd cj 0 0 0 ρ 0 .refl k hk
      simpa using this) S hSP
  refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl) key
  simp only [vcat]
  vtac

include hleg hactOne hcol hemp hbot in
/-- **A listed readout with its absorbed crossings is coloured with colours of `P`** from its target equations. -/
theorem paintOK_readoutMap_pal (i : ℕ) (k : ℕ) :
    ∀ (dd p j : ℕ) (e : CExpr Q.R.signature), Cat.readoutMap ws₀ leg i s k dd p j = some e →
      ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), (∀ j, P (S j)) → (∀ j, P (Tg j)) → CrossOK Cat ws₀ outP ws s e ρ →
        TreeEqs Cat ws₀ T code act inProgram outP X ws y s e ρ vb Tg → 𝐏𝐏 ρ e vb o S Tg
  | 0, p, j, e, he, ρ, vb, o, S, Tg, hS, hT, _, _ => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at he
      exact paintOK_occAt_pal leg hleg hactOne hemp hbot
        (fun a ha => by simp only [List.mem_singleton] at ha; rw [ha]; exact Cat.colourLetter_mem s false)
        (fun a ha => Cat.wl_listed _ a ha) he ρ vb o S Tg hS hT
  | dd + 1, p, j, e, he, ρ, vb, o, S, Tg, hS, hT, hok, heq => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨x, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          exact paintOK_crossNode_tree_pal hactOne hcol hemp hbot hT hok heq
            (fun vb' o' Tg' S' h1 h2 h3 h4 => paintOK_readoutMap_pal i k dd z j inner hinner _ vb' o' S' Tg' h1 h2 h3 h4)
            S hS

include hleg hactOne hcol hemp hbot

mutual
/-- **The tree of a detached node takes any colour of `P` at its source and the colours of `P` at its target
satisfying its target equations**, with colours of `P`. -/
theorem paintOK_treeMap_pal (i : ℕ) : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') →
    ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), (∀ j, P (S j)) → (∀ j, P (Tg j)) → CrossOK Cat ws₀ outP ws s tm ρ →
      TreeEqs Cat ws₀ T code act inProgram outP X ws y s tm ρ vb Tg → 𝐏𝐏 ρ tm vb o S Tg
  | .equality cs, j, tm, j', h, ρ, vb, o, S, Tg, hS, hT, hok, heq => by
      rw [PlusCatalogue.treeMap] at h
      exact paintOK_forestMap_pal i cs j tm j' h ρ vb o S Tg hS hT hok heq
  | .crossing key p inv c, j, tm, j', h, ρ, vb, o, S, Tg, hS, hT, hok, heq => by
      rw [treeMap_crossing] at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact paintOK_crossNode_tree_pal hactOne hcol hemp hbot hT hok heq
        (fun vb' o' Tg' S' h1 h2 h3 h4 => paintOK_treeMap_pal i c j cj.1 cj.2 hcj _ vb' o' S' Tg' h1 h2 h3 h4) S hS
  | .readout _ k p dd, j, tm, j', h, ρ, vb, o, S, Tg, hS, hT, hok, heq => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      exact paintOK_readoutMap_pal leg hleg hactOne hcol hemp hbot i k dd p j e he ρ vb o S Tg hS hT hok heq
  | .corner _, j, tm, j', h, _, _, _, _, _, _, _, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The further legs of an equality tensor take any colour of `P` at their source and the colours of `P` at their
target satisfying their target equations**, with colours of `P`. -/
theorem paintOK_forestMap_pal (i : ℕ) : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') →
    ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), (∀ j, P (S j)) → (∀ j, P (Tg j)) → CrossOK Cat ws₀ outP ws s tm ρ →
      TreeEqs Cat ws₀ T code act inProgram outP X ws y s tm ρ vb Tg → 𝐏𝐏 ρ tm vb o S Tg
  | .nil, j, tm, j', h, _, _, _, _, _, _, _, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, ρ, vb, o, S, Tg, hS, hT, hok, heq => by
      rw [PlusCatalogue.forestMap] at h
      exact paintOK_treeMap_pal i t j tm j' h ρ vb o S Tg hS hT hok heq
  | .cons t (.cons t' rest), j, tm, j', h, ρ, vb, o, S, Tg, hS, hT, hok, heq => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hcm : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := fun a ha => by
        simp only [List.mem_singleton] at ha; rw [ha]; exact Cat.colourLetter_mem s false
      have hcm2 : ∀ a ∈ [Cat.colourLetter s false, Cat.colourLetter s false], a ∈ Cat.letters := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha; rw [ha]; exact Cat.colourLetter_mem s false
      refine paintOK_comp (W := fun _ => SiteColour.bot)
        (paintOK_occAt_pal leg hleg hactOne hemp hbot hcm hcm2 hdup ρ vb o S _ hS (fun _ => hbot)) ?_
      have hR : TgtIn ws outP (.comp dup (.tensor rj.1 tj.1)) ρ rj.1 (leafCount dup + 0) (1 + nComp dup + 0)
          (nVars dup + 0) (permLift (outP tj.1) ρ) 0 := .compR (.tens_l .refl)
      have hT' : TgtIn ws outP (.comp dup (.tensor rj.1 tj.1)) ρ tj.1 (leafCount dup + (leafCount rj.1 + 0))
          (1 + nComp dup + (nComp rj.1 + 0)) (nVars dup + (nVars rj.1 + 0)) ρ ((runTgt ws rj.1 0).length + 0) :=
        .compR (.tens_r .refl)
      refine paintOK_tensor (Sf := fun _ => SiteColour.bot) (Tf := fun j => Tg (0 + j))
        (Sg := fun _ => SiteColour.bot) (Tg' := fun j => Tg ((runTgt ws rj.1 0).length + j))
        (paintOK_forestMap_pal i (.cons t' rest) tj.2 rj.1 rj.2 hrj _ _ _ _ _ (fun _ => hbot) (fun _ => hT _)
          (hok.sub hR) (heq.sub hR))
        (paintOK_treeMap_pal i t (j + 1) tj.1 tj.2 htj _ _ _ _ _ (fun _ => hbot) (fun _ => hT _) (hok.sub hT') (by
          have := heq.sub hT'
          rwa [Nat.add_zero, ← Nat.add_assoc] at this))
        (fun j _ => by simp) (fun j => by rw [length_runTgt_any rj.1 _ 0]) (fun _ _ => rfl) (fun _ => rfl)
end

end Tree

end SymPlGH.Paper.Section14Record
