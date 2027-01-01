module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintCross

/-!
# Colourings of a crossing node of the tree of a detached node (Section 14.10, Lemma 14.47; proof of Lemma
14.23)

The crossing of the colour wire with one port from its left takes `[a] ++ U` to `U ++ [b]` (`paintOK_crossRightY`).
A crossing node `crossNodeC Y Yd cj` whose subtree takes any colour at its source and the colours `C` at its target
takes any colour at its source and the colours `L ++ C ++ R` at its target, whenever the colour of the letter `k` of
`Y` is that of the letter `m - 1 - k` of `Yd` pushed by the move of the identity of `Y` past the subtree
(`paintOK_crossNodeC`): the cup of the node gives `reverse R ++ R`, the crossing passes `reverse R`, and the identity
of `Y` pushes it to `L`. The crossing of the colour letter from the right with a string of ports passes the colours of
the ports (`paintOK_crossLeftRev`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Node

variable {Q : PlusData} {Cat : PlusCatalogue Q} {ws₀ : WordProgram} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)}

set_option hygiene false in
local notation "𝐏𝐎" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ _ => True)

/-- **The crossing of the colour wire with one port from its left takes `[a] ++ U` to `U ++ [b]`.** -/
theorem paintOK_crossRightY (hactOne : ∀ t, act t 1 = 1) (s : Bool) (Y : ℕ × Bool)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
    (hd : (portWordAt ws (Y.1, !Y.2)).length = (portWordAt ws Y).length)
    (hs : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false true, false)).length = (portWordAt ws Y).length + 1)
    (ht : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false false, false)).length = (portWordAt ws Y).length + 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (ρ : H) (vb o : ℕ) (a b : SiteColour) (U : ℕ → SiteColour) :
    𝐏𝐎 ρ (Cat.crossRight ws₀ s false [Y]) vb o (vcat 1 (vone a) U) (vcat (portWordAt ws Y).length U (vone b)) := by
  set m := (portWordAt ws Y).length with hm
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts]
  refine paintOK_comp (W := vcat m U (vone b)) ?_ ?_
  · refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity (Cat.emptyAddr ws₀, false)) hactOne rfl
        (paintOK_crossPinv hactOne s false Y hcol hd hs ht _ vb o a b U)
        (paintOK_identity (Tg := vone b) (fun j hj => by rw [hemp] at hj; omega) (fun _ _ => trivial)
          (fun _ => trivial)))
    simp only [runTgt, PlusCatalogue.crossPinv, lettersAt, List.length_append, List.length_map, List.length_range,
      List.length_nil, hcol, hemp] at hj ⊢
    simp only [vcat, vone]
    vtac
  · refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity (Cat.colourPort ws₀ s false)) hactOne rfl
        (paintOK_identity (Tg := U) (fun j hj => by simp only [vcat]; vtac) (fun _ _ => trivial) (fun _ => trivial))
        (paintOK_identity (Tg := vone b) (fun j hj => by
            rw [hcol] at hj
            simp only [vcat, vone, inLen, ← hm]; vtac) (fun _ _ => trivial) (fun _ => trivial)))
    simp only [runTgt, lettersAt, List.length_append, List.length_map, List.length_range, hcol] at hj ⊢
    simp only [vcat, vone, ← hm]
    vtac

theorem nVars_crossRightY (s : Bool) (Y : ℕ × Bool) :
    nVars (Cat.crossRight ws₀ s false [Y]) = 0 := by
  simp [nVars, CExpr.varKinds, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.crossProgram, PlusCatalogue.idPorts]

theorem leafCount_crossRightY (s : Bool) (Y : ℕ × Bool) :
    leafCount (Cat.crossRight ws₀ s false [Y]) = 12 := by
  simp [leafCount, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.crossProgram, PlusCatalogue.idPorts]

theorem occFree_crossRightY (s : Bool) (Y : ℕ × Bool) : OccFree (Cat.crossRight ws₀ s false [Y]) = true := by
  simp [OccFree, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.crossProgram, PlusCatalogue.idPorts]

/-- **A crossing node takes any colour at its source and `L ++ C ++ R` at its target** (Lemma 14.47), when its
subtree takes any colour at its source and `C` at its target, and the colour of the letter `k` of `Y` is that of the
letter `m - 1 - k` of `Yd` pushed by the move of the identity of `Y` past the subtree. -/
theorem paintOK_crossNodeC (hactOne : ∀ t, act t 1 = 1) (s : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
    (hd : (portWordAt ws (Y.1, !Y.2)).length = (portWordAt ws Y).length)
    (hs : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false true, false)).length = (portWordAt ws Y).length + 1)
    (ht : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false false, false)).length = (portWordAt ws Y).length + 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hYd : (portWordAt ws Yd).length = (portWordAt ws Y).length) (hcjin : inLen ws cj = 1)
    (ρ : H) (vb o : ℕ) (L C R : ℕ → SiteColour)
    (hcj : ∀ S' : ℕ → SiteColour, 𝐏𝐎 (permLift (outP (.identity Yd)) ρ) cj vb (o + 16) S' C)
    (hLR : ∀ k < (portWordAt ws Y).length, L k = SiteColour.push
      (armMove T code act inProgram outP X ws (.identity Y) (.tensor cj (.identity Yd)) ρ y vb k)
      (R ((portWordAt ws Y).length - 1 - k)))
    (S : ℕ → SiteColour) :
    𝐏𝐎 ρ (Cat.crossNodeC ws₀ s Y Yd cj) vb o S
      (vcat (portWordAt ws Y).length L (vcat (runTgt ws cj 0).length C R)) := by
  set m := (portWordAt ws Y).length with hm
  let U : ℕ → SiteColour := fun j => R (m - 1 - j)
  let a : SiteColour := S 0
  let b : SiteColour := SiteColour.bot
  let W₁ : ℕ → SiteColour := vcat 1 (vone a) (vcat m U R)
  let W₂ : ℕ → SiteColour := vcat m U (vcat 1 (vone b) R)
  unfold PlusCatalogue.crossNodeC
  -- the identity of the colour beside the cup
  have h₁ : 𝐏𝐎 ρ (.tensor (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) vb o S W₁ := by
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .cup Y) hactOne rfl
        (paintOK_identity (Tg := vone a) (fun j hj => by
            rw [hcol] at hj
            obtain rfl : j = 0 := by omega
            rfl) (fun _ _ => trivial) (fun _ => trivial))
        (paintOK_cup (Tg := vcat m U R) (fun i hi => by
            have hi' : i < m := hi
            simp only [vcat, U]; vtac) (fun _ _ => trivial) (fun _ => trivial)))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, hcol] at hj ⊢
    simp only [W₁, vcat, vone]
    vtac
  -- the crossing of the colour beside the identity of `Yd`
  have hinC : inLen ws (Cat.crossRight ws₀ s false [Y]) = m + 1 := by
    simp [inLen, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      hcol, hm, hemp, Nat.add_comm]
  have h₂ : ∀ vb' o', 𝐏𝐎 ρ (.tensor (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) vb' o' W₁ W₂ := by
    intro vb' o'
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity Yd) hactOne rfl
        (paintOK_congr_vec (fun _ _ => rfl) (fun j hj => by rw [hinC] at hj; simp only [W₁, vcat]; vtac)
          (paintOK_crossRightY (Cat := Cat) hactOne s Y hcol hd hs ht hemp _ vb' o' a b U))
        (paintOK_identity (Tg := R) (fun j hj => by
            rw [hinC]
            simp only [W₁, vcat]; vtac) (fun _ _ => trivial) (fun _ => trivial)))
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
  have h₃ : 𝐏𝐎 ρ (.tensor (.identity Y) (.tensor cj (.identity Yd)))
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
    have hin : 𝐏𝐎 ρ (.tensor cj (.identity Yd)) (vb + nVars (CExpr.identity (S := Q.R.signature) Y))
        (o + 15 + leafCount (CExpr.identity (S := Q.R.signature) Y))
        (fun j => W₂ (inLen ws (CExpr.identity (S := Q.R.signature) Y) + j))
        (vcat (runTgt ws cj (o + 15 + leafCount (CExpr.identity (S := Q.R.signature) Y))).length C R) :=
      paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity Yd) hactOne rfl
        (by
          have := hcj (fun j => W₂ (inLen ws (CExpr.identity (S := Q.R.signature) Y) + j))
          simpa [nVars, CExpr.varKinds, leafCount, show o + 15 + 1 = o + 16 by omega] using this)
        (paintOK_identity (Tg := R) (fun j hj => by
            rw [hcjin]
            simp only [W₂, vcat, inLen, ← hm]; vtac) (fun _ _ => trivial) (fun _ => trivial))
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor (Sf := fun j => SiteColour.push (armMove T code act inProgram outP X ws (.identity Y)
          (.tensor cj (.identity Yd)) ρ y vb j) (W₂ j)) (Tf := L)
        (paintOK_identity (fun j hj => by
            have hj' : j < m := hj
            rw [hLR j hj']
            simp only [W₂, vcat, U]
            rw [if_pos hj']) (fun _ _ => trivial) (fun _ => trivial)) hin
        (Tg := vcat (runTgt ws (CExpr.identity (S := Q.R.signature) Y) (o + 15)).length L
          (vcat (runTgt ws cj (o + 15 + leafCount (CExpr.identity (S := Q.R.signature) Y))).length C R))
        (fun j hj => vcat_lt _ _ hj) (fun j => vcat_add _ _ _ _) (fun j _ => rfl) (fun j => rfl))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, ← hm]
    rw [length_runTgt_any cj _ 0]
  exact paintOK_comp h₁ (paintOK_comp (h₂ _ _) h₃)

end Node

end SymPlGH.Paper.Section14Record
