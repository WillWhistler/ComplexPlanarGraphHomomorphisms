module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintRail

/-!
# Colourings of the crossings of a colour letter with ports (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The inverse crossing of a colour letter with a port `p` takes the colours `[a] ++ U` to `U ++ [b]` for any `a`, `b`
(`paintOK_crossPinv`): its cup gives `U ++ reverse U`, the table passes the reversed block, and the cap takes
`reverse U ++ U`. So does the crossing of the colour letter with one port from its left (`paintOK_crossRight1`). The
crossing of a colour letter from the right with a string of ports takes `U ++ [a]` to `[b] ++ U`
(`paintOK_crossLeftRev`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Equalities of entries of vectors of colours built one after the other, by cases on the places. -/
syntax "vtac" : tactic
macro_rules
  | `(tactic| vtac) => `(tactic| all_goals ((try split_ifs) <;> first | rfl | omega | (congr 1; omega)))

section Cross

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)}

set_option hygiene false in
local notation "𝐏𝐎" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ _ => True)

/-- **A tensor product with an occurrence-free second arm is coloured by its arms**, the colours of its target one
after the other. -/
theorem paintOK_tensor_free (hactOne : ∀ t, act t 1 = 1) {ρ : H} {f g : CExpr Q.R.signature} {vb o : ℕ}
    {S Tf Tg' : ℕ → SiteColour} (hgo : OccFree g = true)
    (hf : 𝐏𝐎 (permLift (outP g) ρ) f vb o S Tf)
    (hg : 𝐏𝐎 ρ g (vb + nVars f) (o + leafCount f) (fun j => S (inLen ws f + j)) Tg') :
    𝐏𝐎 ρ (.tensor f g) vb o S (vcat (runTgt ws f o).length Tf Tg') :=
  paintOK_tensor hf hg (fun j hj => vcat_lt _ _ hj) (fun j => vcat_add _ _ _ _)
    (fun j _ => by rw [armMove_occFree_at hactOne hgo, SiteColour.push_one]) (fun _ => rfl)

theorem occFree_crossP (s c : Bool) (p : ℕ × Bool) : OccFree (Cat.crossProgram ws₀ s c p) = true := rfl

variable {Cat ws₀}

/-- **The inverse crossing of a colour letter with a port takes the colours `[a] ++ U` to `U ++ [b]`.** -/
theorem paintOK_crossPinv (hactOne : ∀ t, act t 1 = 1) (s c : Bool) (p : ℕ × Bool)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s c)).length = 1)
    (hd : (portWordAt ws (p.1, !p.2)).length = (portWordAt ws p).length)
    (hs : (portWordAt ws (Cat.catAddr ws₀ p.1 (!p.2) s c true, false)).length = (portWordAt ws p).length + 1)
    (ht : (portWordAt ws (Cat.catAddr ws₀ p.1 (!p.2) s c false, false)).length = (portWordAt ws p).length + 1)
    (ρ : H) (vb o : ℕ) (a b : SiteColour) (U : ℕ → SiteColour) :
    𝐏𝐎 ρ (Cat.crossPinv ws₀ s c p) vb o (vcat 1 (vone a) U) (vcat (portWordAt ws p).length U (vone b)) := by
  set m := (portWordAt ws p).length with hm
  let rU : ℕ → SiteColour := fun j => U (m - 1 - j)
  let W₁ : ℕ → SiteColour := vcat (m + m) (vcat m U rU) (vcat 1 (vone a) U)
  let W₂ : ℕ → SiteColour := vcat m U (vcat (m + 1) (vcat 1 (vone b) rU) U)
  unfold PlusCatalogue.crossPinv
  -- the first layer: the cup beside the colour and the port
  have h₁ : 𝐏𝐎 ρ (.tensor (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c)) (.identity p))) vb o
      (vcat 1 (vone a) U) W₁ := by
    have hc : 𝐏𝐎 (permLift (outP (.tensor (.identity (Cat.colourPort ws₀ s c)) (.identity p))) ρ) (.cup p) vb o
        (vcat 1 (vone a) U) (vcat m U rU) :=
      paintOK_cup (fun i hi => by
        have hi' : i < m := hi
        simp only [vcat, rU]
        split_ifs <;> first | omega | (congr 1; omega))
        (fun _ _ => trivial) (fun _ => trivial)
    have hi : 𝐏𝐎 ρ (.tensor (.identity (Cat.colourPort ws₀ s c)) (.identity p)) (vb + nVars (CExpr.cup (S := Q.R.signature) p))
        (o + leafCount (CExpr.cup (S := Q.R.signature) p)) (fun j => vcat 1 (vone a) U (inLen ws (CExpr.cup (S := Q.R.signature) p) + j))
        (vcat 1 (vone a) U) := by
      have := paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ) (S := vcat 1 (vone a) U) (Tf := vone a) (Tg' := U) (g := .identity p) hactOne rfl
        (paintOK_identity (fun j hj => by rw [hcol] at hj; obtain rfl : j = 0 := by omega
                                          rfl) (fun _ _ => trivial) (fun _ => trivial))
        (paintOK_identity (fun j _ => by simp [vcat, inLen, hcol]) (fun _ _ => trivial) (fun _ => trivial))
        (vb := vb + nVars (CExpr.cup (S := Q.R.signature) p)) (o := o + leafCount (CExpr.cup (S := Q.R.signature) p))
      refine paintOK_congr_vec (fun j hj => ?_) (fun j _ => by simp [inLen]) this
      simp only [runTgt, lettersAt, List.length_map, List.length_range, hcol, vcat, vone]
    have := paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ) hactOne (by rfl) hc hi
    refine paintOK_congr_vec (fun j hj => ?_) (fun j _ => rfl) this
    simp only [runTgt, lettersAt, List.length_append, List.length_map, List.length_range, List.length_reverse] at hj ⊢
    rfl
  -- the second layer: the table between two identities of the port
  have h₂ : 𝐏𝐎 ρ (.tensor (.identity p) (.tensor (Cat.crossProgram ws₀ s c (p.1, !p.2)) (.identity p)))
      (vb + nVars (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p))))
      (o + leafCount (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p)))) W₁ W₂ := by
    have hl : ∀ ρ' vb' o', 𝐏𝐎 ρ' (CExpr.identity (S := Q.R.signature) p) vb' o' W₁ U := fun _ _ _ =>
      paintOK_identity (fun j hj => by simp only [W₁, vcat]; vtac)
        (fun _ _ => trivial) (fun _ => trivial)
    have hx : ∀ ρ' vb' o', 𝐏𝐎 ρ' (Cat.crossProgram ws₀ s c (p.1, !p.2)) vb' o' (fun j => W₁ (m + j)) (vcat 1 (vone b) rU) :=
      fun _ _ _ => paintOK_plusTable (by rw [hs, ht]; omega) (fun j h0 hj => by
        rw [ht] at hj
        simp only [W₁, vcat, vone, rU]; vtac)
    have hr : ∀ ρ' vb' o', 𝐏𝐎 ρ' (CExpr.identity (S := Q.R.signature) p) vb' o'
        (fun j => W₁ (m + (inLen ws (Cat.crossProgram ws₀ s c (p.1, !p.2)) + j))) U :=
      fun _ _ _ => paintOK_identity (fun j hj => by
          simp only [inLen, PlusCatalogue.crossProgram, hs, W₁, vcat, vone]; vtac)
        (fun _ _ => trivial) (fun _ => trivial)
    have hin := fun (ρ' : H) (vb' o' : ℕ) => paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ') (vb := vb') (o := o') (g := .identity p) hactOne rfl (hx _ _ _) (hr _ _ _)
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl) (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ) (f := .identity p) hactOne rfl (hl _ _ _) (paintOK_congr_vec (fun _ _ => rfl)
      (fun j _ => by simp only [inLen, ← hm]) (hin _ _ _)))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, PlusCatalogue.crossProgram, ht] at hj ⊢
    simp only [W₂, vcat]
    split_ifs <;> first | rfl | omega
  -- the third layer: the cap beside the colour and the port
  have h₃ : 𝐏𝐎 ρ (.tensor (.identity p) (.tensor (.identity (Cat.colourPort ws₀ s c)) (.cap p)))
      (vb + nVars (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p))) + nVars (CExpr.tensor (S := Q.R.signature) (.identity p) (.tensor (Cat.crossProgram ws₀ s c (p.1, !p.2))
          (.identity p))))
      (o + leafCount (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p))) + leafCount (CExpr.tensor (S := Q.R.signature) (.identity p)
          (.tensor (Cat.crossProgram ws₀ s c (p.1, !p.2)) (.identity p)))) W₂
      (vcat m U (vone b)) := by
    have hl : ∀ ρ' vb' o', 𝐏𝐎 ρ' (CExpr.identity (S := Q.R.signature) p) vb' o' W₂ U := fun _ _ _ =>
      paintOK_identity (fun j hj => by simp only [W₂, vcat]; vtac) (fun _ _ => trivial) (fun _ => trivial)
    have hcl : ∀ ρ' vb' o', 𝐏𝐎 ρ' (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s c)) vb' o' (fun j => W₂ (m + j))
        (vone b) := fun _ _ _ =>
      paintOK_identity (fun j hj => by
          rw [hcol] at hj
          obtain rfl : j = 0 := by omega
          simp only [W₂, vcat, vone]; vtac)
        (fun _ _ => trivial) (fun _ => trivial)
    have hcp : ∀ ρ' vb' o', 𝐏𝐎 ρ' (CExpr.cap (S := Q.R.signature) p) vb' o' (fun j => W₂ (m + (1 + j))) (vone b) :=
      fun _ _ _ => paintOK_cap (fun i hi => by
          have hi' : i < m := hi
          simp only [W₂, vcat, vone, rU]; vtac)
        (fun _ _ => trivial) (fun _ => trivial)
    have hin := fun (ρ' : H) (vb' o' : ℕ) => paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ') (vb := vb') (o := o') (g := .cap p) hactOne rfl (hcl _ _ _) (paintOK_congr_vec (fun _ _ => rfl)
      (fun j _ => by simp [inLen, hcol, Nat.add_comm]) (hcp _ _ _))
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl) (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ) (f := .identity p) hactOne rfl (hl _ _ _) (paintOK_congr_vec (fun _ _ => rfl)
      (fun j _ => by simp only [inLen, ← hm]) (hin _ _ _)))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, List.length_append, List.length_nil, hcol] at hj ⊢
    simp only [vcat, vone]
    split_ifs <;> first | rfl | omega
  exact paintOK_comp h₁ (paintOK_comp h₂ h₃)

end Cross

end SymPlGH.Paper.Section14Record
