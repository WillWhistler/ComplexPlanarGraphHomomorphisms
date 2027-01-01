module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodTree

/-!
# Colourings of the expansion of a detached node with good colours (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

The expansion of a detached node of `D⁺` (`detachedPlusE`) is coloured with colours good at their letters
(`paintOK_detachedPlusE_good`) when its inclusion is coloured with good colours from the given source colours to the
empty colours, its tree with good colours from any colours of a set `P` at its source to the colours `Tq` of `P` at its
target, its unit and its equality tensor of two legs with colours of `P` from any colours of `P`, and every colour of
`P` is good at the letters of the node outside the inclusion and the tree: the colour wires carry the empty colour, and
the rail and the identities of the ports pass the colours of the target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Gen

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)} {G : ℕ × ℕ → SiteColour → Prop}

/-- **A tensor product with an occurrence-free second arm is coloured by its arms**, with colours good at their
letters. -/
theorem paintOK_tensor_free_gen (hactOne : ∀ t, act t 1 = 1) {ρ : H} {f g : CExpr R₀.signature} {vb o : ℕ}
    {S Tf Tg' : ℕ → SiteColour} (hgo : OccFree g = true)
    (hf : PaintOK T code act inProgram outP X ws passes y G (permLift (outP g) ρ) f vb o S Tf)
    (hg : PaintOK T code act inProgram outP X ws passes y G ρ g (vb + nVars f) (o + leafCount f)
      (fun j => S (inLen ws f + j)) Tg') :
    PaintOK T code act inProgram outP X ws passes y G ρ (.tensor f g) vb o S (vcat (runTgt ws f o).length Tf Tg') :=
  paintOK_tensor hf hg (fun j hj => vcat_lt _ _ hj) (fun j => vcat_add _ _ _ _)
    (fun j _ => by
      rw [congrFun (armMove_occFree (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
        (ws := ws) hactOne f g hgo ρ y vb) j, SiteColour.push_one]) (fun _ => rfl)

end Gen

section Site

variable {Q : PlusData} {Cat : PlusCatalogue Q} {ws₀ : WordProgram} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)} {P : SiteColour → Prop} {Good : ℕ × ℕ → SiteColour → Prop}

set_option hygiene false in
local notation "𝐏𝐏" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ C => P C)
set_option hygiene false in
local notation "𝐏𝐆" => PaintOK T code act inProgram outP X ws (plusPasses ws) y Good

/-- **The expansion of a detached node is coloured with good colours** (Lemma 14.47), from the source colours
of its inclusion to the colours `Tq` of `P` at its target, when the inclusion is coloured with good colours to the
empty colours, the tree with good colours from any colours of `P` to `Tq`, the unit and the equality tensor of two
legs with colours of `P` from any colours of `P`, and every colour of `P` is good at the letters outside the inclusion
and the tree. -/
theorem paintOK_detachedPlusE_good (hactOne : ∀ t, act t 1 = 1) (s : Bool) (incl one tm two : CExpr Q.R.signature)
    (Ys : List (ℕ × Bool))
    (hcolT : (portWordAt ws (Cat.colourPort ws₀ s true)).length = 1)
    (hcolF : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hYs : CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s false Ys.reverse)
    (htwoS : inLen ws two = 2) (htwoT : ∀ o, runTgt ws two o = [])
    (htmT : ∀ o, (runTgt ws tm o).length = portsLenW ws Ys)
    (hbot : P SiteColour.bot) (hGbot : ∀ x, Good x SiteColour.bot)
    (ρ : H) (vb o : ℕ) (S Tq : ℕ → SiteColour) (hTq : ∀ j, P (Tq j))
    (hframe : ∀ (x : ℕ × ℕ) (C : SiteColour), o + leafCount incl ≤ x.1 →
      x.1 < o + leafCount (detachedPlusE Cat ws₀ s incl one tm two Ys) →
      ¬ (o + leafCount incl + 1 + leafCount one ≤ x.1 ∧ x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm) →
      P C → Good x C)
    (hincl : 𝐏𝐆 ρ incl vb o S (fun _ => SiteColour.bot))
    (hone : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour), (∀ j, P (S' j)) → (∀ j, P (Tg' j)) →
      𝐏𝐏 ρ' one vb' o' S' Tg')
    (htwo : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour), (∀ j, P (S' j)) → (∀ j, P (Tg' j)) →
      𝐏𝐏 ρ' two vb' o' S' Tg')
    (htm : ∀ S' : ℕ → SiteColour, (∀ j, P (S' j)) → 𝐏𝐆 (permLift (outP (.identity (Cat.colourPort ws₀ s false))) ρ) tm
      (vb + nVars incl + nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) + nVars one)
      (o + leafCount incl + leafCount (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) +
        leafCount one) S' Tq) :
    𝐏𝐆 ρ (detachedPlusE Cat ws₀ s incl one tm two Ys) vb o S Tq := by
  have hYs' := (crossLeftRev_lens (Cat := Cat) (ws₀ := ws₀) (ws := ws) s false hcolF hemp Ys.reverse hYs)
  rw [portsLenW_reverse] at hYs'
  let bot : ℕ → SiteColour := fun _ => SiteColour.bot
  let n := portsLenW ws Ys
  have hlc : leafCount (detachedPlusE Cat ws₀ s incl one tm two Ys) = leafCount incl + (1 + (leafCount one +
      leafCount tm) + 1) + (1 + leafCount (Cat.crossLeft ws₀ s false Ys)) + (leafCount two +
        leafCount (Cat.idPorts ws₀ Ys)) := by
    simp only [detachedPlusE, leafCount]; omega
  rw [hlc] at hframe
  -- the colourings of the pieces outside the inclusion and the tree
  have hA : ∀ (x : ℕ × ℕ) (C : SiteColour), o + leafCount incl ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one → P C → Good x C := fun x C h1 h2 hC =>
    hframe x C h1 (by omega) (by omega) hC
  have hB : ∀ (x : ℕ × ℕ) (C : SiteColour), o + leafCount incl + 1 + leafCount one + leafCount tm ≤ x.1 →
      x.1 < o + leafCount incl + (1 + (leafCount one + leafCount tm) + 1) + (1 + leafCount (Cat.crossLeft ws₀ s false Ys)) +
        (leafCount two + leafCount (Cat.idPorts ws₀ Ys)) → P C → Good x C := fun x C h1 h2 hC =>
    hframe x C (by omega) (by omega) (by omega) hC
  -- the target block: the equality tensor beside the identities of the ports
  have hCL := paintOK_crossLeftRev_pal (Cat := Cat) (ws₀ := ws₀) (T := T) (code := code) (inProgram := inProgram)
    (outP := outP) (X := X) (y := y) hbot hactOne s false hcolF hemp Ys.reverse hYs ρ
    (vb + nVars incl + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s true))
      (.tensor (.comp one tm) (.identity (Cat.colourPort ws₀ s false)))) +
      nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)))
    (o + leafCount incl + leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s true))
      (.tensor (.comp one tm) (.identity (Cat.colourPort ws₀ s false)))) +
      leafCount (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)))
    Tq SiteColour.bot hbot hTq
  rw [portsLenW_reverse] at hCL
  unfold detachedPlusE
  -- the colours between the layers
  let WA : ℕ → SiteColour := vcat 1 (vone SiteColour.bot) (vcat n Tq (vone SiteColour.bot))
  let WB : ℕ → SiteColour := vcat 1 (vone SiteColour.bot) (vcat 1 (vone SiteColour.bot) Tq)
  have hWA : ∀ j, P (WA j) := P_vcat (fun _ => hbot) (P_vcat hTq (fun _ => hbot))
  have hWB : ∀ j, P (WB j) := P_vcat (fun _ => hbot) (P_vcat (fun _ => hbot) hTq)
  refine paintOK_comp (W := bot) hincl (paintOK_comp (W := WA) ?_ (paintOK_comp (W := WB) ?_ ?_))
  · -- the tree between the identities of the colour wires
    have hid1 : 𝐏𝐆 (permLift (outP (.tensor (.comp one tm) (.identity (Cat.colourPort ws₀ s false)))) ρ)
        (.identity (Cat.colourPort ws₀ s true)) (vb + nVars incl) (o + leafCount incl) bot (vone SiteColour.bot) :=
      paintOK_identity (fun _ _ => rfl) (fun j _ => hA _ _ le_rfl (by simp only; omega) hbot) hGbot
    have hone' : 𝐏𝐆 (permLift (outP (.identity (Cat.colourPort ws₀ s false))) ρ) one (vb + nVars incl + nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)))
        (o + leafCount incl + leafCount (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true))) bot bot :=
      paintOK_mono (hone _ _ _ bot bot (fun _ => hbot) (fun _ => hbot)) (fun x h1 h2 C hC =>
        hA x C (by simp only [leafCount] at h1; omega) (by simp only [leafCount] at h2; omega) hC)
    have hcomp := paintOK_comp (W := bot) hone' (htm bot (fun _ => hbot))
    have hid2 : 𝐏𝐆 ρ (.identity (Cat.colourPort ws₀ s false))
        (vb + nVars incl + nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) +
          nVars (CExpr.comp one tm))
        (o + leafCount incl + leafCount (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) +
          leafCount (CExpr.comp one tm))
        (fun j => bot (inLen ws (CExpr.comp one tm) + j)) (vone SiteColour.bot) :=
      paintOK_identity (fun _ _ => rfl) (fun j _ => hB _ _ (by simp only [leafCount]; omega)
        (by simp only [leafCount]; omega) hbot) hGbot
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor (Sf := bot) (Tf := vone SiteColour.bot) (Sg := bot)
        (Tg' := vcat n Tq (vone SiteColour.bot)) hid1
        (paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
          (paintOK_tensor_free_gen (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
            (g := .identity (Cat.colourPort ws₀ s false)) hactOne rfl hcomp hid2))
        (Tg := vcat 1 (vone SiteColour.bot) (vcat n Tq (vone SiteColour.bot)))
        (fun j hj => ?_) (fun j => ?_) (fun _ _ => rfl) (fun _ => rfl))
    · rfl
    · simp only [runTgt, lettersAt, List.length_map, List.length_range] at hj ⊢
      rw [htmT, ← show n = portsLenW ws Ys from rfl]
    · simp only [runTgt, lettersAt, List.length_map, List.length_range, hcolT] at hj
      simp only [vcat, vone]; vtac
    · simp only [runTgt, lettersAt, List.length_map, List.length_range, hcolT]
      exact vcat_add _ _ _ _
  · -- the crossing of the colour wire with the ports
    refine paintOK_mono (paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := Cat.crossLeft ws₀ s false Ys) hactOne
        (by simp [PlusCatalogue.crossLeft, occFree_crossLeftRev])
        (paintOK_identity_pal hbot (Tg := vone SiteColour.bot) (fun j hj => by
            rw [hcolT] at hj
            obtain rfl : j = 0 := by omega
            rfl) hWA)
        (paintOK_congr_vec_good (fun _ _ => rfl) (fun j hj => by
            simp only [PlusCatalogue.crossLeft] at hj
            rw [hYs'.1] at hj
            simp only [WA, inLen, hcolT, vcat, vone]
            vtac) hCL))) (fun x h1 h2 C hC => hB x C (by simp only [leafCount] at h1 ⊢; omega)
              (by simp only [leafCount] at h2 ⊢; omega) hC)
    simp only [runTgt, lettersAt, List.length_map, List.length_range, hcolT, PlusCatalogue.crossLeft,
      List.length_append] at hj ⊢
    simp only [WB, vcat, vone]
    vtac
  · -- the equality tensor of two legs beside the identities of the ports
    refine paintOK_mono (paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := Cat.idPorts ws₀ Ys) hactOne (occFree_idPorts Cat ws₀ Ys)
        (htwo _ _ _ WB bot hWB (fun _ => hbot))
        (paintOK_idPorts_pal hbot hactOne Ys _ _ _ _ Tq (fun j => by
          rw [htwoS]
          simp only [WB, vcat, vone]
          vtac) (fun j => hWB _)))) (fun x h1 h2 C hC => hB x C (by simp only [leafCount] at h1 ⊢; omega)
            (by simp only [leafCount] at h2 ⊢; omega) hC)
    rw [htwoT]
    simp only [List.length_nil, vcat]
    vtac

end Site

end SymPlGH.Paper.Section14Record
