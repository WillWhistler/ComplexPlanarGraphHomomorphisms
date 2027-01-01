module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintTree

/-!
# Colourings of the expansion of a detached node (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The crossing of a colour letter from the right with a string of ports takes `U ++ [a]` to `[a'] ++ U`
(`paintOK_crossLeftRev`). The expansion of a detached node of `D⁺` (`detachedPlusE`), whose inclusion, unit and
equality tensor of two legs take any colours and whose tree takes any colour at its source and the colours `Tq` at its
target, takes any colours at its source and `Tq` at its target (`paintOK_detachedPlusE`): the colour wires carry the
empty colour, and the rail and the identities of the ports pass the colours of the target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The number of letters of a list of ports.** -/
def portsLenW (ws : WordProgram) (L : List (ℕ × Bool)) : ℕ := (L.map fun p => (portWordAt ws p).length).sum

theorem portsLenW_reverse (ws : WordProgram) (L : List (ℕ × Bool)) : portsLenW ws L.reverse = portsLenW ws L := by
  simp [portsLenW, List.map_reverse, List.sum_reverse]

section Site

variable {Q : PlusData} {Cat : PlusCatalogue Q} {ws₀ : WordProgram} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)}

set_option hygiene false in
local notation "𝐏𝐎" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ _ => True)

theorem inLen_idPorts_gen (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) :
    ∀ L : List (ℕ × Bool), inLen ws (Cat.idPorts ws₀ L) = portsLenW ws L
  | [] => by simp [PlusCatalogue.idPorts, inLen, hemp, portsLenW]
  | [p] => by simp [PlusCatalogue.idPorts, inLen, portsLenW]
  | p :: q :: L => by
      have := inLen_idPorts_gen hemp (q :: L)
      simp only [PlusCatalogue.idPorts, inLen] at this ⊢
      rw [this]
      simp [portsLenW]

theorem length_runTgt_idPorts_gen (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) :
    ∀ (L : List (ℕ × Bool)) (o : ℕ), (runTgt ws (Cat.idPorts ws₀ L) o).length = portsLenW ws L
  | [], o => by simp [PlusCatalogue.idPorts, runTgt, lettersAt, hemp, portsLenW]
  | [p], o => by simp [PlusCatalogue.idPorts, runTgt, lettersAt, portsLenW]
  | p :: q :: L, o => by
      have := length_runTgt_idPorts_gen hemp (q :: L) (o + 1)
      simp only [PlusCatalogue.idPorts, runTgt, List.length_append] at this ⊢
      rw [show o + leafCount (CExpr.identity (S := Q.R.signature) p) = o + 1 from rfl, this]
      simp [portsLenW, lettersAt]

/-- The crossings of a colour letter with the ports of a list are in the catalogue. -/
def CrossLeftOK (s c : Bool) (L : List (ℕ × Bool)) : Prop :=
  ∀ q ∈ L, (portWordAt ws (Cat.catAddr ws₀ q.1 q.2 s c true, false)).length = (portWordAt ws q).length + 1 ∧
    (portWordAt ws (Cat.catAddr ws₀ q.1 q.2 s c false, false)).length = (portWordAt ws q).length + 1

theorem crossLeftRev_lens (s c : Bool) (hcol : (portWordAt ws (Cat.colourPort ws₀ s c)).length = 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) :
    ∀ L : List (ℕ × Bool), CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s c L →
      inLen ws (Cat.crossLeftRev ws₀ s c L) = portsLenW ws L + 1 ∧
        ∀ o, (runTgt ws (Cat.crossLeftRev ws₀ s c L) o).length = portsLenW ws L + 1
  | [], _ => ⟨by simp [PlusCatalogue.crossLeftRev, inLen, hcol, portsLenW],
      fun o => by simp [PlusCatalogue.crossLeftRev, runTgt, lettersAt, hcol, portsLenW]⟩
  | q :: rest, h => by
      have ih := crossLeftRev_lens s c hcol hemp rest (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
      have hq := h q List.mem_cons_self
      refine ⟨?_, fun o => ?_⟩
      · simp only [PlusCatalogue.crossLeftRev, inLen, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
        rw [inLen_idPorts_gen hemp, portsLenW_reverse, hq.1]
        simp [portsLenW]; omega
      · simp only [PlusCatalogue.crossLeftRev, runTgt, List.length_append]
        rw [ih.2]
        simp [lettersAt, portsLenW]; omega

/-- **The crossing of a colour letter from the right with a string of ports takes `U ++ [a]` to `[a'] ++ U`.** -/
theorem paintOK_crossLeftRev (hactOne : ∀ t, act t 1 = 1) (s c : Bool)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s c)).length = 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) :
    ∀ L : List (ℕ × Bool), CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s c L →
      ∀ (ρ : H) (vb o : ℕ) (U : ℕ → SiteColour) (a : SiteColour), ∃ a' : SiteColour,
        𝐏𝐎 ρ (Cat.crossLeftRev ws₀ s c L) vb o (vcat (portsLenW ws L) U (vone a)) (vcat 1 (vone a') U)
  | [], _, ρ, vb, o, U, a => ⟨a, paintOK_identity (fun j hj => by
      rw [hcol] at hj
      obtain rfl : j = 0 := by omega
      simp [vcat, vone, portsLenW]) (fun _ _ => trivial) (fun _ => trivial)⟩
  | q :: rest, h, ρ, vb, o, U, a => by
      have hrest : CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s c rest :=
        fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      have hq := h q List.mem_cons_self
      have hlens := crossLeftRev_lens s c hcol hemp rest hrest
      set nr := portsLenW ws rest with hnr
      set nq := (portWordAt ws q).length with hnq
      have hn : portsLenW ws (q :: rest) = nq + nr := by simp [portsLenW, hnr, hnq]
      rw [hn]
      let S : ℕ → SiteColour := vcat (nq + nr) U (vone a)
      let W : ℕ → SiteColour := vcat nr S (vcat 1 (vone a) (fun j => U (nr + j)))
      obtain ⟨a', ha'⟩ := paintOK_crossLeftRev hactOne s c hcol hemp rest hrest (permLift (outP (.identity q)) ρ)
        (vb + nVars (CExpr.tensor (S := Q.R.signature) (Cat.idPorts ws₀ rest.reverse) (Cat.crossLeft1 ws₀ s c q)))
        (o + leafCount (CExpr.tensor (S := Q.R.signature) (Cat.idPorts ws₀ rest.reverse) (Cat.crossLeft1 ws₀ s c q)))
        U a
      refine ⟨a', ?_⟩
      simp only [PlusCatalogue.crossLeftRev]
      refine paintOK_comp (W := W) ?_ ?_
      · -- the identities beside the crossing of the last port
        have hi : inLen ws (Cat.idPorts ws₀ rest.reverse) = nr := by
          rw [inLen_idPorts_gen hemp, portsLenW_reverse]
        refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
          (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
            (g := Cat.crossLeft1 ws₀ s c q) hactOne rfl
            (paintOK_idPorts Cat ws₀ hactOne rest.reverse _ vb o S S fun _ => rfl)
            (paintOK_plusTable (Tg := vcat 1 (vone a) (fun j => U (nr + j)))
              (by rw [hq.1, hq.2]; omega)
              (fun j h0 hj => by
                rw [hq.2] at hj
                rw [hi]
                simp only [S, vcat, vone]
                vtac)))
        rw [length_runTgt_idPorts_gen hemp, portsLenW_reverse]
      · -- the crossing of the rest beside the identity of the last port
        refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
          (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
            (g := .identity q) hactOne rfl
            (paintOK_congr_vec (fun _ _ => rfl) (fun j hj => by
                rw [hlens.1] at hj
                simp only [W, S, vcat, vone]
                vtac) ha')
            (paintOK_identity (Tg := fun j => U (nr + j)) (fun j hj => by
                rw [hlens.1]
                simp only [W, S, vcat, vone]
                vtac) (fun _ _ => trivial) (fun _ => trivial)))
        rw [hlens.2]
        simp only [runTgt, PlusCatalogue.crossLeftRev, lettersAt, List.length_append] at hj
        simp only [vcat, vone]
        vtac

/-- **The expansion of a detached node takes any colours at its source and the colours `Tq` at its target** (Lemma
14.47), when its inclusion, its unit and its equality tensor of two legs take any colours, its tree takes any
colour at its source and `Tq` at its target, and the crossing of the colour wire passes the ports. -/
theorem paintOK_detachedPlusE (hactOne : ∀ t, act t 1 = 1) (s : Bool) (incl one tm two : CExpr Q.R.signature)
    (Ys : List (ℕ × Bool))
    (hcolT : (portWordAt ws (Cat.colourPort ws₀ s true)).length = 1)
    (hcolF : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hYs : CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s false Ys.reverse)
    (htwoS : inLen ws two = 2) (htwoT : ∀ o, runTgt ws two o = [])
    (htmT : ∀ o, (runTgt ws tm o).length = portsLenW ws Ys)
    (ρ : H) (vb o : ℕ) (Tq : ℕ → SiteColour)
    (hincl : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour), 𝐏𝐎 ρ' incl vb' o' S' Tg')
    (hone : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour), 𝐏𝐎 ρ' one vb' o' S' Tg')
    (htwo : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour), 𝐏𝐎 ρ' two vb' o' S' Tg')
    (htm : ∀ S' : ℕ → SiteColour, 𝐏𝐎 (permLift (outP (.identity (Cat.colourPort ws₀ s false))) ρ) tm
      (vb + nVars incl + nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) + nVars one)
      (o + leafCount incl + leafCount (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)) +
        leafCount one) S' Tq)
    (S : ℕ → SiteColour) :
    𝐏𝐎 ρ (detachedPlusE Cat ws₀ s incl one tm two Ys) vb o S Tq := by
  have hYs' := (crossLeftRev_lens (Cat := Cat) (ws₀ := ws₀) (ws := ws) s false hcolF hemp Ys.reverse hYs)
  rw [portsLenW_reverse] at hYs'
  let bot : ℕ → SiteColour := fun _ => SiteColour.bot
  let n := portsLenW ws Ys
  -- the target block: the equality tensor beside the identities of the ports
  obtain ⟨a', hCL⟩ := paintOK_crossLeftRev (Cat := Cat) (ws₀ := ws₀) (T := T) (code := code) (inProgram := inProgram)
    (outP := outP) (X := X) (y := y) hactOne s false hcolF hemp Ys.reverse hYs ρ
    (vb + nVars incl + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s true))
      (.tensor (.comp one tm) (.identity (Cat.colourPort ws₀ s false)))) +
      nVars (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)))
    (o + leafCount incl + leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s true))
      (.tensor (.comp one tm) (.identity (Cat.colourPort ws₀ s false)))) +
      leafCount (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s true)))
    Tq SiteColour.bot
  rw [portsLenW_reverse] at hCL
  unfold detachedPlusE
  -- the colours between the layers
  let WA : ℕ → SiteColour := vcat 1 (vone SiteColour.bot) (vcat n Tq (vone SiteColour.bot))
  let WB : ℕ → SiteColour := vcat 1 (vone SiteColour.bot) (vcat 1 (vone a') Tq)
  refine paintOK_comp (W := bot) (hincl ρ vb o S bot) (paintOK_comp (W := WA) ?_ (paintOK_comp (W := WB) ?_ ?_))
  · -- the tree between the identities of the colour wires
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor (Sf := bot) (Tf := vone SiteColour.bot) (Sg := bot)
        (Tg' := vcat n Tq (vone SiteColour.bot))
        (paintOK_identity (fun _ _ => rfl) (fun _ _ => trivial) (fun _ => trivial))
        (paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
          (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
            (g := .identity (Cat.colourPort ws₀ s false)) hactOne rfl
            (paintOK_comp (W := bot) (hone _ _ _ bot bot) (htm bot))
            (paintOK_identity (Tg := vone SiteColour.bot) (fun _ _ => rfl) (fun _ _ => trivial) (fun _ => trivial))))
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
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := Cat.crossLeft ws₀ s false Ys) hactOne
        (by simp [PlusCatalogue.crossLeft, occFree_crossLeftRev])
        (paintOK_identity (Tg := vone SiteColour.bot) (fun j hj => by
            rw [hcolT] at hj
            obtain rfl : j = 0 := by omega
            rfl) (fun _ _ => trivial) (fun _ => trivial))
        (paintOK_congr_vec (fun _ _ => rfl) (fun j hj => by
            simp only [PlusCatalogue.crossLeft] at hj
            rw [hYs'.1] at hj
            simp only [WA, inLen, hcolT, vcat, vone]
            vtac) hCL))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, hcolT, PlusCatalogue.crossLeft,
      List.length_append] at hj ⊢
    simp only [WB, vcat, vone]
    vtac
  · -- the equality tensor of two legs beside the identities of the ports
    refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := Cat.idPorts ws₀ Ys) hactOne (occFree_idPorts Cat ws₀ Ys)
        (htwo _ _ _ WB bot)
        (paintOK_idPorts Cat ws₀ hactOne Ys _ _ _ _ Tq fun j => by
          rw [htwoS]
          simp only [WB, vcat, vone]
          vtac))
    rw [htwoT]
    simp only [List.length_nil, vcat]
    vtac

end Site

end SymPlGH.Paper.Section14Record
