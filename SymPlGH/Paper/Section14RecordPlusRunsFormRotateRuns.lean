module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateShape
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotMap

/-!
# The runs of the new letters of the map of a rotated form

The map of a rotated form `X₁ ; (X₂ ; (X₃ ; Z))` (`PlusCatalogue.rotMapE`) is, rebracketed, the prefix
`T = X₁ ; X₂` (the wires, the cup and the two sides) before `R = X₃ ; Z` (the old map between identities, and the cap).
The new letters of `T` run along the paths of the wires (from the simulation of the sides with the letters of the ports
new, `pathFacts`), and those of `R` are the new letters of the old map, whose runs have two ends and one start. So the
runs of the new letters of the map of the rotated form have two ends and one start (`rotMap_runsShape`,
`RunsShape.prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Flags

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem mem_lettersAt_false {o m : ℕ} {vb : (ℕ × ℕ) × Bool} (h : vb ∈ lettersAt o m false) : vb.2 = false := by
  simp only [lettersAt, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h; rfl

theorem idPorts_src_flag : ∀ (L : List (ℕ × Bool)) (o : ℕ), ∀ vb ∈ runSrc (Cat.plusProgram ws) (Cat.idPorts ws L) o,
    vb.2 = false
  | [], _, _, h => mem_lettersAt_false h
  | [_], _, _, h => mem_lettersAt_false h
  | _ :: b :: L, o, vb, h => by
    change vb ∈ runSrc _ (CExpr.identity _) o ++ runSrc _ (Cat.idPorts ws (b :: L)) (o + 1) at h
    rcases List.mem_append.mp h with h | h
    · exact mem_lettersAt_false h
    · exact idPorts_src_flag (b :: L) (o + 1) vb h

end Flags

section Runs

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The runs of the new letters of the map of a rotated form** have two ends and one start (see the head of the
file). -/
theorem rotMap_runsShape {xJ x G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)} {wT : ℕ}
    {st : ℕ → Bool} {bG : ℕ × ℕ → ℕ × ℕ} {NG : ℕ × ℕ → Prop}
    (gR : RunSim (Cat.plusProgram ws) G (Cat.idPorts ws (dualPorts Pp)) bG NG (fun _ => False))
    (gS : (runSrc (Cat.plusProgram ws) G 0).map (keepP NG) =
      List.replicate (Cat.portsLen ws Lw) false ++ List.replicate (Cat.portsLen ws (dualPorts Pp)) true)
    (gT : (runTgt (Cat.plusProgram ws) G 0).map (keepP NG) =
      List.replicate (Cat.portsLen ws (dualPorts Pp)) true ++ List.replicate wT false)
    {bG' : ℕ × ℕ → ℕ × ℕ} {NG' : ℕ × ℕ → Prop} {BG : CExpr P.R.signature}
    (gP : RunSim (Cat.plusProgram ws) G BG bG' NG' (fun _ => False)) (iG : IdLike (Cat.plusProgram ws) BG)
    (cG : Compl (Cat.plusProgram ws) G NG NG') (lsG : (runSrc (Cat.plusProgram ws) BG 0).length = Cat.portsLen ws Lw)
    (hGm : markers G = [])
    {bX : ℕ × ℕ → ℕ × ℕ} {NX NXc : ℕ × ℕ → Prop} (hX : RunSim (Cat.plusProgram ws) xJ x bX NX NXc)
    (hXs : RunsShape (Cat.plusProgram ws) xJ NX st)
    (hwT : (runSrc (Cat.plusProgram ws) xJ 0).length = wT)
    (hsrcJ : ∀ vb ∈ runSrc (Cat.plusProgram ws) xJ 0, NX vb.1)
    (htJ : ∀ vb ∈ runTgt (Cat.plusProgram ws) xJ 0, ¬ NX vb.1)
    (hJf : ∀ vb ∈ runSrc (Cat.plusProgram ws) xJ 0, vb.2 = false)
    (hJnd : ((runSrc (Cat.plusProgram ws) xJ 0).map Prod.fst).Nodup) :
    RunsShape (Cat.plusProgram ws) (Cat.rotMapE ws xJ G Lw Pp Rest) (Cat.rotMapNew ws xJ G Lw Pp NG NX) st := by
  set W := Cat.plusProgram ws
  set Q := dualPorts Pp
  have hQP : Cat.portsLen ws Q = Cat.portsLen ws Pp := portsLen_dualPorts Cat ws Pp
  set U := Cat.cupPorts ws Q
  set IQ := Cat.idPorts ws Q
  set IP := Cat.idPorts ws Pp
  set ILw := Cat.idPorts ws Lw
  set Z := Cat.rotZ ws Pp Rest
  set X₁ := CExpr.tensor ILw U
  set X₂ := CExpr.tensor G IP
  set Mid := CExpr.tensor IQ (.tensor xJ IP)
  -- the runs of the old map between identities, and the cap after them
  have S3 := RunSim.tensor (RunSim.refl (W := W) IQ) (RunSim.tensor hX (RunSim.refl (W := W) IP))
  have ntA : ∀ vb ∈ runTgt W Mid 0, ¬ rotMidNew IQ xJ NX vb.1 :=
    tgt_tensor_not_new _ _ (not_false_tgt IQ) (tgt_tensor_not_new _ _ htJ (not_false_tgt IP))
  have hZm : markers Z = [] := markers_tensor_nil (markers_capPorts Pp) (markers_idPorts _)
  have hRs : RunsShape W (.comp Mid Z) (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False)) st :=
    RunsShape.compSuffix (RunsShape.tensor (RunsShape.none IQ st) (RunsShape.tensor hXs (RunsShape.none IP st)))
      S3.closedA ntA hZm
  -- the closure of the new letters of `R`
  have hNR : ∀ a b, JoinsAt W (.comp Mid Z) 0 a b →
      (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False) a ↔
        newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False) b) := by
    intro a b hab
    rcases joinsAt_comp0 Mid Z hab with ⟨h1, h2, hj⟩ | ⟨h1, h2, -⟩ | ⟨k, α, β, y₀, hx', -, rfl⟩
    · rw [newC_lt h1, newC_lt h2]; exact S3.closedA a b hj
    · rw [← shiftL_unshiftL h1, ← shiftL_unshiftL h2, newC_shift, newC_shift]
    · have hl := letterAt_range (runTgt_letter (ws := W) Mid 0 _ (List.mem_of_getElem? hx'))
      rw [newC_lt (by simpa using hl.2), newC_shift]
      exact ⟨fun h => ntA _ (List.mem_of_getElem? hx') h, False.elim⟩
  -- the sides against the identities, and the wires
  have S1 := RunSim.padL ILw (RunSim.refl (W := W) U)
  have S2 := RunSim.tensor gR (RunSim.refl (W := W) IP)
  have p12 : (runTgt W X₁ 0).map (keepP (newC (leafCount ILw) (fun _ => True) (fun _ => False))) =
      (runSrc W X₂ 0).map (keepP (newC (leafCount G) NG (fun _ => False))) := by
    rw [keep_tgt_tensor0, keep_all_new, keep_cupPorts Q, length_runTgt_idPorts', keep_src_tensor0, gS,
      keep_runSrc_idPorts', show 2 * Cat.portsLen ws Q = Cat.portsLen ws Q + Cat.portsLen ws Pp by omega,
      List.replicate_add, List.append_assoc]
  have p12B : (runTgt W U 0).map (keepP (fun _ => False)) =
      (runSrc W (Cat.rotIds ws Q Pp) 0).map (keepP (newC (leafCount IQ) (fun _ => False) (fun _ => False))) := by
    rw [newC_false_false, keep_cupPorts Q, keep_map_all (fun _ _ => id), runSrc_rotIds, List.length_append,
      List.length_map, length_runSrc_idPorts', length_runSrc_idPorts']
    congr 1; omega
  have ST := RunSim.comp S1 S2 p12 p12B
  -- the paths of the wires through `T`
  have P1 := RunSim.padR U (RunSim.refl (W := W) ILw)
  have P2 := RunSim.padR IP gP
  have kSG : (runSrc W G 0).map (keepP NG') =
      List.replicate (Cat.portsLen ws Lw) true ++ List.replicate (Cat.portsLen ws Q) false := by
    rw [keep_compl cG (fun vb hvb => runSrc_letter (ws := W) _ 0 vb hvb),
      show (runSrc W G 0).map (fun vb => !keepP NG vb) = ((runSrc W G 0).map (keepP NG)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], gS]
    simp
  have pp : (runTgt W X₁ 0).map (keepP (newC (leafCount ILw) (fun _ => False) (fun _ => True))) =
      (runSrc W X₂ 0).map (keepP (newC (leafCount G) NG' (fun _ => True))) := by
    rw [keep_tgt_tensor0, keep_src_tensor0, keep_all_new, keep_all_new, keep_runTgt_idPorts', kSG,
      length_runSrc_idPorts', length_runTgt_cupPorts' Q,
      show 2 * Cat.portsLen ws Q = Cat.portsLen ws Q + Cat.portsLen ws Pp by omega, List.replicate_add,
      List.append_assoc, hQP]
  have ppB : (runTgt W ILw 0).map (keepP (fun _ => False)) = (runSrc W BG 0).map (keepP (fun _ => False)) := by
    rw [keep_runTgt_idPorts', keep_map_all (fun _ _ => id), lsG]
  have PC := RunSim.comp P1 P2 pp ppB
  simp only [newC_false_false] at PC
  obtain ⟨pa, pal⟩ := RunSim.absorbId (idLike_idPorts (Cat := Cat) (ws := ws) Lw) (B := BG)
    (by rw [length_runTgt_idPorts', lsG])
  have PT := RunSim.trans PC pa pal
  have cT : Compl W (.comp X₁ X₂) (newC (leafCount X₁) (newC (leafCount ILw) (fun _ => True) (fun _ => False))
      (newC (leafCount G) NG (fun _ => False)))
      (newC (leafCount X₁) (newC (leafCount ILw) (fun _ => False) (fun _ => True))
        (newC (leafCount G) NG' (fun _ => True))) :=
    Compl.comp (Compl.tensor (compl_true_false _) (compl_false_true _)) (Compl.tensor cG (compl_false_true _))
  obtain ⟨f1, f2, f3, f4⟩ := pathFacts PT iG cT
  -- the source of `T`
  have srcT : ∀ vb ∈ runSrc W (.comp X₁ X₂) 0, vb ∈ runSrc W ILw 0 := by
    intro vb hvb
    change vb ∈ runSrc W ILw 0 ++ runSrc W U (0 + _) at hvb
    rw [show runSrc W U (0 + leafCount ILw) = [] from runSrc_cupPorts Cat ws Q _, List.append_nil] at hvb
    exact hvb
  have hTs : ∀ vb ∈ runSrc W (.comp X₁ X₂) 0, vb.2 = false := fun vb hvb =>
    idPorts_src_flag Lw 0 vb (srcT vb hvb)
  have hTsN : ∀ vb ∈ runSrc W (.comp X₁ X₂) 0, newC (leafCount X₁)
      (newC (leafCount ILw) (fun _ => True) (fun _ => False)) (newC (leafCount G) NG (fun _ => False)) vb.1 := by
    intro vb hvb
    have h := srcT vb hvb
    have hl := letterAt_range (runSrc_letter (ws := W) ILw 0 _ h)
    rw [newC_lt (show vb.1.1 < leafCount X₁ by show vb.1.1 < leafCount ILw + leafCount U; simp at hl; omega),
      newC_lt (by simpa using hl.2)]
    trivial
  -- the pattern at the join of `T` and `R`
  have hpat : (runTgt W (.comp X₁ X₂) 0).map (keepP (newC (leafCount X₁)
      (newC (leafCount ILw) (fun _ => True) (fun _ => False)) (newC (leafCount G) NG (fun _ => False)))) =
      (runSrc W (.comp Mid Z) 0).map (keepP (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False))) := by
    rw [keep_tgt_comp0, keep_tgt_tensor0, gT, keep_runTgt_idPorts', keep_src_comp0, rotMidNew, keep_src_tensor0,
      keep_src_tensor0, keep_runSrc_idPorts', keep_runSrc_idPorts', keep_map_none hsrcJ, hwT, hQP]
    simp [List.append_assoc]
  -- the new letters of the source of `R`
  have srcR : runSrc W (.comp Mid Z) 0 = runSrc W IQ 0 ++ ((runSrc W xJ 0).map (shiftLB (leafCount IQ)) ++
      (runSrc W IP 0).map (shiftLB (leafCount IQ + leafCount xJ))) := by
    change runSrc W IQ 0 ++ (runSrc W xJ (0 + _) ++ runSrc W IP (0 + _ + leafCount xJ)) = _
    rw [runSrc_at xJ, runSrc_at IP]; simp
  have newR : ∀ {y : ℕ × ℕ}, newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False) y →
      leafCount IQ ≤ y.1 ∧ y.1 < leafCount IQ + leafCount xJ := by
    intro y hy
    by_cases h1 : y.1 < leafCount Mid
    · rw [newC_lt h1] at hy
      unfold rotMidNew at hy
      by_cases h2 : y.1 < leafCount IQ
      · rw [newC_lt h2] at hy; exact hy.elim
      · rw [← shiftL_unshiftL (not_lt.mp h2), newC_shift] at hy
        by_cases h3 : (unshiftL (leafCount IQ) y).1 < leafCount xJ
        · simp only [unshiftL] at h3; exact ⟨not_lt.mp h2, by omega⟩
        · rw [← shiftL_unshiftL (not_lt.mp h3), newC_shift] at hy; exact hy.elim
    · rw [← shiftL_unshiftL (not_lt.mp h1), newC_shift] at hy; exact hy.elim
  have srcQlt : ∀ vb ∈ runSrc W IQ 0, vb.1.1 < leafCount IQ := fun vb hvb => by
    have := letterAt_range (runSrc_letter (ws := W) IQ 0 _ hvb); simpa using this.2
  have srcJlt : ∀ vb ∈ runSrc W xJ 0, vb.1.1 < leafCount xJ := fun vb hvb => by
    have := letterAt_range (runSrc_letter (ws := W) xJ 0 _ hvb); simpa using this.2
  -- a new place of the source of `R` is a place of the source of `x_J`, moved
  have placeR : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W (.comp Mid Z) 0)[k]? = some (y, b) →
      newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False) y →
      ∃ j, k = (runSrc W IQ 0).length + j ∧ (runSrc W xJ 0)[j]? = some (unshiftL (leafCount IQ) y, b) := by
    intro k y b hk hy
    obtain ⟨hy1, hy2⟩ := newR hy
    rw [srcR] at hk
    by_cases h1 : k < (runSrc W IQ 0).length
    · rw [List.getElem?_append_left h1] at hk
      have := srcQlt _ (List.mem_of_getElem? hk); simp at this; omega
    · rw [List.getElem?_append_right (not_lt.mp h1)] at hk
      by_cases h2 : k - (runSrc W IQ 0).length < ((runSrc W xJ 0).map (shiftLB (leafCount IQ))).length
      · rw [List.getElem?_append_left h2, List.getElem?_map] at hk
        cases h : (runSrc W xJ 0)[k - (runSrc W IQ 0).length]? with
        | none => rw [h] at hk; cases hk
        | some vb =>
          rw [h] at hk
          simp only [Option.map_some, Option.some.injEq, shiftLB] at hk
          refine ⟨k - (runSrc W IQ 0).length, by omega, ?_⟩
          rw [h]
          simp only [Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          simp [unshiftL, shiftL]
      · rw [List.getElem?_append_right (not_lt.mp h2), List.getElem?_map] at hk
        cases h : (runSrc W IP 0)[k - (runSrc W IQ 0).length - ((runSrc W xJ 0).map (shiftLB (leafCount IQ))).length]?
          with
        | none => rw [h] at hk; cases hk
        | some vb =>
          rw [h] at hk
          simp only [Option.map_some, Option.some.injEq, shiftLB] at hk
          have := congrArg (fun v => v.1.1) hk
          simp only [shiftL] at this
          omega
  have hRf : ∀ vb ∈ runSrc W (.comp Mid Z) 0,
      newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False) vb.1 → vb.2 = false := by
    intro vb hvb hn
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
    obtain ⟨j, -, hj⟩ := placeR (y := vb.1) (b := vb.2) (by rw [hk]) hn
    exact hJf (unshiftL (leafCount IQ) vb.1, vb.2) (List.mem_of_getElem? hj)
  have hRnd : ∀ (k k' : ℕ) (y : ℕ × ℕ) (a a' : Bool), (runSrc W (.comp Mid Z) 0)[k]? = some (y, a) →
      (runSrc W (.comp Mid Z) 0)[k']? = some (y, a') →
      newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False) y → k = k' := by
    intro k k' y a a' hk hk' hn
    obtain ⟨j, rfl, hj⟩ := placeR hk hn
    obtain ⟨j', rfl, hj'⟩ := placeR hk' hn
    have e1 : ((runSrc W xJ 0).map Prod.fst)[j]? = some (unshiftL (leafCount IQ) y) := by
      rw [List.getElem?_map, hj]; rfl
    have e2 : ((runSrc W xJ 0).map Prod.fst)[j']? = some (unshiftL (leafCount IQ) y) := by
      rw [List.getElem?_map, hj']; rfl
    rw [nodup_getElem?_inj_pair hJnd e1 e2]
  have hTm : markers (CExpr.comp X₁ X₂) = [] :=
    markers_comp_nil (markers_tensor_nil (markers_idPorts Lw) (markers_cupPorts Q))
      (markers_tensor_nil hGm (markers_idPorts Pp))
  have hpre := RunsShape.prefix hRs hNR ST.closedA hpat hTm hTs hTsN f1 f2 f3 f4 hRf hRnd
  have hcon := RunsShape.congr_a (sameRuns_assoc (W := W) X₁ X₂ (.comp Mid Z)) hpre
  have e := newC_assoc (leafCount X₁) (leafCount X₂) (newC (leafCount ILw) (fun _ => True) (fun _ => False))
    (newC (leafCount G) NG (fun _ => False)) (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False))
  unfold PlusCatalogue.rotMapNew
  rw [show newC (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))))
      (newC (leafCount (Cat.idPorts ws Lw)) (fun _ => True) (fun _ => False))
      (newC (leafCount (CExpr.tensor G (Cat.idPorts ws Pp))) (newC (leafCount G) NG (fun _ => False))
        (newC (leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp))))
          (newC (leafCount (Cat.idPorts ws (dualPorts Pp))) (fun _ => False)
            (newC (leafCount xJ) NX (fun _ => False))) (fun _ => False))) =
    newC (leafCount X₁) (newC (leafCount ILw) (fun _ => True) (fun _ => False))
      (newC (leafCount X₂) (newC (leafCount G) NG (fun _ => False))
        (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False))) from rfl, e]
  exact hcon

end Runs

end SymPlGH.Paper.Section14Record
