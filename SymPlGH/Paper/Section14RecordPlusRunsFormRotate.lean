module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateRuns
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes
public import SymPlGH.Paper.Section14RecordPlusRunsFormNC

/-!
# The runs of the stored form of a rotation (Lemma 14.39, `A rotation, and the stored forms`)

The rotation of a node with a stored base-vector form writes the map of the rotated form (`.rotMap`, expanded by
`PlusCatalogue.rotMapE`) and the rotated node (`.rotate`, expanded by `PlusCatalogue.rotE`). When the runs of the old map
`x_J` against the old node `x` are known (`FormRunsX`) and the two sides are transports past the ports of the rotated
string (`PlusCatalogue.SideSimP`), the runs of the new map against the new node follow (`formRunsX_rotate`): the
simulations of the runs and of the occurrences (`rotMap_sim`), the ends and starts of the runs of the new letters
(`rotMap_runsShape`), and the markers, all in `x_J`, those of `x` moved. The codes of the markers stay
(`codesAt_rotMapE`, `codesAt_rotE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Parts

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem shiftL_shiftL (a b : ℕ) (v : ℕ × ℕ) : shiftL a (shiftL b v) = shiftL (b + a) v := by
  simp [shiftL]; omega

theorem codesAt_eq_markers {n : ℕ} {S : CouponSignature n} (c : CExpr S) :
    codesAt c 0 = (markers c).map (fun e => e.2.1) := by
  unfold codesAt markers
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  intro e _
  rcases e with ⟨o, d⟩
  cases d <;> simp [mcode]

variable {xJ x G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)}

/-- The markers of the map of a rotated form: those of the old map, moved. -/
theorem mem_markers_rotMapE (hGm : markers G = []) {e : ℕ × ℕ × (ℕ × Bool)} :
    e ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest) ↔ ∃ e' ∈ markers xJ,
      e = (e'.1 + (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
        leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))), e'.2) := by
  have hm : markers (Cat.rotMapE ws xJ G Lw Pp Rest) = (markers xJ).map fun e' =>
      (e'.1 + (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
        leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))), e'.2) := by
    unfold PlusCatalogue.rotMapE
    rw [markers_comp, markers_comp, markers_comp, markers_tensor, markers_tensor, markers_tensor, markers_tensor,
      markers_tensor, markers_idPorts, markers_cupPorts, hGm, markers_idPorts, markers_idPorts, markers_capPorts,
      markers_idPorts]
    simp [List.map_map, Function.comp_def, Nat.add_assoc]
    intro a b c; constructor <;> intro _ <;> omega
  rw [hm, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩; exact ⟨e', he', rfl⟩
  · rintro ⟨e', he', rfl⟩; exact ⟨e', he', rfl⟩

/-- The markers of the rotated node: those of the old node, moved. -/
theorem mem_markers_rotE {e : ℕ × ℕ × (ℕ × Bool)} :
    e ∈ markers (Cat.rotE ws x Pp Rest) ↔ ∃ e' ∈ markers x,
      e = (e'.1 + (leafCount (Cat.cupPorts ws (dualPorts Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))), e'.2) := by
  have hm : markers (Cat.rotE ws x Pp Rest) = (markers x).map fun e' =>
      (e'.1 + (leafCount (Cat.cupPorts ws (dualPorts Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))), e'.2) := by
    unfold PlusCatalogue.rotE
    rw [markers_comp, markers_comp, markers_tensor, markers_tensor, markers_tensor, markers_cupPorts,
      markers_idPorts, markers_idPorts, markers_capPorts, markers_idPorts]
    simp [List.map_map, Function.comp_def]
    intro a b c; constructor <;> intro _ <;> omega
  rw [hm, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩; exact ⟨e', he', rfl⟩
  · rintro ⟨e', he', rfl⟩; exact ⟨e', he', rfl⟩

/-- **The codes of the map of a rotated form are those of the old map.** -/
theorem codesAt_rotMapE (hGm : markers G = []) :
    codesAt (Cat.rotMapE ws xJ G Lw Pp Rest) 0 = codesAt xJ 0 := by
  rw [codesAt_eq_markers, codesAt_eq_markers]
  unfold PlusCatalogue.rotMapE
  rw [markers_comp, markers_comp, markers_comp, markers_tensor, markers_tensor, markers_tensor, markers_tensor,
    markers_tensor, markers_idPorts, markers_cupPorts, hGm, markers_idPorts, markers_idPorts, markers_capPorts,
    markers_idPorts]
  simp [List.map_map, Function.comp_def]

/-- **The codes of the rotated node are those of the old node.** -/
theorem codesAt_rotE : codesAt (Cat.rotE ws x Pp Rest) 0 = codesAt x 0 := by
  rw [codesAt_eq_markers, codesAt_eq_markers]
  unfold PlusCatalogue.rotE
  rw [markers_comp, markers_comp, markers_tensor, markers_tensor, markers_tensor, markers_cupPorts,
    markers_idPorts, markers_idPorts, markers_capPorts, markers_idPorts]
  simp [List.map_map, Function.comp_def]

end Parts

section Backs

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
variable {xJ x G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)} {bG bX : ℕ × ℕ → ℕ × ℕ}

/-- The map of the letters of the map of a rotated form, at the old map: the old map of letters, moved. -/
theorem rotMapBack_mid {z : ℕ × ℕ} (hz : z.1 < leafCount xJ) :
    Cat.rotMapBack ws xJ x G Lw Pp Rest bG bX
      (shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
        leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z) =
      shiftL (leafCount (Cat.cupPorts ws (dualPorts Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) (bX z) := by
  have e : shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
      leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z =
      shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))))
        (shiftL (leafCount (CExpr.tensor G (Cat.idPorts ws Pp))) (shiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) z)) := by
    simp [shiftL]; omega
  rw [e]
  unfold PlusCatalogue.rotMapBack
  rw [backC_shift, Function.comp_apply, backC_shift,
    backC_lt (show (shiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) z).1 <
      leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp))) by
        simp only [shiftL, leafCount]; omega),
    backC_shift, backC_lt hz]
  simp only [absorbBack, shiftL_fst_ge, unshiftL_shiftL]
  ext <;> simp [shiftL] <;> omega

/-- The map of the letters of the map of a rotated form, at the cap and the identities after it. -/
theorem rotMapBack_cap (z : ℕ × ℕ) :
    Cat.rotMapBack ws xJ x G Lw Pp Rest bG bX
      (shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
        leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) +
        leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp)))) z) =
      shiftL (leafCount (Cat.cupPorts ws (dualPorts Pp)) +
        leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor x (Cat.idPorts ws Pp)))) z := by
  have e : shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
      leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) +
      leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp)))) z =
      shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))))
        (shiftL (leafCount (CExpr.tensor G (Cat.idPorts ws Pp)))
          (shiftL (leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp)))) z)) := by
    simp [shiftL]; omega
  rw [e]
  unfold PlusCatalogue.rotMapBack
  rw [backC_shift, Function.comp_apply, backC_shift, backC_shift]
  simp only [absorbBack, id]
  rw [if_neg (by simp only [shiftL]; omega), unshiftL_shiftL, shiftL_shiftL, Nat.add_comm]

end Backs

section News

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
variable {xJ x G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)}

theorem rotMapNew_mid {NG NX : ℕ × ℕ → Prop} {z : ℕ × ℕ} (hz : z.1 < leafCount xJ) :
    Cat.rotMapNew ws xJ G Lw Pp NG NX
      (shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
        leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z) ↔ NX z := by
  have e : shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
      leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z =
      shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))))
        (shiftL (leafCount (CExpr.tensor G (Cat.idPorts ws Pp))) (shiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) z)) := by
    simp [shiftL]; omega
  rw [e]
  unfold PlusCatalogue.rotMapNew
  rw [newC_shift, newC_shift, newC_lt (show (shiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) z).1 <
      leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp))) by
        simp only [shiftL, leafCount]; omega), newC_shift, newC_lt hz]

theorem rotNodeNew_mid {NXc : ℕ × ℕ → Prop} {z : ℕ × ℕ} (hz : z.1 < leafCount x) :
    Cat.rotNodeNew ws x Pp NXc
      (shiftL (leafCount (Cat.cupPorts ws (dualPorts Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z) ↔ NXc z := by
  have e : shiftL (leafCount (Cat.cupPorts ws (dualPorts Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z =
      shiftL (leafCount (Cat.cupPorts ws (dualPorts Pp))) (shiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) z) := by
    simp [shiftL]; omega
  rw [e]
  unfold PlusCatalogue.rotNodeNew PlusCatalogue.rotMidNewC
  rw [newC_shift, newC_lt (show (shiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) z).1 <
      leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor x (Cat.idPorts ws Pp))) by
        simp only [shiftL, leafCount]; omega), newC_shift, newC_lt hz]

/-- A letter of the old map is a letter of the map of the rotated form, moved. -/
theorem letterAt_rotMapE_mid {z : ℕ × ℕ} (hz : LetterAt (Cat.plusProgram ws) xJ 0 z) :
    LetterAt (Cat.plusProgram ws) (Cat.rotMapE ws xJ G Lw Pp Rest)
      0 (shiftL (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))) +
        leafCount (CExpr.tensor G (Cat.idPorts ws Pp)) + leafCount (Cat.idPorts ws (dualPorts Pp))) z) := by
  have hzl : z.1 < leafCount xJ := by have := letterAt_range hz; simpa using this.2
  unfold PlusCatalogue.rotMapE
  refine (runLetter_comp0 _ _ _ _).mpr (.inr ⟨by simp [shiftL]; omega, ?_⟩)
  refine (runLetter_comp0 _ _ _ _).mpr (.inr ⟨by simp [shiftL]; omega, ?_⟩)
  refine (runLetter_comp0 _ _ _ _).mpr (.inl ⟨by simp [shiftL, leafCount]; omega, ?_⟩)
  refine (runLetter_tensor0 _ _ _).mpr (.inr ⟨by simp [shiftL]; omega, ?_⟩)
  refine (runLetter_tensor0 _ _ _).mpr (.inl ⟨by simp [shiftL]; omega, ?_⟩)
  have key : ∀ w, w = z → RunLetter (Cat.plusProgram ws) xJ w := fun w hw => hw ▸ hz
  apply key
  ext <;> simp [shiftL] <;> omega

end News

section Main

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs of the stored form of a rotation** (see the head of the file): from the runs of the old map `x_J`
against the old node `x`, the runs of the map of the rotated form against the rotated node. -/
theorem formRunsX_rotate {r : Record} {xJ x G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)}
    {wT : ℕ}
    (hG : Cat.SideSimP r.program G (dualPorts Pp) (Cat.portsLen r.program Lw) wT (Cat.flatAddr r.program)
      (fun q => q < r.program.length ∧ 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
      (fun q => q < r.program.length ∧ ¬ Record.SharedLeaf K r q))
    (hGm : markers G = []) (hLw : ∀ a ∈ Lw, ∃ l ∈ Cat.letters, a = Cat.bentLeafPort r.program l)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r xJ x back fwd bBack bFwd NewM NewC)
    (hwT : (runSrc (Cat.plusProgram r.program) xJ 0).length = wT)
    (hsrcx : runSrc (Cat.plusProgram r.program) x 0 = [])
    (htxl : (runTgt (Cat.plusProgram r.program) x 0).length =
      Cat.portsLen r.program Pp + Cat.portsLen r.program Rest)
    (hJf : ∀ vb ∈ runSrc (Cat.plusProgram r.program) xJ 0, vb.2 = false)
    (hJnd : ((runSrc (Cat.plusProgram r.program) xJ 0).map Prod.fst).Nodup)
    (hJmk : ∀ e ∈ markers xJ, LetterAt (Cat.plusProgram r.program) xJ 0 (e.1, 0))
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hNoSh : ∀ q, Record.SharedLeaf K r q → ∀ p y,
      ¬ OccLetter (Cat.plusProgram r.program) (Cat.rotE r.program x Pp Rest) (Cat.flatAddr r.program q) p y) :
    ∃ back' fwd' bBack' bFwd' NewM' NewC', FormRunsX Cat K r (Cat.rotMapE r.program xJ G Lw Pp Rest)
      (Cat.rotE r.program x Pp Rest) back' fwd' bBack' bFwd' NewM' NewC' := by
  set W := Cat.plusProgram r.program
  set ws := r.program
  obtain ⟨bG, NG, bBG, bFG, bG', NG', BG, gR, gO, gS, gT, gP, iG, cG, lsG, -⟩ := hG
  have hBs : (runSrc W x 0).filter (keepP NewC) = [] := by rw [hsrcx]; rfl
  have hX := runSim_of_formRunsX X hBs
  have hXo := occSim_of_formRunsX X hBs
  have hsrcJ : ∀ vb ∈ runSrc W xJ 0, NewM vb.1 := fun vb hvb => X.newSrc vb.1 ⟨vb.2, hvb⟩
  have hn0 : ∀ q < ws.length, Cat.flatAddr ws q < Cat.n0 ws := fun q hq => Cat.flatAddr_lt ws q hq
  have hELw : ∀ q, (q < ws.length ∧ ¬ Record.SharedLeaf K r q) → ∀ β,
      ¬ OccAt W (Cat.idPorts ws Lw) (Cat.flatAddr ws q) β :=
    fun q hq β => noOcc_idPorts_leaves Lw hLw (hn0 q hq.1) (hpos q hq.1 hq.2) β
  have hELwO : ∀ q, (IsProgLeaf ws q ∧ ¬ Record.SharedLeaf K r q) → ∀ β,
      ¬ OccAt W (Cat.idPorts ws Lw) (Cat.flatAddr ws q) β :=
    fun q hq β => hELw q ⟨hq.1.1, hq.2⟩ β
  obtain ⟨bB, bF, hR, hO, hOr⟩ := rotMap_sim (Rest := Rest) gR (gO.monoGO (fun _ h => h.elim)) gS gT hX hXo hwT
    hsrcx hsrcJ X.newTgtM X.newTgtC htxl hELw (fun q hq => hpos q hq.1 hq.2)
    ((gO.monoGO (fun q hq => ⟨hq.1.1, hpos q hq.1.1 hq.2⟩)).occRel) X.occRel hELwO
  have hXs : RunsShape W xJ NewM
      (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    ⟨X.newRuns, X.newStart⟩
  have hShape := rotMap_runsShape (Rest := Rest) gR gS gT gP iG cG lsG hGm hX hXs hwT hsrcJ X.newTgtM hJf hJnd
  -- the letters of the parts
  set lX1 := leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp)))
  set lX2 := leafCount (CExpr.tensor G (Cat.idPorts ws Pp))
  set lQ := leafCount (Cat.idPorts ws (dualPorts Pp))
  set lU := leafCount (Cat.cupPorts ws (dualPorts Pp))
  set lMid := leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp)))
  set lMid' := leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor x (Cat.idPorts ws Pp)))
  have hM' : lMid' = lQ + (leafCount x + leafCount (Cat.idPorts ws Pp)) := rfl
  have tgtEm : runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0 =
      (runTgt W (Cat.rotZ ws Pp Rest) 0).map (shiftLB (lX1 + lX2 + lMid)) := by
    show runTgt W (Cat.rotZ ws Pp Rest) (0 + lX1 + lX2 + lMid) = _
    rw [runTgt_at]; simp
  have tgtEc : runTgt W (Cat.rotE ws x Pp Rest) 0 =
      (runTgt W (Cat.rotZ ws Pp Rest) 0).map (shiftLB (lU + lMid')) := by
    show runTgt W (Cat.rotZ ws Pp Rest) (0 + lU + lMid') = _
    rw [runTgt_at]; simp
  have tgtZ : runTgt W (Cat.rotZ ws Pp Rest) 0 =
      (runTgt W (Cat.idPorts ws (Rest ++ Pp)) 0).map (shiftLB (leafCount (Cat.capPorts ws Pp))) := by
    show runTgt W (Cat.capPorts ws Pp) 0 ++ runTgt W (Cat.idPorts ws (Rest ++ Pp)) (0 + _) = _
    rw [runTgt_capPorts Cat ws Pp 0, List.nil_append, runTgt_zero_add]
  have ndZ : ((runTgt W (Cat.rotZ ws Pp Rest) 0).map Prod.fst).Nodup := by
    rw [tgtZ, List.map_map]
    have := (idLike_idPorts (Cat := Cat) (ws := r.program) (Rest ++ Pp)).tgt_nodup
    have e : (Prod.fst ∘ shiftLB (leafCount (Cat.capPorts ws Pp))) =
        (shiftL (leafCount (Cat.capPorts ws Pp))) ∘ (Prod.fst : (ℕ × ℕ) × Bool → ℕ × ℕ) := by funext vb; rfl
    rw [e, ← List.map_map]
    exact this.map fun a b hab => by simp only [shiftL, Prod.mk.injEq] at hab; exact Prod.ext (by omega) hab.2
  have ndEc : ((runTgt W (Cat.rotE ws x Pp Rest) 0).map Prod.fst).Nodup := by
    rw [tgtEc, List.map_map]
    have e : (Prod.fst ∘ shiftLB (lU + lMid')) = (shiftL (lU + lMid')) ∘ (Prod.fst : (ℕ × ℕ) × Bool → ℕ × ℕ) := by
      funext vb; rfl
    rw [e, ← List.map_map]
    exact ndZ.map fun a b hab => by simp only [shiftL, Prod.mk.injEq] at hab; exact Prod.ext (by omega) hab.2
  have ntM : ∀ vb ∈ runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0, ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM vb.1 := by
    unfold PlusCatalogue.rotMapNew PlusCatalogue.rotMapE
    exact tgt_comp_not_new _ _ (tgt_comp_not_new _ _ (tgt_comp_not_new _ _ (not_false_tgt _)))
  have ntC : ∀ vb ∈ runTgt W (Cat.rotE ws x Pp Rest) 0, ¬ Cat.rotNodeNew ws x Pp NewC vb.1 := by
    unfold PlusCatalogue.rotNodeNew PlusCatalogue.rotMidNewC PlusCatalogue.rotE
    exact tgt_comp_not_new _ _ (tgt_comp_not_new _ _ (not_false_tgt _))
  -- the markers of the map, at the old map
  have mkM : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest) →
      ∃ e' ∈ markers xJ, e = (e'.1 + (lX1 + lX2 + lQ), e'.2) := fun he => (mem_markers_rotMapE hGm).mp he
  have mkLt : ∀ {c : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers c → e.1 < leafCount c := by
    intro c e he
    obtain ⟨l, s, t, hl⟩ := mem_markers_leaf he
    have := leavesFrom_bound c 0 _ hl; omega
  have backMk : ∀ {e' : ℕ × ℕ × (ℕ × Bool)}, e' ∈ markers xJ →
      Cat.rotMapBack ws xJ x G Lw Pp Rest bG back ((e'.1 + (lX1 + lX2 + lQ), e'.2).1, 0) =
        shiftL (lU + lQ) (back (e'.1, 0)) := by
    intro e' he'
    have := rotMapBack_mid (Cat := Cat) (ws := ws) (x := x) (G := G) (Lw := Lw) (Pp := Pp) (Rest := Rest)
      (bG := bG) (bX := back) (z := (e'.1, 0)) (mkLt he')
    rw [← this]; congr 1
  -- the chosen letters of the map: the targets and the markers away from the new letters
  let Pos : ℕ × ℕ → Prop := fun y => (∃ vb ∈ runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0, vb.1 = y) ∨
    ∃ e ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest), ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM (e.1, 0) ∧ y = (e.1, 0)
  have hPos : ∀ y, Pos y → LetterAt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0 y ∧
      ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM y := by
    rintro y (⟨vb, hvb, rfl⟩ | ⟨e, he, hn, rfl⟩)
    · exact ⟨runTgt_letter (ws := W) _ 0 vb hvb, ntM vb hvb⟩
    · obtain ⟨e', he', rfl⟩ := mkM he
      refine ⟨?_, hn⟩
      exact letterAt_rotMapE_mid (Cat := Cat) (ws := ws) (G := G) (Lw := Lw) (Pp := Pp) (Rest := Rest) (hJmk e' he')
  -- the image of a target, and of a marker
  have backT : ∀ vb ∈ runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0, ∃ z, vb.1 = shiftL (lX1 + lX2 + lMid) z ∧
      Cat.rotMapBack ws xJ x G Lw Pp Rest bG back vb.1 = shiftL (lU + lMid') z := by
    intro vb hvb
    rw [tgtEm] at hvb
    obtain ⟨vb₀, -, rfl⟩ := List.mem_map.mp hvb
    exact ⟨vb₀.1, rfl, rotMapBack_cap vb₀.1⟩
  have hinj : ∀ y y', Pos y → Pos y' → Cat.rotMapBack ws xJ x G Lw Pp Rest bG back y =
      Cat.rotMapBack ws xJ x G Lw Pp Rest bG back y' → y = y' := by
    -- the images of the targets are distinct, and lie beyond those of the markers
    have tgtIdx : ∀ vb ∈ runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0, ∃ (k : ℕ) (a : Bool),
        (runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0)[k]? = some (vb.1, a) := by
      intro vb hvb; obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb; exact ⟨k, vb.2, by rw [hk]⟩
    have hRt := hR.tgt
    rw [List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, ntM vb hvb]),
      List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, ntC vb hvb])] at hRt
    have imgT : ∀ {k : ℕ} {u : ℕ × ℕ} {a : Bool}, (runTgt W (Cat.rotMapE ws xJ G Lw Pp Rest) 0)[k]? = some (u, a) →
        ((runTgt W (Cat.rotE ws x Pp Rest) 0).map Prod.fst)[k]? =
          some (Cat.rotMapBack ws xJ x G Lw Pp Rest bG back u) := by
      intro k u a hk
      rw [← hRt, List.getElem?_map, hk]; rfl
    have mkImg : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest) →
        ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM (e.1, 0) → ∃ e' ∈ markers xJ, ∃ e₀ ∈ markers x,
          e = (e'.1 + (lX1 + lX2 + lQ), e'.2) ∧ back (e'.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e'.1, 0) ∧
          Cat.rotMapBack ws xJ x G Lw Pp Rest bG back (e.1, 0) = shiftL (lU + lQ) (e₀.1, 0) := by
      intro e he hn
      obtain ⟨e', he', rfl⟩ := mkM he
      have hn' : ¬ NewM (e'.1, 0) := by
        intro h; apply hn
        have := (rotMapNew_mid (Cat := Cat) (ws := ws) (G := G) (Lw := Lw) (Pp := Pp) (NG := NG) (NX := NewM)
          (z := (e'.1, 0)) (mkLt he')).mpr h
        exact this
      obtain ⟨e₀, he₀, h1, h2, -⟩ := X.marker e' he' hn'
      exact ⟨e', he', e₀, he₀, rfl, h1, h2, by rw [backMk he', h1]⟩
    rintro y y' (⟨vb, hvb, rfl⟩ | ⟨e, he, hn, rfl⟩) (⟨vb', hvb', rfl⟩ | ⟨e', he', hn', rfl⟩) hb
    · obtain ⟨k, a, hk⟩ := tgtIdx vb hvb
      obtain ⟨k', a', hk'⟩ := tgtIdx vb' hvb'
      have := nodup_getElem?_inj_pair ndEc (imgT hk) (by rw [hb]; exact imgT hk')
      subst this
      rw [hk] at hk'; simp only [Option.some.injEq, Prod.mk.injEq] at hk'; exact hk'.1
    · exfalso
      obtain ⟨z, -, hz⟩ := backT vb hvb
      obtain ⟨-, -, e₀, he₀, -, -, -, h⟩ := mkImg he' hn'
      rw [hz, h] at hb
      have := congrArg Prod.fst hb
      have := mkLt he₀
      simp only [shiftL] at *; omega
    · exfalso
      obtain ⟨z, -, hz⟩ := backT vb' hvb'
      obtain ⟨-, -, e₀, he₀, -, -, -, h⟩ := mkImg he hn
      rw [hz, h] at hb
      have := congrArg Prod.fst hb
      have := mkLt he₀
      simp only [shiftL] at *; omega
    · obtain ⟨f₁, -, e₁, -, rfl, -, g₁, h₁⟩ := mkImg he hn
      obtain ⟨f₂, -, e₂, -, rfl, -, g₂, h₂⟩ := mkImg he' hn'
      rw [h₁, h₂] at hb
      have he : e₁.1 = e₂.1 := by have := congrArg Prod.fst hb; simp only [shiftL] at this; omega
      have : (f₁.1, 0) = (f₂.1, 0) := by rw [← g₁, ← g₂, he]
      simp only [Prod.mk.injEq] at this
      simp [this.1]
  obtain ⟨fwd', hfj, hfb, hpos'⟩ := hR.exists_fwd Pos hPos hinj
  -- the markers
  have hMk : ∀ e ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest), ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM (e.1, 0) →
      ∃ e₀ ∈ markers (Cat.rotE ws x Pp Rest),
        Cat.rotMapBack ws xJ x G Lw Pp Rest bG back (e.1, 0) = (e₀.1, 0) ∧ fwd' (e₀.1, 0) = (e.1, 0) ∧
        Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
        Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
          Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
        Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e := by
    intro e he hn
    have hPe : Pos (e.1, 0) := .inr ⟨e, he, hn, rfl⟩
    obtain ⟨e', he', rfl⟩ := mkM he
    have hn' : ¬ NewM (e'.1, 0) := by
      intro h; apply hn
      exact (rotMapNew_mid (Cat := Cat) (ws := ws) (G := G) (Lw := Lw) (Pp := Pp) (NG := NG) (NX := NewM)
        (z := (e'.1, 0)) (mkLt he')).mpr h
    obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := X.marker e' he' hn'
    have hb : Cat.rotMapBack ws xJ x G Lw Pp Rest bG back ((e'.1 + (lX1 + lX2 + lQ), e'.2).1, 0) =
        ((e₀.1 + (lU + lQ), e₀.2).1, 0) := by
      rw [backMk he', h1]; simp [shiftL]
    refine ⟨(e₀.1 + (lU + lQ), e₀.2), mem_markers_rotE.mpr ⟨e₀, he₀, rfl⟩, hb, ?_, h3, h4, h5⟩
    rw [← hb]; exact hpos' _ hPe
  have hMk' : ∀ e₀ ∈ markers (Cat.rotE ws x Pp Rest), ¬ Cat.rotNodeNew ws x Pp NewC (e₀.1, 0) →
      ∃ e ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest), ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM (e.1, 0) ∧
        Cat.rotMapBack ws xJ x G Lw Pp Rest bG back (e.1, 0) = (e₀.1, 0) ∧ fwd' (e₀.1, 0) = (e.1, 0) := by
    intro e₀ he₀ hn
    obtain ⟨f₀, hf₀, rfl⟩ := mem_markers_rotE.mp he₀
    have hn' : ¬ NewC (f₀.1, 0) := by
      intro h; apply hn
      exact (rotNodeNew_mid (Cat := Cat) (ws := ws) (Pp := Pp) (NXc := NewC) (z := (f₀.1, 0)) (mkLt hf₀)).mpr h
    obtain ⟨f, hf, hfn, h1, h2⟩ := X.marker' f₀ hf₀ hn'
    have hem : (f.1 + (lX1 + lX2 + lQ), f.2) ∈ markers (Cat.rotMapE ws xJ G Lw Pp Rest) :=
      (mem_markers_rotMapE hGm).mpr ⟨f, hf, rfl⟩
    have hnew : ¬ Cat.rotMapNew ws xJ G Lw Pp NG NewM ((f.1 + (lX1 + lX2 + lQ), f.2).1, 0) := by
      intro h; apply hfn
      exact (rotMapNew_mid (Cat := Cat) (ws := ws) (G := G) (Lw := Lw) (Pp := Pp) (NG := NG) (NX := NewM)
        (z := (f.1, 0)) (mkLt hf)).mp h
    have hb : Cat.rotMapBack ws xJ x G Lw Pp Rest bG back ((f.1 + (lX1 + lX2 + lQ), f.2).1, 0) =
        ((f₀.1 + (lU + lQ), f₀.2).1, 0) := by
      rw [backMk hf, h1]; simp [shiftL]
    refine ⟨_, hem, hnew, hb, ?_⟩
    rw [← hb]; exact hpos' _ (.inr ⟨_, hem, hnew, rfl⟩)
  -- the source of the map is new
  have hSrc : ∀ y, ExprSrc W (Cat.rotMapE ws xJ G Lw Pp Rest) y → Cat.rotMapNew ws xJ G Lw Pp NG NewM y := by
    rintro y ⟨b, hb⟩
    change (y, b) ∈ runSrc W (Cat.idPorts ws Lw) 0 ++ runSrc W (Cat.cupPorts ws (dualPorts Pp)) (0 + _) at hb
    rw [runSrc_cupPorts Cat ws _ _, List.append_nil] at hb
    have hl := letterAt_range (runSrc_letter (ws := W) _ 0 _ hb)
    unfold PlusCatalogue.rotMapNew
    rw [newC_lt (show y.1 < lX1 by show y.1 < leafCount (Cat.idPorts ws Lw) + lU; simp at hl; omega),
      newC_lt (by simpa using hl.2)]
    trivial
  -- no shared leaf occurs in the map
  have qlt : ∀ q, Record.SharedLeaf K r q → q < ws.length := by
    intro q hq
    obtain ⟨⟨c, o, hco, -⟩, -⟩ := hq
    by_contra h
    rw [List.getD_eq_default _ _ (not_lt.mp h)] at hco
    cases hco
  have shNo : ∀ q p y, Record.SharedLeaf K r q →
      ¬ OccLetter W (Cat.rotMapE ws xJ G Lw Pp Rest) (Cat.flatAddr ws q) p y := by
    intro q p y hq hy
    have hEc := hNoSh q hq p
    unfold PlusCatalogue.rotMapE at hy
    unfold PlusCatalogue.rotE at hEc
    rcases occLetter_comp0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · rcases occLetter_tensor0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨hp, β, hβ, -⟩ := (occLetter_iff _ _ _ p _).mp hy
        exact noOcc_idPorts_leaves Lw hLw (hn0 q (qlt q hq)) (Nat.lt_of_le_of_lt (Nat.zero_le p) hp) β hβ
      · exact hEc _ (occLetter_comp_left0 hy)
    rcases occLetter_comp0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · rcases occLetter_tensor0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨-, z, hz, -⟩ := gO.occ q ⟨qlt q hq, Nat.lt_of_le_of_lt (Nat.zero_le p) hy.1⟩ p _ hy
        exact hEc _ (occLetter_comp_right0 (occLetter_comp_left0 (occLetter_tensor_left0 hz)))
      · exact hEc _ (occLetter_comp_right0 (occLetter_comp_left0 (occLetter_tensor_right0
          (occLetter_tensor_right0 hy))))
    rcases occLetter_comp0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · rcases occLetter_tensor0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · exact hEc _ (occLetter_comp_right0 (occLetter_comp_left0 (occLetter_tensor_left0 hy)))
      · rcases occLetter_tensor0 hy with ⟨-, hy⟩ | ⟨-, hy⟩
        · exact X.sharedNoOcc q p _ hq hy
        · exact hEc _ (occLetter_comp_right0 (occLetter_comp_left0 (occLetter_tensor_right0
            (occLetter_tensor_right0 hy))))
    · exact hEc _ (occLetter_comp_right0 (occLetter_comp_right0 hy))
  exact ⟨_, _, _, _, _, _, formRunsX_of_sim (GB := fun q => q < ws.length ∧ ¬ Record.SharedLeaf K r q) hR hO
    (fun q p y hq hs hy => by obtain ⟨h1, z, hz, -, hl⟩ := hOr q ⟨hq, hs⟩ p y hy; exact ⟨h1, z, hz, hl⟩)
    (fun q hq hs => ⟨hq, hs⟩) hpos hfj hfb hSrc ntM ntC (fun vb hvb => hpos' _ (.inl ⟨vb, hvb, rfl⟩)) hShape
    hMk hMk' shNo⟩

end Main

end SymPlGH.Paper.Section14Record
