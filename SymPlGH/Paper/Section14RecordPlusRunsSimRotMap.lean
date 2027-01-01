module

public import SymPlGH.Paper.Section14RecordPlusRunsSimRotAbsorb
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccRel

/-!
# The map of a rotated form, simulated by the rotated node

The expansion of the map of a rotated form (`PlusCatalogue.rotMapE`, the expansion of `.rotMap`) is
`X₁ ; (X₂ ; (X₃ ; Z))`: the cup `U` of `Q = P^∨` beside the identity of the wires `L_w`, the two sides `G` beside the
identity of `P`, the old map `x_J` between the identities of `Q` and `P`, and the cap of `P` beside the identities after
it. The rotated node (`PlusCatalogue.rotE`, the expansion of `.rotate`) is `U ; (X₃' ; Z)` with the old node `x`. When
the sides are simulated by the identity of `Q` (`PlusCatalogue.SideSim`) and the old map by the old node, the map of
the rotated form is simulated by the rotated node, for the runs and the occurrences (`rotMap_sim`): `X₁` by `U`, the
wires new; `X₂ ; (X₃ ; Z)` by `(1_Q ⊗ 1_P) ; (X₃' ; Z)` part by part; and the identities `1_Q ⊗ 1_P` absorbed
(`rotAbsorb_sim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Defs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The expansion of the map of a rotated form**: the cup of `P^∨` beside the identity of the wires `L_w`, the sides
`G` beside the identity of `P`, the old map `x_J` between the identities of `P^∨` and `P`, the cap of `P` beside the
identities of `R P`. -/
def PlusCatalogue.rotMapE (xJ G : CExpr P.R.signature) (Lw Pp Rest : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp)))
    (.comp (.tensor G (Cat.idPorts ws Pp))
      (.comp (.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp)))
        (.tensor (Cat.capPorts ws Pp) (Cat.idPorts ws (Rest ++ Pp)))))

/-- The cap of `P` beside the identities of `R P`. -/
abbrev PlusCatalogue.rotZ (Pp Rest : List (ℕ × Bool)) : CExpr P.R.signature :=
  .tensor (Cat.capPorts ws Pp) (Cat.idPorts ws (Rest ++ Pp))

/-- **The map of the letters of the map of a rotated form** to those of the rotated node. -/
def PlusCatalogue.rotMapBack (xJ x G : CExpr P.R.signature) (Lw Pp Rest : List (ℕ × Bool))
    (bG bX : ℕ × ℕ → ℕ × ℕ) : ℕ × ℕ → ℕ × ℕ :=
  backC (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))))
    (leafCount (Cat.cupPorts ws (dualPorts Pp))) (fun y => id (unshiftL (leafCount (Cat.idPorts ws Lw)) y))
    (absorbBack (Cat.rotIds ws (dualPorts Pp) Pp) (Cat.rotRest ws (dualPorts Pp) Pp x (Cat.rotZ ws Pp Rest))
        (Cat.plusProgram ws) ∘
      backC (leafCount (CExpr.tensor G (Cat.idPorts ws Pp))) (leafCount (Cat.rotIds ws (dualPorts Pp) Pp))
        (backC (leafCount G) (leafCount (Cat.idPorts ws (dualPorts Pp))) bG id)
        (backC (leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp))))
          (leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor x (Cat.idPorts ws Pp))))
          (backC (leafCount (Cat.idPorts ws (dualPorts Pp))) (leafCount (Cat.idPorts ws (dualPorts Pp))) id
            (backC (leafCount xJ) (leafCount x) bX id)) id))

/-- **The new letters of the map of a rotated form**: the wires, the new letters of the sides and of the old map. -/
def PlusCatalogue.rotMapNew (xJ G : CExpr P.R.signature) (Lw Pp : List (ℕ × Bool)) (NG NX : ℕ × ℕ → Prop) :
    ℕ × ℕ → Prop :=
  newC (leafCount (CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts Pp))))
    (newC (leafCount (Cat.idPorts ws Lw)) (fun _ => True) (fun _ => False))
    (newC (leafCount (CExpr.tensor G (Cat.idPorts ws Pp))) (newC (leafCount G) NG (fun _ => False))
      (newC (leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor xJ (Cat.idPorts ws Pp))))
        (newC (leafCount (Cat.idPorts ws (dualPorts Pp))) (fun _ => False) (newC (leafCount xJ) NX (fun _ => False)))
        (fun _ => False)))

/-- The new letters of the middle part of a rotated node: those of the old node. -/
def PlusCatalogue.rotMidNewC (x : CExpr P.R.signature) (Pp : List (ℕ × Bool)) (NXc : ℕ × ℕ → Prop) :
    ℕ × ℕ → Prop :=
  newC (leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor x (Cat.idPorts ws Pp))))
    (newC (leafCount (Cat.idPorts ws (dualPorts Pp))) (fun _ => False) (newC (leafCount x) NXc (fun _ => False)))
    (fun _ => False)

/-- **The new letters of the rotated node**: those of the old node. -/
def PlusCatalogue.rotNodeNew (x : CExpr P.R.signature) (Pp : List (ℕ × Bool)) (NXc : ℕ × ℕ → Prop) :
    ℕ × ℕ → Prop :=
  newC (leafCount (Cat.cupPorts ws (dualPorts Pp))) (fun _ => False) (Cat.rotMidNewC ws x Pp NXc)

end Defs

section Sim

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem length_runTgt_cupPorts' (D : List (ℕ × Bool)) :
    (runTgt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0).length = 2 * Cat.portsLen ws D := by
  cases D with
  | nil => simp [PlusCatalogue.cupPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws, PlusCatalogue.portsLen]
  | cons a l => exact length_runTgt_cupPorts Cat ws _ 0 (List.cons_ne_nil _ _)

theorem keep_cupPorts (D : List (ℕ × Bool)) :
    (runTgt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0).map (keepP (fun _ => False)) =
      List.replicate (2 * Cat.portsLen ws D) true := by
  rw [keep_map_all (fun _ _ => id), length_runTgt_cupPorts']

/-- The letters of the source of the middle part of a rotated node, and the letters at the first leaf, are not new. -/
theorem rotMidNewC_src {x : CExpr P.R.signature} {Pp Rest : List (ℕ × Bool)} {NXc : ℕ × ℕ → Prop}
    (hsrcx : runSrc (Cat.plusProgram ws) x 0 = []) {y : ℕ × ℕ}
    (hy : y ∈ (runSrc (Cat.plusProgram ws) (Cat.rotRest ws (dualPorts Pp) Pp x (Cat.rotZ ws Pp Rest)) 0).map
      Prod.fst ∨ y = (0, 0)) : ¬ Cat.rotMidNewC ws x Pp NXc y := by
  have hQ1 : 0 < leafCount (Cat.idPorts ws (dualPorts Pp)) := by
    cases h : dualPorts Pp with
    | nil => simp [PlusCatalogue.idPorts, leafCount]
    | cons a l => cases l <;> simp [PlusCatalogue.idPorts, leafCount]
  have key : y.1 < leafCount (Cat.idPorts ws (dualPorts Pp)) ∨
      (leafCount (Cat.idPorts ws (dualPorts Pp)) + leafCount x ≤ y.1 ∧
        y.1 < leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Pp)) (.tensor x (Cat.idPorts ws Pp)))) := by
    rcases hy with hy | rfl
    · rw [runSrc_rotRest hsrcx, List.map_append, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hy
        have := letterAt_range (runSrc_letter (ws := Cat.plusProgram ws) _ 0 vb hvb)
        left; simpa using this.2
      · rw [List.map_map] at hy
        obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hy
        have := letterAt_range (runSrc_letter (ws := Cat.plusProgram ws) _ 0 vb hvb)
        right
        simp only [Function.comp, shiftLB, shiftL, leafCount] at this ⊢
        omega
    · left; exact hQ1
  unfold PlusCatalogue.rotMidNewC
  rcases key with h | ⟨h1, h2⟩
  · rw [newC_lt (by simp only [leafCount] at h ⊢; omega), newC_lt h]; exact id
  · rw [newC_lt h2, ← shiftL_unshiftL (show leafCount (Cat.idPorts ws (dualPorts Pp)) ≤ y.1 by omega), newC_shift,
      ← shiftL_unshiftL (show leafCount x ≤ (unshiftL (leafCount (Cat.idPorts ws (dualPorts Pp))) y).1 by
        simp [unshiftL]; omega), newC_shift]
    exact id

/-- **The map of a rotated form is simulated by the rotated node** (see the head of the file). -/
theorem rotMap_sim {xJ x G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)}
    {wT : ℕ} {addr : ℕ → ℕ} {GB : ℕ → Prop}
    {bG : ℕ × ℕ → ℕ × ℕ} {NG : ℕ × ℕ → Prop} {bBG bFG : ℕ → OccBlock → OccBlock}
    (gR : RunSim (Cat.plusProgram ws) G (Cat.idPorts ws (dualPorts Pp)) bG NG (fun _ => False))
    (gO : OccSim (Cat.plusProgram ws) G (Cat.idPorts ws (dualPorts Pp)) bG NG (fun _ => False) addr (fun _ => False)
      GB bBG bFG)
    (gS : (runSrc (Cat.plusProgram ws) G 0).map (keepP NG) =
      List.replicate (Cat.portsLen ws Lw) false ++ List.replicate (Cat.portsLen ws (dualPorts Pp)) true)
    (gT : (runTgt (Cat.plusProgram ws) G 0).map (keepP NG) =
      List.replicate (Cat.portsLen ws (dualPorts Pp)) true ++ List.replicate wT false)
    {bX : ℕ × ℕ → ℕ × ℕ} {NX NXc : ℕ × ℕ → Prop} {bBX bFX : ℕ → OccBlock → OccBlock}
    (hX : RunSim (Cat.plusProgram ws) xJ x bX NX NXc)
    (hXo : OccSim (Cat.plusProgram ws) xJ x bX NX NXc addr (fun _ => False) GB bBX bFX)
    (hwT : (runSrc (Cat.plusProgram ws) xJ 0).length = wT)
    (hsrcx : runSrc (Cat.plusProgram ws) x 0 = []) (hsrcJ : ∀ vb ∈ runSrc (Cat.plusProgram ws) xJ 0, NX vb.1)
    (htJ : ∀ vb ∈ runTgt (Cat.plusProgram ws) xJ 0, ¬ NX vb.1)
    (htx : ∀ vb ∈ runTgt (Cat.plusProgram ws) x 0, ¬ NXc vb.1)
    (htxl : (runTgt (Cat.plusProgram ws) x 0).length = Cat.portsLen ws Pp + Cat.portsLen ws Rest)
    (hELw : ∀ q, GB q → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws Lw) (addr q) β)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) {GOl : ℕ → Prop}
    (gOr : OccRel (Cat.plusProgram ws) G (Cat.idPorts ws (dualPorts Pp)) bG NG (fun _ => False) addr GOl)
    (hXor : OccRel (Cat.plusProgram ws) xJ x bX NX NXc addr GOl)
    (hELwO : ∀ q, GOl q → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws Lw) (addr q) β) :
    ∃ bB bF : ℕ → OccBlock → OccBlock,
      RunSim (Cat.plusProgram ws) (Cat.rotMapE ws xJ G Lw Pp Rest) (Cat.rotE ws x Pp Rest)
        (Cat.rotMapBack ws xJ x G Lw Pp Rest bG bX) (Cat.rotMapNew ws xJ G Lw Pp NG NX)
        (Cat.rotNodeNew ws x Pp NXc) ∧
      OccSim (Cat.plusProgram ws) (Cat.rotMapE ws xJ G Lw Pp Rest) (Cat.rotE ws x Pp Rest)
        (Cat.rotMapBack ws xJ x G Lw Pp Rest bG bX) (Cat.rotMapNew ws xJ G Lw Pp NG NX)
        (Cat.rotNodeNew ws x Pp NXc) addr (fun _ => False) GB bB bF ∧
      OccRel (Cat.plusProgram ws) (Cat.rotMapE ws xJ G Lw Pp Rest) (Cat.rotE ws x Pp Rest)
        (Cat.rotMapBack ws xJ x G Lw Pp Rest bG bX) (Cat.rotMapNew ws xJ G Lw Pp NG NX)
        (Cat.rotNodeNew ws x Pp NXc) addr GOl := by
  set W := Cat.plusProgram ws
  set Q := dualPorts Pp
  have hQP : Cat.portsLen ws Q = Cat.portsLen ws Pp := portsLen_dualPorts Cat ws Pp
  set U := Cat.cupPorts ws Q
  set IQ := Cat.idPorts ws Q
  set IP := Cat.idPorts ws Pp
  set Z := Cat.rotZ ws Pp Rest
  set Mid := CExpr.tensor IQ (.tensor xJ IP)
  set Mid' := CExpr.tensor IQ (.tensor x IP)
  -- the parts
  have S1 := RunSim.padL (Cat.idPorts ws Lw) (RunSim.refl (W := W) U)
  have O1 := OccSim.padL (Cat.idPorts ws Lw) (OccSim.refl (W := W) U addr (fun _ => False) GB)
    (fun q hq => hELw q (hq.resolve_left id))
  have S2 := RunSim.tensor gR (RunSim.refl (W := W) IP)
  have O2 := OccSim.tensor gO (OccSim.refl (W := W) IP addr (fun _ => False) GB) hpos gR.tgtN_length gR.srcN_length
  have S3 := RunSim.tensor (RunSim.refl (W := W) IQ) (RunSim.tensor hX (RunSim.refl (W := W) IP))
  have O3 := OccSim.tensor (OccSim.refl (W := W) IQ addr (fun _ => False) GB)
    (OccSim.tensor hXo (OccSim.refl (W := W) IP addr (fun _ => False) GB) hpos hX.tgtN_length hX.srcN_length)
    hpos rfl rfl
  -- the middle part and the cap
  have ntA : ∀ vb ∈ runTgt W Mid 0, ¬ rotMidNew IQ xJ NX vb.1 :=
    tgt_tensor_not_new _ _ (not_false_tgt IQ) (tgt_tensor_not_new _ _ htJ (not_false_tgt IP))
  have ntB : ∀ vb ∈ runTgt W Mid' 0, ¬ rotMidNew IQ x NXc vb.1 :=
    tgt_tensor_not_new _ _ (not_false_tgt IQ) (tgt_tensor_not_new _ _ htx (not_false_tgt IP))
  have lenJ : (runTgt W xJ 0).length = (runTgt W x 0).length := hX.tgt_length_of htJ htx
  have lenT : ∀ (c : CExpr P.R.signature), (runTgt W (.tensor IQ (.tensor c IP)) 0).length =
      (runTgt W IQ 0).length + ((runTgt W c 0).length + (runTgt W IP 0).length) := by
    intro c
    show (runTgt W IQ 0 ++ runTgt W (.tensor c IP) (0 + leafCount IQ)).length = _
    rw [runTgt_zero_add, List.length_append, List.length_map]
    show _ + (runTgt W c 0 ++ runTgt W IP (0 + leafCount c)).length = _
    rw [runTgt_zero_add, List.length_append, List.length_map]
  have hZ : (runTgt W IQ 0).length + ((runTgt W x 0).length + (runTgt W IP 0).length) = (runSrc W Z 0).length := by
    show _ = (runSrc W (Cat.capPorts ws Pp) 0 ++ runSrc W (Cat.idPorts ws (Rest ++ Pp)) (0 + _)).length
    rw [runSrc_zero_add, List.length_append, List.length_map, length_runSrc_idPorts' Cat ws,
      length_runTgt_idPorts' Cat ws, length_runTgt_idPorts' Cat ws, htxl, hQP]
    have hc := length_srcLs_capPorts Cat ws Pp 0
    simp only [srcLs, List.length_map] at hc
    rw [hc, show Cat.pLen ws Pp = Cat.portsLen ws Pp from rfl]
    simp [PlusCatalogue.portsLen]; omega
  have hZk : (runSrc W Z 0).map (keepP (fun _ => False)) = List.replicate (runSrc W Z 0).length true :=
    keep_map_all (fun _ _ => id)
  have pA : (runTgt W Mid 0).map (keepP (rotMidNew IQ xJ NX)) = (runSrc W Z 0).map (keepP (fun _ => False)) := by
    rw [keep_map_all ntA, hZk, lenT, lenJ, hZ]
  have pB : (runTgt W Mid' 0).map (keepP (rotMidNew IQ x NXc)) = (runSrc W Z 0).map (keepP (fun _ => False)) := by
    rw [keep_map_all ntB, hZk, lenT, hZ]
  have S34 := RunSim.comp S3 (RunSim.refl (W := W) Z) pA pB
  have O34 := OccSim.comp O3 (OccSim.refl (W := W) Z addr (fun _ => False) GB) hpos pA pB
    (fun q _ β _ p _ k a hk => ntB _ (List.mem_of_getElem? hk))
  -- the sides against the identities
  have p2 : (runTgt W (.tensor G IP) 0).map (keepP (newC (leafCount G) NG (fun _ => False))) =
      (runSrc W (.comp Mid Z) 0).map
        (keepP (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False))) := by
    rw [keep_tgt_tensor0, gT, keep_runTgt_idPorts', keep_src_comp0, rotMidNew, keep_src_tensor0, keep_src_tensor0,
      keep_runSrc_idPorts', keep_runSrc_idPorts', keep_map_none hsrcJ, hwT, hQP]
    simp [List.append_assoc]
  have q2 : (runTgt W (Cat.rotIds ws Q Pp) 0).map (keepP (newC (leafCount IQ) (fun _ => False) (fun _ => False))) =
      (runSrc W (.comp Mid' Z) 0).map
        (keepP (newC (leafCount Mid') (rotMidNew IQ x NXc) (fun _ => False))) := by
    rw [keep_tgt_tensor0, keep_runTgt_idPorts', keep_runTgt_idPorts', keep_src_comp0, rotMidNew, keep_src_tensor0,
      keep_src_tensor0, keep_runSrc_idPorts', keep_runSrc_idPorts', hsrcx]
    simp
  have S234 := RunSim.comp S2 S34 p2 q2
  have O234 := OccSim.comp O2 O34 hpos p2 q2 (fun _ _ _ _ _ _ _ _ _ => by rw [newC_false_false]; exact id)
  -- the absorption of the identities after the cup
  obtain ⟨Rab, Lab, Oab⟩ := rotAbsorb_sim (Cat := Cat) (ws := ws) (Q := Q) (Pp := Pp) (x := x) (Z := Z) hsrcx
    (addr := addr) (GO := fun _ => False) (GB := GB)
  set NB34 := newC (leafCount Mid') (rotMidNew IQ x NXc) (fun _ => False)
  have srcok : ∀ y, (y ∈ (runSrc W (.comp Mid' Z) 0).map Prod.fst ∨ y = (0, 0)) → ¬ NB34 y :=
    fun y hy => rotMidNewC_src (Rest := Rest) (NXc := NXc) hsrcx hy
  have hIs : runSrc W (Cat.rotIds ws Q Pp) 0 = runTgt W (Cat.rotIds ws Q Pp) 0 :=
    (IdLike.tensor (idLike_idPorts (Cat := Cat) (ws := ws) Q) (idLike_idPorts (Cat := Cat) (ws := ws) Pp)).src_eq
  have hInd : ((runTgt W (Cat.rotIds ws Q Pp) 0).map Prod.fst).Nodup := by
    exact (IdLike.tensor (idLike_idPorts (Cat := Cat) (ws := ws) Q) (idLike_idPorts (Cat := Cat) (ws := ws) Pp)).tgt_nodup
  have sQ := (idLike_idPorts (Cat := Cat) (ws := ws) Q).src_eq
  have sP := (idLike_idPorts (Cat := Cat) (ws := ws) Pp).src_eq
  have hsB := runSrc_rotRest (Cat := Cat) (ws := ws) (Q := Q) (Pp := Pp) (Z := Z) hsrcx
  have hlen : (runTgt W (Cat.rotIds ws Q Pp) 0).length = (runSrc W (Cat.rotRest ws Q Pp x Z) 0).length := by
    rw [runTgt_rotIds, hsB, ← sQ, ← sP]; simp
  have absok : ∀ y, ¬ NB34 (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) W y) ∨
      leafCount (Cat.rotIds ws Q Pp) ≤ y.1 := by
    intro y
    by_cases hy : y.1 < leafCount (Cat.rotIds ws Q Pp)
    · left
      simp only [absorbBack, hy, ↓reduceIte]
      apply srcok
      rw [List.getD_eq_getElem?_getD]
      cases h : ((runSrc W (Cat.rotRest ws Q Pp x Z) 0).map Prod.fst)[
          ((runTgt W (Cat.rotIds ws Q Pp) 0).map Prod.fst).idxOf y]? with
      | none => right; rfl
      | some z => left; exact List.mem_of_getElem? h
    · right; omega
  have eNA : (fun y => NB34 (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) W y)) =
      newC (leafCount (Cat.rotIds ws Q Pp)) (newC (leafCount IQ) (fun _ => False) (fun _ => False)) NB34 := by
    funext y
    apply propext
    by_cases hy : y.1 < leafCount (Cat.rotIds ws Q Pp)
    · rw [newC_lt hy, newC_false_false]
      rcases absok y with h | h
      · exact ⟨h, False.elim⟩
      · omega
    · simp only [newC, hy, ↓reduceIte, absorbBack]
  have hN : ∀ a b, JoinsAt W (.comp Mid' Z) 0 a b → (NB34 a ↔ NB34 b) := S34.closedB
  have Sab := Rab.withNew NB34 hN
  have Lab' := Lab NB34
  have htB : ∀ vb ∈ runTgt W (.comp Mid' Z) 0, ¬ NB34 vb.1 :=
    tgt_comp_not_new Mid' Z (not_false_tgt Z)
  have hsB' : ∀ vb ∈ runSrc W (.comp Mid' Z) 0, ¬ NB34 vb.1 :=
    fun vb hvb => srcok _ (.inl (List.mem_map_of_mem hvb))
  have htA : ∀ vb ∈ runTgt W (.comp (Cat.rotIds ws Q Pp) (.comp Mid' Z)) 0,
      ¬ NB34 (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) W vb.1) := by
    intro vb hvb
    have hvb' : vb ∈ (runTgt W (.comp Mid' Z) 0).map (shiftLB (leafCount (Cat.rotIds ws Q Pp))) := by
      rw [← runTgt_zero_add]; exact hvb
    obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp hvb'
    simp only [absorbBack, shiftLB, shiftL,
      show ¬ vb₀.1.1 + leafCount (Cat.rotIds ws Q Pp) < leafCount (Cat.rotIds ws Q Pp) by omega, ↓reduceIte,
      unshiftL, Nat.add_sub_cancel]
    exact htB vb₀ h0
  have hsA : ∀ vb ∈ runSrc W (.comp (Cat.rotIds ws Q Pp) (.comp Mid' Z)) 0,
      ¬ NB34 (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) W vb.1) := by
    intro vb hvb
    rcases absok vb.1 with h | h
    · exact h
    · have := letterAt_range (runSrc_letter (ws := W) (Cat.rotIds ws Q Pp) 0 vb hvb)
      simp at this; omega
  have Oab' := Oab.withNew NB34 hN (fun _ h => h.elim) htB hsB' htA hsA
  rw [eNA] at Sab Lab' Oab'
  have S234' := RunSim.trans S234 Sab Lab'
  have O234' := OccSim.trans O234 Oab' Sab
  -- the cup against the rest
  have p1 : (runTgt W (.tensor (Cat.idPorts ws Lw) U) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws Lw)) (fun _ => True) (fun _ => False))) =
      (runSrc W (.comp (.tensor G IP) (.comp Mid Z)) 0).map
        (keepP (newC (leafCount (CExpr.tensor G IP)) (newC (leafCount G) NG (fun _ => False))
          (newC (leafCount Mid) (rotMidNew IQ xJ NX) (fun _ => False)))) := by
    rw [keep_tgt_tensor0, keep_all_new, keep_cupPorts Q, length_runTgt_idPorts', keep_src_comp0,
      keep_src_tensor0, gS, keep_runSrc_idPorts',
      show 2 * Cat.portsLen ws Q = Cat.portsLen ws Q + Cat.portsLen ws Pp by omega, List.replicate_add,
      List.append_assoc]
  have q1 : (runTgt W U 0).map (keepP (fun _ => False)) = (runSrc W (.comp Mid' Z) 0).map (keepP NB34) := by
    rw [keep_cupPorts Q, keep_map_all hsB', hsB, List.length_append, List.length_map,
      length_runSrc_idPorts', length_runSrc_idPorts']
    congr 1; omega
  have Sfin := RunSim.comp S1 S234' p1 q1
  have Ofin := OccSim.comp O1 O234' hpos p1 q1 (fun _ _ _ _ _ _ _ _ _ => id)
  -- the occurrence letters
  obtain ⟨-, -, OabL⟩ := rotAbsorb_sim (Cat := Cat) (ws := ws) (Q := Q) (Pp := Pp) (x := x) (Z := Z) hsrcx
    (addr := addr) (GO := GOl) (GB := GB)
  have O1r := (OccSim.padL (Cat.idPorts ws Lw) (OccSim.refl (W := W) U addr GOl GB)
    (fun q hq => hq.elim (fun h => hELwO q h) (fun h => hELw q h))).occRel
  have O2r := OccRel.tensor gOr (OccRel.refl (W := W) IP addr GOl)
  have O3r := OccRel.tensor (OccRel.refl (W := W) IQ addr GOl)
    (OccRel.tensor hXor (OccRel.refl (W := W) IP addr GOl))
  have O34r := OccRel.comp O3r (OccRel.refl (W := W) Z addr GOl)
  have O234r := OccRel.comp O2r O34r
  have Oabr : OccRelW W (.comp (Cat.rotIds ws Q Pp) (.comp Mid' Z)) (.comp Mid' Z)
      (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) W)
      (newC (leafCount (Cat.rotIds ws Q Pp)) (newC (leafCount IQ) (fun _ => False) (fun _ => False)) NB34)
      NB34 addr GOl := by
    intro q hq p y hy hn
    rcases occLetter_comp0 hy with ⟨hl, -⟩ | ⟨hl, hy'⟩
    · obtain ⟨-, z, hz, hlz⟩ := OabL.occ q hq p y hy
      refine ⟨z, hz, fun hz' => ?_, hlz⟩
      have := (S34.closedB' hlz).mp hz'
      rcases absok y with h | h
      · exact h this
      · omega
    · refine ⟨unshiftL (leafCount (Cat.rotIds ws Q Pp)) y, hy', ?_, ?_⟩
      · rw [← shiftL_unshiftL hl, newC_shift] at hn; exact hn
      · simp only [absorbBack, show ¬ y.1 < leafCount (Cat.rotIds ws Q Pp) by omega, ↓reduceIte]
        exact Relation.EqvGen.refl _
  have O234'r := OccRel.trans O234r Oabr Sab
  have Ofinr := OccRel.comp O1r O234'r
  exact ⟨_, _, Sfin, Ofin, Ofinr⟩

end Sim

end SymPlGH.Paper.Section14Record
