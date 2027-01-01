module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshRot

/-!
# Every occurrence of a rotation is chained to an inherited one or to its target

`FreshRep.rotE`: if every occurrence of `Q` in the content `x` is chained to an inherited one or to the target of `x` (whose
ports are `Y C`), then every occurrence in the rotation of `x` by `Y` is chained to an inherited one at its place in the
rotation, or to the target of the rotation (whose ports are `C Y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The letters of the occurrence at a run, among the letters of a list of runs. -/
theorem runsLetters_at {Rs : List PRun} {j : ℕ} {R : PRun} (hR : Rs[j]? = some R) {Q : ℕ} {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) {p : ℕ} (hp : p < Cat.qLen ws Q) :
    (Cat.runsLetters ws Rs)[Cat.pLen ws ((Rs.map (·.2.1)).take j) + Cat.occPos ws Q kd p]? =
      some (blockLetter (Cat.plusProgram ws) Q (Cat.runBlock ws Q R kd) p) := by
  have hj : j < Rs.length := (List.getElem?_eq_some_iff.mp hR).1
  have hRj : Rs[j] = R := (List.getElem?_eq_some_iff.mp hR).2
  rw [runsLetters_split Cat ws Rs j hj, hRj]
  have hlen : (Cat.runsLetters ws (Rs.take j)).length = Cat.pLen ws ((Rs.map (·.2.1)).take j) := by
    rw [length_runsLetters, List.map_take]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_runLetters]; exact runOccPos_lt Cat ws Q hk hp)]
  exact runBlock_letter Cat ws Q R hk hp

/-- A run of ports `Y^∨ Y` reads a port of `Y` forwards or backwards. -/
theorem port_split {Y : List (ℕ × Bool)} {Rs : List PRun} (hp : Rs.map (·.2.1) = dualPorts Y ++ Y) {j : ℕ}
    {R : PRun} (hR : Rs[j]? = some R) :
    (∃ i, ∃ hi : i < Y.length, j = Y.length + i ∧ R.2.1 = Y[i]) ∨
    (∃ i, ∃ hi : i < Y.length, j = Y.length - 1 - i ∧ R.2.1 = dualP Y[i]) := by
  have h := runs_port hp hR
  have hdl : (dualPorts Y).length = Y.length := by simp [dualPorts]
  by_cases hj : j < Y.length
  · rw [List.getElem?_append_left (by omega), dualPorts_getElem?' Y hj] at h
    rw [List.getElem?_eq_getElem (by omega : Y.length - 1 - j < Y.length)] at h
    exact .inr ⟨Y.length - 1 - j, by omega, by omega, (Option.some.inj h).symm⟩
  · rw [List.getElem?_append_right (by omega), hdl] at h
    have hl : j - Y.length < Y.length := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_eq_getElem hl] at h
    exact .inl ⟨j - Y.length, hl, by omega, (Option.some.inj h).symm⟩

theorem flip_back {Q : ℕ} {w : ℕ × Bool} {kd₀ : ℕ × Bool} (hk : kd₀ ∈ portOccs (Cat.plusProgram ws) Q (dualP w)) :
    Cat.flipK ws Q (dualP w) kd₀ ∈ portOccs (Cat.plusProgram ws) Q w ∧
      Cat.flipK ws Q w (Cat.flipK ws Q (dualP w) kd₀) = kd₀ := by
  have h1 := flipK_mem Cat ws hk
  have h2 := flipK_flipK Cat ws hk
  rw [dualP_dualP] at h1 h2
  exact ⟨h1, h2⟩

variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)}

/-- **An occurrence at the target of the content** is chained in the rotation to an occurrence at its target. -/
theorem rot_tgt_step (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {Q : ℕ} {TB : OccBlock}
    {L R : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (Y ++ C) Q TB L w R kd) :
    ∃ L' w' R' kd' TB', TgtBlockAt (Cat := Cat) (ws := ws) (Cat.rotE ws x Y C) (C ++ Y) Q TB' L' w' R' kd' ∧
      ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (shiftB (Cat.rotD ws Y) TB) TB' := by
  obtain ⟨hW, hk, hTB, hlet⟩ := ht
  have hin := rotE_inner Cat ws (x := x) (Y := Y) (C := C)
  have hI1 : (Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))))).length =
      Cat.pLen ws Y := by rw [length_runsLetters, idRuns_ports, pLen_dualPorts]
  have hocc : OccAtO Cat ws (Cat.rotE ws x Y C) 0 Q (shiftB (Cat.rotD ws Y) TB) :=
    occAtO_rot_x ((OccAtO.offset_iff x _ Q TB).mpr hTB)
  -- the letters of the occurrence at the first list of the composite
  have hT : ∀ p < Cat.qLen ws Q,
      (Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))) ++
        tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y) ++ Cat.runsLetters ws (idRuns Y (Cat.rotE2 ws x Y)))[
          Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p)]? =
        some (blockLetter (Cat.plusProgram ws) Q (shiftB (Cat.rotD ws Y) TB) p) := by
    intro p hp
    have h1 := hlet p hp
    have hlt := (List.getElem?_eq_some_iff.mp h1).1
    rw [List.append_assoc, List.getElem?_append_right (by omega), hI1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [tgtL_offset, List.length_map]; exact hlt), tgtL_offset, List.getElem?_map, h1]
    rfl
  rcases List.append_eq_append_iff.mp hW.symm with ⟨a', hY, hC⟩ | ⟨c', hL, hC⟩
  · -- the port lies in `Y` (or begins `C` when `a' = []`)
    cases a' with
    | nil =>
      simp only [List.append_nil] at hY
      subst hY
      -- the first port of `C`
      have hC' : C = w :: R := by simpa using hC.symm
      have hRun : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[0]? = some (Cat.rotE3 ws x Y, w, false) := by
        have e : ∀ (l : List (ℕ × Bool)) (o : ℕ), (idRuns (w :: l) o)[0]? = some (o, w, false) := by
          intro l o; cases l <;> rfl
        rw [hC', List.cons_append]; exact e _ _
      have htb := tgtBlock_rotE (C := C) hRun hk
      refine ⟨_, _, _, _, _, htb, Relation.EqvGen.rel _ _ ⟨hocc, htb.2.2.1, ?_⟩⟩
      refine ⟨_, _, hin, fun p hp => ⟨Cat.pLen ws Y + (Cat.pLen ws Y + Cat.occPos ws Q kd p), hT p hp, ?_⟩⟩
      have hcl : (Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y))).length = 2 * Cat.pLen ws Y := by
        rw [length_runsLetters, capRuns_ports, pLen_append, pLen_dualPorts]; omega
      have h1 := runsLetters_at hRun hk hp
      have e0 : Cat.pLen ws (((idRuns (C ++ Y) (Cat.rotE3 ws x Y)).map (·.2.1)).take 0) = 0 := by
        simp [PlusCatalogue.pLen]
      rw [e0, Nat.zero_add] at h1
      rw [List.getElem?_append_right (by omega), hcl,
        show Cat.pLen ws Y + (Cat.pLen ws Y + Cat.occPos ws Q kd p) - 2 * Cat.pLen ws Y = Cat.occPos ws Q kd p by
          omega]
      exact h1
    | cons a a'' =>
      simp only [List.cons_append, List.cons.injEq] at hC
      obtain ⟨rfl, -⟩ := hC
      set i := L.length with hi
      have hiY : i < Y.length := by rw [hY]; simp [i]
      have hYi : Y[i] = w := by simp [hY, i]
      have hLt : L = Y.take i := by rw [hY]; simp [i]
      have hk' : kd ∈ portOccs (Cat.plusProgram ws) Q Y[i] := by rw [hYi]; exact hk
      obtain ⟨R3, hR3, hp3, -, -, -, -, -, c6⟩ := rot_chain_R3 hsrc hm Q hiY hk'
      have lA : Y.length + i < (Cat.capRuns ws Y (Cat.rotEL ws x Y)).length := by rw [length_capRuns]; omega
      have hRa := List.getElem?_eq_getElem lA
      have pa : (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i].2.1 = Y[i] := by
        have := runs_port (capRuns_ports Cat ws Y _) hRa
        rw [List.getElem?_append_right (by simp [dualPorts]), show Y.length + i - (dualPorts Y).length = i by
          simp [dualPorts], List.getElem?_eq_getElem hiY] at this
        exact (Option.some.inj this).symm
      have hka : kd ∈ portOccs (Cat.plusProgram ws) Q (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i].2.1 := by
        rw [pa]; exact hk'
      have occA : OccAtO Cat ws (Cat.rotE ws x Y C) 0 Q
          (Cat.runBlock ws Q (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i] kd) :=
        (runLeaf_rot_ca Cat ws (runLeaf_capRuns Cat ws _ _ (List.getElem_mem lA))).occ Cat ws hka
      have hidx : ∀ p, Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p) =
          Cat.pLen ws (((Cat.capRuns ws Y (Cat.rotEL ws x Y)).map (·.2.1)).take (Y.length + i)) +
            Cat.occPos ws Q kd p := by
        intro p
        rw [capRuns_ports, show Y.length + i = (dualPorts Y).length + i by simp [dualPorts],
          List.take_length_add_append, pLen_append, pLen_dualPorts, ← hLt]
        omega
      have st : StepO Cat ws (Cat.rotE ws x Y C) 0 Q (shiftB (Cat.rotD ws Y) TB)
          (Cat.runBlock ws Q (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i] kd) := by
        refine ⟨_, _, hin, fun p hp => ⟨Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p), hT p hp, ?_⟩⟩
        have h1 := runsLetters_at hRa hka hp
        rw [← hidx] at h1
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
        exact h1
      have hk3 : kd ∈ portOccs (Cat.plusProgram ws) Q R3.2.1 := by rw [hp3]; exact hk'
      exact ⟨_, _, _, _, _, tgtBlock_rotE hR3 hk3, (Relation.EqvGen.rel _ _ ⟨hocc, occA, st⟩).trans _ _ _
        (Relation.EqvGen.symm _ _ (c6 _ hRa))⟩
  · -- the port lies in `C`
    set i := c'.length with hi
    have hCi : C = c' ++ w :: R := hC
    have hiC : i < C.length := by rw [hCi]; simp [i]
    have lI : i < (idRuns (C ++ Y) (Cat.rotE3 ws x Y)).length := by rw [length_idRuns, List.length_append]; omega
    have hRun := List.getElem?_eq_getElem lI
    have pI : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[i].2.1 = w := by
      have := runs_port (idRuns_ports (C ++ Y) _) hRun
      have hw : (C ++ Y)[i]? = some w := by
        rw [List.getElem?_append_left hiC, hCi, List.getElem?_append_right (by omega)]; simp [i]
      exact Option.some.inj (this.symm.trans hw)
    have hkI : kd ∈ portOccs (Cat.plusProgram ws) Q (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[i].2.1 := by
      rw [pI]; exact hk
    have htb := tgtBlock_rotE hRun hkI
    refine ⟨_, _, _, _, _, htb, Relation.EqvGen.rel _ _ ⟨hocc, htb.2.2.1, ?_⟩⟩
    refine ⟨_, _, hin, fun p hp => ⟨Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p), hT p hp, ?_⟩⟩
    have hcl : (Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y))).length = 2 * Cat.pLen ws Y := by
      rw [length_runsLetters, capRuns_ports, pLen_append, pLen_dualPorts]; omega
    have htk : ((idRuns (C ++ Y) (Cat.rotE3 ws x Y)).map (·.2.1)).take i = c' := by
      rw [idRuns_ports, List.take_append_of_le_length (by omega), hCi]; simp [i]
    rw [List.getElem?_append_right (by rw [hL, pLen_append] at *; omega), hcl,
      show Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p) - 2 * Cat.pLen ws Y =
        Cat.pLen ws (((idRuns (C ++ Y) (Cat.rotE3 ws x Y)).map (·.2.1)).take i) + Cat.occPos ws Q kd p by
          rw [htk, hL, pLen_append]; omega]
    exact runsLetters_at hRun hkI hp


/-- **Every occurrence of a rotation is inherited or chained to its target** (see the head of the file). -/
theorem FreshRep.rotE {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {Inh : OccBlock → Prop}
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh (Y ++ C) Q) :
    FreshRep (Cat := Cat) (ws := ws) (Cat.rotE ws x Y C) (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (Cat.rotD ws Y) B₀)
      (C ++ Y) Q := by
  intro B hB
  -- a block chained to the path of the port `Y[i]` with the occurrence `kd`
  have viaR3 : ∀ i (hi : i < Y.length) (kd : ℕ × Bool), kd ∈ portOccs (Cat.plusProgram ws) Q Y[i] →
      ∀ B', ChainO Cat ws (Cat.rotE ws x Y C) 0 Q B' (Cat.runBlock ws Q
          ((idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i]'(by rw [length_idRuns, List.length_append]; omega)) kd) →
      (∃ B'', (∃ B₀, Inh B₀ ∧ B'' = shiftB (Cat.rotD ws Y) B₀) ∧ ChainO Cat ws (Cat.rotE ws x Y C) 0 Q B' B'') ∨
        ∃ L w R kd' TB, TgtBlockAt (Cat := Cat) (ws := ws)
        (Cat.rotE ws x Y C) (C ++ Y) Q TB L w R kd' ∧ ChainO Cat ws (Cat.rotE ws x Y C) 0 Q B' TB := by
    intro i hi kd hk B' hch
    have l3 : C.length + i < (idRuns (C ++ Y) (Cat.rotE3 ws x Y)).length := by
      rw [length_idRuns, List.length_append]; omega
    have hR := List.getElem?_eq_getElem l3
    have hport : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i].2.1 = Y[i] := by
      have := runs_port (idRuns_ports (C ++ Y) _) hR
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi] at this
      exact (Option.some.inj this).symm
    exact .inr ⟨_, _, _, _, _, tgtBlock_rotE hR (by rw [hport]; exact hk), hch⟩
  have hR3 : ∀ i (hi : i < Y.length) (kd : ℕ × Bool) (hk : kd ∈ portOccs (Cat.plusProgram ws) Q Y[i]),
      (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i]? =
        some ((idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i]'(by rw [length_idRuns, List.length_append]; omega)) :=
    fun i hi _ _ => List.getElem?_eq_getElem _
  rcases rotE_zones hB with h0 | h0 | h0 | h0 | h0 | h0
  · -- the cup of `Y^∨`
    obtain ⟨j, R, kd₀, hR, hk, hch⟩ := cupPorts_blocks hQ _ 0 B h0
    have hpts : (Cat.cupRuns ws (dualPorts Y) 0).map (·.2.1) = dualPorts Y ++ Y := by
      rw [cupRuns_ports, dualPorts_invol]
    have hch' := chainO_rot_cu Cat ws (x := x) (C := C) hch
    rcases port_split hpts hR with ⟨i, hi, rfl, hp⟩ | ⟨i, hi, rfl, hp⟩
    · have hk' : kd₀ ∈ portOccs (Cat.plusProgram ws) Q Y[i] := by rw [← hp]; exact hk
      obtain ⟨R3, h3, -, -, c2, -⟩ := rot_chain_R3 hsrc hm Q hi hk'
      rw [hR3 i hi kd₀ hk'] at h3; cases h3
      exact viaR3 i hi kd₀ hk' B (hch'.trans _ _ _ (Relation.EqvGen.symm _ _ (c2 R hR)))
    · obtain ⟨hk', hkk⟩ := flip_back (w := Y[i]) (by rw [← hp]; exact hk)
      obtain ⟨R3, h3, -, -, -, c3, -⟩ := rot_chain_R3 hsrc hm Q hi hk'
      rw [hR3 i hi _ hk'] at h3; cases h3
      have := c3 R hR
      rw [hkk] at this
      exact viaR3 i hi _ hk' B (hch'.trans _ _ _ (Relation.EqvGen.symm _ _ this))
  · -- the identities on `Y^∨`
    obtain ⟨j, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B h0
    have hpts : (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))).map (·.2.1) = dualPorts Y ++ [] := by
      rw [idRuns_ports, List.append_nil]
    have hdl : (dualPorts Y).length = Y.length := by simp [dualPorts]
    have hj : j < Y.length := by
      have := (List.getElem?_eq_some_iff.mp hR).1; rw [length_idRuns, hdl] at this; exact this
    have hp : R.2.1 = dualP Y[Y.length - 1 - j] := by
      have := runs_port (idRuns_ports (dualPorts Y) _) hR
      rw [dualPorts_getElem?' Y hj, List.getElem?_eq_getElem (by omega : Y.length - 1 - j < Y.length)] at this
      exact (Option.some.inj this).symm
    set i := Y.length - 1 - j
    have hi : i < Y.length := by omega
    obtain ⟨hk', hkk⟩ := flip_back (w := Y[i]) (by rw [← hp]; exact hk)
    obtain ⟨R3, h3, -, -, -, -, c4, -⟩ := rot_chain_R3 hsrc hm Q hi hk'
    rw [hR3 i hi _ hk'] at h3; cases h3
    have := c4 R (by rw [show Y.length - 1 - i = j by omega]; exact hR)
    rw [hkk, ← hBe] at this
    exact viaR3 i hi _ hk' B (Relation.EqvGen.symm _ _ this)
  · -- the content
    have hle : Cat.rotD ws Y ≤ B.leaf := by
      obtain ⟨e, he, h1, -⟩ := h0
      have := (leavesFrom_range x (Cat.rotD ws Y) e he).1
      rw [h1] at this; exact this
    set B₀ : OccBlock := ⟨B.leaf - Cat.rotD ws Y, B.port, B.off, B.rev⟩
    have hBB : B = shiftB (Cat.rotD ws Y) B₀ := by
      show B = ⟨B.leaf - Cat.rotD ws Y + Cat.rotD ws Y, B.port, B.off, B.rev⟩
      rw [Nat.sub_add_cancel hle]
    have h₀ : OccAtO Cat ws x 0 Q B₀ := (OccAtO.offset_iff x _ Q B₀).mp (by rw [← hBB]; exact h0)
    rcases h B₀ h₀ with ⟨B', hI, hch⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
    · refine .inl ⟨shiftB (Cat.rotD ws Y) B', ⟨B', hI, rfl⟩, ?_⟩
      rw [hBB]; exact chainO_rot_x (ChainO.offset hch)
    · obtain ⟨L', w', R', kd', TB', ht', hch'⟩ := rot_tgt_step hsrc hm ht
      refine .inr ⟨L', w', R', kd', TB', ht', ?_⟩
      rw [hBB]
      exact (chainO_rot_x (ChainO.offset hch)).trans _ _ _ hch'
  · -- the identities on `Y`
    obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B h0
    have hi : i < Y.length := by have := (List.getElem?_eq_some_iff.mp hR).1; rwa [length_idRuns] at this
    have hp : R.2.1 = Y[i] := by
      have := runs_port (idRuns_ports Y _) hR
      rw [List.getElem?_eq_getElem hi] at this; exact (Option.some.inj this).symm
    have hk' : (B.off, B.rev) ∈ portOccs (Cat.plusProgram ws) Q Y[i] := by rw [← hp]; exact hk
    obtain ⟨R3, h3, -, c1, -⟩ := rot_chain_R3 hsrc hm Q hi hk'
    rw [hR3 i hi _ hk'] at h3; cases h3
    have := c1 R hR
    rw [← hBe] at this
    exact viaR3 i hi _ hk' B (Relation.EqvGen.symm _ _ this)
  · -- the cap of `Y`
    obtain ⟨j, R, kd₀, hR, hk, hch⟩ := capPorts_blocks hQ _ _ B h0
    have hch' := chainO_rot_ca Cat ws (x := x) (C := C) hch
    rcases port_split (capRuns_ports Cat ws Y _) hR with ⟨i, hi, rfl, hp⟩ | ⟨i, hi, rfl, hp⟩
    · have hk' : kd₀ ∈ portOccs (Cat.plusProgram ws) Q Y[i] := by rw [← hp]; exact hk
      obtain ⟨R3, h3, -, -, -, -, -, -, c6⟩ := rot_chain_R3 hsrc hm Q hi hk'
      rw [hR3 i hi kd₀ hk'] at h3; cases h3
      exact viaR3 i hi kd₀ hk' B (hch'.trans _ _ _ (Relation.EqvGen.symm _ _ (c6 R hR)))
    · obtain ⟨hk', hkk⟩ := flip_back (w := Y[i]) (by rw [← hp]; exact hk)
      obtain ⟨R3, h3, -, -, -, -, -, c5, -⟩ := rot_chain_R3 hsrc hm Q hi hk'
      rw [hR3 i hi _ hk'] at h3; cases h3
      have := c5 R hR
      rw [hkk] at this
      exact viaR3 i hi _ hk' B (hch'.trans _ _ _ (Relation.EqvGen.symm _ _ this))
  · -- the identities on `C Y`: at the target
    obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B h0
    refine .inr ⟨_, _, _, _, _, tgtBlock_rotE hR hk, ?_⟩
    rw [← hBe]; exact Relation.EqvGen.refl _

end SymPlGH.Paper.Section14Record
