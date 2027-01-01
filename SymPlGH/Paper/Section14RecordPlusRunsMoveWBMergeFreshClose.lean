module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshRotE

/-!
# Occurrences of a juxtaposition and of a closing chained to the target

`FreshRep.tensor`: the occurrences of `f ⊗ g` are those of `f` and those of `g` moved, and an occurrence at the
target of a factor stands at the target of the juxtaposition. `FreshRep.close`: in the closing of `x` between the
ports `A` and `B` (the closed ports `M` of the target of `x` between them), an occurrence is chained to an inherited
one, to the one occurrence at the bend of the closing, or to the identities on `A` and `B`, which end the closing; an
occurrence at the target of `x` in the closed ports meets the bend or is chained to an inherited one (the
hypothesis `hcap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The target blocks of runs ending an expression.** -/
theorem tgtBlock_runs {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Rs : List PRun} {Q : ℕ}
    (htgt : tgtL (Cat.plusProgram ws) c 0 = Cat.runsLetters ws Rs) (hp : Rs.map (·.2.1) = W)
    (hocc : ∀ R ∈ Rs, RunLeaf Cat ws c 0 R) {i : ℕ} {R : PRun} (hR : Rs[i]? = some R)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    TgtBlockAt (Cat := Cat) (ws := ws) c W Q (Cat.runBlock ws Q R kd) (W.take i) R.2.1 (W.drop (i + 1)) kd := by
  have hi : i < Rs.length := (List.getElem?_eq_some_iff.mp hR).1
  have hiW : i < W.length := by rw [← hp, List.length_map]; exact hi
  have hpw : W[i] = R.2.1 := by
    have := runs_port hp hR
    rw [List.getElem?_eq_getElem hiW] at this; exact Option.some.inj this
  refine ⟨by rw [← hpw, ← List.drop_eq_getElem_cons hiW, List.take_append_drop], hk,
    (hocc R (List.mem_of_getElem? hR)).occ Cat ws hk, fun p hp' => ?_⟩
  rw [htgt, ← hp]
  exact runsLetters_at hR hk hp'

/-- A port of `A ++ M ++ B` lies in `A`, in `M` or in `B`. -/
theorem three_split {α : Type} {A M B L R : List α} {w : α} (h : A ++ M ++ B = L ++ w :: R) :
    (∃ a, A = L ++ w :: a) ∨ (∃ L' R', L = A ++ L' ∧ M = L' ++ w :: R') ∨
    (∃ L'', L = A ++ M ++ L'' ∧ B = L'' ++ w :: R) := by
  rw [List.append_assoc] at h
  have hMB_case : ∀ c', M ++ B = c' ++ w :: R → (∃ L' R', A ++ c' = A ++ L' ∧ M = L' ++ w :: R') ∨
      (∃ L'', A ++ c' = A ++ M ++ L'' ∧ B = L'' ++ w :: R) := by
    intro c' hMB
    rcases List.append_eq_append_iff.mp hMB with ⟨a', hc, hB⟩ | ⟨c'', hM, hr⟩
    · exact .inr ⟨a', by rw [hc, List.append_assoc], hB⟩
    · cases c'' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hM hr
        exact .inr ⟨[], by rw [hM]; simp, hr.symm⟩
      | cons m rest =>
        simp only [List.cons_append, List.cons.injEq] at hr
        obtain ⟨rfl, -⟩ := hr
        exact .inl ⟨c', rest, rfl, hM⟩
  rcases List.append_eq_append_iff.mp h.symm with ⟨a', hA, hrest⟩ | ⟨c', hL, hMB⟩
  · cases a' with
    | cons a a'' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, -⟩ := hrest
      exact .inl ⟨a'', hA⟩
    | nil =>
      simp only [List.append_nil] at hA
      subst hA
      rcases hMB_case [] (by simpa using hrest.symm) with ⟨L', R', h1, h2⟩ | ⟨L'', h1, h2⟩
      · exact .inr (.inl ⟨L', R', by simpa using h1, h2⟩)
      · exact .inr (.inr ⟨L'', by simpa using h1, h2⟩)
  · subst hL
    rcases hMB_case c' hMB with ⟨L', R', h1, h2⟩ | ⟨L'', h1, h2⟩
    · exact .inr (.inl ⟨L', R', h1, h2⟩)
    · exact .inr (.inr ⟨L'', h1, h2⟩)

/-- **Through a juxtaposition.** -/
theorem FreshRep.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    {Inh₁ Inh₂ : OccBlock → Prop} (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h₁ : FreshRep (Cat := Cat) (ws := ws) f Inh₁ W₁ Q) (h₂ : FreshRep (Cat := Cat) (ws := ws) g Inh₂ W₂ Q) :
    FreshRep (Cat := Cat) (ws := ws) (.tensor f g) (fun B => Inh₁ B ∨ ∃ B₀, Inh₂ B₀ ∧ B = shiftB (leafCount f) B₀)
      (W₁ ++ W₂) Q := by
  intro B hB
  rcases hB.of_tensor with h | h
  · rcases h₁ B h with ⟨B', hI, hch⟩ | ⟨L, w, R, kd, TB, ⟨hW, hk, hTB, hlet⟩, hch⟩
    · exact .inl ⟨B', .inl hI, hch.tensor_left⟩
    · refine .inr ⟨L, w, R ++ W₂, kd, TB, ⟨by rw [hW]; simp, hk, hTB.tensor_left, fun p hp => ?_⟩, hch.tensor_left⟩
      have h1 := hlet p hp
      rw [tgtL_tensor, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
      exact h1
  · rw [Nat.zero_add] at h
    have hle : leafCount f ≤ B.leaf := by
      obtain ⟨e, he, h1, -⟩ := h
      have := (leavesFrom_range g (leafCount f) e he).1
      rw [h1] at this; exact this
    set B₀ : OccBlock := ⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩
    have hBB : B = shiftB (leafCount f) B₀ := by
      show B = ⟨B.leaf - leafCount f + leafCount f, B.port, B.off, B.rev⟩
      rw [Nat.sub_add_cancel hle]
    have h₀ : OccAtO Cat ws g 0 Q B₀ := (OccAtO.offset_iff g _ Q B₀).mp (by rw [← hBB]; exact h)
    have lift : ∀ {X Y : OccBlock}, ChainO Cat ws g 0 Q X Y →
        ChainO Cat ws (.tensor f g) 0 Q (shiftB (leafCount f) X) (shiftB (leafCount f) Y) :=
      fun hc => ChainO.tensor_right (by rw [Nat.zero_add]; exact ChainO.offset hc)
    rcases h₂ B₀ h₀ with ⟨B', hI, hch⟩ | ⟨L, w, R, kd, TB, ⟨hW, hk, hTB, hlet⟩, hch⟩
    · refine .inl ⟨shiftB (leafCount f) B', .inr ⟨B', hI, rfl⟩, ?_⟩
      rw [hBB]; exact lift hch
    · refine .inr ⟨W₁ ++ L, w, R, kd, shiftB (leafCount f) TB, ⟨by rw [hW]; simp, hk,
        OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB), fun p hp => ?_⟩,
        by rw [hBB]; exact lift hch⟩
      have h1 := hlet p hp
      rw [tgtL_tensor, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl,
        Nat.add_sub_cancel_left, Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, h1]
      rfl

/-- The one occurrence at the bend of a closing. -/
def capBlock (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (kd : ℕ × Bool) : OccBlock :=
  ⟨leafCount x + leafCount (Cat.idPorts ws A), 0, kd.1, kd.2⟩

/-- **Through a closing** (see the head of the file). -/
theorem FreshRep.close {x : CExpr P.R.signature} {A M B : List (ℕ × Bool)} {y : ℕ × Bool} {Q : ℕ}
    {Inh : OccBlock → Prop} (hQ : 0 < Cat.qLen ws Q)
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh (A ++ M ++ B) Q)
    (hcap : ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB L w R kd →
      (∃ L' R', L = A ++ L' ∧ M = L' ++ w :: R') → (∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q y ∧
        StepO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB (capBlock (Cat := Cat) (ws := ws) x A kd')) ∨
        ∃ B', Inh B' ∧ ChainO Cat ws x 0 Q TB B')
    (hM : Cat.pLen ws M = 2 * Cat.plen ws y) :
    FreshRep (Cat := Cat) (ws := ws) (.comp x (Cat.capStepM ws A y B))
      (fun B' => Inh B' ∨ ∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q y ∧ B' = capBlock (Cat := Cat) (ws := ws) x A kd')
      (A ++ B) Q := by
  set lx := leafCount x
  set lA := leafCount (Cat.idPorts ws A)
  set Rs := idRuns A lx ++ idRuns B (lx + lA + 1) with hRs
  have htgt : tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 = Cat.runsLetters ws Rs := by
    show tgtL (Cat.plusProgram ws) (Cat.capStepM ws A y B) (0 + lx) = _
    rw [Nat.zero_add]
    simp only [tgtL, PlusCatalogue.runTgt_capStepM, List.map_append]
    rw [← tgtL, ← tgtL, tgtL_idPorts_runs, tgtL_idPorts_runs, hRs]
    simp only [PlusCatalogue.runsLetters, List.flatMap_append]
    rfl
  have hports : Rs.map (·.2.1) = A ++ B := by rw [hRs, List.map_append, idRuns_ports, idRuns_ports]
  have hocc : ∀ R ∈ Rs, RunLeaf Cat ws (.comp x (Cat.capStepM ws A y B)) 0 R := by
    intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · exact RunLeaf.comp_right (RunLeaf.tensor_left (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR))
    · refine RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_right ?_))
      rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR
  have hA : (idRuns A lx).length = A.length := length_idRuns _ _
  -- the composite of the closing
  have hS := srcLs_capStepM Cat ws A y B lx
  have hcp : (tgtL (Cat.plusProgram ws) x 0, srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) lx) ∈
      compPairs (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 := by
    simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl
  have hlA : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) lx).length = Cat.pLen ws A := length_tgtL_idPorts' Cat ws A lx
  intro B' hB'
  rcases hB'.of_comp with h0 | h0
  · rcases h B' h0 with ⟨B'', hI, hch⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
    · exact .inl ⟨B'', .inl hI, hch.comp_left⟩
    obtain ⟨hW, hk, hTB, hlet⟩ := ht
    have hTB' : OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB := hTB.comp_left
    rcases three_split hW with ⟨a, hAe⟩ | hMid | ⟨L'', hL, hBe⟩
    · -- a port of `A`
      have hi : L.length < Rs.length := by rw [hRs, List.length_append, hA, hAe]; simp; omega
      have hRi := List.getElem?_eq_getElem hi
      have hpi : Rs[L.length].2.1 = w := by
        have := runs_port hports hRi
        rw [List.getElem?_append_left (by rw [hAe]; simp), hAe] at this
        have e : (L ++ w :: a)[L.length]? = some w := by simp
        exact Option.some.inj (this.symm.trans e)
      have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q Rs[L.length].2.1 := by rw [hpi]; exact hk
      have htb := tgtBlock_runs htgt hports hocc hRi hkR
      have hLt : (A ++ B).take L.length = L := by rw [hAe]; simp
      refine .inr ⟨_, _, _, _, _, htb, hch.comp_left.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hTB', htb.2.2.1, ?_⟩)⟩
      refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
      have hRA : (idRuns A lx)[L.length]? = some Rs[L.length] := by
        rw [← List.getElem?_eq_getElem hi, hRs, List.getElem?_append_left (by rw [hA, hAe]; simp)]
      have h1 := runsLetters_at hRA hkR hp
      have hAt : ((idRuns A lx).map (·.2.1)).take L.length = L := by rw [idRuns_ports, hAe]; simp
      rw [hAt, ← tgtL_idPorts_runs] at h1
      rw [hS, List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
      exact h1
    · -- a closed port
      rcases hcap L w R kd TB ⟨hW, hk, hTB, hlet⟩ hMid with ⟨kd', hk', st⟩ | ⟨B'', hI, hch'⟩
      swap
      · exact .inl ⟨B'', .inl hI, ChainO.comp_left (hch.trans _ _ _ hch')⟩
      refine .inl ⟨capBlock (Cat := Cat) (ws := ws) x A kd', .inr ⟨kd', hk', rfl⟩,
        hch.comp_left.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hTB', ?_, st⟩)⟩
      refine OccAtO.comp_right (OccAtO.tensor_right (OccAtO.tensor_left ?_))
      rw [Nat.zero_add]
      exact occAtO_run Cat ws (R := (lx + lA, y, false)) (d := CExpr.cap y) (by simp [leavesFrom, lx, lA])
        (by simp [leafPorts_cap]) hk'
    · -- a port of `B`
      have hi : A.length + L''.length < Rs.length := by
        rw [hRs, List.length_append, hA, length_idRuns, hBe]; simp
      have hRi := List.getElem?_eq_getElem hi
      have hpi : Rs[A.length + L''.length].2.1 = w := by
        have := runs_port hports hRi
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hBe] at this
        have e : (L'' ++ w :: R)[L''.length]? = some w := by simp
        exact Option.some.inj (this.symm.trans e)
      have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q Rs[A.length + L''.length].2.1 := by rw [hpi]; exact hk
      have htb := tgtBlock_runs htgt hports hocc hRi hkR
      refine .inr ⟨_, _, _, _, _, htb, hch.comp_left.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hTB', htb.2.2.1, ?_⟩)⟩
      refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
      have hRB : (idRuns B (lx + lA + 1))[L''.length]? = some Rs[A.length + L''.length] := by
        rw [← List.getElem?_eq_getElem hi, hRs, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left]
      have h1 := runsLetters_at hRB hkR hp
      have hBt : ((idRuns B (lx + lA + 1)).map (·.2.1)).take L''.length = L'' := by
        rw [idRuns_ports, hBe]; simp
      rw [hBt, ← tgtL_idPorts_runs] at h1
      rw [hS, hL, pLen_append, pLen_append, hM, List.getElem?_append_right (by
        simp only [List.length_append, List.length_reverse, length_lts, hlA, PlusCatalogue.plen]; omega)]
      simp only [List.length_append, List.length_reverse, length_lts, hlA]
      rw [show Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws L'' + Cat.occPos ws Q kd p -
        (Cat.pLen ws A + (Cat.plen ws y + Cat.plen ws y)) = Cat.pLen ws L'' + Cat.occPos ws Q kd p by
          unfold PlusCatalogue.plen; omega]
      exact h1
  · rcases h0.of_tensor with h0 | h0
    · rw [Nat.zero_add] at h0
      obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B' h0
      have hR' : Rs[i]? = some R := by
        rw [hRs, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hR).1)]; exact hR
      refine .inr ⟨_, _, _, _, _, tgtBlock_runs htgt hports hocc hR' hk, ?_⟩
      rw [← hBe]; exact Relation.EqvGen.refl _
    rcases h0.of_tensor with h0 | h0
    · rw [Nat.zero_add] at h0
      obtain ⟨hk, hBe⟩ := OccAtO.of_leaf (d := CExpr.cap y) rfl rfl h0
      refine .inl ⟨B', .inr ⟨(B'.off, B'.rev), hk, ?_⟩, Relation.EqvGen.refl _⟩
      rw [hBe]; rfl
    · rw [Nat.zero_add] at h0
      obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B' h0
      have hR' : Rs[A.length + i]? = some R := by
        rw [hRs, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left]
        exact hR
      refine .inr ⟨_, _, _, _, _, tgtBlock_runs htgt hports hocc hR' hk, ?_⟩
      rw [← hBe]; exact Relation.EqvGen.refl _

end SymPlGH.Paper.Section14Record
