module

public import SymPlGH.Paper.Section14CompositeSourcesWBStageClear
public import SymPlGH.Paper.Section14CompositeSourcesPairs
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac

/-!
# The sources at the vacuum step of the unshaded bigon (Theorem 14.10, `The content`; Section 14.10, Lemma 14.43)

The vacuum step (`Record.vacFull`) writes the crossing of the base vector into the program, the emitted vector of the
disk (`vacDiskStep`: the map `G` composed of a placed cup on the identity of the letter of the right wire, and the
base vector, the tensor products having an identity factor), and the content of the face beyond rotated, juxtaposed
with `β_N` and rotated back (`vacBeyondStep`: the gathering map on the letter nodes of at most two wires). Every new
critical node and every new stored form has its sources, so the vacuum step grows the record (`sGrow_vacFull`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

/-! ## Letter nodes -/

/-- A letter node read at its place. -/
theorem word_letterNode_at (ws more : WordProgram) (w : Letter) :
    (ws ++ (WordNode.letter w.1 w.2 :: more)).word ws.length = [w] := by
  rw [show ws ++ (WordNode.letter w.1 w.2 :: more) = (ws ++ [WordNode.letter w.1 w.2]) ++ more by simp,
    WordProgram.word_append _ _ (by simp), SymPlGH.Record.Direct.word_snoc]
  rfl

/-- **The addresses of the letter nodes of a list of optional wires** read the letters of the wires. -/
theorem wireAddrs_spec (K : RecordKit) : ∀ (os rest : List (Option ℕ)) (ws : WordProgram), ∀ p ∈ wireAddrs ws.length os,
    p < (ws ++ wireNodes K (os ++ rest)).length ∧ ∃ w, (ws ++ wireNodes K (os ++ rest)).word p = [K.wire w]
  | [], _, _, p, hp => by simp [wireAddrs] at hp
  | none :: os, rest, ws, p, hp => by
    have e : wireNodes K ((none :: os) ++ rest) = wireNodes K (os ++ rest) := by simp [wireNodes]
    rw [e]
    exact wireAddrs_spec K os rest ws p hp
  | some b :: os, rest, ws, p, hp => by
    have e : ws ++ wireNodes K ((some b :: os) ++ rest) =
        (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++ wireNodes K (os ++ rest) := by
      simp [wireNodes]
    rw [e]
    simp only [wireAddrs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨by simp, b, ?_⟩
      rw [WordProgram.word_append _ _ (by simp), SymPlGH.Record.Direct.word_snoc]
      rfl
    · have hl : (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]).length = ws.length + 1 := by simp
      rw [← hl] at hp
      exact wireAddrs_spec K os rest _ p hp

theorem wireAddrs_length_le : ∀ (base : ℕ) (os : List (Option ℕ)), (wireAddrs base os).length ≤ os.length
  | _, [] => by simp [wireAddrs]
  | base, none :: os => by
    have := wireAddrs_length_le base os
    simp only [wireAddrs, List.length_cons]; omega
  | base, some _ :: os => by
    have := wireAddrs_length_le (base + 1) os
    simp only [wireAddrs, List.length_cons]; omega

section Nodes

variable {K : RecordKit} {R : Record}

/-- An identity on a node of the program that is one displacement wire. -/
theorem mapW_ident {j p : ℕ} (he : R.exprs[j]? = some (.ident p)) (hp : WireNodes K R.program [p]) :
    Record.MapW K R 1 j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
  rw [← hL.1]
  exact wireSrc_nodes hp

end Nodes

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-! ## The disk -/

/-- **The emitted vector of the disk grows the record.** -/
theorem sGrow_vacDiskStep (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    Record.SGrow K r (vacDiskStep ops uTag pA fi fm r) := by
  obtain ⟨fn, fR, fL, fmap⟩ := fm
  cases fR with
  | none =>
    have hn : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ r).exprs = r.exprs ++
        [.cup pA, .ident r.program.length, .mtensor fmap (r.exprs.length + 1),
          .mcomp r.exprs.length (r.exprs.length + 2), .fixed uTag [] [], .apply (r.exprs.length + 3)
            (r.exprs.length + 4)] := by
      simp [vacDiskStep, vacDiskNodes, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords,
        Record.pushExprs_exprs]
    have hp : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ r).program = r.program ++ [.dual pA] := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_program]
    have hf : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ r).forms = r.forms.map fun h =>
        if h.node = fn then ⟨r.exprs.length + 5, none, none, r.exprs.length + 3⟩ else h := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_forms,
        vacDiskNode, vacDiskMap]
    refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun Rf hR _ hF => ?_⟩
    have a0 := at_new hn hR (i := 0) (by simp)
    have a1 := at_new hn hR (i := 1) (by simp)
    have a2 := at_new hn hR (i := 2) (by simp)
    have a3 := at_new hn hR (i := 3) (by simp)
    have a4 := at_new hn hR (i := 4) (by simp)
    have a5 := at_new hn hR (i := 5) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4 a5
    have hX : Record.MapW K Rf 0 (r.exprs.length + 4) := mapW_fixed a4 (by simp [WireNodes])
    have hM : Record.MapW K Rf 0 (r.exprs.length + 3) := mapW_mcomp (mapW_cup a0) a3
    have hN : Record.MapW K Rf 0 (r.exprs.length + 5) := mapW_apply hX a5
    refine ⟨fun g hg => ?_, fun j hj1 hj2 e _ _ => ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · exact ⟨hM.mono (by omega), hN⟩
      · exact hF h hh
    · rw [hn] at hj2
      simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      have : j = r.exprs.length ∨ j = r.exprs.length + 1 ∨ j = r.exprs.length + 2 ∨ j = r.exprs.length + 3 ∨
          j = r.exprs.length + 4 ∨ j = r.exprs.length + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (mapW_cup (n := 4) a0).srcOK
      · exact Or.inl (.ident a1)
      · exact Or.inl (.right a2 (.ident a1))
      · exact (hM.mono (by omega)).srcOK
      · exact (hX.mono (by omega)).srcOK
      · exact (hN.mono (by omega)).srcOK
  | some b =>
    have hn : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ r).exprs = r.exprs ++
        [.fixedMap (ops.holdTag true b) [r.program.length + 1] [r.program.length + 1], .cup pA,
          .mtensor r.exprs.length (r.exprs.length + 1), .ident r.program.length, .mtensor fmap (r.exprs.length + 3),
          .mcomp (r.exprs.length + 2) (r.exprs.length + 4), .fixed (ops.baseTag b) [] [r.program.length + 1],
          .apply (r.exprs.length + 5) (r.exprs.length + 6)] := by
      simp [vacDiskStep, vacDiskNodes, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords,
        Record.pushExprs_exprs]
    have hp : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ r).program =
        r.program ++ (WordNode.dual pA :: [WordNode.letter (K.wire b).1 (K.wire b).2]) := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_program]
    have hf : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ r).forms = r.forms.map fun h =>
        if h.node = fn then ⟨r.exprs.length + 7, some b, none, r.exprs.length + 5⟩ else h := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_forms,
        vacDiskNode, vacDiskMap]
    refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun Rf hR _ hF => ?_⟩
    have a0 := at_new hn hR (i := 0) (by simp)
    have a1 := at_new hn hR (i := 1) (by simp)
    have a2 := at_new hn hR (i := 2) (by simp)
    have a3 := at_new hn hR (i := 3) (by simp)
    have a4 := at_new hn hR (i := 4) (by simp)
    have a5 := at_new hn hR (i := 5) (by simp)
    have a6 := at_new hn hR (i := 6) (by simp)
    have a7 := at_new hn hR (i := 7) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4 a5 a6 a7
    have hw : WireNodes K Rf.program [r.program.length + 1] := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      have hlt : r.program.length + 1 < (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ r).program.length := by
        rw [hp]; simp
      refine ⟨b, ?_⟩
      rw [extends_word hR hlt, hp, show r.program ++ (WordNode.dual pA :: [WordNode.letter (K.wire b).1 (K.wire b).2]) =
        (r.program ++ [WordNode.dual pA]) ++ [WordNode.letter (K.wire b).1 (K.wire b).2] by simp,
        show r.program.length + 1 = (r.program ++ [WordNode.dual pA]).length by simp]
      exact word_letterNode_at _ [] (K.wire b)
    have hH : Record.MapW K Rf 1 r.exprs.length := mapW_fixedMap a0 hw
    have hC : Record.MapW K Rf 0 (r.exprs.length + 1) := mapW_cup a1
    have hT : Record.MapW K Rf (1 + 0) (r.exprs.length + 2) := mapW_mtensor hH hC a2
    have hM : Record.MapW K Rf 1 (r.exprs.length + 5) := mapW_mcomp hT a5
    have hX : Record.MapW K Rf 0 (r.exprs.length + 6) := mapW_fixed a6 (by simp [WireNodes])
    have hN : Record.MapW K Rf 0 (r.exprs.length + 7) := mapW_apply hX a7
    refine ⟨fun g hg => ?_, fun j hj1 hj2 e _ _ => ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · exact ⟨hM.mono (by omega), hN⟩
      · exact hF h hh
    · rw [hn] at hj2
      simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      have : j = r.exprs.length ∨ j = r.exprs.length + 1 ∨ j = r.exprs.length + 2 ∨ j = r.exprs.length + 3 ∨ j = r.exprs.length + 4 ∨ j = r.exprs.length + 5 ∨ j = r.exprs.length + 6 ∨
          j = r.exprs.length + 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hH.mono (by omega)).srcOK
      · exact (hC.mono (by omega)).srcOK
      · exact (hT.mono (by omega)).srcOK
      · exact Or.inl (.ident a3)
      · exact Or.inl (.right a4 (.ident a3))
      · exact (hM.mono (by omega)).srcOK
      · exact (hX.mono (by omega)).srcOK
      · exact (hN.mono (by omega)).srcOK

/-! ## The face beyond -/

section Beyond

variable (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

/-- **A rotation of a content with its form by the letters of items grows the pair.** -/
theorem pGrow_vacRotStep (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    PGrow K rf (vacRotStep ops r₀ Y rf) := by
  by_cases hY : Y = []
  · subst hY
    simp only [vacRotStep, ↓reduceIte]
    exact PGrow.refl rf
  · rw [vacRotStep_eq ops r₀ hY rf]
    exact (pGrow_program rf (rf.1.program ++ (dualChain r₀ rf.1.program.length Y).1) ⟨_, rfl⟩).trans
      (pGrow_rotStep ops hrot (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)
        (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1, rf.2))

omit hrot in
/-- **The juxtaposition of a content with its form and the base vector `β_N` grows the pair.** -/
theorem pGrow_vacJuxtStep (N pA : ℕ) (rf : Record × BVForm) (hpA : pA < rf.1.program.length)
    (hpw : rf.1.program.word pA = [K.wire N]) : PGrow K rf (vacJuxtStep ops N pA rf) := by
  obtain ⟨r, f₁⟩ := rf
  simp only at hpA hpw
  have hn : (vacJuxtStep ops N pA (r, f₁)).1.exprs = r.exprs ++
      [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA],
        .fixedMap (ops.gatherTag f₁.right f₁.left none (some N))
          (wireAddrs r.program.length [ops.gatherR f₁.right f₁.left none (some N),
            ops.gatherL f₁.right f₁.left none (some N)])
          (wireAddrs (r.program.length + (wireAddrs r.program.length [ops.gatherR f₁.right f₁.left none (some N),
            ops.gatherL f₁.right f₁.left none (some N)]).length) [f₁.right, f₁.left] ++ [pA]),
        .mtensor f₁.map (r.exprs.length + 1), .mcomp (r.exprs.length + 2) (r.exprs.length + 3),
        .scalar (ops.gatherConst f₁.right f₁.left none (some N)) (r.exprs.length + 4),
        .juxt f₁.node r.exprs.length] := by
    simp [vacJuxtStep, juxtNodes, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords]
  have hp : (vacJuxtStep ops N pA (r, f₁)).1.program = r.program ++
      wireNodes K ([ops.gatherR f₁.right f₁.left none (some N), ops.gatherL f₁.right f₁.left none (some N)] ++
        [f₁.right, f₁.left]) := by
    simp [vacJuxtStep, Record.pushExprs_program, Record.pushExpr, Record.vacPushWords]
  have hf : (vacJuxtStep ops N pA (r, f₁)).2 = ⟨r.exprs.length + 6, ops.gatherR f₁.right f₁.left none (some N),
      ops.gatherL f₁.right f₁.left none (some N), r.exprs.length + 5⟩ := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords]
  refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun Rf hR _ hF => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  have a2 := at_new hn hR (i := 2) (by simp)
  have a3 := at_new hn hR (i := 3) (by simp)
  have a4 := at_new hn hR (i := 4) (by simp)
  have a5 := at_new hn hR (i := 5) (by simp)
  have a6 := at_new hn hR (i := 6) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4 a5 a6
  have hwn : WireNodes K Rf.program (wireAddrs r.program.length [ops.gatherR f₁.right f₁.left none (some N),
      ops.gatherL f₁.right f₁.left none (some N)]) := by
    intro q hq
    obtain ⟨hlt, w, hw⟩ := wireAddrs_spec K _ [f₁.right, f₁.left] r.program q hq
    refine ⟨w, ?_⟩
    rw [extends_word hR (by rw [hp]; exact hlt), hp]
    exact hw
  have hG : Record.MapW K Rf 2 (r.exprs.length + 2) :=
    (mapW_fixedMap a2 hwn).mono (le_trans (wireAddrs_length_le _ _) (by simp))
  have hβ : Record.MapW K Rf 0 r.exprs.length := mapW_fixed a0 (by simp [WireNodes])
  have hwA : WireNodes K Rf.program [pA] := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine ⟨N, ?_⟩
    rw [extends_word hR (by rw [hp, List.length_append]; omega), hp, WordProgram.word_append _ _ hpA, hpw]
  have hH : Record.MapW K Rf 1 (r.exprs.length + 1) := mapW_fixedMap a1 hwA
  have hT : Record.MapW K Rf (2 + 1) (r.exprs.length + 3) := mapW_mtensor hF.1 hH a3
  have hC : Record.MapW K Rf 2 (r.exprs.length + 4) := mapW_mcomp hG a4
  have hS : Record.MapW K Rf 2 (r.exprs.length + 5) := mapW_scalar hC a5
  have hJ : Record.MapW K Rf (0 + 0) (r.exprs.length + 6) := mapW_juxt hF.2 hβ a6
  refine ⟨by rw [hf]; exact ⟨hS, hJ⟩, fun j hj1 hj2 e _ _ => ?_⟩
  change r.exprs.length ≤ j at hj1
  rw [hn] at hj2
  simp only [List.length_append, List.length_cons, List.length_nil] at hj2
  have : j = r.exprs.length ∨ j = r.exprs.length + 1 ∨ j = r.exprs.length + 2 ∨ j = r.exprs.length + 3 ∨
      j = r.exprs.length + 4 ∨ j = r.exprs.length + 5 ∨ j = r.exprs.length + 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hβ.mono (by omega)).srcOK
  · exact (hH.mono (by omega)).srcOK
  · exact (hG.mono (by omega)).srcOK
  · exact (hT.mono (by omega)).srcOK
  · exact (hC.mono (by omega)).srcOK
  · exact (hS.mono (by omega)).srcOK
  · exact (hJ.mono (by omega)).srcOK

/-- **The content of the face beyond after the vacuum step**, read from a record whose forms have their sources. -/
theorem sGrow_vacBeyondStep (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record)
    (hpA : pA < r.program.length) (hpw : r.program.word pA = [K.wire N]) :
    Record.Extends r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) ∧
      ∀ Rf, (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r).Extends Rf →
        (∀ i, i < (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r).exprs.length → RotAt Rf i) → FW K Rf r →
        FormW K Rf fm → FW K Rf (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) ∧
          CritOK K Rf r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  have g₁ := pGrow_vacRotStep ops hrot r₀ Y₁ (r, fm)
  have hpA₁ : pA < (vacRotStep ops r₀ Y₁ (r, fm)).1.program.length := lt_of_lt_of_le hpA g₁.ext.programLength_le
  have hpw₁ : (vacRotStep ops r₀ Y₁ (r, fm)).1.program.word pA = [K.wire N] := by
    rw [extends_word g₁.ext hpA, hpw]
  have g := (g₁.trans (pGrow_vacJuxtStep ops N pA _ hpA₁ hpw₁)).trans
    (pGrow_vacRotStep ops hrot r₀ Y₂ _)
  set rf := vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm))) with hrf
  have hfo : rf.1.forms = r.forms := by
    simp only [hrf]
    have e₁ : ∀ (Y : List RItem) (x : Record × BVForm), (vacRotStep ops r₀ Y x).1.forms = x.1.forms := by
      intro Y x
      unfold vacRotStep
      split
      · rfl
      · simp [Record.pushExprs_forms, Record.vacPushWords]
    have e₂ : ∀ x : Record × BVForm, (vacJuxtStep ops N pA x).1.forms = x.1.forms := by
      intro x
      simp [vacJuxtStep, Record.pushExprs_forms, Record.pushExpr, Record.vacPushWords]
    rw [e₁, e₂, e₁]
  have hB : vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r = (rf.1.vacSetContent fj rf.2.node).vacSetForm fm.node rf.2 := rfl
  have hE : (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r).exprs = rf.1.exprs := by rw [hB]; rfl
  have hP : (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r).program = rf.1.program := by rw [hB]; rfl
  have hext : rf.1.Extends (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := ⟨⟨[], by simp [hP]⟩, ⟨[], by simp [hE]⟩⟩
  refine ⟨extends_trans g.ext hext, fun Rf hR hrA hF hfm => ?_⟩
  have hR' : rf.1.Extends Rf := extends_trans hext hR
  obtain ⟨hf', hc⟩ := g.step Rf hR' (fun i hi => hrA i (by rw [hE]; exact hi)) hfm
  refine ⟨fun g' hg => ?_, fun j hj1 hj2 => hc j hj1 (by rw [← hE]; exact hj2)⟩
  rw [hB] at hg
  simp only [Record.vacSetForm, Record.vacSetContent, hfo, List.mem_map] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  split_ifs
  · exact hf'
  · exact hF h hh

/-- **The vacuum step grows the record.** -/
theorem sGrow_vacFull (r : Record) (i : ℕ) : Record.SGrow K r (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact Record.SGrow.refl r
  · next fm hfm =>
    split
    · exact Record.SGrow.refl r
    · next N _ =>
      have g₁ : Record.SGrow K r (r.vacTrees i (K.wire N)) :=
        sGrow_of_same ⟨_, vacTrees_program r i (K.wire N)⟩ (vacTrees_exprs r i (K.wire N)) rfl
      have g₂ := g₁.trans (sGrow_vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
        (r.vacTrees i (K.wire N)))
      split
      · exact g₂
      · next fm₂ hfm₂ =>
        obtain ⟨hm₂, -⟩ := Record.formOfNode_mem_node hfm₂
        have ed := (sGrow_vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
          (r.vacTrees i (K.wire N))).ext
        have hpA₀ : r.program.length < (r.vacTrees i (K.wire N)).program.length := by
          rw [vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
        obtain ⟨hext, hstep⟩ := sGrow_vacBeyondStep ops hrot r N r.program.length (r.vacFaceIdx (r.graph.vacKb i))
          fm₂ (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2
          (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)))
          (lt_of_lt_of_le hpA₀ ed.programLength_le) (by rw [extends_word ed hpA₀, vacTrees_word_pA])
        refine ⟨extends_trans g₂.ext hext, fun Rf hR hrA hF => ?_⟩
        have hl := hext.length_le
        obtain ⟨hF₂, hc₂⟩ := g₂.step Rf (extends_trans hext hR) (fun j hj => hrA j (by omega)) hF
        obtain ⟨hF₃, hc₃⟩ := hstep Rf hR hrA hF₂ (hF fm₂ hm₂)
        exact ⟨hF₃, critOK_trans hl hc₂ hc₃⟩

end Beyond

end SymPlGH.Paper.Section14Composite
