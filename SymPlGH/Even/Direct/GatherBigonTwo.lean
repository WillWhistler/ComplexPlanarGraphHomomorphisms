module

public import SymPlGH.Even.Direct.GatherBigonRun

/-!
# The gather of the interior of a chord on two disks

Theorem 14.10 and Lemma 14.23. When the inner sides
of a chord are not linked through the interior, the interior is two disks, one on `w` and one on `u`. The gather fuses
the disk on `w` and moves the vacuum of the bank `false` of its owner out through the last strip of the stem of `Q`,
next to the owner; then it fuses the disk on `u` and moves the vacuum of its owner out through the same stem, around
the strip of `P`, the COPY node of its vertex and the two corners. The exit of the vacuum of the owner on `w` writes
data with the facts of a gather, on which the disk on `u` stays a disk the gather fuses
(`ReplayTable.FoldedExtraction.chordGather_two_exit`, `ReplayTable.FoldedExtraction.chordGather_two_exitDisk`). These
are the steps of `chordGatherTwo`, and the gather before the bundling gives the facts the bundling needs
(`ReplayTable.FoldedExtraction.chordGather_two`), with the events of the exits. The
born wires carry the current of their vacuum (`bornWords`). The bundling of the stem of `Q` reads the gathered bigon as
one chord again, its interior attached to its inner sides and natural for the passage of `A_L`
(`GatherDone.finishChord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

namespace ReplayTable.FoldedExtraction

variable {X : T.FoldedExtraction}

/-- **The bundling of a gathered bigon reads it as one chord** (Theorem 14.10 and Lemma 14.23):
after the gather before the
bundling, the bundling of the stem of `Q` from the corner at the step `P.2.1` carries the facts of the gather at its
scale, and the bigon is read as one chord whose interior is the gathered interior and the unbundling junction,
attached to its inner sides and natural for the passage of `A_L`. -/
theorem GatherDone.finishChord {ws : WordProgram} {M : LiveMap} {D₀ : ClearData} {b e₀ : ℕ} {E : List WiringEvent}
    {d e₁ u : ℕ} {B : List (ℕ × Word)} {P : ClearData × ℕ × List MacroVertex} {sc : K}
    (G : X.GatherDone ws M D₀ b e₀ E d e₁ u B P sc) (bg : M.WhiteBigonAt d) :
      X.GatherFacts ws M D₀ (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀) b 0 (P.2.1 + 1) e₀
        (entranceLabel fun e => (B.lookup e).getD [])
        (E ++ bundleEventsD P.1.m (revLinks (P.1.root (M.bigonQ d)) (P.1.stem (M.bigonQ d))) b P.2.1) sc ∧
      ChordAt M (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).old
        (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).stem (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).fringe d
        e₁ u (sweepName b P.2.1 3) (sweepName b P.2.1 4) ((P.1.stem (M.bigonQ d)).map (·.1))
        (P.2.2 ++ [gatherJunction M P.1 d b P.2.1 e₀]) ∧
      (∀ v ∈ P.2.2 ++ [gatherJunction M P.1 d b P.2.1 e₀], ∃ q ∈ v.2,
        NamesLinked (P.2.2 ++ [gatherJunction M P.1 d b P.2.1 e₀]) u q.1 ∨
          NamesLinked (P.2.2 ++ [gatherJunction M P.1 d b P.2.1 e₀]) (sweepName b P.2.1 3) q.1) ∧
      ∀ v ∈ P.2.2 ++ [gatherJunction M P.1 d b P.2.1 e₀], IsNaturalState T.alphabet.dim T.q (T.pass false)
        (v.2.flatMap (portWord (macroWord (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).m)))
        (nodeState T.alphabet (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).m.1
          (macroWord (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).m) v) := by
  obtain ⟨G, GA, nat, born⟩ := G
  have W : WrittenData T M P.1.m P.1.hostIn P.1.legs (T.stemPhysical M P.1.root P.1.stem P.1.fringe) P.1.old
      P.1.root P.1.stem P.1.fringe := G.written
  obtain ⟨⟨-, qB, -, -⟩, -, -, -⟩ := bg.byShore W.coloured W.shored
  obtain ⟨G', -⟩ := G.bundleCorner qB GA.ne fun j => entranceLabel_of_nil (born j)
  obtain ⟨CA, att⟩ := GA.bundle_chordAt G.written bg b P.2.1 e₀
  exact ⟨G', CA, att, GA.bundle_natural G.written bg G.slots G.empty G.helen false nat⟩

/-- **A node beside a fused disk stays natural** for a passage: the fusion keeps the words at its ports. -/
theorem GatherFacts.natural_after_fuse {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd)
    {v : MacroVertex} (hv : v ∈ rest) {s : Bool}
    (nat : IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord D.m)))
      (nodeState T.alphabet D.m.1 (macroWord D.m) v)) :
    IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord (X.fuseD D O rest IO Bd).m)))
      (nodeState T.alphabet (X.fuseD D O rest IO Bd).m.1 (macroWord (X.fuseD D O rest IO Bd).m) v) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := G.written
  have N := (GatherFacts.start (X := X) G.written G.faces G.slots G.empty G.helen G.pre B).fuseDisk H
  have W' : WrittenData T M (X.fuseD D O rest IO Bd).m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe)
      (rest ++ [X.fusedOwner D.m O IO Bd]) D.root D.stem D.fringe := N.written
  exact N.natural W.wf G.slots (W.nodes.symm.subset (List.mem_append_right _ (H.hold.symm.subset
    (List.mem_append_right _ hv)))) (W'.nodes.symm.subset (List.mem_append_right _ (List.mem_append_left _ hv))) nat

/-- **The gather of a chord on two disks, the owner on `w` without a vacuum of the bank `false`**
(Section 14): the owner on `w` is natural; the vacuum of the owner on `u`, when it has one, leaves around the strip of
`P`; these are the steps of `chordGatherTwo`, and they give the facts the bundling needs. -/
theorem chordGather_two_wNone {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold) {Ou Ow rest : List MacroVertex} {IOu IOw : List ℕ}
    (Hw : X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)])
    (Hu₁ : X.DiskFuse M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) Ou
      (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu [(u,false)])
    (hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa = none) :
    X.GatherDone ws M D₀ b e₀ (Ec ++ X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw) d e₁ u
      (X.chordBornTwo M D d b u w Ou Ow rest IOu IOw) (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw)
      (X.chordGatherScaleTwo M D d b u w Ou Ow rest IOu IOw) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have col := W.coloured
  obtain ⟨-, -, nd4, -⟩ := bg.byShore col W.shored
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd4
  obtain ⟨⟨pq, -, -⟩, ⟨qfp, qfq⟩, -⟩ := nd4
  obtain ⟨⟨fu, fu'⟩, -⟩ := chordSides_face S.written S.faces bg C
  have rowW := Hw.row S.written
  set D₁ := X.fuseD D Ow (Ou ++ rest) IOw [(w,true)] with hD₁
  set Ow₁ := X.fusedOwner D.m Ow IOw [(w,true)] with hOw₁
  have empty₀ : ∀ k j, k < 8 → entranceLabel (fun _ => ([] : Word)) (sweepName b k j) = [] := fun _ _ _ =>
    entranceLabel_of_nil rfl
  have W₁ : D₁.Written T M :=
    ((GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word)) empty₀).fuseDisk Hw).written
  have rowU := Hu₁.row W₁
  have flags₁ : ∀ l ∈ D.stem (M.bigonQ d), l.2.2.2 = false := fun l hl => by
    rw [C.stemQ, List.mem_singleton] at hl
    rw [hl]
  have hstem₁ : D.stem (M.bigonQ d) = [] ++ [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  have natW₁ := Hw.noneNatural S.written hfw
  set D₂ := X.fuseD D₁ Ou (rest ++ [Ow₁]) IOu [(u,false)] with hD₂
  set Ou₂ := X.fusedOwner D₁.m Ou IOu [(u,false)] with hOu₂
  have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] = (D₁, 8) := by
    simp only [ownerGatherD, hfw, hD₁]
  have hS : X.chordGatherScaleTwo M D d b u w Ou Ow rest IOu IOw =
      1 * (X.fusedNode D.m Ow IOw [(w,true)]).2.scale * (X.fusedNode D₁.m Ou IOu [(u,false)]).2.scale := by
    rw [one_mul]
    simp only [chordGatherScaleTwo, hgw]
  rw [hS]
  have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] = rest ++ [Ow₁] := by
    simp only [ownerRest, hfw, hOw₁]
  have hOwA : X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)] = Ow₁ := by
    simp only [ownerAfter, hfw, hOw₁]
  cases hfu : (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fa with
  | none =>
    -- both owners natural: bundle at the step `8`
    have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word)) empty₀).fuseDisk Hw
    have G₂ := G₁.fuseDisk Hu₁
    have natW := G₁.natural_after_fuse Hu₁ (List.mem_append_right _ (List.mem_singleton_self _)) natW₁
    have natU := Hu₁.noneNatural W₁ hfu
    have GA : GatherAt M D₂ d e₁ u [Ow₁, Ou₂] := by
      refine ⟨C.stemP, C.bareP, C.bareQ, C.fringeP, C.fringeQ, by show D.stem _ ≠ []; rw [C.stemQ]; simp, flags₁,
        ?_, ?_, fun v hv => ?_⟩
      · show [Ow₁, Ou₂].Subperm ((rest ++ [Ow₁]) ++ [Ou₂])
        rw [List.append_assoc]
        exact (List.sublist_append_right rest _).subperm
      · show ([Ow₁, Ou₂].flatMap Prod.snd).Perm ((u,false) :: (D.stem (M.bigonQ d)).map fun l => (l.1,true))
        rw [C.stemQ]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowW, rowU, List.map_cons, List.map_nil,
          List.singleton_append]
        exact List.Perm.swap _ _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · rw [rowW]; simp
        · rw [rowU]; simp
    have hgu : X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = (D₂, 8) := by
      simp only [ownerGatherD, hfu, hD₂]
    have hOuA : X.ownerAfter D₁ b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = Ou₂ := by
      simp only [ownerAfter, hfu, hOu₂]
    have hP : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = (D₂, 8, [Ow₁, Ou₂]) := by
      simp only [chordGatherTwo, hgw, hrestU, hOwA, hgu, hOuA]
    have hB : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = [] := by
      simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.append_nil]
    have hE : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw = [] := by
      simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu, List.append_nil]
    rw [hP, hB, hE, List.append_nil]
    exact GatherDone.of_words (fun _ => rfl) G₂ GA (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact natW
      · exact natU) (fun _ => rfl)
  | some ωu =>
    -- the vacuum of the owner on `u` leaves around the strip of `P`: a wire born at the step `8`
    set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ωu,true)] (fun _ => []) with hWb
    have born₀ : ∀ k j, k < 8 → entranceLabel Wb (sweepName b k j) = [] := fun k j hk =>
      entranceLabel_of_nil (by rw [hWb, bornWords_off j _ _ (by omega)])
    have bR := bornWords_label b 8 [(X.vacLetter ωu,true)] (fun _ => [])
    have uR'' : entranceLabel Wb (sweepName b (8 + 1) 1) = [] :=
      entranceLabel_of_nil (by rw [hWb, bornWords_off 1 _ _ (by omega)])
    have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) born₀).fuseDisk Hw
    have G₂ := G₁.fuseDisk Hu₁
    have natW := G₁.natural_after_fuse Hu₁ (List.mem_append_right _ (List.mem_singleton_self _)) natW₁
    obtain ⟨hv, hx, hb, hsrc, htgt, yWord, -, typedJ, hvb, natJ⟩ := Hu₁.lastFactor W₁ hfu
    have gv := Hu₁.fusedGather W₁
    have hold₂ : D₂.old.Perm (Ou₂ :: (rest ++ [Ow₁])) := List.perm_append_comm
    have hf : ∀ p ∈ Ou₂.2, M.SameFace (M.pair (M.bigonQ d)) (D₂.rf p.1) ∧
        M.SameFace (D₂.rf p.1) (M.pair (M.bigonQ d)) := by
      rw [rowU]
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨fu, fu'⟩
    set Ou₂' : MacroVertex := (.inr (unglueLast (X.currentCup ωu) (X.fuseF D₁.m Ou IOu [(u,false)]).e₀
      (D₂.m.1.length + 1) (X.vexprE (X.fuseF D₁.m Ou IOu [(u,false)])
      (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fb) (X.fusedNode D₁.m Ou IOu [(u,false)]).2.map
      ((X.fuseF D₁.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) D₂.m.1.length),
      Ou₂.2 ++ [(sweepName b 8 0,true)]) with hOu₂'
    obtain ⟨G₄, nat₄, -, -, -, old₄⟩ := G₂.exitOwner bg [] w e₃ hstem₁ Ou₂ (rest ++ [Ow₁]) hold₂ hv gv hx hb hsrc htgt
      yWord typedJ hvb natJ hf bR uR'' (fun W₃ sl₃ => T.exitFar_planar M _ W₃ bg C.stemP C.bareP C.fringeQ [] w e₃
        hstem₁ (owner := Ou₂') (by simp [unglueD]) (List.mem_append_right _ List.mem_cons_self) (by simp [hOu₂'])
        (by simp [hOu₂', rowU]) _ _ (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact sl₃.fresh 0
          · exact sl₃.fresh 1) (fun e => by have := (sweepName_injective b e).2; omega))
      [Ow₁] (List.forall_mem_singleton.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      (List.forall_mem_singleton.mpr natW)
    have stem₄ : ∀ k, k ≠ M.bigonQ d → Function.update D.stem (M.bigonQ d)
        (exitStem [] w e₃ (sweepName b (8 + 1) 0) (sweepName b 8 0) (sweepName b (8 + 1) 1)
          (legName (M.name (M.bigonQ d)))) k = D.stem k := fun k hk => Function.update_of_ne hk _ _
    set D₄ := T.exitD M (unglueD D₂ Ou₂ (rest ++ [Ow₁]) (X.vexprE (X.fuseF D₁.m Ou IOu [(u,false)])
        (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fb) (X.fusedNode D₁.m Ou IOu [(u,false)]).2.map (X.currentCup ωu) ωu
        (X.fuseF D₁.m Ou IOu [(u,false)]).e₀
        ((X.fuseF D₁.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
        (M.bigonQ d) [] w e₃ ωu (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) with hD₄
    have stemQ₄ : D₄.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false),
        (sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
      show Function.update D.stem (M.bigonQ d) _ (M.bigonQ d) = _
      rw [Function.update_self]
      rfl
    have GA : GatherAt M D₄ d e₁ u [Ow₁, Ou₂'] := by
      refine ⟨(stem₄ _ pq).trans C.stemP, (stem₄ _ fun h => qfq h.symm).trans C.bareP,
        (stem₄ _ fun h => qfp h.symm).trans C.bareQ, C.fringeP, C.fringeQ, by rw [stemQ₄]; simp, ?_, ?_, ?_, ?_⟩
      · intro l hl
        rw [stemQ₄] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> rfl
      · rw [old₄]
        refine List.Sublist.subperm ?_
        simp only [List.append_assoc, List.singleton_append, List.cons_append]
        exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans
          (List.sublist_append_right rest _)
      · rw [stemQ₄]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowW, hOu₂', rowU, List.map_cons,
          List.map_nil, List.singleton_append, List.cons_append]
        exact List.Perm.swap _ _ _
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · rw [rowW]; simp
        · simp [hOu₂']
    have stem₁ : D₁.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
    have hgu : X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = (D₄, 8 + 2) := by
      simp only [ownerGatherD, hfu, stem₁, lastLinkY₁, lastLinkY₂, List.dropLast_singleton, List.getLast?_singleton,
        Option.map_some, Option.getD_some]
      try rfl
    have hOuA : X.ownerAfter D₁ b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = Ou₂' := by
      simp only [ownerAfter, hfu]
      try rfl
    have hP : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = (D₄, 8 + 2, [Ow₁, Ou₂']) := by
      simp only [chordGatherTwo, hgw, hrestU, hOwA, hgu, hOuA]
    have hB : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = [(sweepName b 8 0, [(X.vacLetter ωu, true)])] := by
      simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.nil_append]
    have hE : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
        exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
      simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu, List.nil_append]
    rw [hP, hB, hE]
    exact GatherDone.of_words (fun e => by rw [lookup_born, hWb]; rfl) G₄ GA
      (fun v hv => nat₄ v (by simpa using hv))
      (fun j => by rw [hWb, bornWords_off j _ _ (by omega)] : ∀ j, Wb (sweepName b (8 + 2) j) = [])

/-- **The exit of the vacuum of the owner on `w`** (Section 14): when the owner fused on the disk
on `w` has a vacuum, the gather of that owner (its ungluing and the exit of the vacuum through the stem of `Q`) writes
data with the facts of a gather at the step `10`, with the event of its exit, for born words that carry the current of
the vacuum on the wire born at the step `8` and none on the second wire of the exit: the unglued owner is natural, the
other old nodes keep the words of their ports, the word program is extended, the faces of the ribbons are kept, and the
old nodes are the others, the unglued owner and the vacuum. -/
theorem chordGather_two_exit {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold) {Ou Ow rest : List MacroVertex} {IOw : List ℕ}
    (Hw : X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)]) {ωw : ℕ}
    (hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa = some ωw) (Wb : ℕ → Word)
    (h0 : ∀ k j, k < 8 → Wb (sweepName b k j) = []) (h8 : Wb (sweepName b 8 0) = [(X.vacLetter ωw,true)])
    (h9 : Wb (sweepName b (8 + 1) 1) = []) :
    let D₁ := X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]
    let D₃ := (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1
    let Ow₁' := X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)]
    X.GatherFacts ws M D₀ D₃ b 0 (8 + 2) e₀ (entranceLabel Wb)
        (Ec ++ exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1)) (X.fusedNode D.m Ow IOw [(w,true)]).2.scale ∧
      (∀ v ∈ ([] : List MacroVertex) ++ [Ow₁'], IsNaturalState T.alphabet.dim T.q (T.pass false)
        (v.2.flatMap (portWord (macroWord D₃.m))) (nodeState T.alphabet D₃.m.1 (macroWord D₃.m) v)) ∧
      (∀ v ∈ Ou ++ rest, ∀ p ∈ v.2, macroWord D₃.m p.1 = macroWord D₁.m p.1) ∧
      (∃ more : WordProgram, D₃.m.1 = D₁.m.1 ++ more) ∧
      (∀ e ∈ D₁.m.2.1.map Prod.fst, D₃.rf e = D₁.rf e) ∧
      D₃.old = ((Ou ++ rest) ++ [Ow₁']) ++ [(.inl ωw,[(sweepName b (8 + 1) 1,false)])] := by
  intro D₁ D₃ Ow₁'
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have qB := (bg.byShore W.coloured W.shored).1.2.1
  obtain ⟨-, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
  have rowW := Hw.row S.written
  set Ow₁ := X.fusedOwner D.m Ow IOw [(w,true)] with hOw₁
  obtain ⟨hvW, hxW, hbW, hsrcW, htgtW, yWordW, -, typedJW, hvbW, natJW⟩ := Hw.lastFactor S.written hfw
  have gvW := Hw.fusedGather S.written
  have hold₁ : D₁.old.Perm (Ow₁ :: (Ou ++ rest)) := List.perm_append_comm
  have hfW : ∀ p ∈ Ow₁.2, M.SameFace (M.pair (M.bigonQ d)) (D₁.rf p.1) ∧
      M.SameFace (D₁.rf p.1) (M.pair (M.bigonQ d)) := by
    rw [rowW]
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨fw, fw'⟩
  have hstem₁ : D₁.stem (M.bigonQ d) = [] ++ [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  have stemQ₀ : D.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  set Ow₁'' : MacroVertex := (.inr (unglueLast (X.currentCup ωw) (X.fuseF D.m Ow IOw [(w,true)]).e₀
    (D₁.m.1.length + 1) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
    (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map
    ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) D₁.m.1.length),
    Ow₁.2 ++ [(sweepName b 8 0,true)]) with hOw₁''
  have hOw : Ow₁' = Ow₁'' := by
    simp only [Ow₁', ownerAfter, hfw]
    try rfl
  have hD₃ : D₃ = T.exitD M (unglueD D₁ Ow₁ (Ou ++ rest) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
      (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map (X.currentCup ωw) ωw
      (X.fuseF D.m Ow IOw [(w,true)]).e₀
      ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
      (M.bigonQ d) [] w e₃ ωw (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) := by
    simp only [D₃, ownerGatherD, hfw, stemQ₀, lastLinkY₁, lastLinkY₂, List.dropLast_singleton,
      List.getLast?_singleton, Option.map_some, Option.getD_some]
    try rfl
  rw [hD₃, hOw]
  have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) fun k j hk =>
    entranceLabel_of_nil (h0 k j hk)).fuseDisk Hw
  obtain ⟨G₃, rest'⟩ := G₁.exitOwner bg [] w e₃ hstem₁ Ow₁ (Ou ++ rest) hold₁ hvW gvW hxW hbW hsrcW htgtW yWordW
    typedJW hvbW natJW hfW (by rw [entranceLabel_words, h8]) (entranceLabel_of_nil h9)
    (fun W₂ sl₂ => T.exitLocal_planar M _ W₂ qB [] w e₃ hstem₁ (owner := Ow₁'') (by simp [unglueD])
      (List.mem_append_right _ List.mem_cons_self) (by simp [hOw₁'']) [] (by simp [hOw₁'', rowW]) _ _
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact sl₂.fresh 0
        · exact sl₂.fresh 1) (fun e => by have := (sweepName_injective b e).2; omega))
    [] (by simp) (by simp)
  exact ⟨G₃.congr_scale (one_mul _), rest'⟩

/-- **The disk on `u` after the exit of the vacuum of the owner on `w`** (Section 14): the data
of the gather of the owner on `w` are written, keep the face of `u`, and the disk on `u` is a disk the gather fuses on
them beside the other old nodes after that gather. -/
theorem chordGather_two_exitDisk {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    {Ou Ow rest : List MacroVertex} {IOu IOw : List ℕ} (Hw : X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)])
    (Hu₁ : X.DiskFuse M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) Ou
      (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu [(u,false)]) {ωw : ℕ}
    (hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa = some ωw) :
    let D₃ := (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1
    D₃.Written T M ∧ X.DiskFuse M D₃ Ou (X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)]) IOu [(u,false)] ∧
      D₃.rf u = D.rf u := by
  intro D₃
  set D₁ := X.fuseD D Ow (Ou ++ rest) IOw [(w,true)] with hD₁
  have W₁ : D₁.Written T M := ((GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
    fun _ _ _ => entranceLabel_of_nil rfl).fuseDisk Hw).written
  obtain ⟨G₃₀, -, words₃, prog₃, rf₃, old₃⟩ := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw
    (bornWords b 8 [(X.vacLetter ωw,true)] fun _ => []) (fun k j hk => by
      rw [bornWords_off j _ _ (by omega)]) (bornWords_born b 8 _ _) (bornWords_off 1 _ _ (by omega))
  have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] =
      (rest ++ [X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)]]) ++
        [(.inl ωw,[(sweepName b (8 + 1) 1,false)])] := by
    simp only [ownerRest, hfw]
  have hold₃ : D₃.old.Perm (Ou ++ X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)]) := by
    rw [old₃, hrestU]
    simp [List.append_assoc]
  have uName₁ : u ∈ D₁.m.2.1.map Prod.fst :=
    fuseD_inNames M D₁ W₁ Hu₁.hold Hu₁.ports u (List.mem_append_right _ (List.mem_singleton_self _))
  have pw₃ : ∀ e ∈ IOu ++ [(u,false)].map Prod.fst, macroWord D₃.m e = macroWord D₁.m e := by
    intro e he
    have hq : ∃ q ∈ Ou.flatMap Prod.snd, q.1 = e := by
      rcases List.mem_append.mp he with h | h
      · exact ⟨(e,false), Hu₁.ports.symm.subset (List.mem_append_left _ (mem_bothEnds.mpr h)), rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact ⟨q, Hu₁.ports.symm.subset (List.mem_append_right _ hq), rfl⟩
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact words₃ v (List.mem_append_left _ hv) q hqv
  exact ⟨G₃₀.written, Hu₁.keep W₁ hold₃ prog₃ pw₃ fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact rf₃ u uName₁, rf₃ u uName₁⟩

/-- **The gather of a chord on two disks, the owner on `w` with a vacuum of the bank `false`**
(Section 14): the vacuum of the owner on `w` leaves next to it; then the disk on `u` is fused and the vacuum of
its owner, when it has one, leaves around the strip of `P`; these are the steps of `chordGatherTwo`, and they give
the facts the bundling needs. -/
theorem chordGather_two_wSome {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold) {Ou Ow rest : List MacroVertex} {IOu IOw : List ℕ}
    (Hw : X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)])
    (Hu₁ : X.DiskFuse M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) Ou
      (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu [(u,false)]) {ωw : ℕ}
    (hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa = some ωw) :
    X.GatherDone ws M D₀ b e₀ (Ec ++ X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw) d e₁ u
      (X.chordBornTwo M D d b u w Ou Ow rest IOu IOw) (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw)
      (X.chordGatherScaleTwo M D d b u w Ou Ow rest IOu IOw) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have col := W.coloured
  obtain ⟨-, -, nd4, -⟩ := bg.byShore col W.shored
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd4
  obtain ⟨⟨pq, -, -⟩, ⟨qfp, qfq⟩, -⟩ := nd4
  obtain ⟨⟨fu, fu'⟩, -⟩ := chordSides_face S.written S.faces bg C
  have rowW := Hw.row S.written
  set D₁ := X.fuseD D Ow (Ou ++ rest) IOw [(w,true)] with hD₁
  set Ow₁ := X.fusedOwner D.m Ow IOw [(w,true)] with hOw₁
  set Ow₁' : MacroVertex := (.inr (unglueLast (X.currentCup ωw) (X.fuseF D.m Ow IOw [(w,true)]).e₀
    (D₁.m.1.length + 1) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
    (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map
    ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) D₁.m.1.length),
    Ow₁.2 ++ [(sweepName b 8 0,true)]) with hOw₁'
  set D₃ := T.exitD M (unglueD D₁ Ow₁ (Ou ++ rest) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
    (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map (X.currentCup ωw) ωw
    (X.fuseF D.m Ow IOw [(w,true)]).e₀
    ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
    (M.bigonQ d) [] w e₃ ωw (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) with hD₃
  set rest₃ : List MacroVertex := (rest ++ [Ow₁']) ++ [(.inl ωw,[(sweepName b (8 + 1) 1,false)])] with hrest₃
  have stemQ₀ : D.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] = (D₃, 8 + 2) := by
    simp only [ownerGatherD, hfw, stemQ₀, lastLinkY₁, lastLinkY₂, List.dropLast_singleton, List.getLast?_singleton,
      Option.map_some, Option.getD_some]
    try rfl
  have hS : X.chordGatherScaleTwo M D d b u w Ou Ow rest IOu IOw =
      (X.fusedNode D.m Ow IOw [(w,true)]).2.scale * (X.fusedNode D₃.m Ou IOu [(u,false)]).2.scale := by
    simp only [chordGatherScaleTwo, hgw]
  rw [hS]
  have hOwA : X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)] = Ow₁' := by
    simp only [ownerAfter, hfw]
    try rfl
  have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] = rest₃ := by
    simp only [ownerRest, hfw, hOwA]
    try rfl
  -- the exit of the vacuum of the owner on `w`, on a run whose born words carry its current at the step `8`
  have wExit : ∀ Wb : ℕ → Word, (∀ k j, k < 8 → Wb (sweepName b k j) = []) →
      Wb (sweepName b 8 0) = [(X.vacLetter ωw,true)] → Wb (sweepName b (8 + 1) 1) = [] →
      X.GatherFacts ws M D₀ D₃ b 0 (8 + 2) e₀ (entranceLabel Wb)
        (Ec ++ exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1)) (X.fusedNode D.m Ow IOw [(w,true)]).2.scale ∧
        (∀ v ∈ ([] : List MacroVertex) ++ [Ow₁'], IsNaturalState T.alphabet.dim T.q (T.pass false)
          (v.2.flatMap (portWord (macroWord D₃.m))) (nodeState T.alphabet D₃.m.1 (macroWord D₃.m) v)) ∧
        (∀ v ∈ Ou ++ rest, ∀ p ∈ v.2, macroWord D₃.m p.1 = macroWord D₁.m p.1) ∧
        (∃ more : WordProgram, D₃.m.1 = D₁.m.1 ++ more) ∧
        (∀ e ∈ D₁.m.2.1.map Prod.fst, D₃.rf e = D₁.rf e) ∧
        D₃.old = ((Ou ++ rest) ++ [Ow₁']) ++ [(.inl ωw,[(sweepName b (8 + 1) 1,false)])] := by
    intro Wb h0 h8 h9
    have h := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw Wb h0 h8 h9
    simp only [hgw, hOwA] at h
    exact h
  -- the disk on `u` stays a disk the fusion takes
  obtain ⟨W₃, Hu₃, rfU⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
  simp only [hgw, hrestU] at W₃ Hu₃ rfU
  have rowU := Hu₃.row W₃
  have stem₃ : ∀ k, k ≠ M.bigonQ d → D₃.stem k = D.stem k := fun k hk => Function.update_of_ne hk _ _
  have stemQ₃ : D₃.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false),
      (sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
    show Function.update D.stem (M.bigonQ d) _ (M.bigonQ d) = _
    rw [Function.update_self]
    rfl
  have own₃ : Ow₁' ∈ rest₃ := by simp [hrest₃]
  set D₄ := X.fuseD D₃ Ou rest₃ IOu [(u,false)] with hD₄
  set Ou₄ := X.fusedOwner D₃.m Ou IOu [(u,false)] with hOu₄
  cases hfu : (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fa with
  | none =>
    -- the owner on `u` is natural: bundle at the step `10`
    obtain ⟨G₃, nat₃, -⟩ := wExit (bornWords b 8 [(X.vacLetter ωw,true)] fun _ => [])
      (fun k j hk => by rw [bornWords_off j _ _ (by omega)])
      (bornWords_born b 8 _ _) (bornWords_off 1 _ _ (by omega))
    have G₄ := G₃.fuseDisk Hu₃
    have natW := G₃.natural_after_fuse Hu₃ own₃ (nat₃ Ow₁' (by simp))
    have natU := Hu₃.noneNatural W₃ hfu
    have GA : GatherAt M D₄ d e₁ u [Ow₁', Ou₄] := by
      refine ⟨(stem₃ _ pq).trans C.stemP, (stem₃ _ fun h => qfq h.symm).trans C.bareP,
        (stem₃ _ fun h => qfp h.symm).trans C.bareQ, C.fringeP, C.fringeQ, by
          show D₃.stem _ ≠ []; rw [stemQ₃]; simp, fun l hl => by
          change l ∈ D₃.stem (M.bigonQ d) at hl
          rw [stemQ₃] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> rfl, ?_, ?_, fun v hv => ?_⟩
      · show [Ow₁', Ou₄].Subperm (rest₃ ++ [Ou₄])
        refine List.Sublist.subperm ?_
        simp only [hrest₃, List.append_assoc, List.singleton_append, List.cons_append]
        exact (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))).trans
          (List.sublist_append_right rest _)
      · show ([Ow₁', Ou₄].flatMap Prod.snd).Perm ((u,false) :: (D₃.stem (M.bigonQ d)).map fun l => (l.1,true))
        rw [stemQ₃]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hOw₁', rowW, rowU, List.map_cons,
          List.map_nil, List.singleton_append, List.cons_append, List.nil_append]
        exact List.perm_middle (l₁ := [(w,true),(sweepName b 8 0,true)]) (l₂ := [])
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · simp [hOw₁']
        · rw [rowU]; simp
    have hgu : X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)] = (D₄, 8 + 2) := by
      simp only [ownerGatherD, hfu, hD₄]
    have hOuA : X.ownerAfter D₃ b (8 + 2) Ou rest₃ IOu [(u,false)] = Ou₄ := by
      simp only [ownerAfter, hfu, hOu₄]
    have hP : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = (D₄, 8 + 2, [Ow₁', Ou₄]) := by
      simp only [chordGatherTwo, hgw, hrestU, hOwA, hgu, hOuA]
    have hB : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = [(sweepName b 8 0, [(X.vacLetter ωw, true)])] := by
      simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.append_nil]
    have hE : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
        exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
      simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu, List.append_nil]
    rw [hP, hB, hE]
    exact GatherDone.of_words (Wb := bornWords b 8 [(X.vacLetter ωw,true)] fun _ => [])
      (fun e => by rw [lookup_born]; rfl) G₄ GA (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact natW
      · exact natU) (fun j => by rw [bornWords_off j _ _ (by omega)] :
        ∀ j, bornWords b 8 [(X.vacLetter ωw,true)] (fun _ => []) (sweepName b (8 + 2) j) = [])
  | some ωu =>
    -- both vacua leave: wires born at the steps `8` and `10`; bundle at the step `12`
    set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ωw,true)]
      (bornWords b 10 [(X.vacLetter ωu,true)] fun _ => []) with hWb
    have offU : ∀ k j, k ≠ 8 → Wb (sweepName b k j) =
        bornWords b 10 [(X.vacLetter ωu,true)] (fun _ => []) (sweepName b k j) := fun k j h8 =>
      bornWords_off j _ _ h8
    obtain ⟨G₃, nat₃, -⟩ := wExit Wb
      (fun k j hk => by rw [offU k j (by omega), bornWords_off j _ _ (by omega)])
      (bornWords_born b 8 _ _) (by rw [offU 9 1 (by omega), bornWords_off 1 _ _ (by omega)])
    have bRu : (entranceLabel Wb (sweepName b 10 0)).map Prod.fst = [(X.vacLetter ωu,true)] := by
      rw [entranceLabel_words, offU 10 0 (by omega)]
      exact bornWords_born b 10 _ _
    have uRu'' : entranceLabel Wb (sweepName b (10 + 1) 1) = [] :=
      entranceLabel_of_nil (by rw [offU 11 1 (by omega), bornWords_off 1 _ _ (by omega)])
    have G₄ := G₃.fuseDisk Hu₃
    have natW := G₃.natural_after_fuse Hu₃ own₃ (nat₃ Ow₁' (by simp))
    obtain ⟨hv, hx, hb, hsrc, htgt, yWord, -, typedJ, hvb, natJ⟩ := Hu₃.lastFactor W₃ hfu
    have gv := Hu₃.fusedGather W₃
    have hold₄ : D₄.old.Perm (Ou₄ :: rest₃) := List.perm_append_comm
    have hf : ∀ p ∈ Ou₄.2, M.SameFace (M.pair (M.bigonQ d)) (D₄.rf p.1) ∧
        M.SameFace (D₄.rf p.1) (M.pair (M.bigonQ d)) := by
      rw [rowU]
      intro p hp
      rw [List.mem_singleton.mp hp]
      show M.SameFace _ (D₃.rf u) ∧ M.SameFace (D₃.rf u) _
      rw [rfU]
      exact ⟨fu, fu'⟩
    have hstem₄ : D₄.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false)] ++
        [(sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := stemQ₃
    set Ou₄' : MacroVertex := (.inr (unglueLast (X.currentCup ωu) (X.fuseF D₃.m Ou IOu [(u,false)]).e₀
      (D₄.m.1.length + 1) (X.vexprE (X.fuseF D₃.m Ou IOu [(u,false)])
      (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fb) (X.fusedNode D₃.m Ou IOu [(u,false)]).2.map
      ((X.fuseF D₃.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) D₄.m.1.length),
      Ou₄.2 ++ [(sweepName b 10 0,true)]) with hOu₄'
    obtain ⟨G₆, nat₆, -, -, -, old₆⟩ := G₄.exitOwner (kk := 8 + 2) bg [(w,e₃,sweepName b (8 + 1) 0,false)]
      (sweepName b 8 0) (sweepName b (8 + 1) 1) hstem₄ Ou₄ rest₃ hold₄ hv gv hx hb hsrc htgt yWord typedJ hvb natJ hf
      bRu uRu'' (fun W₅ sl₅ => T.exitFar_planar M _ W₅ bg ((stem₃ _ pq).trans C.stemP)
        ((stem₃ _ fun h => qfq h.symm).trans C.bareP) C.fringeQ [(w,e₃,sweepName b (8 + 1) 0,false)]
        (sweepName b 8 0) (sweepName b (8 + 1) 1) hstem₄ (owner := Ou₄') (by simp [unglueD])
        (List.mem_append_right _ List.mem_cons_self) (by simp [hOu₄']) (by simp [hOu₄', rowU]) _ _
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact sl₅.fresh 0
          · exact sl₅.fresh 1) (fun e => by have := (sweepName_injective b e).2; omega))
      [Ow₁'] (List.forall_mem_singleton.mpr own₃) (List.forall_mem_singleton.mpr natW)
    set D₆ := T.exitD M (unglueD D₄ Ou₄ rest₃ (X.vexprE (X.fuseF D₃.m Ou IOu [(u,false)])
      (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fb) (X.fusedNode D₃.m Ou IOu [(u,false)]).2.map (X.currentCup ωu) ωu
      (X.fuseF D₃.m Ou IOu [(u,false)]).e₀
      ((X.fuseF D₃.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) (sweepName b (8 + 2) 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) [(w,e₃,sweepName b (8 + 1) 0,false)] (sweepName b 8 0)
      (sweepName b (8 + 1) 1) ωu (sweepName b (8 + 2) 0) (sweepName b (8 + 2 + 1) 0)
      (sweepName b (8 + 2 + 1) 1) with hD₆
    have stem₆ : ∀ k, k ≠ M.bigonQ d → D₆.stem k = D.stem k := fun k hk =>
      (Function.update_of_ne hk _ _).trans (stem₃ k hk)
    have stemQ₆ : D₆.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false),
        (sweepName b 8 0,sweepName b (8 + 1) 1,sweepName b (8 + 2 + 1) 0,false),
        (sweepName b (8 + 2) 0,sweepName b (8 + 2 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
      show Function.update D₃.stem (M.bigonQ d) _ (M.bigonQ d) = _
      rw [Function.update_self]
      rfl
    have GA : GatherAt M D₆ d e₁ u [Ow₁', Ou₄'] := by
      refine ⟨(stem₆ _ pq).trans C.stemP, (stem₆ _ fun h => qfq h.symm).trans C.bareP,
        (stem₆ _ fun h => qfp h.symm).trans C.bareQ, C.fringeP, C.fringeQ, by rw [stemQ₆]; simp, fun l hl => by
          rw [stemQ₆] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> rfl, ?_, ?_, fun v hv => ?_⟩
      · rw [old₆]
        refine List.Sublist.subperm ?_
        simp only [hrest₃, List.append_assoc, List.singleton_append, List.cons_append]
        exact (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))).trans
          (List.sublist_append_right rest _)
      · rw [stemQ₆]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hOw₁', rowW, hOu₄', rowU, List.map_cons,
          List.map_nil, List.singleton_append, List.cons_append, List.nil_append]
        exact List.perm_middle (l₁ := [(w,true),(sweepName b 8 0,true)])
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · simp [hOw₁']
        · simp [hOu₄']
    have hgu : X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)] = (D₆, 8 + 2 + 2) := by
      simp only [ownerGatherD, hfu, stemQ₃, lastLinkY₁, lastLinkY₂, List.dropLast_cons_cons, List.dropLast_singleton,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.map_some, Option.getD_some]
      try rfl
    have hOuA : X.ownerAfter D₃ b (8 + 2) Ou rest₃ IOu [(u,false)] = Ou₄' := by
      simp only [ownerAfter, hfu]
      try rfl
    have hP : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = (D₆, 8 + 2 + 2, [Ow₁', Ou₄']) := by
      simp only [chordGatherTwo, hgw, hrestU, hOwA, hgu, hOuA]
    have hB : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw =
        [(sweepName b 8 0, [(X.vacLetter ωw, true)]), (sweepName b (8 + 2) 0, [(X.vacLetter ωu, true)])] := by
      simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.cons_append, List.nil_append]
    have hE : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
        exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) ++
          exitEvents (sweepName b (8 + 2) 0) 1 (sweepName b (8 + 2 + 1) 1) := by
      simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu]
    rw [hP, hB, hE, ← List.append_assoc]
    exact GatherDone.of_words (fun e => by rw [lookup_born, hWb]; congr 1; funext e'; rw [lookup_born]; rfl)
      G₆ GA (fun v hv => nat₆ v (by simpa using hv)) (fun j => by
      rw [offU (8 + 2 + 2) j (by omega), bornWords_off j _ _ (by omega)] :
        ∀ j, Wb (sweepName b (8 + 2 + 2) j) = [])

/-- **The gather of the interior of a chord on two disks** (Section 14): from the data
after the clearing, whose inner sides are not joined through the interior, the part joined to `u` a disk on `u` and the
other part a disk on `w`, beside the other old nodes `rest`, the gather before the bundling gives the facts the
bundling needs, with the events of the clearing and of the gather. -/
theorem chordGather_two {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hl : ¬ NamesLinked Oold u w) (split : Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u))
    (ioSplit : IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u))
    (portsU : (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])))
    (portsW : (portList (unlinkedPart Oold u)).Perm
      (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])))
    (du : DiskOn (linkedPart Oold u) [u]) (dw : DiskOn (unlinkedPart Oold u) [w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    X.GatherDone ws M D₀ b e₀ (Ec ++ X.chordEvents M D d b u w Oold rest IO) d e₁ u
      (X.chordBorn M D d b u w Oold rest IO) (X.chordGatherPre M D d b u w Oold rest IO)
      (X.chordGatherScale M D d b u w Oold rest IO) := by
  have hS : X.chordGatherScale M D d b u w Oold rest IO = X.chordGatherScaleTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordGatherScale, hl, ↓reduceIte, chordGatherScaleTwo]
  have hP : X.chordGatherPre M D d b u w Oold rest IO = X.chordGatherTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordGatherPre, hl, ↓reduceIte]
  have hB : X.chordBorn M D d b u w Oold rest IO = X.chordBornTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordBorn, hl, ↓reduceIte]
  have hE : X.chordEvents M D d b u w Oold rest IO = X.chordEventsTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordEvents, hl, ↓reduceIte]
  rw [hP, hB, hE, hS]
  set Ou := linkedPart Oold u with hOu
  set Ow := unlinkedPart Oold u with hOw
  set IOu := linkedNames IO Oold u with hIOu
  set IOw := unlinkedNames IO Oold u with hIOw
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have nd := chordAt_names_nodup T W bg C
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have ndUW : (IOu ++ IOw).Nodup := ioSplit.nodup_iff.mp ndIO
  have apart : ∀ e ∈ IOu ++ [(u,false)].map Prod.fst, e ∉ IOw := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact fun h' => (List.nodup_append.mp ndUW).2.2 e h e h' rfl
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      exact fun h' => uIO (ioSplit.symm.subset (List.mem_append_right _ h'))
  obtain ⟨Hw, Hu⟩ :=
    X.chordFuse_two S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du dw hold
  have Hu₁ := DiskFuse.afterFuse S.written Hw Hu apart
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none => exact chordGather_two_wNone S wf₀ slots₀ bg C Hw Hu₁ hfw
  | some ωw => exact chordGather_two_wSome S wf₀ slots₀ bg C Hw Hu₁ hfw

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
