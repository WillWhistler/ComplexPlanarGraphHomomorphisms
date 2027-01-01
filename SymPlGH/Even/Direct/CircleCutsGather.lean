module

public import SymPlGH.Even.Direct.CircleCutsFuse
public import SymPlGH.Even.Direct.CircleCutsUnglue
public import SymPlGH.Even.Direct.GatherBigonRun
public import SymPlGH.Even.Direct.Tag3.Tag3Anchor
public import SymPlGH.Even.Direct.LabelReplayFacts
public import SymPlGH.Even.Direct.CircleCutsWriters
public import SymPlGH.Even.Direct.RetireLabels

/-!
# The circle cuts through the clearing, the gather and the chord of a white bigon

Theorem 14.10 and Lemmas 14.11, 14.23 and 14.34.

On written data the circle cuts of the drawing are those of its old nodes, the physical material being coupons
(`WrittenData.nodeCutSum_eq`). A run of the clearing keeps the old nodes and adds grouping junctions, which have no cap
(`StepsRecord.nodeCutSum_old`). In the gather, the fusion of a disk adds at most one circle cut per strand start and a
number polynomial in the size of the disk, at a state whose letters of one label are passage components and whose
letters of the internal ribbons are labelled (`FoldedExtraction.nodeCutSum_fuseD`); the ungluing of a vacuum adds at
most three and the letters of the other factor (`nodeCutSum_unglueD`), one letter at a fused owner
(`FoldedExtraction.DiskFuse.tgtLen_vexprE_le`); the exit of a vacuum moves a coupon (`nodeCutSum_exitD`); so the gather
of a fused disk adds at most one circle cut per strand start and a number polynomial in the size of the disk
(`FoldedExtraction.nodeCutSum_ownerGatherD`). The chord renames the interior and adds grouping junctions
(`nodeCutSum_chordOldAfter`). The letters of a ribbon of old letters are
labelled at every state with the replay facts (`LabelReplay.positionLabel_isSome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- **The owner with its last factor unglued is typed** on the program with the words of the ungluing, when the owner
reads words of the program, its factor and its map are typed, the map reads the factor and the current, and the vacuum
reads the empty word. -/
theorem typed_unglueLast_of {m : Macro} {κ ω e₀ y : ℕ} {vb J : SymPlGH.Record.Direct.Expr}
    (hw : (Expr.comp (.tensor vb (.coupon ω e₀ y)) J).Within m.1.length) (hvb : vb.Typed m.1) (hJ : J.Typed m.1)
    (hsrc : J.src m.1 = vb.tgt m.1 ++ m.1.word y) (he₀ : m.1.word e₀ = []) :
    (unglueLast κ e₀ (m.1.length + 1) vb J y m.1.length).Typed (m.1 ++ unglueWords m y) := by
  obtain ⟨⟨wb, ⟨we, wy⟩⟩, wJ⟩ := hw
  obtain ⟨-, oldW, wz, ww, -⟩ := unglueWords_spec m wy
  have ey : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y wy
  refine Expr.typed_unglueLast (typed_append _ _ vb wb hvb) (typed_append _ _ J wJ hJ) ?_ ?_ ?_ ?_
  · rw [(Expr.words_append _ _ J wJ).1, (Expr.words_append _ _ vb wb).2, ey]
    exact hsrc
  · rw [oldW e₀ we]
    exact he₀
  · rw [wz, ey]
  · rw [ww, ey]

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) in
/-- **The circle cuts of written data are those of its old nodes**: the physical material is coupons. -/
theorem WrittenData.nodeCutSum_eq {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (ws : WordProgram) :
    nodeCutSum listOne tsrc rail ws m.2.2 = nodeCutSum listOne tsrc rail ws old := by
  have hp : ∀ v ∈ M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical,
      nodeCutCount listOne tsrc rail ws v = 0 := by
    intro v hv
    have hph : T.physNode v = true := by
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
            exact T.physNode_corner (M.shore i) _ _ _
          · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
            exact T.physNode_copy _
        · simp at hv
      · obtain ⟨i, hi, hv⟩ := List.mem_flatMap.mp (W.phys.subset hv)
        rcases List.mem_append.mp hv with hv | hv
        · exact T.physNode_linkNodes _ _ _ v hv
        · obtain ⟨f, hf, hv⟩ := List.mem_flatMap.mp hv
          exact T.physNode_leaf f (W.leaves i hi f hf).1 v hv
    unfold nodeCutCount
    unfold ReplayTable.physNode at hph
    rcases h : v.1 with l | r
    · rfl
    · rw [h] at hph
      exact absurd hph Bool.false_ne_true
  have h0 : nodeCutSum listOne tsrc rail ws
      (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical) = 0 := by
    unfold nodeCutSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    exact hp v hv
  rw [nodeCutSum_perm listOne tsrc rail ws W.nodes, nodeCutSum_append_nodes, h0, Nat.zero_add]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

variable {listOne tsrc} in
/-- **Every letter of a ribbon of old letters is labelled** at a state with the replay facts. -/
theorem LabelReplay.positionLabel_isSome {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) {e j : ℕ}
    (he : e ∈ st.1.ribbonNames) (old : ∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters)
    (hj : j < (macroWord st.1 e).length) : (positionLabel st (e, j)).isSome := by
  unfold positionLabel
  rw [List.getElem?_eq_getElem (by rw [h.lens he old]; exact hj)]
  simp

/-- **A run of the clearing keeps the circle cuts of the old nodes**: it keeps them and adds grouping junctions. -/
theorem StepsRecord.nodeCutSum_old {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {D D' : ClearData} {E : List WiringEvent}
    (h : T.StepsRecord ws e₀ b k₁ k₂ D D' E)
    (hw : ∀ v ∈ D.old, ∀ recipe, v.1 = .inr recipe → recipe.Within D.m.1.length) :
    nodeCutSum listOne tsrc rail D'.m.1 D'.old = nodeCutSum listOne tsrc rail D.m.1 D.old := by
  obtain ⟨J, hJ, hJj⟩ := h.olds
  obtain ⟨more, hm, -⟩ := h.prog
  have h0 : nodeCutSum listOne tsrc rail (D.m.1 ++ more) J = 0 := by
    unfold nodeCutSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨⟨w, hw', -⟩, -⟩ := hJj v hv
    simp only [nodeCutCount, hw']
    exact cutCount_junctionRecipe listOne tsrc rail _ _ w
  rw [hJ, hm, nodeCutSum_append_nodes, nodeCutSum_append listOne tsrc rail more hw, h0, Nat.add_zero]

/-- **The exit of a vacuum keeps the circle cuts of the old nodes**: it moves a coupon. -/
theorem nodeCutSum_exitD (M : LiveMap) (D : ClearData) (i : ℕ) (pre : List StripLink) (y₁ y₂ ω r x r'' : ℕ) :
    nodeCutSum listOne tsrc rail (T.exitD M D i pre y₁ y₂ ω r x r'').m.1 (T.exitD M D i pre y₁ y₂ ω r x r'').old =
      nodeCutSum listOne tsrc rail D.m.1 D.old := by
  show nodeCutSum listOne tsrc rail D.m.1 (D.old.erase (.inl ω, [(r, false)]) ++ [(.inl ω, [(r'', false)])]) = _
  rw [nodeCutSum_append_nodes, nodeCutSum_erase listOne tsrc rail _ _ rfl, nodeCutSum_singleton]
  rfl

/-- **The ungluing of a vacuum adds at most three circle cuts to the old nodes and the letters of the first factor**
(Section 14). -/
theorem nodeCutSum_unglueD {M : LiveMap} {D : ClearData} (hW : D.Written T M) {v : MacroVertex}
    {rest : List MacroVertex} (hv₀ : D.old.Perm (v :: rest)) {vb J : SymPlGH.Record.Direct.Expr} {κ ω x y r f : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hcap : Expr.capAddrs vb = [])
    (hy : (D.m.1.word y).length = 1)
    (hty : (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length).Typed (D.m.1 ++ unglueWords D.m y)) :
    nodeCutSum listOne tsrc rail (unglueD D v rest vb J κ ω x y r f).m.1 (unglueD D v rest vb J κ ω x y r f).old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + Expr.tgtLen D.m.1 vb + 3 := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have oldIn : ∀ u ∈ D.old, u ∈ D.m.2.2 := fun u hu => W.nodes.symm.subset (List.mem_append_right _ hu)
  have vIn : v ∈ D.m.2.2 := oldIn v (hv₀.symm.subset List.mem_cons_self)
  have restIn : ∀ u ∈ rest, u ∈ D.m.2.2 := fun u hu => oldIn u (hv₀.symm.subset (List.mem_cons_of_mem _ hu))
  have hc := nodeCutCount_unglueLast_le listOne tsrc rail W.wf vIn (r := r) hv hcap hy hty
  show nodeCutSum listOne tsrc rail (D.m.1 ++ unglueWords D.m y)
    (rest ++ [(.inr (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r, true)]),
      (.inl ω, [(r, false)])]) ≤ _
  rw [nodeCutSum_append_nodes, nodeCutSum_append listOne tsrc rail _
      (fun u hu recipe hr => W.wf.recipes u (restIn u hu) recipe hr),
    nodeCutSum_perm listOne tsrc rail _ hv₀, nodeCutSum_cons listOne tsrc rail D.m.1 v rest, nodeCutSum_cons,
    nodeCutSum_singleton]
  have hω : nodeCutCount listOne tsrc rail (D.m.1 ++ unglueWords D.m y) (.inl ω, [(r, false)]) = 0 := rfl
  omega

/-- **The chord keeps the circle cuts of the old nodes** (Theorem 14.10): the old nodes off the
interior stay, the interior
is renamed and the unfolded segment adds grouping junctions. -/
theorem nodeCutSum_chordOldAfter (M : LiveMap) (hostIn root : ℕ → ℕ) (fringe : ℕ → List FringeLeaf)
    (d e₁ u w e₃ : ℕ) {Oold old : List MacroVertex} (base : ℕ) (m : Macro) (sub : Oold.Subperm old)
    (hw : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    nodeCutSum listOne tsrc rail (m.1 ++ [WordNode.empty])
        (chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m) =
      nodeCutSum listOne tsrc rail m.1 old := by
  have hwO : ∀ v ∈ Oold, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length :=
    fun v hv => hw v (sub.subset hv)
  have hwE : ∀ v ∈ eraseAll old Oold, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length :=
    fun v hv => hw v ((eraseAll_sublist' old Oold).subset hv)
  have hJ : nodeCutSum listOne tsrc rail (m.1 ++ [WordNode.empty])
      (unfoldJunctions m.1.length (m.address e₃) e₃ ((chordSeg M fringe base d).map SegTerm.xOut)) = 0 := by
    unfold nodeCutSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w', hw'⟩ := unfoldJunctions_junction _ _ _ _ v hv
    simp only [nodeCutCount, hw']
    exact cutCount_junctionRecipe listOne tsrc rail _ _ w'
  have hsum := sum_eraseAll_of_subperm sub (nodeCutCount listOne tsrc rail m.1)
  unfold chordOldAfter chordInterior
  rw [nodeCutSum_append_nodes, nodeCutSum_append_nodes, hJ, Nat.add_zero, nodeCutSum_renameNode,
    nodeCutSum_append listOne tsrc rail _ hwE, nodeCutSum_append listOne tsrc rail _ hwO]
  unfold nodeCutSum
  omega

namespace FoldedExtraction

variable (X : T.FoldedExtraction)

/-- **The fusion of a disk adds at most one circle cut per strand start to the old nodes** and a number polynomial in
the size of the disk (Section 14), at a state of the drawing of the data whose letters of one label are
passage components and whose letters of the internal ribbons are labelled. -/
theorem nodeCutSum_fuseD (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) {M : LiveMap} {D : ClearData} (hW : D.Written T M)
    {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd)
    {st : MacroState} (hst : st.1 = D.m) (hLC : LabelComponents T listOne tsrc st)
    (hlab : ∀ e ∈ IO, ∀ j < (macroWord D.m e).length, (positionLabel st (e, j)).isSome) :
    nodeCutSum listOne tsrc rail (X.fuseD D O rest IO Bd).m.1 (X.fuseD D O rest IO Bd).old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + st.strands.length +
        ((4 * (O.flatMap Prod.snd).length + 12) * IO.length + 12 * O.length + 4 * Bd.length + 2) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨dm, more⟩ := st
  obtain rfl : dm = D.m := hst
  have hn := fuseD_nodes M D hW H.hold
  have h₁ := X.nodeCutCount_fusedOwner_le rail htr hvac (st := (D.m, more)) W.wf hn H.kinds H.recNodes H.ports H.nd
    H.bd_out H.bdNd (fuseD_inNames M D hW H.hold H.ports) H.oldBased H.plane H.joined hLC hlab
  have oldIn : ∀ u ∈ D.old, u ∈ D.m.2.2 := fun u hu => W.nodes.symm.subset (List.mem_append_right _ hu)
  have restIn : ∀ u ∈ rest, u ∈ D.m.2.2 := fun u hu =>
    oldIn u (H.hold.symm.subset (List.mem_append_right _ hu))
  show nodeCutSum listOne tsrc rail (D.m.1 ++ X.fuseMoreOf D.m O IO Bd) (rest ++ [X.fusedOwner D.m O IO Bd]) ≤ _
  rw [nodeCutSum_append_nodes, nodeCutSum_singleton,
    nodeCutSum_append listOne tsrc rail _ (fun u hu recipe hr => W.wf.recipes u (restIn u hu) recipe hr),
    nodeCutSum_perm listOne tsrc rail _ H.hold, nodeCutSum_append_nodes]
  exact (Nat.add_le_add_left h₁ _).trans (by simp only [MacroState.strands]; omega)

/-- **The fusion of a disk at a state with the label invariants and the replay facts** adds at most one circle cut per
strand start to the old nodes and a number polynomial in the size of the disk (Lemmas 14.23 and 14.34). -/
theorem nodeCutSum_fuseD_of_labels (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) {M : LiveMap} {D : ClearData} (hW : D.Written T M)
    {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd)
    {st : MacroState} (hst : st.1 = D.m) (hRL : T.RouteLabels listOne tsrc st) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) :
    nodeCutSum listOne tsrc rail (X.fuseD D O rest IO Bd).m.1 (X.fuseD D O rest IO Bd).old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + st.strands.length +
        ((4 * (O.flatMap Prod.snd).length + 12) * IO.length + 12 * O.length + 4 * Bd.length + 2) := by
  refine X.nodeCutSum_fuseD listOne tsrc rail htr hvac hW H hst hRL.2.1 fun e he j hj => ?_
  have hin := fuseD_inNames M D hW H.hold H.ports e (List.mem_append_left _ he)
  have hold := (H.oldBased e (List.mem_append_left _ he)).1
  rw [← hst] at hin hold hj
  exact lr.positionLabel_isSome hin hold hj

variable {X} in
/-- **The factor beside the vacuum of a fused owner reads at most one letter** (Section 14): it is the identity of the
empty word or the vacuum coupon on its current. -/
theorem DiskFuse.tgtLen_vexprE_le {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) {ω : ℕ}
    (hfa : (X.fusedNode D.m O IO Bd).2.fa = some ω) :
    Expr.tgtLen (X.fuseD D O rest IO Bd).m.1 (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb) ≤ 1 := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨-, hx, -, -, -, -, -, -, hvb, -⟩ := H.lastFactor hW hfa
  have fits := X.fuseWrite_fits D.m O IO Bd W.wf (fuseD_nodes M D hW H.hold) (fuseD_inNames M D hW H.hold H.ports)
    H.oldBased
  cases hfb : (X.fusedNode D.m O IO Bd).2.fb with
  | none =>
    show ((X.fuseD D O rest IO Bd).m.1.word (X.fuseF D.m O IO Bd).e₀).length ≤ 1
    rw [hx]
    exact Nat.zero_le 1
  | some ω' =>
    rw [hfb] at hvb
    rcases hvb with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨l, hl, x, y, hxy, -⟩
    · cases hw
    · cases hw
    · simp only [vexprE, Expr.coupon.injEq] at hxy
      obtain ⟨rfl, -, -⟩ := hxy
      show ((X.fuseWrite D.m O IO Bd).1.word ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω') true)).length ≤ 1
      rw [fits.letter _ ω' hl true]
      exact le_rfl

/-- **The gather of a fused disk adds at most one circle cut per strand start to the old nodes** and a number
polynomial in the size of the disk (Section 14): the fusion, at a state of the drawing
of the data with the label invariants and the replay facts; the ungluing of the vacuum, at most four more; and its
exit, none. -/
theorem nodeCutSum_ownerGatherD (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData}
    {b₀ k₀ kk₀ e₀ : ℕ} {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K}
    (G : X.GatherFacts ws M D₀ D b₀ k₀ kk₀ e₀ B E sc) {O rest : List MacroVertex} {IO : List ℕ}
    {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) {st : MacroState} (hst : st.1 = D.m)
    (hRL : T.RouteLabels listOne tsrc st) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (d b kk : ℕ) :
    nodeCutSum listOne tsrc rail (X.ownerGatherD M D d b kk O rest IO Bd).1.m.1
        (X.ownerGatherD M D d b kk O rest IO Bd).1.old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + st.strands.length +
        ((4 * (O.flatMap Prod.snd).length + 12) * IO.length + 12 * O.length + 4 * Bd.length + 6) := by
  have h₁ := X.nodeCutSum_fuseD_of_labels listOne tsrc rail htr hvac G.written H hst hRL lr
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none =>
    have e : (X.ownerGatherD M D d b kk O rest IO Bd).1 = X.fuseD D O rest IO Bd := by
      simp only [ownerGatherD, hfa]
    rw [e]
    omega
  | some ω =>
    obtain ⟨hv, hx, hb, hsrc, -, yWord, -, typedJ, -, -⟩ := H.lastFactor G.written hfa
    have htl := H.tgtLen_vexprE_le G.written hfa
    have W₁ : WrittenData T M (X.fuseD D O rest IO Bd).m (X.fuseD D O rest IO Bd).hostIn
        (X.fuseD D O rest IO Bd).legs (T.stemPhysical M (X.fuseD D O rest IO Bd).root (X.fuseD D O rest IO Bd).stem
          (X.fuseD D O rest IO Bd).fringe) (X.fuseD D O rest IO Bd).old (X.fuseD D O rest IO Bd).root
        (X.fuseD D O rest IO Bd).stem (X.fuseD D O rest IO Bd).fringe := (G.fuseDisk H).written
    have e : (X.ownerGatherD M D d b kk O rest IO Bd).1 = T.exitD M (unglueD (X.fuseD D O rest IO Bd)
        (X.fusedOwner D.m O IO Bd) rest (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb)
        (X.fusedNode D.m O IO Bd).2.map (X.currentCup ω) ω (X.fuseF D.m O IO Bd).e₀
        ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true) (sweepName b kk 0) (M.pair (M.bigonQ d)))
        (M.bigonQ d) (D.stem (M.bigonQ d)).dropLast (lastLinkY₁ (D.stem (M.bigonQ d)))
        (lastLinkY₂ (D.stem (M.bigonQ d))) ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
        (sweepName b (kk + 1) 1) := by
      simp only [ownerGatherD, hfa]
    rw [e, nodeCutSum_exitD]
    have vIn : X.fusedOwner D.m O IO Bd ∈ (X.fuseD D O rest IO Bd).m.2.2 :=
      W₁.nodes.symm.subset (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have hw := W₁.wf.recipes _ vIn _ hv
    have hcap : Expr.capAddrs (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb) = [] := by
      cases (X.fusedNode D.m O IO Bd).2.fb <;> rfl
    have hvbT : (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb).Typed
        (X.fuseD D O rest IO Bd).m.1 := by
      cases (X.fusedNode D.m O IO Bd).2.fb <;> trivial
    have hU := nodeCutSum_unglueD listOne tsrc rail (G.fuseDisk H).written (v := X.fusedOwner D.m O IO Bd)
      (rest := rest) List.perm_append_comm (κ := X.currentCup ω) (r := sweepName b kk 0) (f := M.pair (M.bigonQ d))
      hv hcap (by rw [yWord]; rfl) (typed_unglueLast_of hw hvbT typedJ hsrc hx)
    omega

end FoldedExtraction

end ReplayTable

end SymPlGH.Record.Direct
