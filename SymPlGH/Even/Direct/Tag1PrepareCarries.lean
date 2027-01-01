module

public import SymPlGH.Even.Direct.SideCarries
public import SymPlGH.Even.Direct.PassOptLabels
public import SymPlGH.Even.Direct.Bigon.BigonPrepareY

/-!
# The preparation of the black bigon move carries the label invariants

Lemmas 14.9 and 14.23. The preparation of the black bigon move
(`ReplayTable.tag1Prepare`) inserts the two-leg COPY nodes before the bare corners, lists the legs of the two COPY
nodes of the bigon from its roots and passes the corner of `d` over its fringe leaves (`ReplayTable.tag1_passCarries`),
then prepares the endpoints `x` and `y`. Each step carries the label invariants and keeps the replay facts, on the
inputs of the steps read from the written data of the state (`ReplayTable.tag1_passInputs`). Both stages also carry
the owner labels, from the same derivation (`ReplayTable.tag1_passCarriesOwners`,
`ReplayTable.tag1_prepareCarriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The pass stage of the black bigon move carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9, 14.23 and 14.34): the two insertions of a two-leg COPY node, the two listings of the legs of a COPY node
from its root, and the pass of the corner of `d`, from replay facts whose labelled letters are empty on the names of
the move. -/
theorem tag1_passCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (opp : OldOpposite T.oldLetters st.1) {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (emptyL : ∀ k j, L (sweepName b k j) = []) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₁ := T.insertHostCopy (st.1.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length
    let P := if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
      (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)
    WiringWellFormed (st.wiring ++ P) →
      (CarriesLabels T listOne tsrc st (st.afterMove m₄ P) ∧ LabelReplay T (st.afterMove m₄ P) (replayRecord L P)) ∧
        CarriesOwners T listOne tsrc st (st.afterMove m₄ P) := by
  intro e bx ay sd m₁ m₂ m₃ σ m₄ P rec
  obtain ⟨⟨X₀, hn₀⟩, wbx, ndBx, u₁New, physBx, wf₁, ⟨X₁, hn₁⟩, way, ndBy, u₂New, physBy, wf₂, ⟨X₂, hn₂⟩, physD,
    wfP, ⟨XP, hnP⟩, physE, wf₃, -, -, opp₃, -, hn₃, path, ndPath, shapes, hostsOld₃, wh₃, wa₃, ℓOld, aOld, freshNew,
    -, ndFresh, cw₃, -, -, oldsIn, empty₃, len₃, oldsOld, names₃, -⟩ :=
    T.tag1_passInputs M st.1 hostIn legs physical old root stem fringe W d bb b hb hrx hry
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rp₄, -⟩ :=
    T.tag1_passStage M st.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rec₀ : WiringWellFormed st.wiring := wiringWellFormed_of_append_left rec
  set mP := T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))) with hmP
  have rec₁ : WiringWellFormed (st.afterMove m₁ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using rec₀
  have rec₂ : WiringWellFormed ((st.afterMove m₁ []).afterMove m₂ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using rec₀
  have rec₃ : WiringWellFormed (((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using rec₀
  -- the insertions of the two-leg COPY nodes
  obtain ⟨c₁, lr₁⟩ := T.insertHostCopy_carries listOne tsrc st [.empty] (T.L.corner sd) (legName (M.name bx))
    (hostIn bx) (hostName (M.name bx)) (sweepName b 0 3) rec₀ W.wf X₀ hn₀ wbx ndBx u₁New physBx lr
  have o₁ : CarriesOwners T listOne tsrc st (st.afterMove m₁ []) := fun _ ho =>
    T.insertHostCopy_owners listOne tsrc st [.empty] (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3) rec₀ W.wf X₀ hn₀ wbx ndBx u₁New physBx ho
  obtain ⟨c₂, lr₂⟩ := T.insertHostCopy_self_carries listOne tsrc (st.afterMove m₁ []) (T.L.corner (M.shore e))
    (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4) rec₁ wf₁ X₁ hn₁ way ndBy u₂New physBy
    lr₁
  have o₂ : CarriesOwners T listOne tsrc (st.afterMove m₁ []) ((st.afterMove m₁ []).afterMove m₂ []) := fun _ ho =>
    T.insertHostCopy_self_owners listOne tsrc (st.afterMove m₁ []) (T.L.corner (M.shore e)) (legName (M.name ay))
      (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4) rec₁ wf₁ X₁ hn₁ way ndBy u₂New physBy ho
  -- the listings of the legs of the two COPY nodes of the bigon
  obtain ⟨c₃, lr₃⟩ := T.permCopy_carries listOne tsrc ((st.afterMove m₁ []).afterMove m₂ []) (legs (M.vertex d))
    (rotateAt (root d) (legs (M.vertex d))) (rotateAt_perm _ _).symm rec₂ wf₂ X₂ hn₂ physD lr₂
  have o₃ : CarriesOwners T listOne tsrc ((st.afterMove m₁ []).afterMove m₂ [])
      (((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []) := fun _ ho =>
    T.permCopy_owners listOne tsrc ((st.afterMove m₁ []).afterMove m₂ []) (legs (M.vertex d))
      (rotateAt (root d) (legs (M.vertex d))) (rotateAt_perm _ _).symm rec₂ wf₂ X₂ hn₂ physD ho
  obtain ⟨c₄, lr₄⟩ := T.permCopy_carries listOne tsrc (((st.afterMove m₁ []).afterMove m₂ []).afterMove mP [])
    (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) (rotateAt_perm _ _).symm rec₃ wfP XP hnP physE lr₃
  have o₄ : CarriesOwners T listOne tsrc (((st.afterMove m₁ []).afterMove m₂ []).afterMove mP [])
      ((((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).afterMove m₃ []) := fun _ ho =>
    T.permCopy_owners listOne tsrc (((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []) (legs (M.vertex e))
      (rotateAt (root e) (legs (M.vertex e))) (rotateAt_perm _ _).symm rec₃ wfP XP hnP physE ho
  -- the inputs of the leaves read their flags before the pass
  have inputs : ∀ f ∈ fringe d, (f.input, true) ∈ m₃.2.2.flatMap Prod.snd := fun f hf => by
    have hx : f.input ∈ (fringe d).flatMap leafOld := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
    exact (opp₃ opp f.input (oldsIn _ hx) (oldsOld _ hx)).2
  -- the pass
  have hostsIn₃ : ∀ f ∈ fringe d, macroWord m₃ f.hostIn = [(T.L.host,false)] := fun f hf => by
    rcases hostPath_hostIn_outs (fringe d) _ _ path f hf with h | h
    · rw [h]; exact wh₃
    · obtain ⟨g, hg, hgo⟩ := List.mem_map.mp h
      rw [← hgo]; exact hostsOld₃ g hg
  have tmpNew : ∀ j, sweepName b 1 (3 + j) ∉ m₃.ribbonNames := fun j h => by
    rcases names₃ _ h with h | h | h
    · have := hb _ h; have := sweepName_ge b 1 (3 + j); omega
    · have := (sweepName_injective b h).1; omega
    · have := (sweepName_injective b h).1; omega
  have tmpNe : ∀ j, sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 0 ∧ ∀ x ∈ (fringe d).flatMap leafOld, sweepName b 1 (3 + j) ≠ σ x :=
    fun j => ⟨fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun x _ h => by have := (sweepName_injective b h).1; omega⟩
  have rep₄ := (rp₄ L lr.replays emptyL).1
  obtain ⟨⟨c₅, lr₅⟩, o₅⟩ := T.passOpt_carriesOwners listOne tsrc
    ((((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).afterMove m₃ []) sd σ (fringe d)
    (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2) st.1.1.length (fun j => sweepName b 1 (3 + j)) _ wf₃ hn₃ path ndPath shapes hostsOld₃
    hostsIn₃ wh₃ wa₃ ℓOld aOld freshNew ndFresh (cw₃.1 _ (linkEnd_mem _ _)) empty₃ len₃
    (fun x hx => mates _ (oldsOld x hx))
    (fun a c h => by
      have := (sweepName_injective b (show sweepName b 1 (3 + a) = sweepName b 1 (3 + c) from h)).2
      omega)
    tmpNew tmpNe (show WiringWellFormed (((((st.wiring ++ []) ++ []) ++ []) ++ []) ++ P) by
      simp only [List.append_nil]; exact rec) inputs lr₄
    (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) (fun x _ => emptyL 0 _) rep₄
  -- the five steps are one move
  have e₄ : (((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).afterMove m₃ [] = st.afterMove m₃ [] := by
    simp only [MacroState.afterMove_afterMove, List.nil_append]
  have e₅ : ((((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).afterMove m₃ []).afterMove
      (T.passOpt (((((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).afterMove m₃ []).1) sd σ (fringe d)
        (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2) st.1.1.length)
      (if fringe d = [] then [] else passEvents
        (fun x => (macroWord (((((st.afterMove m₁ []).afterMove m₂ []).afterMove mP []).afterMove m₃ []).1) x).length)
        (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) =
      st.afterMove m₄ P := by
    rw [e₄, MacroState.afterMove_afterMove, List.nil_append]
    rfl
  exact ⟨⟨(c₁.trans (c₂.trans (c₃.trans (c₄.trans c₅)))).of_eq e₅, lr₅.of_eq e₅⟩,
    (CarriesOwners.trans c₁ o₁ (CarriesOwners.trans c₂ o₂ (CarriesOwners.trans c₃ o₃
      (CarriesOwners.trans c₄ o₄ o₅)))).of_eq e₅⟩

/-- **The preparation of the black bigon move carries the labels and the owner labels and keeps the replay facts**
(for Lemma 14.13): the pass stage, then the preparations of `x` and of `y`, from replay facts whose
labelled letters are empty on the names of the move; the labelled letters stay empty on the names of the steps from
`7` on. -/
theorem tag1_prepareCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (opp : OldOpposite T.oldLetters st.1) {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (emptyL : ∀ k j, L (sweepName b k j) = []) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let se := M.shore e
    let osx := tag1OthersX M legs root d
    let osy := tag1OthersY M legs root d
    let m₃ := T.permCopy (T.permCopy (T.insertHostCopy (T.insertHostCopy (st.1.extendWords [.empty]) (T.L.corner sd)
      (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) (sweepName b 0 3)) (T.L.corner se)
      (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4)) (legs (M.vertex d))
      (rotateAt (root d) (legs (M.vertex d)))) (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 st.1.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 st.1.1.length
    let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 st.1.1.length
    let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
    let P := (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
        (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0) (sweepName b 1 1) (sweepName b 1 2)
        st.1.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx])
          ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
      clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
        ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) ++
      clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2)
        st.1.1.length (root ay :: osy)) b 5 (root ay :: osy)
          ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
      clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
        ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay)
    WiringWellFormed (st.wiring ++ P) →
      (CarriesLabels T listOne tsrc st (st.afterMove (T.tag1Prepare M hostIn legs root stem fringe d b st.1) P) ∧
      LabelReplay T (st.afterMove (T.tag1Prepare M hostIn legs root stem fringe d b st.1) P) (replayRecord L P) ∧
      ∀ k j, 7 ≤ k → replayRecord L P (sweepName b k j) = []) ∧
        CarriesOwners T listOne tsrc st (st.afterMove (T.tag1Prepare M hostIn legs root stem fringe d b st.1) P) := by
  intro e bx ay sd se osx osy m₃ σ m₄ La m₅ restx m₆ m₇ resty P rec
  set P₄ := (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
    (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) with hP₄
  set EA := clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0) (sweepName b 1 1) (sweepName b 1 2)
    st.1.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx]) ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La)
    with hEA
  set EB := clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
    ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) with hEB
  set EC := clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2)
    st.1.1.length (root ay :: osy)) b 5 (root ay :: osy) ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e)
    with hEC
  set ED := clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
    ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) with hED
  have recAll : WiringWellFormed (st.wiring ++ (P₄ ++ (EA ++ (EB ++ (EC ++ ED))))) := by
    have h : WiringWellFormed (st.wiring ++ ((((P₄ ++ EA) ++ EB) ++ EC) ++ ED)) := rec
    simp only [List.append_assoc] at h
    exact h
  -- the pass stage
  have rec₄ : WiringWellFormed (st.wiring ++ P₄) := by
    apply wiringWellFormed_of_append_left (B := EA ++ (EB ++ (EC ++ ED)))
    rw [List.append_assoc]; exact recAll
  obtain ⟨⟨cP, lrP⟩, oP⟩ := T.tag1_passCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe W d bb
    b hb mates hrx hry opp lr emptyL rec₄
  obtain ⟨-, wf₄, ⟨Z₄, n₄⟩, -, names₄, cw₄, -, -, emp₄, len₄, -, -, -, -, -, rp₄, -⟩ :=
    T.tag1_passStage M st.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have off₄ := (rp₄ L lr.replays emptyL).2
  have empty₄ : ∀ k j, 1 < k ∨ (k = 1 ∧ j < 3) → replayRecord L P₄ (sweepName b k j) = [] := fun k j h => by
    rw [off₄ _ (fun j' e => by have := (sweepName_injective b e).1; omega)
      (fun j' e => by have := sweepName_injective b e; omega)]
    exact emptyL k j
  -- the preparation at `x`
  obtain ⟨ndLx₁, ndLx₂, cwBx, wOx⟩ :=
    T.tag1_xInputs M st.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨⟨cX, lrX, offX⟩, oX⟩ := T.sidesX_carriesOwners listOne tsrc (st.afterMove m₄ P₄) wf₄ sd (root d) (root bx) osx
    La (stem bx) _ b 1 st.1.1.length n₄ ndLx₁ ndLx₂ cw₄ cwBx wOx
    (fun x hx => (names₄ x hx).imp_right fun ⟨j, h⟩ => ⟨0, j, by omega, h⟩) emp₄ len₄ mates
    (show WiringWellFormed ((st.wiring ++ P₄) ++ (EA ++ EB)) by
      apply wiringWellFormed_of_append_left (B := EC ++ ED)
      simp only [List.append_assoc]; exact recAll)
    lrP (empty₄ 1 1 (Or.inr ⟨rfl, by omega⟩)) (empty₄ 1 2 (Or.inr ⟨rfl, by omega⟩))
    fun k j h => empty₄ k j (Or.inl h)
  -- the preparation at `y`
  obtain ⟨-, wf₆, -, -, fresh₆, -, -, -, -, -, -, emp₆, len₆, -⟩ :=
    T.tag1_xStage M st.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨⟨Y₆, hn₆⟩, ndLy₁, ndLy₂, cwAy, cwBy, wOy⟩ :=
    T.tag1_yInputs M st.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have empty₆ : ∀ k j, 4 ≤ k → replayRecord (replayRecord L P₄) (EA ++ EB) (sweepName b k j) = [] := fun k j h =>
    (offX _ fun k' j' _ h₂ e => by have := (sweepName_injective b e).1; omega).trans (empty₄ k j (Or.inl (by omega)))
  obtain ⟨⟨cY, lrY, -⟩, oY⟩ := T.sidesY_carriesOwners listOne tsrc ((st.afterMove m₄ P₄).afterMove m₆ (EA ++ EB)) wf₆ se
    (root e) (root ay) osy (stem e) (stem ay) Y₆ b 4 st.1.1.length hn₆ ndLy₁ ndLy₂ cwAy cwBy wOy fresh₆ emp₆ len₆
    mates (show WiringWellFormed (((st.wiring ++ P₄) ++ (EA ++ EB)) ++ (EC ++ ED)) by
      simp only [List.append_assoc]; exact recAll)
    lrX (empty₆ 4 1 le_rfl) (empty₆ 4 2 le_rfl) fun k j h => empty₆ k j (by omega)
  -- the three stages are one move
  have eE : P₄ ++ ((EA ++ EB) ++ (EC ++ ED)) = P := by
    show _ = (((P₄ ++ EA) ++ EB) ++ EC) ++ ED
    simp only [List.append_assoc]
  have e₈ : ((st.afterMove m₄ P₄).afterMove m₆ (EA ++ EB)).afterMove
      (T.tag1Prepare M hostIn legs root stem fringe d b st.1) (EC ++ ED) =
      st.afterMove (T.tag1Prepare M hostIn legs root stem fringe d b st.1) P := by
    rw [MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, eE]
  have eL : replayRecord (replayRecord (replayRecord L P₄) (EA ++ EB)) (EC ++ ED) = replayRecord L P := by
    rw [← replayRecord_append, ← replayRecord_append, eE]
  refine ⟨⟨((cP.trans cX).trans cY).of_eq e₈, ?_,
    (T.tag1Prepare_replays M st.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry L lr.replays
      emptyL).2⟩, (CarriesOwners.trans (cP.trans cX) (CarriesOwners.trans cP oP oX) oY).of_eq e₈⟩
  rw [← eL]
  exact lrY.of_eq e₈

end ReplayTable

end SymPlGH.Record.Direct
