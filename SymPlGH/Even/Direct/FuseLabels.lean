module

public import SymPlGH.Even.Direct.FuseJoins
public import SymPlGH.Even.Direct.White.WhitePetalFuseOwnerLabels
public import SymPlGH.Even.Direct.LabelCarrySteps

/-!
# The label invariants through the fusion of a disk

Lemmas 14.23 and 14.37. The fusion of a disk of
record nodes into one owner (`ReplayTable.FoldedExtraction.fuseWrite`) carries the label invariants of a state
(`ReplayTable.FoldedExtraction.fuseWrite_routeStep`), given the strand correspondence of the fusion (`FuseJoinsStmt`,
`FuseStartsStmt`): it is a step in region form without events (`fuseWrite_regionStep`), so the labelled letters of its
drawing are those of the state; the new region joins what the disk joined and the node starts of the fused owner
continue those of the disk, so the labels stay passage components (`RegionStep.labelComponents`); the fused owner is no
strip; and it is typed by the labels of its ports (`fusedOwner_ownerTyped`) when the transport continues the letters it
copies and the old labels, among them the vacua, the adjoint products and the coupons of the disk, have no table source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The fusion of a disk carries the label invariants of a state** (Lemmas 14.23 and 14.37), with the same
labelled letters, given the strand correspondence of the fusion, when the transport continues the letters it copies,
the old labels have no table source and the owner recipes of the disk continue every letter at most once. -/
theorem fuseWrite_routeStep
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (st : MacroState) (O Z : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed) (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (recNodes : ∀ v ∈ O, T.RecordNode st.1 v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (once : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce st.1.1 listOne tsrc)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    RouteStep T listOne tsrc st (st.afterMove (X.fuseWrite st.1 O IO Bd) []) L := by
  have h := X.fuseWrite_regionStep rec wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  obtain ⟨-, -, -, -, hBd, -, -, -, -, names, words, -⟩ :=
    X.fuseWrite_spec st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  have lens : ∀ e ∈ IO ++ Bd.map Prod.fst,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length :=
    fun e he => lr.lens (in_names e he) (oldBased e he).1
  have hP : ∀ q, portLabels (st.afterMove (X.fuseWrite st.1 O IO Bd) []) q = portLabels st q :=
    portLabels_congr (p := st) (p' := st.afterMove (X.fuseWrite st.1 O IO Bd) []) rfl (List.append_nil _)
  have notStrip : ∀ v ∈ [X.fusedOwner st.1 O IO Bd], ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut → False := by
    intro v hv sh legIn yIn yOut legOut hvs
    rw [List.mem_singleton.mp hv] at hvs
    exact absurd (congrArg Prod.fst hvs) (by simp [fusedOwner, stripNode])
  have rep : ReplaysOn T.oldLetters (st.afterMove (X.fuseWrite st.1 O IO Bd) []).1 (replayRecord L []) := by
    intro e he hold'
    obtain ⟨he₀, heI⟩ := (names e).mp he
    have hw := words e he₀ heI
    change ∀ a ∈ macroWord (X.fuseWrite st.1 O IO Bd) e, a.1 ∈ T.oldLetters at hold'
    show (L e).map Prod.fst = macroWord (X.fuseWrite st.1 O IO Bd) e
    rw [hw] at hold' ⊢
    exact lr.replays e he₀ hold'
  have newOwners : ∀ v ∈ [X.fusedOwner st.1 O IO Bd], ∀ recipe, v.1 = .inr recipe → ∀ q ∈ v.2,
      ∀ a ∈ macroWord (st.afterMove (X.fuseWrite st.1 O IO Bd) []).1 q.1, a.1 ∈ T.oldLetters := by
    intro v hv recipe _ q hq a ha
    rw [List.mem_singleton.mp hv] at hq
    have hqB : q ∈ Bd := by rw [← hBd]; exact hq
    have hqn : q.1 ∈ IO ++ Bd.map Prod.fst := List.mem_append_right _ (List.mem_map_of_mem hqB)
    have hw := words q.1 (in_names q.1 hqn) (bd_out q hqB)
    have ha' : a ∈ macroWord st.1 q.1 := by rw [← hw]; exact ha
    exact (oldBased q.1 hqn).1 a ha'
  refine ⟨fun ⟨ow, lc, sl⟩ => ⟨?_, ?_, ?_⟩, lr.step h rep newOwners
    fun v hv sh legIn yIn yOut legOut hvs => (notStrip v hv sh legIn yIn yOut legOut hvs).elim⟩
  · refine h.ownerLabels ow fun v hv recipe hrec => ?_
    refine X.fusedOwner_ownerTyped htr (fun s ω hω h1 => hold ω (T.vacuaOld s ω hω) h1)
      (fun _ _ _ _ _ h1 => hold _ (X.productAdjointOld _ _).1 h1) O IO Bd rfl (fun e _ b => hP (e, b)) wf hn kinds
      ports in_names oldBased (fun v' hv' l hl h1 => ?_) lens ow v hv recipe hrec
    rcases recNodes v' hv' with ⟨l', hl', hvl⟩ | ⟨r, hr, -⟩
    · rw [hl] at hvl
      cases hvl
      exact hold l hl' h1
    · rw [hl] at hr
      cases hr
  · exact h.labelComponents T listOne tsrc lc
      (FJ st O Z IO Bd wf hn kinds recNodes ports nd bd_out bdNd in_names oldBased plane joined)
      (h.origins_in_drawing T fun x hx hs _ _ =>
        absurd ((h.names_sub (ribbon_of_mem_drawingPositions hx)).resolve_left hs) (by simp))
      (FS st O Z IO Bd wf hn kinds recNodes ports nd bd_out bdNd in_names oldBased plane joined ow once lens)
  · exact h.stripLabels sl fun v hv _ sh legIn yIn yOut legOut hvs =>
      (notStrip v hv sh legIn yIn yOut legOut hvs).elim

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
