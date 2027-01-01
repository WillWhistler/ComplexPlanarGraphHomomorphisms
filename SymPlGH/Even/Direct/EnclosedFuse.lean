module

public import SymPlGH.Even.Direct.EnclosedInit
public import SymPlGH.Even.Direct.CircleCutsFuse

/-!
# The enclosed strands of a fusion

Lemma 14.23.a (Lemma 14.23: the fusion writer replaces a disk by the owner of its
fused node), Lemmas 14.23 and 14.34.

A node of a disk starts its fusion with at most the enclosed strands of the node: an owner with its vacuum coupons read
as the identities of their words encloses at most the strands of the owner (`enclosedCount_initPay_le`). Through the
elimination the strands enclosed by the caps pass closed classes of the disk (`enclosed_eliminate`), at most the strand
starts of the state (`length_elimClosed_le_strands`). So the owner of the fused disk encloses at most the strands of
the nodes of the disk, one per strand start, and a number polynomial in the size of the disk
(`nodeEnclosedCount_fusedOwner_le`), and the fusion writer adds at most these to the state
(`nodeEnclosedSum_fuseWrite_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **A node of a disk starts its fusion with at most its enclosed strands** (Section 14): a coupon has none, and an
owner with its vacuum coupons read as the identities of their words has the enclosed strands of the owner. -/
theorem enclosedCount_initPay_le (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) {ws : WordProgram}
    {word : ℕ → Word} {F : FuseAddrs} {pa : ℕ × Bool → ℕ} {rowAddr : ℕ → ℕ} (i : ℕ) {v : MacroVertex}
    (hk : X.FuseNode ws word v) (hw : ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (initPay T F pa rowAddr i v).map ≤ nodeEnclosedCount listOne tsrc ws v := by
  obtain ⟨kind, prts⟩ := v
  cases kind with
  | inl l =>
    have hc : Expr.enclosedCount ws listOne tsrc (initPay T F pa rowAddr i (.inl l, prts)).map = 0 := by
      simp only [initPay]
      split_ifs
      · exact Expr.enclosedCount_identity ws listOne tsrc _
      · exact Expr.enclosedCount_identity ws listOne tsrc _
      · exact Expr.enclosedCount_coupon ws listOne tsrc _ _ _
    rw [hc]
    exact Nat.zero_le _
  | inr r =>
    rcases hk with ⟨l, hl, -⟩ | ⟨s, ω, r', hv, -⟩ | ⟨vb, va, J₀, hr, hb, ha, tb, ta, -⟩
    · cases hl
    · cases hv
    · simp only [Sum.inr.injEq] at hr
      subst hr
      have vacOf : ∀ {s : Bool} {e : SymPlGH.Record.Direct.Expr} {l x y : ℕ}, T.OpenFactor ws s e →
          e = .coupon l x y → l ∈ T.vacua s := by
        intro s e l x y he hc
        subst hc
        rcases he with (⟨w, hw', -⟩ | ⟨l', hl', x', y', e'⟩) | ⟨w, hw'⟩
        · cases hw'
        · cases e'
          exact hl'
        · cases hw'
      have tb' : ∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ ∀ j, tsrc l 0 (ws.word y).length j = none :=
        fun l x y h => ⟨(tb l x y h).1, by rw [(tb l x y h).2]; exact hvac true l (vacOf hb h)⟩
      have ta' : ∀ l x y, va = .coupon l x y → ws.word x = [] ∧ ∀ j, tsrc l 0 (ws.word y).length j = none :=
        fun l x y h => ⟨(ta l x y h).1, by rw [(ta l x y h).2]; exact hvac false l (vacOf ha h)⟩
      show Expr.enclosedCount ws listOne tsrc (.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀) ≤ _
      exact Expr.enclosedCount_factorSplit_le ws listOne tsrc (hw _ rfl) tb' ta'

/-- **The owner of a fused disk has at most the enclosed strands of the nodes of the disk and one per strand start**,
besides a number polynomial in the size of the disk (Lemmas 14.23 and 14.34). -/
theorem nodeEnclosedCount_fusedOwner_le (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) {st : MacroState} {O Z : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (wf : st.1.WellFormed) (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (recNodes : ∀ v ∈ O, T.RecordNode st.1 v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (hLC : LabelComponents T listOne tsrc st)
    (hlab : ∀ e ∈ IO, ∀ j < (macroWord st.1 e).length, (positionLabel st (e, j)).isSome) :
    nodeEnclosedCount listOne tsrc (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) (X.fusedOwner st.1 O IO Bd) ≤
      nodeEnclosedSum listOne tsrc st.1.1 O + st.strands.length +
        ((4 * (O.flatMap Prod.snd).length + 28) * IO.length + 28 * O.length + 4 * Bd.length + 2) := by
  set m := st.1 with hm
  obtain ⟨fits, pf, rowsOK⟩ := X.fuseWrite_reads m O IO Bd wf hn in_names oldBased
  obtain ⟨kinds', inEs⟩ := X.fuseWrite_nodes m O IO Bd wf hn kinds ports
  have h0 := X.fuseNet_init (S := fun _ => True) fits pf kinds' rowsOK ports nd bd_out bdNd inEs
    (fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩)
  have plane' : PlanarRows ((X.fuseStart m O IO Bd).map Prod.fst ++ [(Bd.map Direct.mate).reverse]) := by
    rw [X.fuseStart_fst]; exact plane
  have joined' : RowsJoined ((X.fuseStart m O IO Bd).map Prod.fst) Bd := by
    rw [X.fuseStart_fst]; exact joined
  obtain ⟨hE, -, -⟩ := FuseNet.eliminateAll fits pf IO.length (X.fuseStart m O IO Bd) IO rfl h0 plane' joined'
  obtain ⟨rowPerm, V, hRep, -⟩ := FuseNet.close fits pf hE
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  -- the addresses of the recipes
  have hF := X.fuseAddrsOf_below m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)
  have hpa : ∀ q, X.fusePA m O IO Bd q < (m.1 ++ X.fuseMoreOf m O IO Bd).length := by
    intro q
    obtain ⟨e, bb⟩ := q
    cases bb with
    | true => exact X.fuseKeyAddr_lt _ _ _ _ _
    | false =>
      show m.address e < _
      have hlen : m.1.length + 1 ≤ (m.1 ++ X.fuseMoreOf m O IO Bd).length := by
        simp only [fuseMoreOf, fuseMore, List.length_append, length_fuseAtoms]; omega
      rcases m.address_le wf e with h | h <;> omega
  have hrowLt : ∀ i, X.fuseRowAddr m O IO Bd i < (m.1 ++ X.fuseMoreOf m O IO Bd).length :=
    fun i => X.fuseKeyAddr_lt _ _ _ _ _
  have startWithin : ∀ x ∈ X.fuseStart m O IO Bd, x.2.map.Within (m.1 ++ X.fuseMoreOf m O IO Bd).length := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    refine within_initPay hF hpa hrowLt n O[n] fun recipe hr => ?_
    exact (wf.recipes _ (inO _ (List.getElem_mem hn')) recipe hr).mono (by simp)
  have hflat : (X.fuseStart m O IO Bd).flatMap Prod.fst = O.flatMap Prod.snd := by
    simp only [List.flatMap, X.fuseStart_fst]
  -- the enclosed strands through the elimination
  have hnd₀ : ((X.fuseStart m O IO Bd).flatMap Prod.fst).Nodup := h0.nodup_ports
  have hc₀ : (elimClosed (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (X.fuseStart m O IO Bd) IO (X.fuseStart m O IO Bd)
      IO).length = 0 := by
    unfold elimClosed
    rw [closedReps_eq_nil (fun a => Relation.EqvGen.refl a)]
    rfl
  obtain ⟨Rs', hE', -, hcirc⟩ := ReplayTable.enclosed_eliminate fits pf htr hF hpa
    (nodes₀ := X.fuseStart m O IO Bd) hnd₀ IO.length
    (X.fuseStart m O IO Bd) IO 0 h0 (elimJoins_start hnd₀ IO) (fun q hq => hq) startWithin (by omega)
  have hRs : Rs' = [] := by
    have e := hE.ports.length_eq.symm.trans hE'.ports.length_eq
    rw [List.length_append, List.length_append] at e
    have : (bothEnds Rs').length = 0 := by
      have h₀ : (bothEnds ([] : List ℕ)).length = 0 := rfl
      omega
    cases Rs' with
    | nil => rfl
    | cons e Rs' => simp [bothEnds] at this
  subst hRs
  -- the closed classes are at most the strand starts
  have hBd : ∀ q ∈ Bd, q ∈ (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd)
      IO.length (X.fuseStart m O IO Bd)).flatMap Prod.fst := fun q hq =>
    hE.ports.symm.subset (by simp [bothEnds, hq])
  have hlabels : (elimClosed (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (X.fuseStart m O IO Bd) IO
      (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
        (X.fuseStart m O IO Bd)) []).length ≤ st.strands.length :=
    X.length_elimClosed_le_strands wf hn kinds' recNodes ports (by rw [← hflat]; exact hnd₀) bdNd
      (fun e he => in_names e (List.mem_append_left _ he)) (fun e he => (oldBased e (List.mem_append_left _ he)).1)
      hLC hlab hBd
  -- the juxtaposition, the rotation to the first boundary port and the owner
  have hEw := X.within_eliminateNF (ws := m.1 ++ X.fuseMoreOf m O IO Bd) hF hpa IO.length _ startWithin
  have hclose := X.enclosedCount_closeNF_le listOne tsrc fits pf hF _ (fun x hx => hE.row_es hx)
    (fun x hx => hE.rep hx) hEw
  have closedEs : ∀ q ∈ (X.fusedClosed m O IO Bd).1, q.1 ∈ IO ++ Bd.map Prod.fst := fun q hq =>
    List.mem_append_right _ (List.mem_map_of_mem (rowPerm.subset hq))
  have hwC : (X.fusedClosed m O IO Bd).2.map.Within (m.1 ++ X.fuseMoreOf m O IO Bd).length :=
    X.within_closeNF (ws := m.1 ++ X.fuseMoreOf m O IO Bd) hF _ hEw
  have hrot := X.enclosedCount_rotKNF_le listOne tsrc fits pf htr hF hpa
    ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0, false))) (X.fusedClosed m O IO Bd) closedEs hRep hwC
  have hk : (X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0, false)) ≤ Bd.length :=
    List.idxOf_le_length.trans rowPerm.length_eq.le
  have hRep' := NFRep.rotK fits pf ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0, false)))
    (X.fusedClosed m O IO Bd) closedEs hRep
  have hown := X.enclosedCount_ownerRecipe_le listOne tsrc fits hF hRep'
    (X.within_rotKNF (ws := m.1 ++ X.fuseMoreOf m O IO Bd) hF hpa _ _ hwC)
  -- the nodes at the start
  have hstart : fuseNodesEnc (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc (X.fuseStart m O IO Bd) ≤
      nodeEnclosedSum listOne tsrc (m.1 ++ X.fuseMoreOf m O IO Bd) O :=
    sum_mapIdx_le_of_mem _ _ O _ fun i v hv => by
      refine X.enclosedCount_initPay_le hvac i (kinds' v hv) fun recipe hr => ?_
      exact (wf.recipes _ (inO _ hv) recipe hr).mono (by simp)
  have hO : nodeEnclosedSum listOne tsrc (m.1 ++ X.fuseMoreOf m O IO Bd) O = nodeEnclosedSum listOne tsrc m.1 O :=
    nodeEnclosedSum_append listOne tsrc _ fun v hv recipe hr => wf.recipes _ (inO _ hv) recipe hr
  have hlenE : (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd)
      IO.length (X.fuseStart m O IO Bd)).length ≤ O.length :=
    (X.length_eliminateNF_le _ _).trans (by simp [fuseStart])
  rw [hflat, Nat.zero_add] at hcirc
  have e₁ : nodeEnclosedCount listOne tsrc (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusedOwner m O IO Bd) =
      Expr.enclosedCount (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc
        (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) := rfl
  have e₃ : (X.fusedClosed m O IO Bd).2.map = (X.closeNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
      (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
        (X.fuseStart m O IO Bd))).2.map := rfl
  have hclose' : Expr.enclosedCount (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc
      (X.closeNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
        (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
          (X.fuseStart m O IO Bd))).2.map ≤
      fuseNodesEnc (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc
        (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
          (X.fuseStart m O IO Bd)) +
        28 * (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
          (X.fuseStart m O IO Bd)).length := hclose
  rw [e₃] at hrot
  rw [e₁]
  change Expr.enclosedCount _ listOne tsrc (X.ownerRecipe (X.fuseF m O IO Bd) (X.rotKNF (X.fuseF m O IO Bd)
    (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0, false)))
    (X.fusedClosed m O IO Bd)).2) ≤ _
  omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
