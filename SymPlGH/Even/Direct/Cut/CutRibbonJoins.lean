module

public import SymPlGH.Even.Direct.Cut.CutRibbonElim
public import SymPlGH.Even.Direct.Cut.CutGraphCapKeys
public import SymPlGH.Even.Direct.Cut.CutGraphInit
public import SymPlGH.Even.Direct.Cut.CutGraphPartners
public import SymPlGH.Even.Direct.Cut.CutGraphTerminal
public import SymPlGH.Even.Direct.TerminalPassages
public import SymPlGH.Even.Direct.Cut.CutGraphRun
public import SymPlGH.Even.Direct.Cut.CutGraphFinal

/-!
# The joins of the cut graph across the ribbons move the lifts of the ends by the inverse weight

Lemma 14.23 (the position of a strand at a piece is its start variable carried along the strand;
the two ends of a ribbon may have different rotation factors), at the typed datum (Lemmas 13.25 and 14.24).

The lifts of the ports of the state are the lifts of their rows at the lifts of the elimination of the vertices
(`vertexPortLift`): a port at its vertex, read at the right lift of the vertex. Every node of the elimination keeps
them (`ktInv_initC`, `offInv_initC`, `inv_eliminateC`), so every cap of a ribbon of the tracking elimination of a
terminal state relates the lifts of its two ports, its prefixes read at the twists of the occurrences of the compiled
expression at the lift one, and every vertex has the leaves of its expression at its offset (`finalKt_lifts`,
`leaf_varOffset`). Lifts at the ends of the cut graph reading the letters of the ends at the lifts of
their port positions (`EndAtPort`) then move by the inverse weight `P_{q̄}⁻¹ P_q` across every ribbon
(`sort_crossPartner`): at the ends of the coupon nodes (`hjoin_term`), and at the target ends of the owners joined
through no join of their recipe (`hjoin_own_cross`), the hypothesis `hjoin` of `inputPuts_of_endLifts` at these
joins. The lifts of the ends of the coupon nodes are the lifts of their port positions (`couponLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Joins

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)
  {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

/-- **The right lift of a vertex**: the lift of its row in the elimination of the oracle nodes (Lemma 14.24). -/
def vertexLift (v : ℕ) : H :=
  elimLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p)
    p.1.ribbonNames.length ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW) (vertexAt p v).2

/-- **The lift of a port of the state**: the left lift of the rest of the row of its vertex, read at the right lift of
the vertex (Lemma 13.25). -/
def vertexPortLift (q : ℕ × Bool) : H :=
  match portVertex p q with
  | some (v, k) => rowPortLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (vertexAt p v).2
      (vertexLift X NT T Dd hpos transportLabel coreOf rail p TL v) k
  | none => 1

/-- **The lift of an end of a coupon node**: the lift of its port position (`portPlaceLift`). -/
def couponLift (v k i : ℕ) : H :=
  portPlaceLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
    (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) (portOf p v k) i

/-- **Lifts at the ends read the letters of the ends at the lifts of their port positions**: at every port position
the exposed end there, at its lift, gives the letter of the program there the sort that the lift of the position gives
the letter of the port word. -/
def EndAtPort (Λ₀ : ℕ × Bool → H) (lam : CEnd → H) : Prop :=
  ∀ v k i, v < p.1.2.2.length → k < (vertexAt p v).2.length → i < portLen p (portOf p v k) →
    RT.letterSort (TL.lo (lam (exposedEnd p v k i)) (X.letterOf (endLetter Dd p (exposedEnd p v k i)).1)) =
      RT.letterSort (TL.lo (portPlaceLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) Λ₀ (portOf p v k) i)
        (X.letterOf ((portWordAt (compressWords Dd.progOf Dd.addrOf p)
          (portAt (Dd.addrOf p) (portOf p v k))).getD i (0, false))))

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TL}

/-- **The letter at an end of a coupon node is the letter of its port word there** (Lemma 14.34): the decorated word of
the port read in its orientation erases to the port word of the compressed program. -/
theorem endLetter_term (v k i : ℕ) :
    (endLetter Dd p (.term v k i)).1 =
      (portWordAt (compressWords Dd.progOf Dd.addrOf p) (portAt (Dd.addrOf p) (portOf p v k))).getD i (0, false) := by
  have hws : ∀ a, ((Dd.prog p).word a).map Prod.fst = (Dd.words p).word a := fun a =>
    word_eraseDecorated (Dd.prog p) a
  have h := map_fst_decoWordAt (P := Dd.prog p) (ws := Dd.words p) hws (Dd.addrOf p (portOf p v k).1)
    (!(portOf p v k).2)
  rw [Bool.not_not] at h
  show ((decoWordAt (Dd.prog p) (Dd.addrOf p (portOf p v k).1) (!(portOf p v k).2)).getD i
    ((0, false), (0, 0), [])).1 = _
  have key : ∀ (l : List DecoLetter) (j : ℕ) (d : DecoLetter), (l.getD j d).1 = (l.map Prod.fst).getD j d.1 := by
    intro l j d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[j]? <;> rfl
  rw [key, h]
  rfl

/-- **The ends of the coupon nodes are read at the lifts of their port positions** (`EndAtPort` at the coupon
nodes): lifts at the ends giving every end of a coupon node the lift of its port position, and reading the letters of
the target ends of the owners at the lifts of their port positions, read every end at its port position. -/
theorem endAtPort_of_owners {lam : CEnd → H}
    (hterm : ∀ v k i, lam (.term v k i) = couponLift X NT T Dd hpos transportLabel coreOf rail p TL v k i)
    (hown : ∀ v k i, v < p.1.2.2.length → ∀ r, (vertexAt p v).1 = .inr r → k < (vertexAt p v).2.length →
      i < portLen p (portOf p v k) →
      RT.letterSort (TL.lo (lam (exposedEnd p v k i)) (X.letterOf (endLetter Dd p (exposedEnd p v k i)).1)) =
        RT.letterSort (TL.lo (portPlaceLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
            (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) (portOf p v k) i)
          (X.letterOf ((portWordAt (compressWords Dd.progOf Dd.addrOf p)
            (portAt (Dd.addrOf p) (portOf p v k))).getD i (0, false))))) :
    EndAtPort X Dd p TL (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) lam := by
  intro v k i hv hk hi
  cases hvx : (vertexAt p v).1 with
  | inl l =>
      rw [exposedEnd_inl hvx, hterm, endLetter_term]
      rfl
  | inr r => exact hown v k i hv r hvx hk hi

/-- **The nodes of the three runs start at the lifts of the ports** (Lemma 13.25): every vertex at its right lift,
its prefixes one, its expression its twist and outputting its row. -/
theorem ktInv_initC (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hok : ∀ v < p.1.2.2.length, KtExprOK R TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
      (vertexAt p v).2 (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v))) :
    ∀ n ∈ initC X NT T Dd hpos transportLabel coreOf rail p,
      KtInv TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
        (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL)
        (elimLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
          (Dd.entOf p) p.1.ribbonNames.length ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW) n.1)
        (projK n) := by
  intro n hn
  have hK := initC_projK X NT T Dd hpos transportLabel coreOf rail p
  have hm : projK n ∈ trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
    rw [← hK]; exact List.mem_map_of_mem hn
  obtain ⟨v, hv, hnv⟩ := List.mem_map.mp hm
  have hv' : v < p.1.2.2.length := List.mem_range.mp hv
  have hrow : n.1 = (vertexAt p v).2 := by
    have := congrArg Prod.fst hnv
    exact this.symm
  have hexpr : (projK n).2.1 =
      nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v) := by
    rw [← hnv]
  have hpre : (projK n).2.2.1 = (vertexAt p v).2.map fun _ => AccTerm.one := by
    rw [← hnv]
  have hkeys : ∀ t ∈ (projK n).2.2.2.1, ∃ k, t.2 = KeyOrigin.word v k := by
    rw [← hnv]
    intro t ht
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show KtExprOK R TL X _ _ n.1 (projK n).2.1
    rw [hexpr, hrow]
    exact hok v hv'
  · show (projK n).2.2.1.length = n.1.length
    rw [hpre, hrow, List.length_map]
  · intro m hm
    rw [hpre] at hm
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
    trivial
  · intro t ht
    obtain ⟨k, hk⟩ := hkeys t ht
    rw [hk]
    trivial
  · intro k hk
    have hk' : k < (vertexAt p v).2.length := by rw [← hrow]; exact hk
    unfold ktPortLift
    show vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL (n.1.getD k (0, false)) =
      rowPortLift TL X _ _ n.1 _ k * (((projK n).2.2.1).getD k .one).eval _ fun _ => 1
    have hg : ((projK n).2.2.1).getD k .one = .one := by
      rw [hpre, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map]
    rw [hg, hrow]
    simp only [AccTerm.eval, mul_one]
    have hq : (vertexAt p v).2.getD k (0, false) = portOf p v k := rfl
    rw [hq]
    unfold vertexPortLift
    rw [portVertex_eq hP hv' hk']
    rfl
  · intro t ht
    obtain ⟨k, hk⟩ := hkeys t ht
    rw [hk]
    trivial

/-- The expression of the starting node of a vertex. -/
abbrev vertexExpr (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
    (Dd : ReplayDeco) (p : MacroState) (v : ℕ) : CExpr R.signature :=
  nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)

/-- **The starting nodes have the leaves of their vertices at their offsets**: every vertex at the offset zero of its
own node, at its right lift. -/
theorem offInv_initC :
    ∀ n ∈ initC X NT T Dd hpos transportLabel coreOf rail p,
      OffInv TL X (compressWords Dd.progOf Dd.addrOf p) (vertexExpr X NT T Dd p)
        (vertexLift X NT T Dd hpos transportLabel coreOf rail p TL)
        (elimLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
          (Dd.entOf p) p.1.ribbonNames.length ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW) n.1)
        (projK n) := by
  intro n hn
  have hm : projK n ∈ trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
    rw [← initC_projK X NT T Dd hpos transportLabel coreOf rail p]; exact List.mem_map_of_mem hn
  obtain ⟨v, -, hnv⟩ := List.mem_map.mp hm
  have hrow : n.1 = (vertexAt p v).2 := (congrArg Prod.fst hnv).symm
  intro t ht
  have ht' : t ∈ [(v, 0)] := by rw [← hnv] at ht; exact ht
  rw [List.mem_singleton.mp ht']
  have hexpr : (projK n).2.1 = vertexExpr X NT T Dd p v := by rw [← hnv]
  refine ⟨by rw [hexpr]; dsimp only; omega, fun j _ => ?_⟩
  rw [hexpr, Nat.zero_add]
  show leafTwAt TL X _ _ (elimLift TL X _ _ _ _ _ _ _ n.1) j = leafTwAt TL X _ _ (elimLift TL X _ _ _ _ _ _ _ _) j
  rw [hrow]

/-- One step of the three runs keeps the vertices of the nodes, up to order. -/
theorem verts_elimStepC (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (Z : List (List (ℕ × Bool) × NodeC R)) :
    ((elimStepC NT Dd p segs ent e0 addr Z).flatMap fun n => (offsC n).map Prod.fst).Perm
      (Z.flatMap fun n => (offsC n).map Prod.fst) := by
  unfold elimStepC
  rcases hf : fuseSplit Z with _ | ⟨⟨e, b⟩, x, y, rest⟩
  · rcases hc : capSplit Z with _ | ⟨⟨e, b⟩, x, rest⟩
    · exact List.Perm.refl _
    · obtain ⟨hperm, -, -⟩ := capSplit_spec hc
      simp only [List.flatMap_cons, offsC_capLoopC]
      have := hperm.flatMap_right fun n : List (ℕ × Bool) × NodeC R => (offsC n).map Prod.fst
      rw [List.flatMap_cons] at this
      exact this.symm
  · obtain ⟨hperm, -, -⟩ := fuseSplit_spec hf
    simp only [List.flatMap_cons, offsC_fuseC, List.map_append, List.map_map]
    have := hperm.flatMap_right fun n : List (ℕ × Bool) × NodeC R => (offsC n).map Prod.fst
    rw [List.flatMap_cons, List.flatMap_cons] at this
    rw [show (Prod.fst ∘ fun t : ℕ × ℕ => (t.1, t.2 + (CExpr.varKinds x.2.2.2.1).length)) = Prod.fst from rfl,
      List.append_assoc]
    exact this.symm

/-- The elimination of the three runs keeps the vertices of the nodes, up to order. -/
theorem verts_eliminateC (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (Z : List (List (ℕ × Bool) × NodeC R)),
      ((eliminateC NT Dd p segs ent e0 addr k Z).flatMap fun n => (offsC n).map Prod.fst).Perm
        (Z.flatMap fun n => (offsC n).map Prod.fst)
  | 0, _ => List.Perm.refl _
  | k + 1, Z => (verts_eliminateC segs ent e0 addr k _).trans (verts_elimStepC segs ent e0 addr Z)

/-- **The lifts of the ports and the leaves of the vertices along the elimination of a terminal state**
(Lemmas 13.25, 14.23 and 14.24): every cap of a ribbon of the tracking elimination relates the lifts of its two ports,
its prefixes read at the twists of the occurrences of the compiled expression at the lift one, and every vertex has,
at its offset in the compiled expression, the leaves of its expression at its right lift. -/
theorem finalKt_lifts (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hmate : ∀ x : Letter, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hok : ∀ v < p.1.2.2.length, KtExprOK R TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
      (vertexAt p v).2 (vertexExpr X NT T Dd p v)) :
    KtInv TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
        (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) 1
        ([], finalKt X NT T Dd hpos transportLabel coreOf rail p) ∧
      OffInv TL X (compressWords Dd.progOf Dd.addrOf p) (vertexExpr X NT T Dd p)
        (vertexLift X NT T Dd hpos transportLabel coreOf rail p TL) 1
        ([], finalKt X NT T Dd hpos transportLabel coreOf rail p) := by
  set ws := compressWords Dd.progOf Dd.addrOf p
  set Λ₀ := vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL
  set ρv := vertexLift X NT T Dd hpos transportLabel coreOf rail p TL
  have hnd : ((initC X NT T Dd hpos transportLabel coreOf rail p).flatMap Prod.fst).Nodup := by
    rw [← flatMap_fst_mapSnd (fun c : NodeC R => c.2.2)]
    show (((initC X NT T Dd hpos transportLabel coreOf rail p).map projK).flatMap Prod.fst).Nodup
    rw [initC_projK, ← flatMap_fst_mapSnd Prod.fst (trackNodes X NT T Dd hpos transportLabel coreOf rail p),
      trackNodes_map]
    simpa [drawingNodes, List.flatMap_map] using hP
  have hall := inv_eliminateC (NT := NT) (Dd := Dd) (p := p) (segs := Dd.segsOf p) (ent := Dd.entOf p)
    (fun ρ z => KtInv TL X ws (Dd.addrOf p) Λ₀ ρ z ∧ OffInv TL X ws (vertexExpr X NT T Dd p) ρv ρ z)
    (fun q row x ρ h => ⟨ktInv_rot empty q row x ρ h.1, offInv_rot q row x ρ h.2⟩)
    (fun x y ρ hx hy => ⟨ktInv_tensor hx.1 hy.1, offInv_tensor hy.1.ok.2 hx.2 hy.2⟩)
    (fun p' z ρ hrow h => ⟨ktInv_cap empty hmate NT Dd p hrow h.1, offInv_cap NT Dd p p' h.2⟩)
    p.1.ribbonNames.length _ hnd (fun n hn => ⟨ktInv_initC hP hok n hn, offInv_initC n hn⟩)
  have hrows : ∀ n ∈ runC X NT T Dd hpos transportLabel coreOf rail p, n.1 = [] := by
    intro n hn
    have hm : mapSnd Prod.fst (projW n) ∈ ((runC X NT T Dd hpos transportLabel coreOf rail p).map projW).map
        (mapSnd Prod.fst) := List.mem_map_of_mem (List.mem_map_of_mem hn)
    simp only [runC] at hm
    rw [(eliminateC_proj NT Dd p _ _ _ _ _ _).1, eliminateW_map, initC_projW, stateNodesW_map] at hm
    exact rows_eliminate_terminal (R := R) T p hT _ _ _ _ hm
  rw [finalKt_eq]
  have hs : ∀ s ∈ (runC X NT T Dd hpos transportLabel coreOf rail p).map projK,
      s.1 = [] ∧ KtInv TL X ws (Dd.addrOf p) Λ₀ 1 s ∧ OffInv TL X ws (vertexExpr X NT T Dd p) ρv 1 s := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
    exact ⟨hrows n hn, (hall n hn).1, (hall n hn).2⟩
  exact ⟨ktInv_close empty _ fun s h => ⟨(hs s h).1, (hs s h).2.1⟩, offInv_close empty _ hs⟩

/-- **The leaves of the compiled expression at the lift one at the offset of a vertex are the leaves of its
expression at its right lift** (Lemma 14.24): the hypothesis `hleaf` of the joins of the owners, read at the
expressions of the starting nodes. -/
theorem leaf_varOffset (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hmate : ∀ x : Letter, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hok : ∀ v < p.1.2.2.length, KtExprOK R TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
      (vertexAt p v).2 (vertexExpr X NT T Dd p v))
    {v : ℕ} (hv : v < p.1.2.2.length) :
    ∀ j < (CExpr.varKinds (vertexExpr X NT T Dd p v)).length,
      leafTwAt TL X (compressWords Dd.progOf Dd.addrOf p) (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 1
          (varOffset X NT T Dd hpos transportLabel coreOf rail p v + j) =
        leafTwAt TL X (compressWords Dd.progOf Dd.addrOf p) (vertexExpr X NT T Dd p v)
          (vertexLift X NT T Dd hpos transportLabel coreOf rail p TL v) j := by
  have hoff : OffInv TL X (compressWords Dd.progOf Dd.addrOf p) (vertexExpr X NT T Dd p)
      (vertexLift X NT T Dd hpos transportLabel coreOf rail p TL) 1
      ([], finalKt X NT T Dd hpos transportLabel coreOf rail p) := (finalKt_lifts hT hP empty hmate hok).2
  have hfst : (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2.map Prod.fst =
      (runC X NT T Dd hpos transportLabel coreOf rail p).flatMap fun n => (offsC n).map Prod.fst := by
    rw [finalKt_eq, keys_closeNodesKt]
  have hperm : ((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2.map Prod.fst).Perm
      (List.range p.1.2.2.length) := by
    rw [hfst]
    refine (verts_eliminateC (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) _ _).trans ?_
    rw [initC, offs_initFrom, List.range_eq_range']
  have hmem : v ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2.map Prod.fst :=
    hperm.symm.subset (List.mem_range.mpr hv)
  obtain ⟨⟨u, o⟩, ho, rfl⟩ := List.mem_map.mp hmem
  have hlk := lookup_of_mem_nodup (hperm.nodup_iff.mpr List.nodup_range) ho
  have hvo : varOffset X NT T Dd hpos transportLabel coreOf rail p u = o := by
    unfold varOffset
    rw [hlk]
    rfl
  intro j hj
  rw [hvo]
  exact (hoff (u, o) ho).2 j hj

/-- The word of a port of the compressed program at the mirrored position of the other end of the ribbon reads the
dual letter. -/
theorem getD_portWordAt_flip (ws : WordProgram) (addr : ℕ → ℕ) (q : ℕ × Bool) {i : ℕ}
    (hi : i < (portWordAt ws (portAt addr q)).length) :
    (portWordAt ws (portAt addr (q.1, !q.2))).getD ((portWordAt ws (portAt addr q)).length - 1 - i) (0, false) =
      dualLetter (portWordAt ws (portAt addr q))[i] := by
  rw [show portAt addr (q.1, !q.2) = ((portAt addr q).1, !(portAt addr q).2) from rfl, portWordAt_flip,
    show ((portAt addr q).1, (portAt addr q).2) = portAt addr q from rfl]
  generalize portWordAt ws (portAt addr q) = W at hi ⊢
  have hl : W.length - 1 - i < (WordNode.dualWord W).length := by simp [WordNode.dualWord]; omega
  rw [List.getD_eq_getElem _ _ hl]
  simp only [WordNode.dualWord, List.getElem_map, List.getElem_reverse]
  have key : ∀ j (hj : j < W.length), j = i → (W[j].1, !W[j].2) = dualLetter W[i] := by
    rintro j hj rfl
    rfl
  exact key _ _ (by omega)

/-- **Across a ribbon the lifts of the ends move by the inverse weight** (Lemma 14.34): at a terminal state, lifts at
the ends reading the letters of the ends at the lifts of their port positions give, at a port position moved by the
inverse of `P_{q̄}⁻¹ P_q` and at its partner across the ribbon, the letters of the ends one sort, under the mate law,
the dual law of the sorts and the right congruence of the sorts. -/
theorem sort_crossPartner (hT : TerminalState T p)
    (hmate : ∀ x : Letter, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter, RT.letterSort (TL.lo (TL.σ (X.letterOf x)) (X.letterOf (dualLetter x))) =
      RT.letterSort (TL.lo 1 (X.letterOf x)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    {Λ₀ : ℕ × Bool → H} {ℓ : ℕ → H} {lam : CEnd → H} (hend : EndAtPort X Dd p TL Λ₀ lam)
    (hcap : ∀ t ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1,
      CapRel TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) Λ₀ ℓ t.2)
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt (compressWords Dd.progOf Dd.addrOf p) (portAt (Dd.addrOf p) (portOf p v k))).length =
        portLen p (portOf p v k))
    (hname : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, (portOf p v k).1 ∈ p.1.ribbonNames)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    {e' : CEnd} (hx : crossPartner NT Dd p v k i = some e') :
    RT.letterSort (TL.lo (lam (exposedEnd p v k i) *
        ((AccTerm.mul (.inv (capPrefix X NT T Dd hpos transportLabel coreOf rail p
            ((portOf p v k).1, !(portOf p v k).2)))
          (capPrefix X NT T Dd hpos transportLabel coreOf rail p (portOf p v k))).eval ℓ fun _ => 1)⁻¹)
        (X.letterOf (endLetter Dd p (exposedEnd p v k i)).1)) =
      RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)) := by
  set q := portOf p v k with hqd
  set ws := compressWords Dd.progOf Dd.addrOf p
  set W := portWordAt ws (portAt (Dd.addrOf p) q) with hWd
  unfold crossPartner at hx
  split_ifs at hx with hrd
  obtain ⟨vk, hvk, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hv', hk', hq'⟩ := portVertex_spec hvk
  have hj : ribbonPos p (q.1, !q.2) (ribbonPos p q i) = W.length - 1 - i := by
    rw [ribbonPos_dual, hWd, hlenW v hv k hk]
  have hiW : i < W.length := by rw [hWd, hlenW v hv k hk]; exact hi
  have hj' : W.length - 1 - i < portLen p (portOf p vk.1 vk.2) := by
    have := hlenW v hv k hk
    rw [← hWd] at this
    rw [hq', portLen_dual]
    calc W.length - 1 - i < W.length := by omega
      _ = portLen p q := this
  obtain ⟨t, ht, q0, P0, q1, P1, hto, hq1, hq0, hPq, hPqb⟩ :=
    capPrefix_eq X NT T Dd hpos transportLabel coreOf rail p hT (hname v hv k hk)
  have hc := hcap t ht
  rw [hto] at hc
  have hqq : q = q0 ∨ q = q1 := by
    have key : ∀ a b c : ℕ × Bool, c.1 = a.1 → b = (c.1, !c.2) → a = b ∨ a = c := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ h1 h2
      simp only at h1 h2
      subst h1
      cases a2 <;> cases c2 <;> simp_all
    exact key q q0 q1 hq1 hq0
  have hrs := ribbon_sort hmate hdual hsortR hq0 hc hqq hiW
  have h1 := hsortR _ _ _ _ ((AccTerm.mul (.inv (if q0 = q then P1 else P0)) (if q0 = q then P0 else P1)).eval ℓ
    fun _ => 1)⁻¹ (hend v k i hv hk hi)
  have h2 := hend vk.1 vk.2 (W.length - 1 - i) hv' hk' hj'
  rw [hPq, hPqb, h1, hj, h2, hq', List.getD_eq_getElem _ _ hiW, getD_portWordAt_flip ws (Dd.addrOf p) q hiW]
  exact hrs

/-- **At an end of a coupon node the join across its ribbon moves the lift by the inverse weight**: the hypothesis
`hjoin` of `inputPuts_of_endLifts` at the ends of the coupon nodes. -/
theorem hjoin_term (hT : TerminalState T p)
    (hmate : ∀ x : Letter, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter, RT.letterSort (TL.lo (TL.σ (X.letterOf x)) (X.letterOf (dualLetter x))) =
      RT.letterSort (TL.lo 1 (X.letterOf x)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    {Λ₀ : ℕ × Bool → H} {ℓ : ℕ → H} {lam : CEnd → H} (hend : EndAtPort X Dd p TL Λ₀ lam)
    (hcap : ∀ t ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1,
      CapRel TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) Λ₀ ℓ t.2)
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt (compressWords Dd.progOf Dd.addrOf p) (portAt (Dd.addrOf p) (portOf p v k))).length =
        portLen p (portOf p v k))
    (hname : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, (portOf p v k).1 ∈ p.1.ribbonNames)
    {v k i : ℕ} (he : CEnd.term v k i ∈ endsOf (fun _ => false) p) {e' : CEnd}
    (hb : bPartner NT Dd listOne tsrc p (.term v k i) = some e') :
    RT.letterSort (TL.lo (lam (.term v k i) *
        ((joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (.term v k i)).eval ℓ fun _ => 1)⁻¹)
        (X.letterOf (endLetter Dd p (.term v k i)).1)) =
      RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)) := by
  obtain ⟨hv, ⟨l, hl⟩, hk, hi, -⟩ := mem_endsOf_term.mp he
  have hx := exposedEnd_inl (p := p) (k := k) (i := i) hl
  have h := sort_crossPartner hT hmate hdual hsortR hend hcap hlenW hname hv hk hi
    hb
  rw [hx] at h
  exact h

/-- **At a target end of an owner joined through no join of its recipe the join across the ribbon of its port moves
the lift by the inverse weight**: the hypothesis `hjoin` of `inputPuts_of_endLifts` at these ends. -/
theorem hjoin_own_cross (hT : TerminalState T p)
    (hmate : ∀ x : Letter, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter, RT.letterSort (TL.lo (TL.σ (X.letterOf x)) (X.letterOf (dualLetter x))) =
      RT.letterSort (TL.lo 1 (X.letterOf x)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    {Λ₀ : ℕ × Bool → H} {ℓ : ℕ → H} {lam : CEnd → H} (hend : EndAtPort X Dd p TL Λ₀ lam)
    (hcap : ∀ t ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1,
      CapRel TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) Λ₀ ℓ t.2)
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt (compressWords Dd.progOf Dd.addrOf p) (portAt (Dd.addrOf p) (portOf p v k))).length =
        portLen p (portOf p v k))
    (hname : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, (portOf p v k).1 ∈ p.1.ribbonNames)
    {x : ℕ × ℕ} {b : Bool} {v₀ : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v₀, r))
    (hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) = none) {e' : CEnd}
    (hb : bPartner NT Dd listOne tsrc p (.own x b) = some e') :
    RT.letterSort (TL.lo (lam (.own x b) *
        ((joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (.own x b)).eval ℓ fun _ => 1)⁻¹)
        (X.letterOf (endLetter Dd p (.own x b)).1)) =
      RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)) := by
  simp only [bPartner, hown, hj] at hb
  obtain ⟨⟨v, k, i⟩, hrp, hcp⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨r', hown', hk, hi, htg⟩ := recPort_spec hrp
  obtain ⟨hv, hr, -⟩ := ownerOf_spec hown'
  have hx : exposedEnd p v k i = .own x b := by
    simp only [exposedEnd, hr, htg]
  have hw : joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (.own x b) =
      AccTerm.mul (.inv (capPrefix X NT T Dd hpos transportLabel coreOf rail p
          ((portOf p v k).1, !(portOf p v k).2)))
        (capPrefix X NT T Dd hpos transportLabel coreOf rail p (portOf p v k)) := by
    simp only [joinWeight, hown, hj, hrp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have h := sort_crossPartner hT hmate hdual hsortR hend hcap hlenW hname hv hk hi hcp
  rw [hx] at h
  rw [hw]
  exact h

/-! ## The hypotheses at the route -/

/-- **The expressions of the starting nodes are their twists and output their rows** (Lemma 14.24), read off any
instrumented nodes in order for the typing with the rows and the expressions of the vertices. -/
theorem kteOK_of_elimInv {wp : CExpr R.signature → List ℕ} {st : ℕ × ℕ → H × Fin R.letters} {tw : ℕ → H}
    {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {ent : ℕ × Bool → List Bool} {rr : ℕ × Bool → ℕ → ℕ}
    (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)))
    (hmap : (nodes.map (mapSnd Prod.fst)).map (mapSnd Prod.fst) =
      drawingNodes p.1 (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p))
    (hI : ∀ s ∈ nodes, ElimInv TL X (compressWords Dd.progOf Dd.addrOf p) wp st tw P segs (Dd.addrOf p) ent rr s) :
    ∀ v < p.1.2.2.length, KtExprOK R TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
      (vertexAt p v).2 (vertexExpr X NT T Dd p v) := by
  intro v hv
  have hl : nodes.length = p.1.2.2.length := by
    have := congrArg List.length hmap
    simpa [drawingNodes] using this
  have hvn : v < nodes.length := by rw [hl]; exact hv
  have he := congrArg (fun l => l[v]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hvn, drawingNodes, List.getElem?_eq_getElem hv,
    Option.map_some, Option.some.injEq, mapSnd, Prod.mk.injEq] at he
  have hvx : vertexAt p v = p.1.2.2[v] := by rw [vertexAt, List.getD_eq_getElem _ _ hv]
  obtain ⟨hS, -⟩ := hI _ (List.getElem_mem hvn)
  have htw := hS.2.1
  have hout := hS.2.2.1
  rw [he.1] at htw hout
  simp only [vertexExpr, hvx]
  refine ⟨?_, ?_⟩
  · show TwistOK TL X _ _ p.1.2.2[v].2 (exprNodeW R (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf
      (decoCapOf NT Dd) p p.1.2.2[v]))
    rw [← he.2]
    exact htw
  · show outLettersC X _ (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p p.1.2.2[v]) = _
    rw [← he.2]
    exact hout

/-- **The port words of the compressed program of the terminal datum have the lengths of the ribbons.** -/
theorem portWordAt_length_terminal (hF : SegFacts listOne tsrc p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.ribbonNames) :
    (portWordAt (compressWords (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p)
      (portAt ((termDeco NT listOne tsrc rail p).addrOf p) q)).length = portLen p q := by
  have h1 : ∀ (ws : WordProgram) (a : ℕ) (b : Bool), (portWordAt ws (a, b)).length = (ws.word a).length := by
    intro ws a b
    cases b <;> simp [portWordAt, WordNode.dualWord]
  rw [show portAt ((termDeco NT listOne tsrc rail p).addrOf p) q = ((termDeco NT listOne tsrc rail p).addrOf p q.1, q.2)
    from rfl, h1]
  unfold compressWords
  rw [← word_eraseDecorated, List.length_map, ← DecoProgram.length_occs]
  exact ribbonLen_terminal hF _ hq

end Joins

end CutGraph

end SymPlGH.Record.Direct
