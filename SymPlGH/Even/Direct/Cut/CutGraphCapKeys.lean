module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseFinal
public import SymPlGH.Even.Direct.Replay.ReplayElimRows

/-!
# Every ribbon is capped once by the tracking elimination

Lemmas 14.23 and 14.34.

Every step of the tracking elimination caps the ribbon it removes and records the cap with its two ports
(`capNodeKt`), while rotations and tensor products record no cap; so the ribbons capped by the tracking elimination are
those removed by the elimination (`capRibs_eliminateKt`). At a terminal state the elimination removes every ribbon once
(`ribbons_elimRibbons_terminal`), so every ribbon of the state has exactly one cap among the keys of the final node
(`capRibs_finalKt_perm`), the cap pairs the two ends of the ribbon (`ribPairs_finalKt`), and the prefix of a port at the
cap of its ribbon is read off that cap (`capPrefix_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- The ribbon of the cap recorded by a key origin. -/
def capRib : KeyOrigin → Option ℕ
  | .ribCap _ _ q₁ _ => some q₁.1
  | _ => none

/-- Shifting a key origin does not change its capped ribbon. -/
theorem capRib_shift (n : ℕ) (o : KeyOrigin) : capRib (o.shift n) = capRib o := by
  cases o <;> rfl

/-- The first value of a filter map with a unique hit is the value at the hit. -/
theorem head?_filterMap_of_unique {α β : Type} (F : α → Option β) {A B : List α} {t : α}
    (hA : ∀ a ∈ A, F a = none) (hB : ∀ b ∈ B, F b = none) : ((A ++ t :: B).filterMap F).head? = F t := by
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr hA, List.nil_append, List.filterMap_cons]
  cases hF : F t with
  | none =>
      simp only
      rw [List.filterMap_eq_nil_iff.mpr hB]
      rfl
  | some b => rfl

section Steps

variable {L : ExactFieldPresentation} {R : RecordDatum L} (e0 : ℕ) (addr : ℕ → ℕ)

/-- The ribbons capped by a tracked node, key by key. -/
def nodeCapRibs (x : NodeKt R) : List ℕ := x.2.2.1.filterMap fun t => capRib t.2

/-- The ribbons capped by a list of tracked nodes. -/
def capRibs (nodes : List (List (ℕ × Bool) × NodeKt R)) : List ℕ := nodes.flatMap fun n => nodeCapRibs n.2

/-- **The caps of a tracked node pair the two ends of a ribbon.** -/
def RibPairs (x : NodeKt R) : Prop :=
  ∀ t ∈ x.2.2.1, ∀ q0 P0 q1 P1, t.2 = .ribCap q0 P0 q1 P1 → q0 = (q1.1, !q1.2)

/-- Rotating a node does not change its capped ribbons. -/
theorem nodeCapRibs_rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) :
    nodeCapRibs (rotNodeKt e0 addr q row x) = nodeCapRibs x := by
  simp only [nodeCapRibs, rotNodeKt, List.filterMap_append, List.filterMap_map, Function.comp_def]
  simp [capRib]

/-- Iterated rotation does not change the capped ribbons. -/
theorem nodeCapRibs_rotKKt : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeKt R),
    nodeCapRibs (rotKKt e0 addr k s).2 = nodeCapRibs s.2
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKKt, nodeCapRibs_rotKKt k]
      exact nodeCapRibs_rotNodeKt e0 addr q row c

/-- The capped ribbons of a tensor are those of its factors. -/
theorem nodeCapRibs_tensorKt (x y : NodeKt R) :
    nodeCapRibs (tensorKt x y) = nodeCapRibs x ++ nodeCapRibs y := by
  simp only [nodeCapRibs, tensorKt, List.filterMap_append, List.filterMap_map, Function.comp_def, capRib_shift]

/-- Rotating a node keeps the ribbon pairs. -/
theorem ribPairs_rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeKt R} (h : RibPairs x) :
    RibPairs (rotNodeKt e0 addr q row x) := by
  intro t ht q0 P0 q1 P1 he
  simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at ht
  rcases ht with (rfl | ⟨t', ht', rfl⟩) | rfl
  · simp at he
  · exact h t' ht' q0 P0 q1 P1 he
  · simp at he

/-- Iterated rotation keeps the ribbon pairs. -/
theorem ribPairs_rotKKt : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeKt R), RibPairs s.2 → RibPairs (rotKKt e0 addr k s).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (q :: row, _), h => ribPairs_rotKKt k _ (ribPairs_rotNodeKt e0 addr q row h)

/-- The tensor of two nodes with ribbon pairs has ribbon pairs. -/
theorem ribPairs_tensorKt {x y : NodeKt R} (hx : RibPairs x) (hy : RibPairs y) : RibPairs (tensorKt x y) := by
  intro t ht q0 P0 q1 P1 he
  simp only [tensorKt, List.mem_append, List.mem_map] at ht
  rcases ht with ht | ⟨t', ht', rfl⟩
  · exact hx t ht q0 P0 q1 P1 he
  · cases h2 : t'.2 with
    | ribCap a P b P' =>
        rw [h2] at he
        simp only [KeyOrigin.shift, KeyOrigin.ribCap.injEq] at he
        obtain ⟨rfl, -, rfl, -⟩ := he
        exact hy t' ht' _ P _ P' h2
    | word _ _ => rw [h2] at he; simp [KeyOrigin.shift] at he
    | rotCup _ _ => rw [h2] at he; simp [KeyOrigin.shift] at he
    | rotCap _ _ => rw [h2] at he; simp [KeyOrigin.shift] at he

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState)

/-- Capping a node adds its ribbon to the capped ribbons. -/
theorem nodeCapRibs_capNodeKt (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) :
    nodeCapRibs (capNodeKt NT Dd p e0 addr p' row x) = nodeCapRibs x ++ [p'.1] := by
  simp [nodeCapRibs, capNodeKt, List.filterMap_append, capRib]

/-- Capping a node keeps the ribbon pairs. -/
theorem ribPairs_capNodeKt (p' : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeKt R} (h : RibPairs x) :
    RibPairs (capNodeKt NT Dd p e0 addr p' row x) := by
  intro t ht q0 P0 q1 P1 he
  simp only [capNodeKt, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact h t ht q0 P0 q1 P1 he
  · simp only [KeyOrigin.ribCap.injEq] at he
    obtain ⟨rfl, -, rfl, -⟩ := he
    rfl

/-- Fusing two nodes along `e` adds `e` to their capped ribbons. -/
theorem nodeCapRibs_fuseNodesKt (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) :
    nodeCapRibs (fuseNodesKt NT Dd p e0 addr e b x y).2 = nodeCapRibs x.2 ++ nodeCapRibs y.2 ++ [e] := by
  simp only [fuseNodesKt]
  rw [nodeCapRibs_capNodeKt, nodeCapRibs_rotKKt, nodeCapRibs_tensorKt, nodeCapRibs_rotKKt, nodeCapRibs_rotKKt]

/-- Capping a loop along `e` adds `e` to the capped ribbons. -/
theorem nodeCapRibs_capLoopKt (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) :
    nodeCapRibs (capLoopKt NT Dd p e0 addr e b x).2 = nodeCapRibs x.2 ++ [e] := by
  simp only [capLoopKt]
  rw [nodeCapRibs_capNodeKt, nodeCapRibs_rotKKt]

/-- Fusing two nodes keeps the ribbon pairs. -/
theorem ribPairs_fuseNodesKt (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeKt R} (hx : RibPairs x.2)
    (hy : RibPairs y.2) : RibPairs (fuseNodesKt NT Dd p e0 addr e b x y).2 :=
  ribPairs_capNodeKt e0 addr NT Dd p _ _ (ribPairs_rotKKt e0 addr _ _
    (ribPairs_tensorKt (ribPairs_rotKKt e0 addr _ _ hx) (ribPairs_rotKKt e0 addr _ _ hy)))

/-- Capping a loop keeps the ribbon pairs. -/
theorem ribPairs_capLoopKt (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeKt R} (hx : RibPairs x.2) :
    RibPairs (capLoopKt NT Dd p e0 addr e b x).2 :=
  ribPairs_capNodeKt e0 addr NT Dd p _ _ (ribPairs_rotKKt e0 addr _ _ hx)

/-- The tracking elimination step projects to the elimination step. -/
theorem elimStepKt_map (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (elimStepKt NT Dd p e0 addr nodes).map (mapSnd Prod.fst) = elimStep e0 addr (nodes.map (mapSnd Prod.fst)) := by
  unfold elimStepKt elimStep
  rw [fuseSplit_mapSnd, capSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · rfl
    · simp only [Option.map_some, Option.map_none, List.map_cons]
      rw [capLoopKt_map e0 addr NT Dd p]
  · simp only [Option.map_some, List.map_cons]
    rw [fuseNodesKt_map e0 addr NT Dd p]

/-- **A step of the tracking elimination caps the ribbon it removes.** -/
theorem capRibs_elimStepKt (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (capRibs (elimStepKt NT Dd p e0 addr nodes)).Perm
      (capRibs nodes ++ stepRibbon (R := R) (nodes.map (mapSnd Prod.fst))) := by
  unfold elimStepKt stepRibbon
  rw [fuseSplit_mapSnd, capSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · simp
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      have hp : (capRibs nodes).Perm (capRibs (x :: rest)) := perm.flatMap_right _
      show (capRibs (capLoopKt NT Dd p e0 addr q.1 q.2 x :: rest)).Perm (capRibs nodes ++ [q.1])
      refine List.Perm.trans ?_ (hp.symm.append_right _)
      simp only [capRibs, List.flatMap_cons, nodeCapRibs_capLoopKt, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    have hp : (capRibs nodes).Perm (capRibs (x :: y :: rest)) := perm.flatMap_right _
    show (capRibs (fuseNodesKt NT Dd p e0 addr q.1 q.2 x y :: rest)).Perm (capRibs nodes ++ [q.1])
    refine List.Perm.trans ?_ (hp.symm.append_right _)
    simp only [capRibs, List.flatMap_cons, nodeCapRibs_fuseNodesKt, List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- **The ribbons capped by the tracking elimination are those it removes.** -/
theorem capRibs_eliminateKt : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)),
    (capRibs (eliminateKt NT Dd p e0 addr k nodes)).Perm
      (capRibs nodes ++ elimRibbons (R := R) e0 addr k (nodes.map (mapSnd Prod.fst)))
  | 0, nodes => by simp [eliminateKt, elimRibbons]
  | k + 1, nodes => by
      rw [eliminateKt, elimRibbons]
      refine (capRibs_eliminateKt k _).trans ?_
      rw [elimStepKt_map, ← List.append_assoc]
      exact (capRibs_elimStepKt e0 addr NT Dd p nodes).append_right _

/-- The tracking elimination step keeps the ribbon pairs. -/
theorem ribPairs_elimStepKt (nodes : List (List (ℕ × Bool) × NodeKt R)) (h : ∀ n ∈ nodes, RibPairs n.2) :
    ∀ n ∈ elimStepKt NT Dd p e0 addr nodes, RibPairs n.2 := by
  unfold elimStepKt
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ribPairs_capLoopKt e0 addr NT Dd p _ _ (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ribPairs_fuseNodesKt e0 addr NT Dd p _ _ (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The tracking elimination keeps the ribbon pairs. -/
theorem ribPairs_eliminateKt : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)),
    (∀ n ∈ nodes, RibPairs n.2) → ∀ n ∈ eliminateKt NT Dd p e0 addr k nodes, RibPairs n.2
  | 0, _, h => h
  | k + 1, nodes, h => ribPairs_eliminateKt k _ (ribPairs_elimStepKt e0 addr NT Dd p nodes h)

/-- The capped ribbons of the closed nodes are the capped ribbons of the nodes. -/
theorem nodeCapRibs_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    nodeCapRibs (closeNodesKt e0 nodes) = capRibs nodes
  | [] => by simp [closeNodesKt, nodeCapRibs, capRibs]
  | x :: rest => by
      rw [closeNodesKt, nodeCapRibs_tensorKt, nodeCapRibs_closeNodesKt rest]
      rfl

/-- Closing nodes keeps the ribbon pairs. -/
theorem ribPairs_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    (∀ n ∈ nodes, RibPairs n.2) → RibPairs (closeNodesKt e0 nodes)
  | [], _ => fun _ h => absurd h (by simp [closeNodesKt])
  | x :: rest, h => ribPairs_tensorKt (h x List.mem_cons_self)
      (ribPairs_closeNodesKt rest fun n hn => h n (List.mem_cons_of_mem _ hn))

/-- The elimination caps at most `k` ribbons in `k` steps. -/
theorem length_elimRibbons_le : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr R.signature)),
    (elimRibbons (R := R) e0 addr k nodes).length ≤ k
  | 0, _ => by simp [elimRibbons]
  | k + 1, nodes => by
      rw [elimRibbons, List.length_append]
      have h1 : (stepRibbon (R := R) nodes).length ≤ 1 := by
        unfold stepRibbon
        split
        · simp
        · split <;> simp
      have h2 := length_elimRibbons_le k (elimStep e0 addr nodes)
      omega

end Steps

/-! ## The caps of the final node -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- The tracked nodes project to the nodes of the drawing. -/
theorem trackNodes_map :
    (trackNodes X NT T Dd hpos transportLabel coreOf rail p).map (mapSnd Prod.fst) =
      drawingNodes p.1 (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p) := by
  unfold trackNodes drawingNodes
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [vertexAt_eq p h1]

/-- **Every ribbon of a terminal state is capped exactly once by the tracking elimination** (Lemmas 14.23 and 14.34). -/
theorem capRibs_finalKt_perm (hT : TerminalState T p) :
    (nodeCapRibs (finalKt X NT T Dd hpos transportLabel coreOf rail p)).Perm p.1.ribbonNames := by
  unfold finalKt
  rw [nodeCapRibs_closeNodesKt]
  refine (capRibs_eliminateKt (Dd.progOf p).length (Dd.addrOf p) NT Dd p _ _).trans ?_
  have h0 : capRibs (trackNodes X NT T Dd hpos transportLabel coreOf rail p) = [] := by
    simp [capRibs, trackNodes, nodeCapRibs, capRib]
  rw [h0, List.nil_append, trackNodes_map]
  have hall := ribbons_elimRibbons_terminal (R := R) T p hT (Dd.progOf p).length (Dd.addrOf p)
    (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p)
  have hsub := List.subperm_of_subset hT.wellFormed.names hall
  refine (hsub.perm_of_length_le ?_).symm
  exact length_elimRibbons_le (R := R) (Dd.progOf p).length (Dd.addrOf p) _ _

/-- **The caps of the final node pair the two ends of a ribbon.** -/
theorem ribPairs_finalKt : RibPairs (finalKt X NT T Dd hpos transportLabel coreOf rail p) := by
  unfold finalKt
  refine ribPairs_closeNodesKt (Dd.progOf p).length _
    (ribPairs_eliminateKt (Dd.progOf p).length (Dd.addrOf p) NT Dd p _ _ ?_)
  intro n hn
  simp only [trackNodes, List.mem_map, List.mem_range] at hn
  obtain ⟨v, -, rfl⟩ := hn
  intro t ht q0 P0 q1 P1 he
  simp only [List.mem_map] at ht
  obtain ⟨t', -, rfl⟩ := ht
  simp at he

/-- The cap of a ribbon among keys that cap every ribbon once, and the prefixes it gives to the two ends of the
ribbon. -/
theorem capPick_unique (ks : List (ℕ × KeyOrigin)) {names : List ℕ}
    (hperm : (ks.filterMap fun t => capRib t.2).Perm names) (hnames : names.Nodup)
    (hpairs : ∀ t ∈ ks, ∀ q0 P0 q1 P1, t.2 = .ribCap q0 P0 q1 P1 → q0 = (q1.1, !q1.2))
    {q : ℕ × Bool} (hq : q.1 ∈ names) :
    ∃ t ∈ ks, ∃ q0 P0 q1 P1, t.2 = .ribCap q0 P0 q1 P1 ∧ q1.1 = q.1 ∧ q0 = (q1.1, !q1.2) ∧
      ((ks.filterMap fun t => match t.2 with
        | .ribCap q₀ P₀ q₁ P₁ => if q₀ = q then some P₀ else if q₁ = q then some P₁ else none
        | _ => none).head?).getD .one = (if q0 = q then P0 else P1) ∧
      ((ks.filterMap fun t => match t.2 with
        | .ribCap q₀ P₀ q₁ P₁ => if q₀ = (q.1, !q.2) then some P₀ else if q₁ = (q.1, !q.2) then some P₁ else none
        | _ => none).head?).getD .one = (if q0 = q then P1 else P0) := by
  have hnd : (ks.filterMap fun t => capRib t.2).Nodup := hperm.nodup_iff.mpr hnames
  obtain ⟨t, ht, hct⟩ := List.mem_filterMap.mp (hperm.mem_iff.mpr hq)
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ht
  subst hAB
  obtain ⟨q0, P0, q1, P1, ht2, hq1⟩ : ∃ q0 P0 q1 P1, t.2 = .ribCap q0 P0 q1 P1 ∧ q1.1 = q.1 := by
    cases h2 : t.2 with
    | ribCap a P b P' =>
        rw [h2] at hct
        exact ⟨a, P, b, P', rfl, Option.some.inj hct⟩
    | word _ _ => rw [h2] at hct; simp [capRib] at hct
    | rotCup _ _ => rw [h2] at hct; simp [capRib] at hct
    | rotCap _ _ => rw [h2] at hct; simp [capRib] at hct
  have hq0 := hpairs t ht q0 P0 q1 P1 ht2
  have hnd' := hnd
  simp only [List.filterMap_append, List.filterMap_cons, ht2, capRib] at hnd'
  rw [List.nodup_append] at hnd'
  obtain ⟨-, hndB, hdisj⟩ := hnd'
  have hnotA : q.1 ∉ A.filterMap fun t => capRib t.2 := fun hA =>
    hdisj _ hA _ List.mem_cons_self (by rw [hq1])
  have hnotB : q.1 ∉ B.filterMap fun t => capRib t.2 := by
    intro hB
    rw [hq1] at hndB
    exact (List.nodup_cons.mp hndB).1 hB
  have hnone : ∀ (qq : ℕ × Bool), qq.1 = q.1 → ∀ t' ∈ A ++ B, ∀ a P b P',
      t'.2 = .ribCap a P b P' → a ≠ qq ∧ b ≠ qq := by
    intro qq hqq t' ht' a P b P' h2
    have hmem : t' ∈ A ++ t :: B := by
      rcases List.mem_append.mp ht' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hab := hpairs t' hmem a P b P' h2
    have hb : b.1 ≠ q.1 := by
      intro hb
      have : q.1 ∈ (A ++ B).filterMap fun t => capRib t.2 :=
        List.mem_filterMap.mpr ⟨t', ht', by rw [h2, ← hb]; rfl⟩
      rw [List.filterMap_append] at this
      rcases List.mem_append.mp this with h | h
      · exact hnotA h
      · exact hnotB h
    refine ⟨fun e => hb ?_, fun e => hb ?_⟩
    · rw [← hqq, ← e, hab]
    · rw [← hqq, e]
  have hside : ∀ (qq : ℕ × Bool), qq.1 = q.1 → ∀ a ∈ A ++ B, (match a.2 with
      | .ribCap q₀ P₀ q₁ P₁ => if q₀ = qq then some P₀ else if q₁ = qq then some P₁ else none
      | _ => none) = none := by
    intro qq hqq a ha
    cases h2 : a.2 with
    | ribCap a' P b P' =>
        obtain ⟨h1, h1'⟩ := hnone qq hqq a ha a' P b P' h2
        simp [h1, h1']
    | word _ _ => rfl
    | rotCup _ _ => rfl
    | rotCap _ _ => rfl
  refine ⟨t, ht, q0, P0, q1, P1, ht2, hq1, hq0, ?_, ?_⟩
  · rw [head?_filterMap_of_unique (t := t) _ (fun a ha => ?_) (fun b hb => ?_), ht2]
    rotate_left
    · exact hside q rfl a (List.mem_append_left _ ha)
    · exact hside q rfl b (List.mem_append_right _ hb)
    obtain ⟨a, b⟩ := q1
    obtain ⟨c, d⟩ := q
    simp only at hq1
    subst hq1
    subst hq0
    cases b <;> cases d <;> simp
  · rw [head?_filterMap_of_unique (t := t) _ (fun a ha => ?_) (fun b hb => ?_), ht2]
    rotate_left
    · exact hside (q.1, !q.2) rfl a (List.mem_append_left _ ha)
    · exact hside (q.1, !q.2) rfl b (List.mem_append_right _ hb)
    obtain ⟨a, b⟩ := q1
    obtain ⟨c, d⟩ := q
    simp only at hq1
    subst hq1
    subst hq0
    cases b <;> cases d <;> simp

/-- **The prefix of a port at the cap of its ribbon** (Lemma 14.34): the unique cap of the ribbon of
a port of a terminal
state pairs its two ends, and the prefixes of the two ends are those of the cap. -/
theorem capPrefix_eq (hT : TerminalState T p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.ribbonNames) :
    ∃ t ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1, ∃ q0 P0 q1 P1,
      t.2 = .ribCap q0 P0 q1 P1 ∧ q1.1 = q.1 ∧ q0 = (q1.1, !q1.2) ∧
      capPrefix X NT T Dd hpos transportLabel coreOf rail p q = (if q0 = q then P0 else P1) ∧
      capPrefix X NT T Dd hpos transportLabel coreOf rail p (q.1, !q.2) = (if q0 = q then P1 else P0) := by
  have hperm := capRibs_finalKt_perm X NT T Dd hpos transportLabel coreOf rail p hT
  have hpairs := ribPairs_finalKt X NT T Dd hpos transportLabel coreOf rail p
  unfold capPrefix
  unfold nodeCapRibs at hperm
  unfold RibPairs at hpairs
  generalize (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1 = ks at hperm hpairs ⊢
  exact capPick_unique ks hperm hT.wellFormed.names hpairs hq

end Final

end CutGraph

end SymPlGH.Record.Direct
