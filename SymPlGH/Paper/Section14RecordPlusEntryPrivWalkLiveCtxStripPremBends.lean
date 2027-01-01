module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsBends
public import SymPlGH.Paper.Section14RecordPlusRunsChainBendPorts
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRoot
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatD

/-!
# The bends of the expansion of a detached node stand at flattened nodes (Section 14.10, Lemma 14.47;
Lemma 14.37)

The expansion of a detached node in `D⁺` with legs that are readers or identities puts its cups and caps only at the
crossings of its tree and of its listed readouts, on the flattened address of the node of the crossing string
(`bendsIn_detached`); its local tensors, the equality tensors and the crossings of the colour have none. A flattened
address is a flattened node, of no literal letter (`isLitNode_flatAddr`). So every cup of the expansion of a detached
node is a read bend on a node of the flattened program (`detached_cup_flat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The address of a node of the flattened program. -/
abbrev FA (n : ℕ) : Prop := ∃ i, n = Cat.flatAddr ws i

variable {Cat ws}

theorem fa_piece {c : CExpr P.R.signature} (h : legPiece c = true) : BendsIn (Cat.FA ws) c := by
  cases c <;> simp_all [legPiece, BendsIn]

theorem fa_idPorts : ∀ ps : List (ℕ × Bool), BendsIn (Cat.FA ws) (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, fa_idPorts (q :: qs)⟩

theorem fa_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (offset : ℕ) (w : Word), BendsIn (Cat.FA ws) (Cat.readsAt ws lg offset w)
  | _, [] => trivial
  | offset, a :: rest => ⟨fa_piece (hlg offset a), fa_readsAt lg hlg (offset + 1) rest⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, legPiece (leg i j o a) = true)

include hleg in
theorem fa_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → BendsIn (Cat.FA ws) c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨fa_readsAt _ (hleg i j) _ _, trivial, fa_readsAt _ (hleg i j) _ _⟩

theorem fa_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.FA ws p.1) : BendsIn (Cat.FA ws) (Cat.crossPinv ws s c p) :=
  ⟨⟨h, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial, h⟩

theorem fa_crossLeftRev (s c : Bool) : ∀ qs : List (ℕ × Bool), BendsIn (Cat.FA ws) (Cat.crossLeftRev ws s c qs)
  | [] => trivial
  | _ :: rest => ⟨⟨fa_idPorts _, trivial⟩, fa_crossLeftRev s c rest, trivial⟩

theorem fa_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.FA ws q.1) → BendsIn (Cat.FA ws) (Cat.crossRight ws s c ps)
  | [], _ => trivial
  | p :: ps, h =>
      ⟨⟨fa_crossPinv s c (h p (List.mem_cons_self ..)), fa_idPorts _⟩, trivial,
        fa_crossRight s c ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))⟩

include hleg in
theorem fa_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some c → BendsIn (Cat.FA ws) c
  | 0, _, j, c, h => fa_occAt leg hleg i j _ _ _ c h
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, hin, rfl⟩ := h
      exact ⟨⟨trivial, ⟨_, rfl⟩⟩,
        ⟨fa_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ⟨_, rfl⟩), trivial⟩,
        trivial, fa_readoutMap i s k d xz.2 j inner hin, trivial⟩

include hleg in
mutual
theorem fa_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws leg i s t j = some c →
      BendsIn (Cat.FA ws) c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      exact fa_forestMap i s cs j c h
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := fa_treeMap i s ch j cj hcj
      cases inv
      · exact ⟨⟨trivial, ⟨_, rfl⟩⟩,
          ⟨fa_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ⟨_, rfl⟩),
            trivial⟩, trivial, hg, trivial⟩
      · exact ⟨⟨trivial, ⟨_, rfl⟩⟩,
          ⟨fa_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ⟨_, rfl⟩),
            trivial⟩, trivial, hg, trivial⟩
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact fa_readoutMap leg hleg i s k d p j e he
  | .corner _, j, c, h => by simp [treeMap] at h

theorem fa_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws leg i s f j = some c →
      BendsIn (Cat.FA ws) c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      exact fa_treeMap i s t j c h
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨fa_occAt leg hleg i j _ _ _ dup hdup, fa_forestMap i s (.cons t' rest) tj.2 rj hrj,
        fa_treeMap i s t (j + 1) tj htj⟩
end

include hleg in
/-- **The bends of the expansion of a detached node stand at flattened addresses**, with legs that are readers or
identities. -/
theorem bendsIn_detached (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ) (c : CExpr P.R.signature)
    (h : Cat.nodePlus ws leg K legs env i (.detached t w) = some c) : BendsIn (Cat.FA ws) c := by
  simp only [nodePlus] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
    exact ⟨fa_occAt leg hleg i 0 _ _ _ incl hincl,
      ⟨⟨trivial, ⟨fa_occAt leg hleg i 1 _ _ _ one hone, fa_treeMap leg hleg i _ t 2 tm htm⟩, trivial⟩,
        ⟨⟨trivial, fa_crossLeftRev _ _ _⟩, fa_occAt leg hleg i _ _ _ _ two htwo, fa_idPorts _⟩⟩⟩
  · cases h

end PlusCatalogue

/-- **A flattened address is no literal letter** of the program of the expansion. -/
theorem isLitNode_flatAddr {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (ws : WordProgram)
    (hf : Cat.flat ws = flatD wl ws) (ha : ∀ i, Cat.flatAddr ws i = flatAddrD wl ws i) (i : ℕ) :
    isLitNode (Cat.plusProgram ws) (Cat.flatAddr ws i) = false ∧ Cat.flatAddr ws i < Cat.n0 ws := by
  have hlt : Cat.flatAddr ws i < (Cat.flat ws).length := by
    rw [ha, hf]; exact flatAddrD_lt_length wl ws i
  refine ⟨?_, hlt⟩
  obtain ⟨M, hM⟩ := plusProgram_flat_split Cat ws
  unfold isLitNode
  rw [hM, List.getD_append _ _ _ _ hlt, hf, ha]
  split
  · rename_i c o he
    exact absurd he (flatD_flatAddrD_not_letter wl ws i)
  · rfl

/-- **Every cup of the expansion of a detached node is a read bend on a node of the flattened program**, with legs
that are readers or identities. -/
theorem detached_cup_flat {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (ws : WordProgram)
    (hf : Cat.flat ws = flatD wl ws) (ha : ∀ i, Cat.flatAddr ws i = flatAddrD wl ws i)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, legPiece (leg i j o a) = true)
    (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (i : ℕ) (t : RTree) (w : ℕ) {c : CExpr P.R.signature}
    (h : Cat.nodePlus ws leg K legs env i (.detached t w) = some c) {oc : ℕ} {q : ℕ × Bool}
    (hq : (oc, CExpr.cup q) ∈ leavesFrom c 0) :
    isLitNode (Cat.plusProgram ws) q.1 = false ∧ q.1 < Cat.n0 ws := by
  obtain ⟨i', hi'⟩ := bendsIn_leaf _ c 0 (PlusCatalogue.bendsIn_detached leg hleg K legs env i t w c h) oc q
    (Or.inl hq)
  rw [hi']
  exact isLitNode_flatAddr Cat wl ws hf ha i'

end SymPlGH.Paper.Section14Record
