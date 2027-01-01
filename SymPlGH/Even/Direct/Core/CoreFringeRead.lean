module

public import SymPlGH.Even.Direct.Core.CoreSoundTag0
public import SymPlGH.Even.Direct.White.WhiteBigonChordConfig
public import SymPlGH.Even.Direct.DataAgree
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextADrawing

/-!
# The fringe leaves of a corner, read along its host path

Lemma 14.23 (the physical material). After the corner of a black dart `i` the host
path passes the fringe leaves of `i` in order and reaches the corner of the next dart `face i` of its face, which reads
the host ribbon `hostIn (face i)` (`WrittenData.paths`). A fringe leaf is a corner coupon on the host path, a chain of
strips on its leg read in from the side of its decoder, and the decoder with its old input (`FringeLeaf.nodes`). So
the fringe leaves are read by a walk along the host path from the ribbon `hostName (name i)`, leaving the corner of
`i`, up to the host ribbon read by the next corner (`leafStep`, `leafWalkFrom`): on every other ribbon, the node other
than the last one is the corner of the next leaf. The walk keeps the positions of these corners; each is then read as
a fringe leaf, its leg walked down to its decoder by the walk of the stems (`readLeaf`, `walkFrom`, `readFringe`,
`fringeOf`).

On a written state the walk returns the fringe leaves (`readFringe_black`, `fringeOf_black`). Every ribbon of a
well-formed drawing is a port of two nodes, so the node on a ribbon other than a given one is the next node of the
path (`portNode?_eq`); and a ribbon of the path met again would be a port of three of the corner of `i` and the corners
of its leaves (`leafWalk_path`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

/-! ## The reader -/

/-- The label of a node (`0` for a recipe). -/
def couponLabel (v : MacroVertex) : ℕ :=
  match v.1 with
  | .inl l => l
  | .inr _ => 0

/-- **The fringe leaf whose corner is the node `v` at the position `k`**: the shore of its corner label, the walk from
its leg through the strips of that shore, and the decoder on the ribbon where the walk stops, with its input. -/
def readLeaf (C : CoreLabels) (vs : List MacroVertex) (k : ℕ) (v : MacroVertex) : FringeLeaf :=
  let w := walkFrom (C.strip (hasLabel C.cornerQ v)) vs (portAt v 0) k
  let dec : MacroVertex := ((portNode? vs w.1 w.2.1).map Prod.snd).getD (.inl 0, [])
  ⟨hasLabel C.cornerQ v, couponLabel dec, portAt dec 0, w.1, w.2.2.1, portAt v 1, portAt v 2⟩

/-- The state of the walk along a host path: the current host ribbon, the position of the last node, the positions
of the corners of the fringe leaves passed and whether the walk has stopped. -/
abbrev LeafWalk := ℕ × ℕ × List ℕ × Bool

/-- **One step of the walk along a host path** up to the host ribbon `stop`: at `stop` the walk stops; otherwise the
node on the current ribbon other than the last one is the corner of the next fringe leaf, whose position is kept, and
the walk goes on from the host ribbon it writes. -/
def leafStep (vs : List MacroVertex) (stop : ℕ) : LeafWalk → LeafWalk
  | (r, cur, acc, true) => (r, cur, acc, true)
  | (r, cur, acc, false) =>
      if r = stop then (r, cur, acc, true)
      else match portNode? vs r cur with
        | none => (r, cur, acc, true)
        | some (k, v) => (portAt v 2, k, acc ++ [k], false)

/-- **The walk along a host path** from the ribbon `r₀`, leaving the node at the position `c₀`, one step per node. -/
def leafWalkFrom (vs : List MacroVertex) (stop r₀ c₀ : ℕ) : LeafWalk :=
  vs.foldl (fun w _ => leafStep vs stop w) (r₀, c₀, [], false)

/-- The node at a position (an empty coupon off the list). -/
def nodeAt (vs : List MacroVertex) (k : ℕ) : MacroVertex := vs.getD k (.inl 0, [])

/-- **The fringe leaves of an original dart**: the corners passed by the walk along the host path after its corner, up
to the host ribbon `stop`, each read as a fringe leaf. -/
def readFringe (C : CoreLabels) (vs : List MacroVertex) (o stop : ℕ) : List FringeLeaf :=
  (leafWalkFrom vs stop (hostName o) (cornerIdx C vs o)).2.2.1.map fun k => readLeaf C vs k (nodeAt vs k)

section Darts

variable (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep)

/-- **The fringe leaves of the darts**: read after the corner of the dart up to the host ribbon read by the corner of
the next dart of its face. -/
def fringeOf (i : ℕ) : List FringeLeaf :=
  readFringe C vs ((readMap C vs step).name i) (hostInOf C vs step ((readMap C vs step).face i))

end Darts

/-! ## The walk along a host path -/

/-- Iterating the leaf step on a stopped walk leaves it unchanged. -/
theorem leafStep_stopped (vs : List MacroVertex) (stop r c : ℕ) (a : List ℕ) :
    ∀ n, (leafStep vs stop)^[n] (r, c, a, true) = (r, c, a, true)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact leafStep_stopped vs stop r c a n

/-- Folding the leaf step over a list iterates it as often as the list is long. -/
theorem foldl_leafStep (vs : List MacroVertex) (stop : ℕ) :
    ∀ (es : List MacroVertex) (w : LeafWalk), es.foldl (fun w _ => leafStep vs stop w) w =
      (leafStep vs stop)^[es.length] w
  | [], _ => rfl
  | e :: es, w => by
      rw [List.foldl_cons, foldl_leafStep vs stop es, List.length_cons, Function.iterate_succ_apply]

/-- **The walk along a host path passes the corners of its fringe leaves in order** and stops at its end, when the
node it leaves writes the first ribbon at its third port, the corners of the leaves are read as the leaves, and that
node and the corners are nodes of a drawing whose ribbons are ports of at most two of them. -/
theorem leafWalk_path {C : CoreLabels} {vs : List MacroVertex} {L : PhysicalLabels} {stop : ℕ}
    (hc : ∀ S : List MacroVertex, S.Subperm vs → ∀ e, (S.flatMap fun v => v.2.map Prod.fst).count e ≤ 2)
    {fs₀ : List FringeLeaf}
    (hread : ∀ f ∈ fs₀, ∀ k, vs[k]? = some (fringeCorner L f) → readLeaf C vs k (fringeCorner L f) = f) :
    ∀ (fs : List FringeLeaf) (a cur : ℕ) (w : MacroVertex) (acc : List ℕ), (∀ f ∈ fs, f ∈ fs₀) →
      HostPath a fs stop → vs[cur]? = some w → (w.2.map Prod.fst)[2]? = some a →
      (w :: fs.map (fringeCorner L)).Subperm vs →
      ∃ cur' ks, (leafStep vs stop)^[fs.length + 1] (a, cur, acc, false) = (stop, cur', acc ++ ks, true) ∧
        ks.map (fun k => readLeaf C vs k (nodeAt vs k)) = fs
  | [], a, cur, _, acc, _, hp, _, _, _ => by
      have e : stop = a := hp
      exact ⟨cur, [], by simp [leafStep, e], rfl⟩
  | f :: fs, a, cur, w, acc, hfs, hp, hcur, hw, hS => by
      obtain ⟨hfa, hp'⟩ := hp
      have hcf : (fringeCorner L f).2.map Prod.fst = [linkEnd f.leg f.links, f.hostIn, f.hostOut] := by
        simp [fringeCorner, cornerNode]
      have hS₂ : (w :: fringeCorner L f :: fs.map (fringeCorner L)).Subperm vs := hS
      have hcount := hc _ hS₂ a
      simp only [List.flatMap_cons, List.count_append] at hcount
      have hwa : a ∈ w.2.map Prod.fst := List.mem_of_getElem? hw
      have hw1 : 1 ≤ (w.2.map Prod.fst).count a := List.count_pos_iff.mpr hwa
      have hc1 : 1 ≤ ((fringeCorner L f).2.map Prod.fst).count a := by
        rw [hcf, hfa]
        exact List.count_pos_iff.mpr (by simp)
      -- the walk does not stop before the end of the path
      have hne : a ≠ stop := by
        intro e
        rcases hostPath_end fs f.hostOut stop hp' with h | ⟨g, hg, h⟩
        · have : 2 ≤ ((fringeCorner L f).2.map Prod.fst).count a := by
            rw [hcf, hfa, ← h, ← e]
            simp [List.count_cons]
          omega
        · have : 1 ≤ ((fs.map (fringeCorner L)).flatMap fun v => v.2.map Prod.fst).count a := by
            refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨fringeCorner L g, List.mem_map_of_mem hg, ?_⟩)
            rw [e, h]
            simp [fringeCorner, cornerNode]
          omega
      -- the next node is the corner of the first leaf
      have hcvs : fringeCorner L f ∈ vs := hS₂.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp hcvs
      have hcb : cur ≠ b := by
        intro e
        subst e
        rw [hcur] at hb
        obtain rfl := Option.some.inj hb
        rw [hcf] at hw
        have hout : f.hostOut = a := by simpa using hw
        have : 2 ≤ ((fringeCorner L f).2.map Prod.fst).count a := by
          rw [hcf, hfa, hout]
          simp [List.count_cons]
        omega
      have hca : a ∈ (fringeCorner L f).2.map Prod.fst := by rw [hcf, hfa]; simp
      have hport := portNode?_eq hcur hb hcb hwa hca (hc vs (List.Subperm.refl vs) a)
      have hstep : leafStep vs stop (a, cur, acc, false) = (f.hostOut, b, acc ++ [b], false) := by
        simp only [leafStep, hne, ↓reduceIte, hport]
        simp [portAt, fringeCorner, cornerNode]
      have hrb : readLeaf C vs b (nodeAt vs b) = f := by
        rw [nodeAt, List.getD_eq_getElem?_getD, hb, Option.getD_some]
        exact hread f (hfs f List.mem_cons_self) b hb
      obtain ⟨cur', ks, hit, hks⟩ := leafWalk_path hc hread fs f.hostOut b (fringeCorner L f) (acc ++ [b])
        (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) hp' hb (by rw [hcf]; rfl)
        ((List.sublist_cons_self _ _).subperm.trans hS₂)
      refine ⟨cur', b :: ks, ?_, by rw [List.map_cons, hrb, hks]⟩
      rw [List.length_cons, Function.iterate_succ_apply, hstep, hit]
      simp

/-! ## The fringe leaves of a written state -/

section Written

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- The corner of a fringe leaf is one of its nodes. -/
theorem fringeCorner_mem_nodes (f : FringeLeaf) : fringeCorner T.L f ∈ FringeLeaf.nodes T f := by
  simp [FringeLeaf.nodes, fringeCorner]

/-- A list of chosen members of the lists of its entries is a sublist of their concatenation. -/
theorem map_sublist_flatMap_of_mem {α β : Type} (f : α → β) (g : α → List β) (h : ∀ x, f x ∈ g x) :
    ∀ l : List α, (l.map f).Sublist (l.flatMap g)
  | [] => List.Sublist.slnil
  | x :: l => by
      rw [List.map_cons, List.flatMap_cons, ← List.singleton_append]
      exact (List.singleton_sublist.mpr (h x)).append (map_sublist_flatMap_of_mem f g h l)

/-- The port names of nodes of a well-formed drawing count every ribbon at most twice. -/
theorem count_ports_le_two {m : Macro} (wf : m.WellFormed) {S : List MacroVertex} (hS : S.Subperm m.2.2) (e : ℕ) :
    (S.flatMap fun v => v.2.map Prod.fst).count e ≤ 2 :=
  ((subperm_flatMap hS _).count_le e).trans (count_le_two wf e)

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}

/-- The physical nodes of a written state are nodes of its drawing. -/
theorem physical_subperm (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    physical.Subperm m.2.2 :=
  List.Subperm.trans (List.Sublist.subperm ((List.sublist_append_right _ physical).trans
    (List.sublist_append_left _ old))) W.nodes.symm.subperm

/-- The nodes of the fringe leaves of a black dart are physical nodes. -/
theorem leafNodes_subperm (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ((fringe i).flatMap (FringeLeaf.nodes T)).Subperm physical := by
  refine List.Subperm.trans ?_ W.phys.symm.subperm
  refine List.Sublist.subperm ?_
  refine (List.sublist_append_right (linkNodes (T.strip (M.shore i)) (root i) (stem i))
    ((fringe i).flatMap (FringeLeaf.nodes T))).trans ?_
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun j => linkNodes (T.strip (M.shore j)) (root j)
    (stem j) ++ (fringe j).flatMap (FringeLeaf.nodes T)) hi)

/-- **The corner of a black dart and the corners of its fringe leaves are nodes of the drawing.** -/
theorem hostPath_subperm (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) :
    (M.cornerOf T.L hostIn i :: (fringe i).map (fringeCorner T.L)).Subperm m.2.2 := by
  refine List.Subperm.trans ?_ W.nodes.symm.subperm
  have h1 : [M.cornerOf T.L hostIn i].Subperm (M.corners T.L hostIn) :=
    (List.singleton_sublist.mpr (List.mem_map_of_mem hi)).subperm
  have h2 : ((fringe i).map (fringeCorner T.L)).Subperm physical :=
    (map_sublist_flatMap_of_mem _ _ fringeCorner_mem_nodes (fringe i)).subperm.trans (leafNodes_subperm W hi)
  refine (h1.append h2).trans (List.Sublist.subperm ?_)
  simp only [List.map_nil, List.append_nil]
  exact ((List.sublist_append_left _ _).append (List.Sublist.refl _)).trans (List.sublist_append_left _ _)

/-- **The corner of a fringe leaf of a written state is read as the leaf**: the walk from its leg passes the strips
of its chain and stops at its decoder. -/
theorem readLeaf_eq (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) {f : FringeLeaf} (hf : f ∈ fringe i) {k : ℕ}
    (hk : m.2.2[k]? = some (fringeCorner T.L f)) : readLeaf (ofTable T) m.2.2 k (fringeCorner T.L f) = f := by
  obtain ⟨hdec, -, -, -, -⟩ := W.leaves i hi f hf
  set dec := decoderNode f.decoder f.input f.leg with hdecN
  have hN : (FringeLeaf.nodes T f).Subperm m.2.2 := by
    have h : (FringeLeaf.nodes T f).Sublist ((fringe i).flatMap (FringeLeaf.nodes T)) := by
      rw [List.flatMap_def]
      exact List.sublist_flatten_of_mem (List.mem_map_of_mem hf)
    exact h.subperm.trans ((leafNodes_subperm W hi).trans (physical_subperm W))
  have hperm : (FringeLeaf.nodes T f).Perm
      (fringeCorner T.L f :: dec :: linkNodes (T.strip f.shore) f.leg f.links) := by
    simp only [FringeLeaf.nodes, fringeCorner, hdecN]
    exact ((List.perm_append_singleton _ _).cons _).trans (List.Perm.swap _ _ _)
  have hreg := hperm.symm.subperm.trans hN
  have hcr : linkEnd f.leg f.links ∈ (fringeCorner T.L f).2.map Prod.fst := by
    simp [fringeCorner, cornerNode]
  have hcp : f.leg ∈ dec.2.map Prod.fst := by simp [hdecN, decoderNode]
  obtain ⟨hlegs, hlen⟩ := chain_legs_nodup W.wf (T.strip f.shore) f.leg f.links _ _ hreg hcr hcp
  obtain ⟨id, hid⟩ := List.mem_iff_getElem?.mp (hreg.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hap := T.decodersApart f.shore f.decoder hdec
  have hsd := T.stripDistinct.2 f.shore
  have hcopyL : hasLabel (T.strip f.shore) dec = false := by
    cases f.shore <;> simp [hasLabel, hdecN, decoderNode, hap.2.2.2.2.1, hap.2.2.2.2.2]
  have hcl : hasLabel (T.strip f.shore) (fringeCorner T.L f) = false := by
    cases hs : f.shore <;> rw [hs] at hsd <;>
      simp [hasLabel, fringeCorner, cornerNode, PhysicalLabels.corner, hs, Ne.symm hsd.2.1, Ne.symm hsd.2.2.1]
  have hcne : fringeCorner T.L f ≠ dec := by
    intro e
    have := congrArg (fun v : MacroVertex => v.2.length) e
    simp [fringeCorner, cornerNode, hdecN, decoderNode] at this
  have hnodes : ∀ v ∈ linkNodes (T.strip f.shore) f.leg f.links, v ∈ m.2.2 := fun v hv =>
    hreg.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  obtain ⟨c', v', hc', hr', hne', hw⟩ := walkFrom_chain (count_le_two W.wf) hid hcp hcopyL f.links k _ hk hcr hcl
    hcne hnodes hlegs hlen
  have hneq : c' ≠ id := by
    intro e
    rw [e, hid] at hc'
    exact hne' (Option.some.inj hc').symm
  have hport := portNode?_eq hc' hid hneq hr' hcp (count_le_two W.wf f.leg)
  have hsh : hasLabel (ofTable T).cornerQ (fringeCorner T.L f) = f.shore := by
    have hPQ := T.distinct.PQ
    cases hs : f.shore <;> simp [hasLabel, fringeCorner, cornerNode, PhysicalLabels.corner, ofTable, hs, hPQ]
  have h0 : portAt (fringeCorner T.L f) 0 = linkEnd f.leg f.links := by simp [portAt, fringeCorner, cornerNode]
  have h1 : portAt (fringeCorner T.L f) 1 = f.hostIn := by simp [portAt, fringeCorner, cornerNode]
  have h2 : portAt (fringeCorner T.L f) 2 = f.hostOut := by simp [portAt, fringeCorner, cornerNode]
  have e1 : couponLabel dec = f.decoder := by simp [couponLabel, hdecN, decoderNode]
  have e2 : portAt dec 0 = f.input := by simp [portAt, hdecN, decoderNode]
  unfold readLeaf
  simp only [hsh, ofTable_strip, h0, h1, h2, hw, hport, Option.map_some, Option.getD_some, e1, e2]

/-- **The fringe leaves of a black dart of a written state are read along its host path.** -/
theorem readFringe_black (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (hcn : CornerNodes T M m hostIn) {i : ℕ} (hi : i ∈ M.blackDarts) :
    readFringe (ofTable T) m.2.2 (M.name i) (hostIn (M.face i)) = fringe i := by
  obtain ⟨idx, hidx, hc⟩ := cornerIdx_black hcn (corners_mem W) hi
  have hS := hostPath_subperm W hi
  obtain ⟨cur', ks, hit, hks⟩ := leafWalk_path (C := ofTable T) (fun S hS' e => count_ports_le_two W.wf hS' e)
    (fun f hf k hk => readLeaf_eq W hi hf hk) (fringe i) (hostName (M.name i)) idx (M.cornerOf T.L hostIn i) []
    (fun f hf => hf) (W.paths i hi) hc (by simp [LiveMap.cornerOf, cornerNode]) hS
  have hlen : (fringe i).length + 1 ≤ m.2.2.length := by
    have := hS.length_le
    simp only [List.length_cons, List.length_map] at this
    exact this
  unfold readFringe leafWalkFrom
  rw [hidx, foldl_leafStep, show m.2.2.length = (m.2.2.length - ((fringe i).length + 1)) + ((fringe i).length + 1)
    by omega, Function.iterate_add_apply, hit, leafStep_stopped]
  simpa using hks

/-- **The fringe leaves read at a black dart are those of the state**, at a row whose map is the live map. -/
theorem fringeOf_black {step : FieldedCheckerboardStep} {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (hcn : CornerNodes T M m hostIn) {i : ℕ} (hi : i ∈ M.blackDarts) :
    fringeOf (ofTable T) m.2.2 step i = fringe i := by
  have hface : (readMap (ofTable T) m.2.2 step).face i = M.face i := by
    simp only [LiveMap.face, readMap_rot hM, readMap_pair hM]
  unfold fringeOf
  rw [readMap_name hM, hface, (read_black hM W hcn (W.coloured.face_mem_blackDarts hi)).1]
  exact readFringe_black W hcn hi

end Written

end SymPlGH.Record.Direct.CoreProg
