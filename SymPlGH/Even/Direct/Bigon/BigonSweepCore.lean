module

public import SymPlGH.Even.Direct.Bigon.BigonSweep

/-!
# The state of a sweep with its far end given by its nodes

See Lemma 14.9. The steps of the sweep at the corner of `U` and the passes of a leaf
over the rest of the interval touch the far end of the face only as a frame: they read neither its nodes nor its
words. `SweepCore` is the state of the sweep with the far end given by its nodes `VN` (from the host ribbon `vIn` read by
its corner to the ribbon `uIn` that closes the face), their named ribbons `VNames` and the other legs `VOthers` of its
COPY node. The far end of the black bigon (`sideNodesV`, `SweepState.toCore`) and that of an endpoint of degree two of
the black leaf petal are instances.

* `coreNames`, `SweepCore`.
* `SweepState.toCore`, `SweepCore.toState`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The named ribbons of a sweep: those of `U`, the named ribbons of the far end, and the ribbon closing the face. -/
def coreNames (U : SlideSide) (VNames : List ℕ) (uIn : ℕ) : List ℕ :=
  [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout] ++ VNames ++ [uIn]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Sweep names are not names of the written state. -/
theorem sweepName_not_mem (m : Macro) (base k : ℕ)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) (j : ℕ) :
    sweepName base k j ∉ m.2.1.map Prod.fst := by
  intro h
  rcases fresh _ h with h | ⟨k',j',hk,e⟩
  · unfold sweepName at h; omega
  · have := (sweepName_injective base e).1
    omega

/-- Three new names outside a list with no repeats give a list with no repeats. -/
theorem nodup_three_append {a b c : ℕ} {L : List ℕ} (nd : L.Nodup) (ha : a ∉ L) (hb : b ∉ L) (hc : c ∉ L)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (a :: b :: c :: L).Nodup := by
  simp only [List.nodup_cons,List.mem_cons,not_or]
  exact ⟨⟨ab,ac,ha⟩,⟨bc,hb⟩,hc,nd⟩

/-- A list whose counts are bounded by those of `l` has all its members in `l`. -/
theorem mem_of_count_le {l l' : List ℕ} (h : ∀ x, l'.count x ≤ l.count x) : ∀ x ∈ l', x ∈ l := fun x hx =>
  List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hx) (h x))

/-- The word of a ribbon after a transposition renaming is the old word of the swapped ribbon. -/
theorem macroWord_rename_swap (m : Macro) (a b e : ℕ) :
    macroWord (m.rename (Equiv.swap a b)) e = macroWord m (Equiv.swap a b e) := by
  have := macroWord_rename (Equiv.swap a b).injective m (Equiv.swap a b e)
  rwa [Equiv.swap_apply_self] at this

/-- A transposition of two names not among the ports of a node fixes the node. -/
theorem renameNode_swap_eq_self (a b : ℕ) (v : MacroVertex) (ha : a ∉ v.2.map Prod.fst) (hb : b ∉ v.2.map Prod.fst) :
    renameNode (Equiv.swap a b) v = v := by
  unfold renameNode
  obtain ⟨l,ps⟩ := v
  simp only [Prod.mk.injEq,true_and]
  conv_rhs => rw [← List.map_id ps]
  refine List.map_congr_left fun p hp => ?_
  have h₁ : p.1 ≠ a := fun e => ha (by rw [← e]; exact List.mem_map_of_mem hp)
  have h₂ : p.1 ≠ b := fun e => hb (by rw [← e]; exact List.mem_map_of_mem hp)
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rfl

/-- The next leg of every link of a chain is a leg of the chain. -/
theorem link_next_mem : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links, l.2.2.1 ∈ linkLegs prev links
  | _, [], _, h => absurd h List.not_mem_nil
  | prev, (y₁,y₂,next,fr) :: rest, l, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp only [linkLegs]; exact List.mem_cons_of_mem _ (head_mem_linkLegs _ _)
      · simp only [linkLegs]; exact List.mem_cons_of_mem _ (link_next_mem next rest l h)

/-- The host input of every leaf of a host path is its start or a ribbon of the path. -/
alias hostPath_hostIn_mem := SymPlGH.Record.Direct.hostIn_of_hostPath

/-- **The state of a sweep with its far end given by its nodes** (Lemma 14.9): as `SweepState`, the far end given by
its nodes `VN`, whose ports are its named ribbons `VNames`, the other legs `VOthers` of its COPY node, the host ribbon
`vIn` read by its corner and the ribbon `uIn` closing the face. -/
structure SweepCore (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn uOut vIn : ℕ) (fs : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex) : Prop where
  wf : m.WellFormed
  nodes : m.2.2.Perm (T.sideNodes s U uIn uOut ++ VN ++ fs.flatMap (FringeLeaf.nodes T) ++ X)
  path : HostPath uOut fs vIn
  wordsU : T.SideWords (macroWord m) s U
  hosts : ∀ e ∈ [uIn,uOut,vIn], macroWord m e = [(T.L.host,false)]
  leafHosts : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)]
  leaves : ∀ f ∈ fs, T.LeafShape (macroWord m) f ∧ PathChain T.letterPath 1 (macroWord m f.input)
  nd : (coreNames U VNames uIn ++ (uOut :: fs.flatMap leafRibbons)).Nodup
  others : ∀ o ∈ U.others ++ VOthers, o ∉ coreNames U VNames uIn ++ (uOut :: fs.flatMap leafRibbons)
  fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j
  empty : m.1.word e₀ = [] ∧ e₀ < m.1.length
  vports : ∀ x ∈ portList VN, x ∈ VNames ∨ x ∈ VOthers ∨ x = vIn ∨ x = uIn
  vnames : ∀ x ∈ VNames ++ VOthers, x ∈ portList VN

/-- The named ribbons of the far end of the black bigon. -/
def slideNames (V : SlideSide) : List ℕ := [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,V.bout]

/-- The port list of the side nodes on the `V` side, written out. -/
theorem portList_sideNodesV_eq (s : Bool) (V : SlideSide) (cin cout : ℕ) :
    portList (T.sideNodesV s V cin cout) = V.n :: (V.others ++ [V.r,V.ℓ,V.y₁,V.n,V.y₂,V.r,V.bin,V.bout,V.ℓ,cin,cout]) := by
  simp [sideNodesV,portList,ports_copyNode,stripNode,cornerNode]

/-- **A state of the sweep of the black bigon is a state with its far end given by its nodes.** -/
theorem SweepState.toCore {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    T.SweepCore m s U (T.sideNodesV (!s) V vIn uIn) (slideNames V) V.others uIn uOut vIn fs base e₀ k X :=
  ⟨St.wf,St.nodes,St.path,St.wordsU,St.hosts,St.leafHosts,St.leaves,St.nd,St.others,St.fresh,St.empty,
    fun x hx => by
      rw [T.portList_sideNodesV_eq] at hx
      simp only [slideNames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢
      tauto,
    fun x hx => by
      rw [T.portList_sideNodesV_eq]
      simp only [slideNames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢
      tauto⟩

/-- The strand data of a side are determined by the words of its named ribbons. -/
theorem sideWords_of_keep {w w' : ℕ → Word} {s : Bool} {V : SlideSide} (keep : ∀ x ∈ slideNames V, w' x = w x)
    (h : T.SideWords w s V) : T.SideWords w' s V := by
  obtain ⟨wℓ,wn,wr,wy,oldW,based,wbin,wbout⟩ := h
  have k : ∀ x ∈ slideNames V, w' x = w x := keep
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [k V.ℓ (by simp [slideNames])]; exact wℓ
  · rw [k V.n (by simp [slideNames])]; exact wn
  · rw [k V.r (by simp [slideNames])]; exact wr
  · rw [k V.y₂ (by simp [slideNames]),k V.y₁ (by simp [slideNames])]; exact wy
  · rw [k V.y₁ (by simp [slideNames])]; exact oldW
  · rw [k V.y₁ (by simp [slideNames])]; exact based
  · rw [k V.bin (by simp [slideNames])]; exact wbin
  · rw [k V.bout (by simp [slideNames])]; exact wbout

/-- **A state with the far end of the black bigon, with the words of its far end, is a state of the sweep.** -/
theorem SweepCore.toState {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U (T.sideNodesV (!s) V vIn uIn) (slideNames V) V.others uIn uOut vIn fs base e₀ k X)
    (wV : T.SideWords (macroWord m) (!s) V) : T.SweepState m s U V uIn uOut vIn fs base e₀ k X :=
  ⟨St.wf,St.nodes,St.path,St.wordsU,wV,St.hosts,St.leafHosts,St.leaves,St.nd,St.others,St.fresh,St.empty⟩

end ReplayTable

end SymPlGH.Record.Direct
