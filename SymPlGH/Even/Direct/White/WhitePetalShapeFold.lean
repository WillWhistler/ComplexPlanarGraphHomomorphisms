module

public import SymPlGH.Even.Direct.White.WhitePetalShapeLoop
public import SymPlGH.Even.Direct.White.WhitePetalInterior

/-!
# The fold of the petal on a written state, from the gathered interior

See Section 14. After the chain of the loop
is bundled, the hub COPY node reads the two ends of the loop next to each other, and the bundled drawing is the hub COPY
node, the corner of `P_j`, the strip of the loop and the nodes outside this region (`tag4WriteLoop_region`); the
ribbons of the region carry the strand letter, the host letter and the concatenated word of the loop
(`tag4WriteLoop_words`). The vacua of the strand of the hub inside the petal are then gathered at one gate (Lemma 14.11:
its `A_L`-vacua are routed to one gate at the hub by current transport and combined there, Section 14); the
gathered drawing is described by `ReplayTable.PetalGather`: the value up to a unit of the table field, a well-formed
drawing typed from the bundled one, whose nodes are the region of the fold (the hub COPY node, the vacuum on the gate,
the bare corner of `P_j`, the strip of the loop and the interior in the form `ψ' = L ω_N`) and the rest of the bundled
drawing. The fold then writes the decoder of the gathered vacuum at the hub (`tag4WriteFold_spec`): the value of the
state is the unit of the gather times `d_Q^(1/2)` times the value of the folded drawing, which is well formed and typed
from the state. With no vacuum of the strand inside the petal the loop around the transparent interior leaves
(`ReplayTable.PetalClearInterior`, `tag4WriteClear_spec`, Section 14). The old ribbons keep their words through the
front (`tag4WriteSwept_keep`).

* `ReplayTable.tag4WriteSwept_keep`, `ReplayTable.tag4WriteLoop_region`, `ReplayTable.tag4WriteLoop_words`.
* `ReplayTable.PetalGather`, `ReplayTable.tag4WriteFold_spec`.
* `ReplayTable.PetalClearInterior`, `ReplayTable.tag4WriteClear_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The old ribbons keep their words through the swept front** (Section 14). -/
theorem tag4WriteSwept_keep (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) :
    ∀ e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst →
      macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e = macroWord m e := by
  intro e he hm
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,wfun,names₁,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d
    w hub (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,C⟩ := HF.connect
  obtain ⟨-,wv⟩ := C.words
  have eq : T.tag4WriteSwept M hostIn legs root stem fringe d base m = T.petalConnect
      (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d)))) (root (M.face (M.rot d)))
      ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
      (stem (M.face (M.rot d))) (hostName (M.name (M.face (M.rot d)))) (tag4Rename M fringe d base)
      (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) (tag4Chain M legs root d base)
      (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length := rfl
  rw [eq] at he ⊢
  have out : ∀ k j, sweepName base k j ∉ m.2.1.map Prod.fst := fun k j => sweepName_out m base hbase k j
  rcases wv e he with ⟨h,hw⟩ | h
  · refine hw.trans ?_
    obtain ⟨h₁,h₂,h₃⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp h
    rw [Macro.macroWord_mergeRegion _ _ _ _ e h₂ h₃,wfun]
  · exfalso
    rcases h with ⟨e',-,rfl,-⟩ | ⟨h | ⟨-,h⟩,-⟩ | ⟨h | h,-⟩ | ⟨-,h | h | h,-⟩
    · exact out _ _ hm
    · rw [h] at hm; exact out _ _ hm
    · exact freshOut e (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ h)))) hm
    · rw [h] at hm; exact out _ _ hm
    · rw [h] at hm; exact out _ _ hm
    · rw [h] at hm; exact out _ _ hm
    · exact freshOut e (List.mem_append_right _ (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))) hm
    · exact freshOut e (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ h)))) hm

/-- **The gather of the vacua of the strand of the hub at one gate** (Section 14): the bundled
drawing `mL` is the hub COPY node, the bare corner of `P_j`, the strip of the loop, the old interior `Oold` and the rest
`Z`; the value of `mL` is the unit `sc` times that of the gathered drawing `mG`, which is well formed and typed from
`mL`, its nodes are the region of the fold (with the vacuum `ω` of the shore `s` on the gate `r` and the interior `O`
in the form `ψ' = L ω_N`) and the same rest; the ribbons of the region keep their words, the gate carries the dual
letter of the current, the ribbons of the region are distinct and apart from the internal ribbons of `O`, and the new
ribbons are named at the step `6` of the sweep. -/
structure PetalGather (R : RouteTyping) (mL mG : Macro) (s : Bool) (X : T.FoldedExtraction) (ω : ℕ)
    (ℓ₁ ℓ₂ la u vo r a b : ℕ) (X₁ IO : List ℕ) (Oold O Z : List MacroVertex) (Y : Word) (base : ℕ) (sc : Kˣ) :
    Prop where
  before : mL.2.2.Perm ([copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ [la])),cornerNode (T.L.corner s) ℓ₂ a b,
    stripNode (T.strip s) la vo u ℓ₁] ++ Oold ++ Z)
  after : mG.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ [] O ++ Z)
  value : macroDenote T.alphabet mL = (sc : K) * macroDenote T.alphabet mG
  wf : mG.WellFormed
  typed : TypedStep T R mL mG
  vacuum : ω ∈ T.vacua s
  interior : T.PetalInterior mG s [(X.vacLetter ω,true)] Y u r IO O
  wr : macroWord mG r = [(X.vacLetter ω,true)]
  keepWords : ∀ e ∈ [ℓ₁,ℓ₂,la,u,vo,a,b], macroWord mG e = macroWord mL e
  distinct : [ℓ₁,la,r,u,vo,ℓ₂,a,b].Nodup
  apart : ∀ e ∈ X₁, e ∉ [ℓ₁,la,r,u] ∧ e ∉ IO
  ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,vo,ℓ₂,a,b]
  names : ∀ e ∈ mG.2.1.map Prod.fst, e ∈ mL.2.1.map Prod.fst ∨ ∃ j, e = sweepName base 6 j

/-- The legs of the hub COPY node after the loop passage besides the two ends of the loop and the leg of `P_j`. -/
def tag4OtherLegs (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d base : ℕ) :
    List ℕ :=
  (clearOthers (stem (M.face (M.rot d)))
    ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
    (tag4Chain M legs root d base)).dropLast

/-- The host ribbon read by the corner of `P_j` after the loop passage. -/
def tag4LoopIn (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    ℕ :=
  passIn (tag4Leaves M hostIn stem fringe d) (hostIn (M.pair d)) (hostName (M.name (M.pair d)))

/-- The nodes written by the loop passage besides the chain of the loop, the hub COPY node and the corner of `P_j`: the
extra nodes of the pass and the junctions and strips of the clearing of the stem of `P_j`. -/
def petalLoopOuter (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf) (bx : ℕ)
    (Lb : List StripLink) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ) : List MacroVertex :=
  T.passExtra m σ fs ax hx B B' e₀ ++
    (if Lb = [] then [] else
      [bundleNode e₀ ((T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).crossAt (chainCross Lb)) Bc'
          (chainCross Lb),
        unbundleNode e₀ ((T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).crossAt (chainCross Lb)) Bc
          (chainPartner Lb) (chainCross Lb)] ++
      stripChain (T.strip s) ((tb.map (·.2.2)).headD Bc) (revChain tb).tail)

/-- The nodes of the bundled drawing outside the region of the hub (Lemma 14.11): the rest of the front, the extra
nodes of the pass, the clearing of the stem of `P_j` and the two junctions of the bundle of the loop. -/
def tag4LoopOuter (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d base : ℕ) (m : Macro) : List MacroVertex :=
  (T.petalRest M hostIn legs root stem fringe old d).map
      (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))) ++
    T.petalLoopOuter (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
      (stem (M.face (M.rot d))) (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1)
      (sweepName base 0 2) (tag4Chain M legs root d base) (sweepName base 2 0)
      (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length ++
    [bundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 1)
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)),
      unbundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 0)
        (chainPartner (tag4LoopLinks M hostIn legs root stem fringe d base))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))]

/-- A nonempty list is its list without the last entry followed by the last entry. -/
theorem dropLast_append_getLastD {α : Type} (l : List α) (a : α) (h : l ≠ []) : l.dropLast ++ [l.getLastD a] = l := by
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast h,Option.getD_some]
  exact List.dropLast_append_getLast h

/-- **The legs of the hub COPY node after the loop passage** (Lemma 14.11): the end leg of the chain
of the loop, the leg
of `P_j`, the other legs, and last the leg of the loop at the hub; the two ends of the loop are next to each other. -/
theorem tag4Hub_legs (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)]) :
    linkEnd (root (M.pair d)) (passLinks (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (sweepName base 0 0)
        (sweepName base 0 1) (sweepName base 0 2)) =
      linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) ∧
    clearOthers (stem (M.face (M.rot d)))
        ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
        (tag4Chain M legs root d base) =
      tag4OtherLegs M legs root stem d base ++ [tag4LoopLeg M legs root stem d base] := by
  have fst : (tag4Chain M legs root d base).map (·.1) = Ob₁ ++ [root (M.pair d)] := by
    rw [tag4Chain,clearChain_fst,order]
  unfold tag4OtherLegs tag4LoopLeg tag4LoopLinks petalLoopLeg petalLoopLinks
  by_cases hL : stem (M.face (M.rot d)) = []
  · simp only [hL,↓reduceIte,List.nil_append,clearOthers,order,List.dropLast_concat,and_self]
  · simp only [hL,↓reduceIte,clearOthers,List.singleton_append,linkEnd,true_and]
    have ne : (tag4Chain M legs root d base).map (·.2.1) ≠ [] := by
      intro h
      rw [List.map_eq_nil_iff] at h
      rw [h] at fst
      simp at fst
    exact (dropLast_append_getLastD _ _ ne).symm

/-- A permutation regrouping the hub region. -/
theorem perm_hubRegion {α : Type} [DecidableEq α] (A B : List α) (c c' k bu st un : α) (hc : c' = c) :
    ((A ++ (B ++ [c',k])) ++ [bu,st,un]).Perm ([c,k,st] ++ (A ++ B ++ [bu,un])) := by
  subst hc
  rw [List.perm_iff_count]; intro v
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

/-- **The region of the hub in the bundled drawing** (Lemma 14.11): the nodes of the bundled drawing are the hub COPY
node with the two ends of the loop next to each other, the corner of `P_j`, the strip of the loop, and the nodes outside
this region. -/
theorem tag4WriteLoop_region (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2.Perm
      ([copyNode T.L (linkEnd (tag4LoopLeg M legs root stem d base)
            (tag4LoopLinks M hostIn legs root stem fringe d base) ::
          linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))) ::
          (tag4OtherLegs M legs root stem d base ++ [tag4LoopLeg M legs root stem d base])),
        cornerNode (T.L.corner (M.shore (M.pair d))) (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))))
          (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d)))),
        stripNode (T.strip (M.shore (M.pair d))) (tag4LoopLeg M legs root stem d base) (sweepName base 4 0)
          (sweepName base 4 1)
          (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))] ++
        T.tag4LoopOuter M hostIn legs root stem fringe old d base m) := by
  obtain ⟨-,-,-,nodesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb
  obtain ⟨e₁,e₂⟩ := tag4Hub_legs M hostIn legs root stem fringe d base Ob₁ order
  refine nodesL.trans (perm_hubRegion _ _ _ _ _ _ _ _ ?_)
  rw [e₁,e₂]

/-- **The ribbons of the region of the fold in the bundled drawing** (Lemma 14.11): the end leg `ℓ₁` and the leg
`la` of the loop at the hub, the leg `ℓ₂` of `P_j`, the host ribbons read and written by `P_j` and the two bundles are
ribbons of the bundled drawing; the legs carry the strand letter, the host ribbons the host letter, the two bundles the
concatenated word of the loop, a word of old letters. -/
theorem tag4WriteLoop_words (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    let mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m
    let mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m
    let la := tag4LoopLeg M legs root stem d base
    let links := tag4LoopLinks M hostIn legs root stem fringe d base
    let s := M.shore (M.pair d)
    let ℓ₁ := linkEnd la links
    let ℓ₂ := linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))
    let ai := tag4LoopIn M hostIn stem fringe d
    let bo := hostName (M.name (M.face (M.rot d)))
    (∀ e ∈ [ℓ₁,ℓ₂,la,ai,bo,sweepName base 4 0,sweepName base 4 1], e ∈ mL.2.1.map Prod.fst) ∧
      macroWord mL ℓ₁ = [(T.L.strand s,false)] ∧ macroWord mL la = [(T.L.strand s,false)] ∧
      macroWord mL ℓ₂ = [(T.L.strand s,false)] ∧ macroWord mL ai = [(T.L.host,false)] ∧
      macroWord mL bo = [(T.L.host,false)] ∧
      macroWord mL (sweepName base 4 1) = crossWord (macroWord mF) (chainCross links) ∧
      macroWord mL (sweepName base 4 0) = crossWord (macroWord mF) (chainCross links) ∧
      (∀ x ∈ crossWord (macroWord mF) (chainCross links), x.1 ∈ T.oldLetters) := by
  intro mF mL la links s ℓ₁ ℓ₂ ai bo
  obtain ⟨-,wfL,-,nodesL,namesL,wordsL,wB,wB',-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  obtain ⟨-,wfF,-,nodesF,ne,-,cw,namesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe
    W d w hub mates base hbase Ob₁ order nb
  have keepF := T.tag4WriteSwept_keep R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,-,blt,ab,-,bb,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb' =>
    (M.mem_blackDarts i).mpr ⟨hi,hb'⟩
  have aB := memB _ alt ab
  have bB := memB _ blt bb
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  have outM : ∀ k j, sweepName base k j ∉ m.2.1.map Prod.fst := fun k j => sweepName_out m base hbase k j
  -- the corners of `P_i` and `P_j` read ribbons of the state
  have cornerIn : ∀ i ∈ M.blackDarts, ∀ e ∈ [legName (M.name i),hostIn i,hostName (M.name i)],
      e ∈ m.2.1.map Prod.fst := by
    intro i hi e he
    have hc : [cornerNode (M.cornerLabel T.L i) (legName (M.name i)) (hostIn i) (hostName (M.name i))].Subperm m.2.2 :=
      List.singleton_subperm_iff.mpr (W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))))))
    refine m.portList_mem W.wf hc ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [portList,cornerNode]
  have ℓ₂m : ℓ₂ ∈ m.2.1.map Prod.fst := by
    show linkEnd _ _ ∈ _
    rw [W.ends _ bB]; exact cornerIn _ bB _ (by simp)
  have aim : ai ∈ m.2.1.map Prod.fst := by
    show tag4LoopIn M hostIn stem fringe d ∈ _
    unfold tag4LoopIn passIn
    split_ifs
    · exact cornerIn _ aB _ (by simp)
    · exact cornerIn _ aB _ (by simp)
  have bom : bo ∈ m.2.1.map Prod.fst := cornerIn _ bB _ (by simp [bo])
  -- the ribbons of the loop chain are ribbons of the front
  have subF : (linkNodes (T.strip s) la links).Subperm mF.2.2 :=
    (List.sublist_append_left _ _).subperm.trans nodesF.symm.subperm
  have legF : ∀ e ∈ linkLegs la links, e ∈ mF.2.1.map Prod.fst := fun e he =>
    mF.portList_mem wfF subF (linkLegs_mem_portList _ _ _ ne e he)
  have notS4F : ∀ e ∈ mF.2.1.map Prod.fst, ∀ j, e ≠ sweepName base 4 j := by
    intro e he j h
    rcases namesF e he with h' | ⟨k,j',hk,h'⟩
    · exact outM 4 j (h ▸ h')
    · have := (inj (h'.symm.trans h)).1; rcases hk with rfl | rfl <;> omega
  have notS4M : ∀ e ∈ m.2.1.map Prod.fst, ∀ j, e ≠ sweepName base 4 j := fun e he j h => outM 4 j (h ▸ he)
  -- the ribbons of the region in the bundled drawing
  have stripMem : stripNode (T.strip s) la (sweepName base 4 0) (sweepName base 4 1) ℓ₁ ∈ mL.2.2 :=
    nodesL.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have copyMem : copyNode T.L (linkEnd (root (M.pair d)) (passLinks (tag4Leaves M hostIn stem fringe d)
        (stem (M.pair d)) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)) :: ℓ₂ ::
        clearOthers (stem (M.face (M.rot d))) ((rotateAt (root (M.face (M.rot d)))
          (legs (M.vertex (M.face (M.rot d))))).tail) (tag4Chain M legs root d base)) ∈ mL.2.2 := by
    refine nodesL.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
    unfold petalLoopRest
    exact List.mem_append_right _ List.mem_cons_self
  have cornerMem : cornerNode (T.L.corner s) ℓ₂ ai bo ∈ mL.2.2 := by
    refine nodesL.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
    unfold petalLoopRest
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have inL : ∀ e ∈ [ℓ₁,ℓ₂,la,ai,bo,sweepName base 4 0,sweepName base 4 1], e ∈ mL.2.1.map Prod.fst := by
    intro e he
    have sS := List.singleton_subperm_iff.mpr stripMem
    have sC := List.singleton_subperm_iff.mpr copyMem
    have sK := List.singleton_subperm_iff.mpr cornerMem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mL.portList_mem wfL sS (by simp [portList,stripNode])
    · exact mL.portList_mem wfL sK (by simp [portList,cornerNode])
    · exact mL.portList_mem wfL sS (by simp [portList,stripNode])
    · exact mL.portList_mem wfL sK (by simp [portList,cornerNode])
    · exact mL.portList_mem wfL sK (by simp [portList,cornerNode])
    · exact mL.portList_mem wfL sS (by simp [portList,stripNode])
    · exact mL.portList_mem wfL sS (by simp [portList,stripNode])
  have viaL : ∀ e ∈ mL.2.1.map Prod.fst, (∀ j, e ≠ sweepName base 4 j) →
      e ∈ mF.2.1.map Prod.fst ∧ macroWord mL e = macroWord mF e := by
    intro e he h
    rcases (namesL e).mp he with ⟨hF,hd⟩ | h' | h'
    · exact ⟨hF,wordsL e hF hd⟩
    · exact absurd h' (h 0)
    · exact absurd h' (h 1)
  have ℓ₁F := legF ℓ₁ (linkEnd_mem la links)
  have laF := legF la (head_mem_linkLegs la links)
  have ℓ₁L := viaL ℓ₁ (inL ℓ₁ (by simp)) (notS4F ℓ₁ ℓ₁F)
  have laL := viaL la (inL la (by simp)) (notS4F la laF)
  have ℓ₂L := viaL ℓ₂ (inL ℓ₂ (by simp)) (notS4M ℓ₂ ℓ₂m)
  have aiL := viaL ai (inL ai (by simp)) (notS4M ai aim)
  have boL := viaL bo (inL bo (by simp)) (notS4M bo bom)
  refine ⟨inL,?_,?_,?_,?_,?_,wB',wB,?_⟩
  · rw [ℓ₁L.2]; exact cw.1 ℓ₁ (linkEnd_mem la links)
  · rw [laL.2]; exact cw.1 la (head_mem_linkLegs la links)
  · rw [ℓ₂L.2,keepF ℓ₂ ℓ₂L.1 ℓ₂m]
    show macroWord m (linkEnd _ _) = [(T.L.strand (M.shore (M.pair d)),false)]
    rw [← sb]
    exact (W.chains _ bB).1 _ (linkEnd_mem _ _)
  · rw [aiL.2,keepF ai aiL.1 aim]
    show macroWord m (tag4LoopIn M hostIn stem fringe d) = _
    unfold tag4LoopIn passIn
    split_ifs
    · exact hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord _ aB
    · exact W.hostWord _ aB
  · rw [boL.2,keepF bo boL.1 bom]; exact W.hostWord _ bB
  · refine old_crossWord _ _ _ fun e he => ?_
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    obtain ⟨c₁,c₂,-⟩ := cw.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact c₂
    · rw [c₁]; exact c₂

/-- **The fold of the petal on a written state** (Lemma 14.11): the gathered drawing is folded, the decoder of the
gathered vacuum written at the hub with its corner, the new ribbons named at the step `5` of the sweep. -/
def tag4WriteFold (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (X : T.FoldedExtraction) (ω r : ℕ) (IO : List ℕ)
    (O : List MacroVertex) (mG : Macro) : Macro :=
  T.petalFold mG (M.shore (M.pair d)) X ω
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
    (hostName (M.name (M.face (M.rot d))))
    (sweepName base 5 0) (sweepName base 5 1) (sweepName base 5 2) (tag4OtherLegs M legs root stem d base) [] IO O

/-- **The fold of the petal on a written state** (Lemma 14.11): from a gather of the bundled drawing, the value of
the state is the unit of the gather times `d_Q^(1/2)` times that of the folded drawing, which is well formed, typed
from the state when the decoder of the vacuum is listed at its type `[Nᵛ, A]`, plane when the
gathered drawing is; its nodes are the rest and the nodes written by the fold; the ribbons of the loop leave, the leg
of the decoder and the host ribbon after its corner enter, with the words of the leg of `P_i` and of the host ribbon
read by `P_j`. -/
theorem tag4WriteFold_spec (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (X : T.FoldedExtraction) (ω r : ℕ) (IO : List ℕ) (Oold O Z : List MacroVertex) (mG : Macro) (sc : Kˣ)
    (G : T.PetalGather R (T.tag4WriteLoop M hostIn legs root stem fringe d base m) mG (M.shore (M.pair d)) X ω
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) IO Oold O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) base sc) :
    let mFold := T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG
    macroDenote T.alphabet m = (sc : K) * (X.vacScale ω : K) * macroDenote T.alphabet mFold ∧ mFold.WellFormed ∧
      ((R.listOne (X.vacDecoder ω) = false →
        (([] : Word), [(X.vacLetter ω,true), (T.L.strand (M.shore (M.pair d)),false)]) ∈ R.types (X.vacDecoder ω) ∧
          (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels)) → TypedStep T R m mFold) ∧
      (mG.toMap.IsPlanar → mFold.toMap.IsPlanar) ∧
      mFold.2.2.Perm (Z ++ T.foldOut (M.shore (M.pair d)) X ω
        (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))))
        (sweepName base 4 1) (sweepName base 4 0) r (sweepName base 5 1) (sweepName base 5 2)
        (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d))))
        (tag4OtherLegs M legs root stem d base)
        [] O) ∧
      (∀ e, e ∈ mFold.2.1.map Prod.fst ↔ (e ∈ mG.2.1.map Prod.fst ∧
        e ∉ [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
          tag4LoopLeg M legs root stem d base,sweepName base 4 1]) ∨ e = sweepName base 5 1 ∨ e = sweepName base 5 2) ∧
      (∀ e, e ∉ [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
          tag4LoopLeg M legs root stem d base,sweepName base 4 1,sweepName base 5 1,sweepName base 5 2] →
        macroWord mFold e = macroWord mG e) ∧
      macroWord mFold (sweepName base 5 1) = [(T.L.strand (M.shore (M.pair d)),false)] ∧
      macroWord mFold (sweepName base 5 2) = [(T.L.host,false)] := by
  intro mFold
  obtain ⟨vL,-,TL,-,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨-,w₁L,wlaL,w₂L,waL,wbL,wuL,wvoL,oldY⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root
    stem fringe W d w hub mates base hbase Ob₁ order nb
  set la := tag4LoopLeg M legs root stem d base
  set links := tag4LoopLinks M hostIn legs root stem fringe d base
  set mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m
  set s := M.shore (M.pair d)
  set ℓ₁ := linkEnd la links
  set ℓ₂ := linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))
  set ai := tag4LoopIn M hostIn stem fringe d
  set bo := hostName (M.name (M.face (M.rot d)))
  set X₁ := tag4OtherLegs M legs root stem d base
  set S := sweepName base
  have inj : ∀ {a c e f : ℕ}, S a c = S e f → a = e ∧ c = f := fun h => sweepName_injective base h
  have outM : ∀ k j, S k j ∉ m.2.1.map Prod.fst := fun k j => sweepName_out m base hbase k j
  -- the words of the region in the gathered drawing
  have w₁ : macroWord mG ℓ₁ = [(T.L.strand s,false)] := (G.keepWords ℓ₁ (by simp)).trans w₁L
  have wla : macroWord mG la = [(T.L.strand s,false)] := (G.keepWords la (by simp)).trans wlaL
  have w₂ : macroWord mG ℓ₂ = [(T.L.strand s,false)] := (G.keepWords ℓ₂ (by simp)).trans w₂L
  have wa : macroWord mG ai = [(T.L.host,false)] := (G.keepWords ai (by simp)).trans waL
  have wb : macroWord mG bo = [(T.L.host,false)] := (G.keepWords bo (by simp)).trans wbL
  have wu : macroWord mG (S 4 1) = crossWord (macroWord mF) (chainCross links) :=
    (G.keepWords (S 4 1) (by simp)).trans wuL
  have wvo : macroWord mG (S 4 0) = crossWord (macroWord mF) (chainCross links) :=
    (G.keepWords (S 4 0) (by simp)).trans wvoL
  -- the new ribbons of the fold are fresh
  have subG : (T.foldRegion s ω ℓ₁ ℓ₂ la (S 4 1) (S 4 0) r ai bo X₁ [] O).Subperm mG.2.2 :=
    (List.sublist_append_left _ _).subperm.trans G.after.symm.subperm
  have inG : ∀ e ∈ portList (T.foldRegion s ω ℓ₁ ℓ₂ la (S 4 1) (S 4 0) r ai bo X₁ [] O),
      e ∈ mG.2.1.map Prod.fst := fun e he => mG.portList_mem G.wf subG he
  have out5 : ∀ j, S 5 j ∉ mG.2.1.map Prod.fst := by
    intro j h
    rcases G.names _ h with h | ⟨j',h⟩
    · rcases (namesL _).mp h with ⟨hF,-⟩ | h | h
      · rcases namesF _ hF with h | ⟨k,j',hk,h⟩
        · exact outM 5 j h
        · have := (inj h).1; rcases hk with rfl | rfl <;> omega
      · have := (inj h).1; omega
      · have := (inj h).1; omega
    · have := (inj h).1; omega
  have pf := T.portList_foldRegion s ω ℓ₁ ℓ₂ la (S 4 1) (S 4 0) r ai bo X₁ [] O
  have regionIn : ∀ e ∈ [ℓ₁,la,r,S 4 1,S 4 0,ℓ₂,ai,bo], e ∈ mG.2.1.map Prod.fst := by
    intro e he
    refine inG e ?_
    rw [pf]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ne5 : ∀ e ∈ mG.2.1.map Prod.fst, ∀ j, e ≠ S 5 j := fun e he j h => out5 j (h ▸ he)
  have distinct : [ℓ₁,la,r,S 4 1,S 5 1,S 5 2,S 5 0,S 4 0,ℓ₂,ai,bo].Nodup := by
    have p : [ℓ₁,la,r,S 4 1,S 5 1,S 5 2,S 5 0,S 4 0,ℓ₂,ai,bo].Perm
        ([S 5 1,S 5 2,S 5 0] ++ [ℓ₁,la,r,S 4 1,S 4 0,ℓ₂,ai,bo]) := by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_cons,List.count_nil,List.count_append]
      omega
    refine p.nodup_iff.mpr (List.nodup_append.mpr ⟨?_,G.distinct,fun x hx y hy e => ?_⟩)
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
        not_false_eq_true]
      refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (inj h).2 <;> omega
    · subst e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact out5 1 (regionIn _ hy)
      · exact out5 2 (regionIn _ hy)
      · exact out5 0 (regionIn _ hy)
  have apart : ∀ e ∈ X₁ ++ [], e ∉ [ℓ₁,la,r,S 4 1,S 5 1,S 5 2,S 5 0] ∧ e ∉ IO := by
    intro e he
    rw [List.append_nil] at he
    obtain ⟨h₁',h₂'⟩ := G.apart e he
    have eG : e ∈ mG.2.1.map Prod.fst := inG e (by rw [pf]; simp [he])
    refine ⟨fun h => ?_,h₂'⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h h₁'
    rcases h with h | h | h | h | h | h | h
    · exact h₁' (Or.inl h)
    · exact h₁' (Or.inr (Or.inl h))
    · exact h₁' (Or.inr (Or.inr (Or.inl h)))
    · exact h₁' (Or.inr (Or.inr (Or.inr h)))
    · exact ne5 e eG 1 h
    · exact ne5 e eG 2 h
    · exact ne5 e eG 0 h
  have ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,S 4 1,S 5 1,S 5 2,S 5 0,S 4 0,ℓ₂,ai,bo] := by
    intro e he h
    have eO : e ∈ portList O := G.interior.ports.symm.subset (List.mem_append_left _ he)
    have eG : e ∈ mG.2.1.map Prod.fst := inG e (by rw [pf]; exact List.mem_append_right _ eO)
    have h' := G.ioApart e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h h'
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · exact h' (Or.inl h)
    · exact h' (Or.inr (Or.inl h))
    · exact h' (Or.inr (Or.inr (Or.inl h)))
    · exact h' (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact ne5 e eG 1 h
    · exact ne5 e eG 2 h
    · exact ne5 e eG 0 h
    · exact h' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact h' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact h' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact h' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  have freshOut : ∀ e ∈ [S 5 0,S 5 1,S 5 2], e ∉ mG.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact out5 0
    · exact out5 1
    · exact out5 2
  obtain ⟨vF,wfF,TF,planF,nodesF',namesF',wordsF',wℓd,wh⟩ := T.petalFold_step R Pone mG G.wf s X ω G.vacuum ℓ₁ ℓ₂ la
    (S 4 1) (S 4 0) r ai bo (S 5 0) (S 5 1) (S 5 2) X₁ IO O Z (crossWord (macroWord mF) (chainCross links)) G.interior
    G.after distinct (by simpa using apart) ioApart freshOut w₁ wla w₂ G.wr wu wvo oldY wa wb
  exact ⟨vL.trans (G.value.trans (by rw [vF,mul_assoc]; rfl)),wfF,
    fun vacDec => (TL.trans T G.typed).trans T (TF vacDec),
    planF,nodesF',namesF',wordsF',
    wℓd.trans w₁,wh.trans wa⟩

/-- **The transparent interior of the petal in the bundled drawing** (Section 14): with no vacuum of the
strand of the hub inside the petal, the bundled drawing is the hub COPY node, the strip of the loop, the interior `O`
natural as a state and the rest `Z`; the ribbons of the region are distinct and apart from the internal ribbons of
`O`. -/
structure PetalClearInterior (mL : Macro) (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ IO : List ℕ) (O Z : List MacroVertex)
    (Y : Word) : Prop where
  hn : mL.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ [] O ++ Z)
  interior : T.PetalInteriorClear mL s Y u IO O
  distinct : [ℓ₁,la,u,vo,ℓ₂].Nodup
  apart : ∀ e ∈ X₁, e ∉ [ℓ₁,la,u] ∧ e ∉ IO
  ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂]

/-- **The loop around a transparent interior leaves, on a written state** (for Lemma 14.13). -/
def tag4WriteClear (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (IO : List ℕ) (O : List MacroVertex) (m : Macro) : Macro :=
  T.petalClear (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) [] IO O

/-- **The loop around a transparent interior leaves, on a written state** (for Lemma 14.13): the value of the
state is kept, the drawing is well formed, typed from the state and plane when the bundled drawing is; its nodes are the
rest and the interior read through the outer ribbon of the loop with the COPY node without the loop; the ribbons of the
loop leave and the others keep their words. -/
theorem tag4WriteClear_spec (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (IO : List ℕ) (O Z : List MacroVertex)
    (C : T.PetalClearInterior (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) IO O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)))) :
    let mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m
    let mC := T.tag4WriteClear M hostIn legs root stem fringe d base IO O m
    macroDenote T.alphabet m = macroDenote T.alphabet mC ∧ mC.WellFormed ∧ TypedStep T R m mC ∧
      (mL.toMap.IsPlanar → mC.toMap.IsPlanar) ∧
      mC.2.2.Perm (Z ++ T.clearOut (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (sweepName base 4 1)
        (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) [] O) ∧
      (∀ e, e ∈ mC.2.1.map Prod.fst ↔ e ∈ mL.2.1.map Prod.fst ∧
        e ∉ [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
          tag4LoopLeg M legs root stem d base,sweepName base 4 1]) ∧
      (∀ e, e ∉ [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
          tag4LoopLeg M legs root stem d base,sweepName base 4 1] → macroWord mC e = macroWord mL e) := by
  intro mL mC
  obtain ⟨vL,wfL,TL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb
  obtain ⟨-,w₁,wla,w₂,-,-,wu,wvo,oldY⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  obtain ⟨vC,wfC,TC,planC,nodesC,namesC,wordsC⟩ := T.petalClear_step R Pone mL wfL (M.shore (M.pair d))
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) IO O Z _ C.interior C.hn
    C.distinct C.apart C.ioApart w₁ wla w₂ wu wvo oldY
  exact ⟨vL.trans vC,wfC,TL.trans T TC,planC,nodesC,namesC,wordsC⟩

end ReplayTable

end SymPlGH.Record.Direct
