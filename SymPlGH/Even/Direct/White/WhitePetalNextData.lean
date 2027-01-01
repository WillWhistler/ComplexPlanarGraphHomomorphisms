module

public import SymPlGH.Even.Direct.White.WhitePetalShapeFold
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAData

/-!
# The data written after the move of a white leaf petal

See Lemma 14.11. After the fold, or after the loop around a transparent interior
leaves, the live map after the cut is written as follows. The corner `P_j` at `b = face (rot d)` keeps its leg on the
hub
COPY node with an empty stem (the cleared stem reads the leg directly) and reads the host ribbon `xb` written before it:
the host ribbon after the corner of the decoder of the gathered vacuum, or the host ribbon read by the fused corner when
no vacuum is gathered. A dart at the hub other than `b` receives the strip moved through the COPY node by the
clearing of
the stem of `P_j` (`clearLinks`). The dart before `pair d` in the black face receives the passed leaves, shifted between
the host ribbons read and written by the corner `P_i` (`shifted4`), followed by the leaves `ext` (the leaf of the
decoder,
`ReplayTable.vacLeaf`). The hub keeps its COPY node without the two legs of the loop.

The nodes of the bundled drawing outside the region of the hub are the material away from the move (`petalRestPhys`),
the physical nodes written by the loop passage (the shifted leaves and the moved strips, `tag4LoopPhysical`), and the
old
nodes renamed by the contraction of the stem of the leaf with the junctions of the move (`tag4Junctions`):
`tag4LoopOuter_perm`.

* `hostIn4`, `root4`, `stem4`, `shifted4`, `fringe4`, `legs4`.
* `ReplayTable.vacLeaf`, `ReplayTable.physical4`, `ReplayTable.petalRestPhys`, `ReplayTable.petalLoopPhysical`,
  `ReplayTable.petalJunctions`, `ReplayTable.tag4LoopPhysical`, `ReplayTable.tag4Junctions`,
  `ReplayTable.tag4LoopOuter_perm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ)

/-- The host ribbon read by the corner of a dart after the move: the corner `P_j` reads `xb`. -/
def hostIn4 (xb k : ℕ) : ℕ := if srcA M d k = M.face (M.rot d) then xb else hostIn (srcA M d k)

/-- The root of the stem of a dart after the move: `P_j` reads its leg directly, a dart at the hub carrying the moved
strip of the clearing reads the new leg of the clearing chain at its old root. -/
def root4 (k : ℕ) : ℕ :=
  if srcA M d k = M.face (M.rot d) then legName (M.name (M.face (M.rot d)))
  else if M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
    clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k))
  else root (srcA M d k)

/-- The stem of a dart after the move: empty at `P_j`, the moved strip of the clearing before the old stem at the other
darts of the hub. -/
def stem4 (k : ℕ) : List StripLink :=
  if srcA M d k = M.face (M.rot d) then []
  else if M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
    ((clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup (root (srcA M d k))).toList ++
      stem (srcA M d k)
  else stem (srcA M d k)

/-- The passed leaves, renamed by the pass and shifted between the host ribbons read and written by the corner `P_i`. -/
def shifted4 : List FringeLeaf :=
  if tag4Leaves M hostIn stem fringe d = [] then [] else
    shiftPath (hostIn (M.pair d)) (hostName (M.name (M.pair d)))
      ((tag4Leaves M hostIn stem fringe d).map (renameLeaf (tag4Rename M fringe d base)))

/-- The fringe leaves after the move: the dart before `pair d` in the black face receives the shifted passed leaves and
then the leaves `ext`. -/
def fringe4 (ext : List FringeLeaf) (k : ℕ) : List FringeLeaf :=
  fringe (srcA M d k) ++ (if M.face (srcA M d k) = M.pair d then shifted4 M hostIn stem fringe d base ++ ext else [])

/-- The legs of the COPY nodes after the move: the hub reads the leg of `P_j` and its other legs. -/
def legs4 (v : ℕ) : List ℕ :=
  if M.vertex (srcA M d v) = M.vertex (M.pair d) then
    legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base
  else legs (M.vertex (srcA M d v))

end Data

section Cases

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base k : ℕ)

/-- The new root at the source of the leaf face is its leg name. -/
theorem root4_b (h : srcA M d k = M.face (M.rot d)) :
    root4 M legs root stem d base k = legName (M.name (M.face (M.rot d))) := by
  unfold root4; rw [ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The new stem at the source of the leaf face is empty. -/
theorem stem4_b (h : srcA M d k = M.face (M.rot d)) : stem4 M legs root stem d base k = [] := by
  unfold stem4; rw [ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The new root at a hub dart with a stem, in closed form. -/
theorem root4_hub (h₀ : srcA M d k ≠ M.face (M.rot d))
    (h : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []) :
    root4 M legs root stem d base k = clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k)) := by
  unfold root4
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The new stem at a hub dart with a stem, in closed form. -/
theorem stem4_hub (h₀ : srcA M d k ≠ M.face (M.rot d))
    (h : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []) :
    stem4 M legs root stem d base k =
      ((clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup (root (srcA M d k))).toList ++
        stem (srcA M d k) := by
  unfold stem4
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_left_iff.mpr fun h' => absurd h h']

/-- At any other dart the new root is the old root of its source dart. -/
theorem root4_else (h₀ : srcA M d k ≠ M.face (M.rot d))
    (h : ¬(M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [])) :
    root4 M legs root stem d base k = root (srcA M d k) := by
  unfold root4
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_right_iff.mpr fun h' => absurd h' h]

/-- At any other dart the new stem is the old stem of its source dart. -/
theorem stem4_else (h₀ : srcA M d k ≠ M.face (M.rot d))
    (h : ¬(M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [])) :
    stem4 M legs root stem d base k = stem (srcA M d k) := by
  unfold stem4
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_right_iff.mpr fun h' => absurd h' h]

/-- The new host input at the source of the leaf face is the given name. -/
theorem hostIn4_b (xb : ℕ) (h : srcA M d k = M.face (M.rot d)) : hostIn4 M hostIn d xb k = xb := by
  unfold hostIn4; rw [ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The new host input at any other dart is the old host input at its source. -/
theorem hostIn4_else (xb : ℕ) (h : srcA M d k ≠ M.face (M.rot d)) : hostIn4 M hostIn d xb k = hostIn (srcA M d k) := by
  unfold hostIn4; rw [ite_eq_right_iff.mpr fun h' => absurd h' h]

end Cases

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf of the decoder of the gathered vacuum** (Lemma 14.11): the decoder `d_(N^v)` on the gate `r` with its leg
`ℓd` read directly by its corner, which reads the host ribbon `a` and writes `h`. -/
def vacLeaf (X : T.FoldedExtraction) (s : Bool) (ω r ℓd a h : ℕ) : FringeLeaf :=
  { shore := s, decoder := X.vacDecoder ω, input := r, leg := ℓd, links := [], hostIn := a, hostOut := h }

/-- The nodes of a vacuum leaf are its decoder node and its corner node. -/
theorem vacLeaf_nodes (X : T.FoldedExtraction) (s : Bool) (ω r ℓd a h : ℕ) :
    FringeLeaf.nodes T (T.vacLeaf X s ω r ℓd a h) =
      [decoderNode (X.vacDecoder ω) r ℓd,cornerNode (T.L.corner s) ℓd a h] := by
  simp [FringeLeaf.nodes,vacLeaf,linkNodes,linkEnd]

/-- The physical material after the move. -/
def physical4 (M M' : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (ext : List FringeLeaf) : List MacroVertex :=
  M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (root4 M legs root stem d base k)
    (stem4 M legs root stem d base k) ++ (fringe4 M hostIn stem fringe d base ext k).flatMap (FringeLeaf.nodes T)

/-- The material away from the move: the fringe leaves of `P_j`, and the corners, COPY nodes, stems and fringe leaves of
the black darts and vertices other than those of the petal. -/
def petalRestPhys (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : List MacroVertex :=
  (fringe (M.face (M.rot d))).flatMap (FringeLeaf.nodes T) ++
    ((M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).map (M.cornerOf T.L hostIn) ++
      (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.rot d),M.vertex (M.pair d)])).map
        (fun v => copyNode T.L (legs v)) ++
      (M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).flatMap
        (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))

/-- The rest of the petal is the physical rest followed by the old nodes. -/
theorem petalRest_eq (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d : ℕ) :
    T.petalRest M hostIn legs root stem fringe old d = T.petalRestPhys M hostIn legs root stem fringe d ++ old := by
  simp only [petalRest,petalRestPhys,List.append_assoc]

/-- The physical nodes written by the loop passage besides the chain of the loop and the corner of `P_j`: the shifted
passed leaves and the strips moved by the clearing onto the other hub legs. -/
def petalLoopPhysical (s : Bool) (ax hx : ℕ) (fs : List FringeLeaf) (Lb : List StripLink) (σ : ℕ → ℕ)
    (tb : List (ℕ × ℕ × ℕ)) (Bc : ℕ) : List MacroVertex :=
  (if fs = [] then [] else (shiftPath ax hx (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T)) ++
    (if Lb = [] then [] else stripChain (T.strip s) ((tb.map (·.2.2)).headD Bc) (revChain tb).tail)

/-- The junctions written by the loop passage: the two of the pass and the two of the clearing of the stem of `P_j`. -/
def petalJunctions (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf) (bx : ℕ)
    (Lb : List StripLink) (σ : ℕ → ℕ) (g B B' : ℕ) (Bc Bc' e₀ : ℕ) : List MacroVertex :=
  (if fs = [] then [] else
    [bundleNode e₀ (m.crossAt (pathCrossings fs)) B' (pathCrossings fs),
      unbundleNode e₀ (m.crossAt (pathCrossings fs)) B σ (pathCrossings fs)]) ++
    (if Lb = [] then [] else
      [bundleNode e₀ ((T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).crossAt (chainCross Lb)) Bc'
          (chainCross Lb),
        unbundleNode e₀ ((T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).crossAt (chainCross Lb)) Bc
          (chainPartner Lb) (chainCross Lb)])

/-- The outer loop nodes are a permutation of the physical loop nodes and the rest. -/
theorem petalLoopOuter_perm (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf)
    (bx : ℕ) (Lb : List StripLink) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ) :
    (T.petalLoopOuter m s rx Lx ax hx fs bx Lb σ g B B' tb Bc Bc' e₀).Perm
      (T.petalLoopPhysical s ax hx fs Lb σ tb Bc ++ T.petalJunctions m s rx Lx ax hx fs bx Lb σ g B B' Bc Bc' e₀) := by
  unfold petalLoopOuter petalLoopPhysical petalJunctions passExtra
  rw [List.perm_iff_count]; intro v
  split_ifs <;> simp only [List.count_append,List.count_cons,List.count_nil,List.nil_append,List.append_nil] <;> omega

section Tag4

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ)

/-- The physical nodes written by the loop passage of tag 4 besides the chain of the loop and the corner of `P_j`. -/
def tag4LoopPhysical : List MacroVertex :=
  T.petalLoopPhysical (M.shore (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d)))
    (tag4Leaves M hostIn stem fringe d) (stem (M.face (M.rot d))) (tag4Rename M fringe d base)
    (tag4Chain M legs root d base) (sweepName base 2 0)

/-- The junctions written by the move of tag 4: those of the pass and of the clearing of the stem of `P_j`, and the
two junctions of the bundle of the loop. -/
def tag4Junctions (m : Macro) : List MacroVertex :=
  T.petalJunctions (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d)) (stem (M.pair d))
      (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
      (stem (M.face (M.rot d))) (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1)
      (sweepName base 0 2) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
      m.1.length ++
    [bundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 1)
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)),
      unbundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 0)
        (chainPartner (tag4LoopLinks M hostIn legs root stem fringe d base))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))]

end Tag4

/-- **The nodes outside the region of the hub in the bundled drawing** (Lemma 14.11): the material away from the move
renamed by the contraction of the stem of the leaf, the physical nodes written by the loop passage, and the old nodes
renamed by the contraction with the junctions of the move. -/
theorem tag4LoopOuter_perm (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d base : ℕ) (m : Macro) :
    (T.tag4LoopOuter M hostIn legs root stem fringe old d base m).Perm
      ((T.petalRestPhys M hostIn legs root stem fringe d).map
          (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))) ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base ++
        (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
          (stem (M.rot d))))) ++
          T.tag4Junctions M hostIn legs root stem fringe d base m)) := by
  have p := T.petalLoopOuter_perm (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
    (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
    (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
      (hostIn (M.face (M.rot d))))
    (stem (M.face (M.rot d))) (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1)
    (sweepName base 0 2) (tag4Chain M legs root d base) (sweepName base 2 0)
    (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length
  unfold tag4LoopOuter tag4LoopPhysical tag4Junctions
  rw [T.petalRest_eq,List.map_append]
  rw [List.perm_iff_count]; intro v
  have c := p.count_eq v
  simp only [List.count_append] at c ⊢
  omega

end ReplayTable

end SymPlGH.Record.Direct
