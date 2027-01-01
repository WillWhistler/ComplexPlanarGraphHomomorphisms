module

public import SymPlGH.Paper.RealHadamard.PaleyPath
public import SymPlGH.Paper.RealHadamard.PaleyCube

/-!
# Pinned path gadgets of the Paley double on one face: infinitely many rays

The pinned path gadget of `PaleyPath` as an ordered boundary graph of the twinned double `M(H)`
of the Paley matrix, in ordinary mode. All marks of an ordered boundary graph lie on one face.
The two bare marks `L₀, L_m` are the first and the last mark, and the `4m` pinned leaves lie in
between, in path order. They are pinned to the colours `(true, 0, 0)` and `(true, 1, 0)` at
`L_{k-1}`, then `(false, 0, 0)` and `(false, 1, 0)` at `R_k`.

The gadget is assembled by the ordered plane operations of the library. Stars come from edges,
juxtaposition, cut rotation and copy gathering. One segment is two stars joined along the vertex
`R_k`. The path grows by an interval join along the vertex `L_k`, which sums its colour.
Pinning all leaves gives the binary `pathSegment ^ m` between the two bare marks. No two of
these binaries are proportional, so the pinned two-mark binaries of the twinned Paley double
lie on infinitely many rays, although every pin and both marks lie on one face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Paper.Example SymPlGH.FiniteType SymPlGH

/-- The twinned double `M(H)` of the Paley matrix, over `ℚ`. -/
def paleyDouble : Matrix (Colour 12) (Colour 12) ℚ := (twinnedDouble paley).map (Int.castRingHom ℚ)

theorem twinnedDouble_symm {q : ℕ} (H : Matrix (Fin q) (Fin q) ℤ) (x y : Colour q) :
    twinnedDouble H x y = twinnedDouble H y x := by
  obtain ⟨s, a, u⟩ := x
  obtain ⟨t, b, v⟩ := y
  cases s <;> cases t <;> simp [twinnedDouble, add_comm]

theorem paleyDouble_symm (x y : Colour 12) : paleyDouble x y = paleyDouble y x := by
  simp only [paleyDouble, Matrix.map_apply, twinnedDouble_symm paley x y]

section Assembly

local notation "M" => paleyDouble

theorem mem_of_eq {n : ℕ} {f g : (Fin n → Colour 12) → ℚ} (hf : f ∈ ordinaryMarkedTensors M n)
    (e : ∀ p, g p = f p) : g ∈ ordinaryMarkedTensors M n := by
  rwa [show g = f from funext e]

theorem edge_mem : (fun p : Fin 2 → Colour 12 => M (p 0) (p 1)) ∈ ordinaryMarkedTensors M 2 := by
  refine mem_of_eq ⟨Empty, Unit, inferInstance, inferInstance, boundaryEdgeGraph,
    ⟨boundaryEdgeOrderedDrawing⟩, fun _ => M, fun _ => Set.mem_singleton _, rfl⟩ fun p => ?_
  simp [boundaryGraphValue, boundaryEdgeGraph]

/-- A star with two leaves and its centre as the last mark. -/
def fanTwo (p : Fin 3 → Colour 12) : ℚ := M (p 1) (p 2) * M (p 2) (p 0)

/-- A star with three leaves and its centre as the last mark. -/
def fanThree (p : Fin 4 → Colour 12) : ℚ := M (p 2) (p 3) * M (p 3) (p 1) * M (p 3) (p 0)

theorem fanTwo_mem : (fun p => fanTwo p) ∈ ordinaryMarkedTensors M 3 := by
  have j := juxtaposeBoundaryTensors_actual {M} edge_mem edge_mem
  have r := rotateBlockBoundaryTensor_actual {M} (a := 3) (b := 1) j
  have g := copyGatherTensor_actual {M} (a := 2) (b := 1) r
  exact mem_of_eq g fun p => rfl

theorem fanThree_mem : (fun p => fanThree p) ∈ ordinaryMarkedTensors M 4 := by
  have j := juxtaposeBoundaryTensors_actual {M} fanTwo_mem edge_mem
  have r := rotateBlockBoundaryTensor_actual {M} (a := 4) (b := 1) j
  have g := copyGatherTensor_actual {M} (a := 3) (b := 1) r
  exact mem_of_eq g fun p => rfl

/-- The value of one pinned segment at its six marks `L_{k-1}`, two leaves at `L_{k-1}`, two
leaves at `R_k`, and `L_k`, with `R_k` summed. -/
def segValue (p : Fin 6 → Colour 12) : ℚ :=
  ∑ z, M (p 1) (p 0) * M (p 0) (p 2) * M (p 0) z * (M (p 3) z * M z (p 4) * M z (p 5))

theorem segValue_mem : (fun p => segValue p) ∈ ordinaryMarkedTensors M 6 := by
  have x := reflectBoundaryTensor_actual {M} fanThree_mem
  have j := ordinaryBoundaryGraphValues_joinSeam {M} (a := 3) (b := 1) (c := 3) x fanThree_mem
  refine mem_of_eq j fun p => ?_
  rw [boundarySeamContraction, sum_fin_one_fun]
  rfl

/-- The six marks of one segment with its four leaves pinned. -/
def segPins (x w : Colour 12) : Fin 6 → Colour 12 :=
  ![x, rightPin 0, rightPin 1, leftPin 0, leftPin 1, w]

theorem segValue_segPins (x w : Colour 12) : segValue (segPins x w) = pathSegment x w := by
  simp only [segValue, segPins, pathSegment, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, paleyDouble, Matrix.map_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [twinnedDouble_symm paley (rightPin 0) x, twinnedDouble_symm paley z (leftPin 1),
    twinnedDouble_symm paley z w]
  simp only [eq_intCast]
  ring

/-- The boundary of a path gadget with `n` pins between the bare marks `x` (first) and `w`
(last); `pins k` is the colour of the mark at position `k`. -/
def pathBoundary (n : ℕ) (x w : Colour 12) (pins : ℕ → Colour 12) : Fin (n + 2) → Colour 12 :=
  fun i => if i.val = 0 then x else if i.val = n + 1 then w else pins i.val

/-- The colours of the four leaves of one segment, at positions `1, …, 4`. -/
def segLeaf (k : ℕ) : Colour 12 :=
  if k = 1 then rightPin 0 else if k = 2 then rightPin 1 else if k = 3 then leftPin 0 else leftPin 1

/-- The binary `T` between the bare marks of a gadget with one face of pins: an ordered
boundary tensor of `M(H)` with `n` pinned marks between the first and the last mark. -/
def PinnedBinary (T : Matrix (Colour 12) (Colour 12) ℚ) : Prop :=
  ∃ (n : ℕ) (f : (Fin (n + 2) → Colour 12) → ℚ) (pins : ℕ → Colour 12),
    f ∈ ordinaryMarkedTensors M (n + 2) ∧ ∀ x w, f (pathBoundary n x w pins) = T x w

theorem append_val {α : Type*} {m k : ℕ} (u : Fin m → α) (v : Fin k → α) (i : Fin (m + k)) :
    Fin.append u v i =
      if h : i.val < m then u ⟨i.val, h⟩ else v ⟨i.val - m, by have := i.isLt; omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · rw [Fin.append_right]
    split_ifs with h
    · simp at h
    · congr 1
      ext
      simp

theorem pinnedBinary_segment : PinnedBinary pathSegment := by
  refine ⟨4, _, segLeaf, segValue_mem, fun x w => ?_⟩
  rw [← segValue_segPins]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem pinnedBinary_mul_segment {T : Matrix (Colour 12) (Colour 12) ℚ} (hT : PinnedBinary T) :
    PinnedBinary (T * pathSegment) := by
  obtain ⟨n, f, pins, hf, hv⟩ := hT
  have g := reflectBoundaryTensor_actual {M} segValue_mem
  have j := ordinaryBoundaryGraphValues_joinSeam {M} (a := n + 1) (b := 1) (c := 5) hf g
  let pins' : ℕ → Colour 12 := fun k => if k ≤ n then pins k else segLeaf (k - n)
  refine ⟨n + 4, _, pins', j, fun x w => ?_⟩
  rw [boundarySeamContraction, sum_fin_one_fun, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : Fin.append (fun i : Fin (n + 1) => pathBoundary (n + 4) x w pins' (Fin.castAdd 5 i))
      (fun _ : Fin 1 => z) = pathBoundary n x z pins := by
    funext i
    rw [append_val]
    by_cases hi : i.val < n + 1
    · simp only [hi, ↓reduceDIte, pathBoundary, Fin.val_castAdd]
      by_cases h0 : i.val = 0
      · simp [h0]
      · have h1 : i.val ≠ n + 4 + 1 := by omega
        have h2 : i.val ≠ n + 1 := by omega
        simp [h0, h1, h2, pins', show i.val ≤ n by omega]
    · simp only [hi, ↓reduceDIte]
      have : i.val = n + 1 := by omega
      simp [pathBoundary, this]
  have h2 : (Fin.append (fun j : Fin 5 => pathBoundary (n + 4) x w pins' (Fin.natAdd (n + 1) j.rev))
      (fun _ : Fin 1 => z)) ∘ Fin.rev = segPins z w := by
    funext k
    fin_cases k <;>
      simp [append_val, pathBoundary, pins', segPins, segLeaf, Fin.rev, add_assoc]
  rw [h1, hv]
  congr 1
  rw [← segValue_segPins, ← h2]

/-- **The pinned path gadgets.** For every `m`, the path gadget with `m + 1` segments, with all
pins and both bare marks on one face, has binary `pathSegment ^ (m + 1)` between its marks. -/
theorem pinnedBinary_pathSegment_pow (m : ℕ) : PinnedBinary (pathSegment ^ (m + 1)) := by
  induction m with
  | zero => simpa using pinnedBinary_segment
  | succ m ih =>
    rw [pow_succ]
    exact pinnedBinary_mul_segment ih

end Assembly

/-- **Infinitely many cofacially pinned rays.** The binaries between two bare marks of ordered
boundary graphs of the twinned Paley double `M(H)`, with all other marks pinned (so every pin
and both marks lie on one face), lie on infinitely many rays. -/
theorem pinnedBinary_rays_infinite :
    (projectiveRay ℚ '' {t : Colour 12 × Colour 12 → ℚ |
      ∃ T, PinnedBinary T ∧ t = fun q => T q.1 q.2}).Infinite := by
  let r : ℕ → Submodule ℚ (Colour 12 × Colour 12 → ℚ) := fun m =>
    projectiveRay ℚ (fun q => (pathSegment ^ (m + 1)) q.1 q.2)
  have hr : Function.Injective r := by
    intro m m' h
    by_contra hmm
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℚ _ _).1 h
    refine pathSegment_pow_ne_smul (Ne.symm hmm) (c : ℚ) ?_
    ext a b
    have := congrFun hc (a, b)
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at this
    rw [Matrix.smul_apply, smul_eq_mul, ← this]
  refine (Set.infinite_range_of_injective hr).mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨_, ⟨_, pinnedBinary_pathSegment_pow m, rfl⟩, rfl⟩

end SymPlGH.Paper.RealHadamard
