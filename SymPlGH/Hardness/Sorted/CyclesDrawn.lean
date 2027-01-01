module

public import SymPlGH.Hardness.Sorted.FrameClassify
public import SymPlGH.Problem.Tied.TiedBinaryKernel
public import SymPlGH.Hardness.Sorted.CyclesMirror
public import SymPlGH.Hardness.Sorted.CyclesRealize
public import SymPlGH.Problem.Ordinary.OrdinaryBoundarySeam

/-!
# Tied-free members drawn in an ordered tensor library

Theorem 27.1 and Lemmas 21.2 and 21.4. The tied-free members of a
generated class (`GenPal`: the atoms, their mirrors and `eq3`, closed under
scalars, juxtaposition, contraction of adjacent legs and rotation) are
built by the ordered contour operations of plane boundary tensors. So if
the atoms, their mirrors and `eq3` are, up to scalars, members of an
ordered tensor library (`OrderedTensorLibrary`: closed under gluing final
intervals, reflection and rotation of blocks) that contains the identity
cup, then every tied-free member is, up to a scalar, a member of the
library (`genPal_drawn`).

* `Drawn emb Lib n f`: `f` on the `n`-tuples is a multiple of a library
  member, read through `emb`.
* `Drawn.rotate`, `Drawn.rotateN`, `Drawn.contract_last`, `Drawn.contract`,
  `Drawn.juxt`: the operations of `GenPal` on drawn tensors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH
open scoped BigOperators Classical

variable {e : ℕ} {K : Type} [Field K]

/-- `f` is, on the `n`-tuples, a multiple of a member of the library. -/
def Drawn (emb : K →+* ℂ) (Lib : OrderedTensorLibrary (Cube e) K) (n : ℕ) (f : Tensor e) : Prop :=
  ∃ c : K, ∃ T ∈ Lib.values n, ∀ p : Fin n → Cube e, f (List.ofFn p) = emb c * emb (T p)

variable {emb : K →+* ℂ} {Lib : OrderedTensorLibrary (Cube e) K}

/-- The identity cup on two legs. -/
def cupTensor : (Fin 2 → Cube e) → K := fun p => if p 0 = p 1 then 1 else 0

/-- A tensor agreeing on lists of length `n` with a drawn tensor is drawn. -/
theorem Drawn.congr {n : ℕ} {f g : Tensor e} (h : Drawn emb Lib n f)
    (same : ∀ l : List (Cube e), l.length = n → f l = g l) : Drawn emb Lib n g := by
  obtain ⟨c, T, hT, read⟩ := h
  exact ⟨c, T, hT, fun p => by rw [← same _ (List.length_ofFn), read]⟩

/-- A scalar multiple of a drawn tensor is drawn. -/
theorem Drawn.smul {n : ℕ} {f : Tensor e} (h : Drawn emb Lib n f) (c : K) :
    Drawn emb Lib n (fun l => emb c * f l) := by
  obtain ⟨c₀, T, hT, read⟩ := h
  refine ⟨c * c₀, T, hT, fun p => ?_⟩
  show emb c * f (List.ofFn p) = _
  rw [read, map_mul]
  ring

/-- One rotation of the legs stays in the library. -/
theorem OrderedTensorLibrary.rotateOne {n : ℕ} {T : (Fin n → Cube e) → K} (hT : T ∈ Lib.values n) :
    (fun p : Fin n → Cube e => T (p ∘ finRotate n)) ∈ Lib.values n := by
  cases n with
  | zero =>
    have : (fun p : Fin 0 → Cube e => T (p ∘ finRotate 0)) = T := by
      funext p
      congr 1
    rw [this]
    exact hT
  | succ n =>
    have h1 := Lib.rotateBlocks (a := n) (b := 1) hT
    have h2 := OrderedTensorLibrary.cast Lib (Nat.add_comm 1 n) h1
    have key : ∀ i : Fin (n + 1), Fin.cast (Nat.add_comm 1 n) (finAddFlip i) = finRotate (n + 1) i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hj : (Fin.castAdd 1 j : Fin (n + 1)) ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last j)
        apply Fin.ext
        rw [coe_finRotate_of_ne_last hj, finAddFlip_apply_castAdd]
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
        omega
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        apply Fin.ext
        have last : (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = Fin.last n := rfl
        rw [last, finRotate_last, ← last, finAddFlip_apply_natAdd]
        simp
    have value : (fun p : Fin (n + 1) → Cube e => T (p ∘ finRotate (n + 1))) =
        fun p => T ((p ∘ Fin.cast (Nat.add_comm 1 n)) ∘ finAddFlip) := by
      funext p
      congr 1
    rw [value]
    exact h2

/-- Rotating a drawn tensor by one gives a drawn tensor. -/
theorem Drawn.rotate {n : ℕ} {f : Tensor e} (h : Drawn emb Lib n f) :
    Drawn emb Lib n (fun l => f (l.rotate 1)) := by
  obtain ⟨c, T, hT, read⟩ := h
  refine ⟨c, _, OrderedTensorLibrary.rotateOne hT, fun p => ?_⟩
  change f ((List.ofFn p).rotate 1) = _
  rw [← ofFn_finRotate, read]

/-- Every rotation of a drawn tensor is drawn. -/
theorem Drawn.rotateN {n : ℕ} {f : Tensor e} (h : Drawn emb Lib n f) (j : ℕ) :
    Drawn emb Lib n (fun l => f (l.rotate j)) := by
  induction j with
  | zero => exact h.congr (fun l _ => by simp)
  | succ j ih =>
    exact ih.rotate.congr (fun l _ => by simp only [List.rotate_rotate, Nat.add_comm])

/-- Contracting the last two legs with the identity cup. -/
theorem Drawn.contract_last (cup : cupTensor ∈ Lib.values 2) {a : ℕ} {f : Tensor e}
    (h : Drawn emb Lib (a + 2) f) :
    Drawn emb Lib a (fun l => ∑ z : Cube e, f (l ++ [z, z])) := by
  obtain ⟨c, T, hT, read⟩ := h
  refine ⟨c, _, Lib.joinSeam (a := a) (b := 2) (c := 0) hT cup, fun p => ?_⟩
  have tail : ∀ q : Fin 2 → Cube e, Fin.append (fun j : Fin 0 => p (Fin.natAdd a j.rev)) q = q := by
    intro q
    funext i
    have hi : i = Fin.natAdd 0 (Fin.cast (zero_add 2) i) := Fin.ext (by simp)
    rw [hi, Fin.append_right]
    congr 1
  have head : (fun i : Fin a => p (Fin.castAdd 0 i)) = p := rfl
  simp only [boundarySeamContraction, cupTensor, tail, head, map_sum, map_mul, Finset.mul_sum]
  rw [← (finTwoArrowEquiv (Cube e)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w (fun w' _ hw => by simp [finTwoArrowEquiv, Ne.symm hw]) (by simp)]
  simp [finTwoArrowEquiv]
  rw [show List.ofFn p ++ [w, w] = List.ofFn (Fin.append p ![w, w]) by
    rw [List.ofFn_add]
    simp only [Fin.append_right]
    simp, read]

/-- A drawn tensor of arity `n` is drawn of any equal arity. -/
theorem Drawn.cast {n n' : ℕ} {f : Tensor e} (h : Drawn emb Lib n f) (hn : n = n') : Drawn emb Lib n' f := by
  subst hn
  exact h

/-- Contracting two adjacent legs at any position. -/
theorem Drawn.contract (cup : cupTensor ∈ Lib.values 2) {m k : ℕ} {f : Tensor e}
    (h : Drawn emb Lib (m + 2 + k) f) :
    Drawn emb Lib (m + k) (fun l => ∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m)) := by
  have h1 : Drawn emb Lib (m + k + 2) (fun u => f (u.rotate k)) :=
    (h.rotateN k).cast (by omega)
  have h2 := (Drawn.contract_last cup h1).rotateN m
  refine h2.congr fun l hl => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  have hm : m ≤ l.length := by omega
  rw [List.rotate_eq_drop_append_take hm]
  have hk : (l.drop m).length = k := by simp [hl]
  rw [List.append_assoc, ← hk, List.rotate_append_length_eq]
  simp

/-- Juxtaposition. -/
theorem Drawn.juxt {m n : ℕ} {f g : Tensor e} (hf : Drawn emb Lib m f) (hg : Drawn emb Lib n g) :
    Drawn emb Lib (m + n) (fun l => f (l.take m) * g (l.drop m)) := by
  obtain ⟨c, T, hT, read⟩ := hf
  obtain ⟨c', T', hT', read'⟩ := hg
  refine ⟨c * c', _, Lib.juxtapose hT hT', fun p => ?_⟩
  have split : List.ofFn p = List.ofFn (p ∘ Fin.castAdd n) ++ List.ofFn (p ∘ Fin.natAdd m) := by
    rw [List.ofFn_add]
    rfl
  have take : (List.ofFn p).take m = List.ofFn (p ∘ Fin.castAdd n) := by
    rw [split, List.take_left' (by simp)]
  have drop : (List.ofFn p).drop m = List.ofFn (p ∘ Fin.natAdd m) := by
    rw [split, List.drop_left' (by simp)]
  show f ((List.ofFn p).take m) * g ((List.ofFn p).drop m) = _
  rw [take, drop, read, read']
  simp only [juxtaposeBoundaryTensors, map_mul]
  ring

/-- **Tied-free members are drawn.** If the atoms of `pal`, their mirrors and
`eq3` are drawn in an ordered tensor library containing the identity cup,
then so is every tied-free member of the generated class, at its arity. -/
theorem genPal_drawn (S : Subfield ℂ) (hS : ∀ z ∈ S, ∃ c : K, emb c = z) (pal : ℕ → Set (Tensor e))
    (cup : cupTensor ∈ Lib.values 2)
    (atom : ∀ {n : ℕ} {f : Tensor e}, f ∈ pal n → Drawn emb Lib n f)
    (mirror : ∀ {n : ℕ} {f : Tensor e}, f ∈ pal n → Drawn emb Lib n (mirrorT f))
    (equality : Drawn emb Lib 3 eq3) :
    ∀ {n : ℕ} {f : Tensor e}, GenPal S pal n f → Drawn emb Lib n f := by
  intro n f h
  induction h with
  | atom hf => exact atom hf
  | atomMirror hf => exact mirror hf
  | equality => exact equality
  | congr _ same ih => exact ih.congr same
  | smul c hc _ ih =>
    obtain ⟨c', rfl⟩ := hS c hc
    exact ih.smul c'
  | juxt _ _ ihf ihg => exact ihf.juxt ihg
  | contract _ ih => exact Drawn.contract cup ih
  | rotate _ ih => exact ih.rotate

section Frame

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH MvPolynomial
open scoped Matrix

/-- **The all-ones component grows with a Hadamard-stable frame.** -/
theorem matrixAllOnesComponent_mono {X K : Type} [Field K] {W W' : Set (Matrix X X K)}
    (ones : frameOnes ∈ W) (ones' : frameOnes ∈ W') (sub : W ⊆ W')
    (hadamard' : ∀ A ∈ W', ∀ B ∈ W', A ⊙ B ∈ W') :
    matrixAllOnesComponent W ones ⊆ matrixAllOnesComponent W' ones' := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  have irreducible : IsIrreducible (matrixAllOnesComponent W ones) := by
    unfold matrixAllOnesComponent
    exact isIrreducible_irreducibleComponent.image _ continuous_subtypeVal.continuousOn
  exact subset_matrixAllOnesComponent W' ones' hadamard' _
    ((matrixAllOnesComponent_subset W ones).trans sub) irreducible
    (frameOnes_mem_matrixAllOnesComponent W ones)

/-- **The tied tables of the class groups lie in the component of a larger
frame.** For the tied binary frame of the tied-free members (the frame of
`PlaneClass.ofFrame`, with groups `grp`), every tied table of `grp` lies in
the all-ones component of any Hadamard-stable frame containing
`frameZero F pal`. -/
theorem classTied_mem_component {G : Type} [Fintype G] (F : ExactFieldPresentation)
    (pal : ℕ → Set (Tensor e)) (grp : Fin e → G) (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F pal)
    (W : Set (CubeMatrix e F.K)) (onesW : frameOnes ∈ W) (hadamardW : ∀ A ∈ W, ∀ B ∈ W, A ⊙ B ∈ W)
    (sub : frameZero F pal ⊆ W) (c : F.K) (w : G × Bool → F.K) :
    (fun x y => c * tiedBinaryWeight grp w x y) ∈ matrixAllOnesComponent W onesW := by
  let _ : CharZero F.K := F.charZero
  have h := frame.kernel_mem_component c w
  rw [Structure.Frame.component_congr frame.ones frameZero_ones hframe] at h
  exact matrixAllOnesComponent_mono frameZero_ones onesW sub hadamardW h

end Frame

end SymPlGH.Hardness.Sorted.Cycles
