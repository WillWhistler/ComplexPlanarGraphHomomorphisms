module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameInputs

/-!
# The slot matrices and the configuration-free blocks read over the record field

See Lemmas 17.27 and 17.29: the discrete data are fixed, and there are finitely many scalar entries to choose.

The frames give the slot matrices and the blocks of the configuration-free letters as complex matrices
(`SlotDataC`): the slot matrices `frC` at the tags of a configuration and the reader slot matrices `frRC` at a tag
and a transition, homogeneous of the shifts `frSh`, the unit and the line cups
nonzero, the blocks of the swaps and block coupons unitary and even. Their entries, with
their conjugates, `0` and `1`, form a finite set (`SlotDataC.entries`). Over a field `K` with an
injective embedding `κ` into `ℂ` and a section `f` of `κ` on that set (the record field of Lemma 17.26),
the matrices read through `f` (`SlotDataC.frK`, `SlotDataC.frRK`, `SlotDataC.blocksK`) keep homogeneity,
nonvanishing and left inverses (`SlotDataC.frK_homog`, `SlotDataC.frRK_homog`, `SlotDataC.plain_facts`), and read
back through `κ` they are the complex ones (`SlotDataC.frK_map`, `SlotDataC.frRK_map`). These are the strand-side
inputs of the record evaluation over the record field: `fr := frK`, `frR := frRK`,
`plainM := plainOf crd blocksK` with its facts by `plainOf_*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

/-- The entries of a matrix, as a finite set. -/
def matEntries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Finset ℂ :=
  Finset.univ.biUnion fun i => Finset.univ.image fun j => A i j

/-- Every entry of a matrix lies in its entry set. -/
theorem mem_matEntries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : A i j ∈ matEntries A := by
  unfold matEntries
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨i, j, rfl⟩

section Read

variable {K : Type} [Field K] (κ : K →+* ℂ) (f : ℂ → K) (S : Finset ℂ) (hf : ∀ z ∈ S, κ (f z) = z)
  {n : ℕ}

include hf in
/-- Mapping a matrix along a section and back recovers it. -/
theorem map_section (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, A i j ∈ S) : (A.map f).map κ = A := by
  ext i j; simp [hf _ (hA i j)]

end Read

/-- **The complex slot data of the frames**: the slot matrices with their shifts and the matrix-index
parities, and the blocks of the configuration-free letters, with the facts of Lemma 17.27
(homogeneous slot matrices, nonzero unit and line cups, unitary even blocks of the swaps and block
coupons, shift zero on those slots, the unit and cups homogeneous of the shifts of their slots). -/
structure SlotDataC (G : Type) [Fintype G] (n N L C D : ℕ) where
  frC : Slot N L C → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) ℂ
  frRC : Slot N L C → Fin D → G → Matrix (Fin n) (Fin n) ℂ
  frSh : Slot N L C → ZMod 2
  parI : Fin n → ZMod 2
  blocks : PlainBlocks G n N C ℂ
  hfr : ∀ sl v v₁ v₂, HomogMat parI (frC sl v v₁ v₂) (frSh sl)
  hfrR : ∀ sl v h, HomogMat parI (frRC sl v h) (frSh sl)
  hU : blocks.unit ≠ 0
  hK : ∀ ℓ, blocks.cup ℓ ≠ 0
  hSu : ∀ ℓ ℓ' g, (blocks.swap ℓ ℓ' g)ᴴ * blocks.swap ℓ ℓ' g = 1
  hBu : ∀ c j g, (blocks.block c j g)ᴴ * blocks.block c j g = 1
  hUh : HomogMat parI blocks.unit (frSh .rootU)
  hKh : ∀ ℓ, HomogMat parI (blocks.cup ℓ) (frSh (.lineCup ℓ))
  hSh : ∀ ℓ ℓ' g, HomogMat parI (blocks.swap ℓ ℓ' g) 0
  hBh : ∀ c j g, HomogMat parI (blocks.block c j g) 0
  hS0 : ∀ ℓ ℓ', frSh (.swap ℓ ℓ') = 0
  hB0 : ∀ c j, frSh (.blockA c j) = 0

namespace SlotDataC

variable {G : Type} [Fintype G] {n N L C D : ℕ} (Dc : SlotDataC G n N L C D)

/-- **The entries of the slot data**, with `0` and `1` and the conjugates of the block entries: the set
the record field must cover (the `extra` of the physical record field). -/
def entries : Finset ℂ :=
  {0, 1} ∪ ((Finset.univ : Finset (Slot N L C × Fin D × Fin D × Fin D)).biUnion
      (fun t => matEntries (Dc.frC t.1 t.2.1 t.2.2.1 t.2.2.2)) ∪
    (Finset.univ : Finset (Slot N L C × Fin D × G)).biUnion (fun t => matEntries (Dc.frRC t.1 t.2.1 t.2.2)))
    ∪ matEntries Dc.blocks.unit
    ∪ (Finset.univ : Finset (LineLetter N)).biUnion (fun ℓ => matEntries (Dc.blocks.cup ℓ))
    ∪ (Finset.univ : Finset (LineLetter N × LineLetter N × G)).biUnion (fun t =>
        matEntries (Dc.blocks.swap t.1 t.2.1 t.2.2) ∪ matEntries (Dc.blocks.swap t.1 t.2.1 t.2.2)ᴴ)
    ∪ (Finset.univ : Finset (Fin C × Fin 2 × G)).biUnion (fun t =>
        matEntries (Dc.blocks.block t.1 t.2.1 t.2.2) ∪ matEntries (Dc.blocks.block t.1 t.2.1 t.2.2)ᴴ)

open Finset in
/-- `0` is an entry of the slot data. -/
theorem zero_mem : (0 : ℂ) ∈ Dc.entries :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp)))))

open Finset in
/-- The frame entries are entries of the slot data. -/
theorem frC_mem (sl : Slot N L C) (v v₁ v₂ : Fin D) (i j : Fin n) : Dc.frC sl v v₁ v₂ i j ∈ Dc.entries :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨(sl, v, v₁, v₂), mem_univ _, mem_matEntries _ i j⟩))))))

open Finset in
/-- The unit block entries are entries of the slot data. -/
theorem unit_mem (i j : Fin n) : Dc.blocks.unit i j ∈ Dc.entries :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_matEntries _ i j))))

open Finset in
/-- The cup block entries are entries of the slot data. -/
theorem cup_mem (ℓ : LineLetter N) (i j : Fin n) : Dc.blocks.cup ℓ i j ∈ Dc.entries :=
  mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_biUnion.mpr ⟨ℓ, mem_univ _, mem_matEntries _ i j⟩)))

/-- The conjugate entries lie in the entry set of the adjoint. -/
theorem star_mem_adj {A : Matrix (Fin n) (Fin n) ℂ} (i j : Fin n) : star (A j i) ∈ matEntries Aᴴ := by
  simpa [Matrix.conjTranspose_apply] using mem_matEntries Aᴴ i j

open Finset in
/-- The swap block entries and their conjugates are entries of the slot data. -/
theorem swap_mem (ℓ ℓ' : LineLetter N) (g : G) (i j : Fin n) :
    Dc.blocks.swap ℓ ℓ' g i j ∈ Dc.entries ∧ star (Dc.blocks.swap ℓ ℓ' g j i) ∈ Dc.entries :=
  ⟨mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(ℓ, ℓ', g), mem_univ _,
    mem_union_left _ (mem_matEntries _ i j)⟩)),
   mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(ℓ, ℓ', g), mem_univ _,
    mem_union_right _ (star_mem_adj i j)⟩))⟩

open Finset in
/-- The block entries and their conjugates are entries of the slot data. -/
theorem block_mem (c : Fin C) (j' : Fin 2) (g : G) (i j : Fin n) :
    Dc.blocks.block c j' g i j ∈ Dc.entries ∧ star (Dc.blocks.block c j' g j i) ∈ Dc.entries :=
  ⟨mem_union_right _ (mem_biUnion.mpr ⟨(c, j', g), mem_univ _, mem_union_left _ (mem_matEntries _ i j)⟩),
   mem_union_right _ (mem_biUnion.mpr ⟨(c, j', g), mem_univ _, mem_union_right _ (star_mem_adj i j)⟩)⟩

variable {K : Type} [Field K] (κ : K →+* ℂ) (f : ℂ → K) (hf : ∀ z ∈ Dc.entries, κ (f z) = z)

/-- **The slot matrices over the record field.** -/
def frK : Slot N L C → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) K := fun sl v v₁ v₂ => (Dc.frC sl v v₁ v₂).map f

/-- **The reader slot matrices over the record field.** -/
def frRK : Slot N L C → Fin D → G → Matrix (Fin n) (Fin n) K := fun sl v h => (Dc.frRC sl v h).map f

include hf in
/-- **Read back in `ℂ`, the slot matrices over the record field are the complex ones.** -/
theorem frK_map (sl : Slot N L C) (v v₁ v₂ : Fin D) : (Dc.frK f sl v v₁ v₂).map κ = Dc.frC sl v v₁ v₂ :=
  map_section κ f Dc.entries hf _ (Dc.frC_mem sl v v₁ v₂)

end SlotDataC

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
