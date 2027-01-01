module

public import SymPlGH.Even.Support.CodeFrame
public import SymPlGH.Core.Physical.PhysicalRegularPointReadout
public import SymPlGH.Core.Physical.PhysicalRegularOpenedPointProjections
public import SymPlGH.Core.OneWireCopyPointBasis
public import SymPlGH.Core.Physical.PhysicalRegularSlotMultiplication

/-!
# The slot copies and merges of a placed code are native

Section 13 (slot products, units, adjoints and permutations on the full frame are actual), Lemma 13.19
(on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of
`K`), Theorem 42.2.

The permutations of the slots (`PlacedCode.perm_mem`, the exchange words of the code) and COPY of the last wire into a
new wire (`PlacedCode.copyLast_mem`) are reads of code diagrams, hence native; so are the slot copies `U_i`
(`PlacedCode.slotCopy_mem`) and the merges `β_i = m (1 ⊗ γ_i) = U_iᴴ` read on the concatenated word
(`PlacedCode.mergeMat_eq`, `PlacedCode.merge_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix NativeObject Equiv
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedCode

variable (Q : PlacedCode R)

/-- **The exchange words of the code are native**: every permutation of `k + 1` wires. -/
theorem perm_mem {k : ℕ} (σ : Perm (Fin (k + 1))) :
    physicalExchangeRepresentation Q.S.exchange Q.square Q.braid σ ∈ (Q.codeObj (k + 1)).Hom (Q.codeObj (k + 1)) := by
  obtain ⟨d, hd⟩ := Q.S.exists_permutationDiagram Q.square Q.braid σ
  have h := Q.read_mem d
  rw [hd] at h
  exact h

/-- **COPY of the last wire into a new wire is native.** -/
theorem copyLast_mem (k : ℕ) :
    copyLastWireMatrix (C := Q.C) (K := ℂ) (n := k) ∈ (Q.codeObj (k + 1)).Hom (Q.codeObj (k + 2)) := by
  have e : Q.S.read (CodeDiagram.tensor (CodeDiagram.identity k) (CodeDiagram.adjoint CodeDiagram.mul)) =
      copyLastWireMatrix (C := Q.C) (K := ℂ) (n := k) := by
    ext y x
    obtain ⟨⟨y₀, y₁⟩, rfl⟩ := (Fin.appendEquiv k 2).surjective y
    obtain ⟨⟨x₀, x₁⟩, rfl⟩ := (Fin.appendEquiv k 1).surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective y₁
    change codeWordKronecker (1 : CodeWordMatrix Q.C k k) (Q.S.mul)ᴴ (Fin.append y₀ (Fin.append a b))
      (Fin.append x₀ x₁) = copyLastWireMatrix (Fin.append y₀ (Fin.append a b)) (Fin.append x₀ x₁)
    rw [codeWordKronecker_append, Matrix.conjTranspose_apply, Q.copy]
    change (1 : CodeWordMatrix Q.C k k) y₀ x₀ * star (if a = x₁ ∧ b = x₁ then (1 : ℂ) else 0) =
      (if appendLastCopy (Fin.append x₀ x₁) = Fin.append y₀ (Fin.append a b) then 1 else 0)
    have hlast : Fin.append y₀ (Fin.append a b) (Fin.last (k + 1)) = b 0 := by
      have : Fin.last (k + 1) = Fin.natAdd k (Fin.last 1) := Fin.ext (by simp)
      rw [this, Fin.append_right]
      have : (Fin.last 1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := Fin.ext (by simp)
      rw [this, Fin.append_right]
    have hprev : Fin.append y₀ (Fin.append a b) (Fin.last k).castSucc = a 0 := by
      have : (Fin.last k).castSucc = Fin.natAdd k (0 : Fin 2) := Fin.ext (by simp)
      rw [this, Fin.append_right]
      have : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := Fin.ext (by simp)
      rw [this, Fin.append_left]
    have hinit : Fin.init (n := k + 1) (Fin.append y₀ (Fin.append a b) : Fin (k + 2) → Q.C) = Fin.append y₀ a := by
      funext j
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j
      · have e1 : (Fin.castAdd 1 t).castSucc = Fin.castAdd 2 t := Fin.ext (by simp)
        simp only [Fin.init, e1, Fin.append_left]
      · have e1 : (Fin.natAdd k t).castSucc = Fin.natAdd k (Fin.castAdd 1 t) := Fin.ext (by simp)
        simp only [Fin.init, e1, Fin.append_right, Fin.append_left]
    have hinj : Fin.append y₀ a = Fin.append x₀ x₁ ↔ y₀ = x₀ ∧ a = x₁ := by
      constructor
      · intro h
        refine ⟨funext fun t => ?_, funext fun t => ?_⟩
        · have := congrFun h (Fin.castAdd 1 t)
          simpa only [Fin.append_left] using this
        · have := congrFun h (Fin.natAdd k t)
          simpa only [Fin.append_right] using this
      · rintro ⟨rfl, rfl⟩; rfl
    have hb : b 0 = a 0 ↔ b = a := by
      constructor
      · intro h; funext j; fin_cases j; exact h
      · rintro rfl; rfl
    have key : appendLastCopy (Fin.append x₀ x₁) = Fin.append y₀ (Fin.append a b) ↔
        (y₀ = x₀ ∧ a = x₁ ∧ b = x₁) := by
      rw [appendLastCopy_eq_iff, hlast, hprev, hinit, hinj, hb]
      constructor
      · rintro ⟨hba, hy, hax⟩; exact ⟨hy, hax, hba.trans hax⟩
      · rintro ⟨hy, hax, hbx⟩; exact ⟨hbx.trans hax.symm, hy, hax⟩
    rw [Matrix.one_apply]
    by_cases h : y₀ = x₀ ∧ a = x₁ ∧ b = x₁
    · have h' := key.mpr h
      simp [h.1, h.2.1, h.2.2, h']
    · have h' : ¬ appendLastCopy (Fin.append x₀ x₁) = Fin.append y₀ (Fin.append a b) := fun e => h (key.mp e)
      simp only [h', ite_false]
      by_cases h₀ : y₀ = x₀
      · have h₁ : ¬ (a = x₁ ∧ b = x₁) := fun hh => h ⟨h₀, hh⟩
        simp [h₀, h₁]
      · simp [h₀]
  have h := Q.read_mem (CodeDiagram.tensor (CodeDiagram.identity k) (CodeDiagram.adjoint CodeDiagram.mul))
  rw [e] at h
  exact h

/-- The mirror data of the palette, read in the complex numbers. -/
def mirrorData : MirrorData R where
  mirror := Q.mirror
  edge i j := by rw [Q.edge]; exact Q.compatible _
  left m i := by rw [Q.left]; exact Q.compatible _
  right m j := by rw [Q.right]; exact Q.compatible _

/-- The regular product of the code in the tuple coordinates. -/
abbrev prod : Matrix (CodeWordIndex Q.C (Q.slots + 2)) (CodeWordIndex Q.C (Q.slots + 2) × CodeWordIndex Q.C (Q.slots + 2)) ℂ :=
  physicalRegularProduct (n := Q.slots) Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural

/-- The slot copy `U_i`: COPY of the slot `i` into a new wire, on the regular range. -/
abbrev slotCopy (i : Fin (Q.slots + 2)) :
    Matrix (CodeWordIndex Q.C (Q.slots + 3)) (CodeWordIndex Q.C (Q.slots + 2)) ℂ :=
  physicalRegularSlotCopy (n := Q.slots) Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural i

/-- **The slot copies are native.** -/
theorem slotCopy_mem (i : Fin (Q.slots + 2)) :
    Q.slotCopy i ∈ (Q.codeObj (Q.slots + 2)).Hom (Q.codeObj (Q.slots + 3)) := by
  unfold slotCopy physicalRegularSlotCopy physicalRegularLastSlotCopy
  refine comp_mem (adjoint_mem Q.mirrorData (Q.perm_mem _)) (comp_mem (comp_mem Q.regularProjection_mem
    (Q.copyLast_mem (Q.slots + 1))) (Q.perm_mem _))

end PlacedCode

namespace PlacedCode

variable (Q : PlacedCode R)

/-- **The merge of a code wire into the slot `i` of the frame**: `m (1 ⊗ γ_i)`, the right multiplication by the
image of the wire at the slot `i`. -/
abbrev mergeMat (i : Fin (Q.slots + 2)) :
    Matrix (CodeWordIndex Q.C (Q.slots + 2)) (CodeWordIndex Q.C (Q.slots + 2) × CodeWordIndex Q.C 1) ℂ :=
  Q.prod * ((1 : Matrix (CodeWordIndex Q.C (Q.slots + 2)) (CodeWordIndex Q.C (Q.slots + 2)) ℂ) ⊗ₖ
    physicalRegularSlotMap (n := Q.slots) Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural i)

/-- The merge is the adjoint of the slot copy on the concatenated word. -/
theorem mergeMat_eq (i : Fin (Q.slots + 2)) : Q.mergeMat i = (Q.slotCopy i)ᴴ * Q.splitMat (Q.slots + 2) 1 := by
  unfold slotCopy
  rw [← physicalRegularSlotMultiplication_eq_copy Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural Q.flip i]
  ext a ⟨k, w⟩
  rw [Matrix.mul_apply]
  simp only [splitMat, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change _ = (Q.mergeMat i) a ((Fin.appendEquiv (Q.slots + 2) 1).symm (Fin.appendEquiv (Q.slots + 2) 1 (k, w)))
  rw [Equiv.symm_apply_apply]

/-- **The merge of a code wire into a slot is native.** -/
theorem merge_mem (i : Fin (Q.slots + 2)) :
    Q.mergeMat i ∈ ((Q.codeObj (Q.slots + 2)).tensor (Q.codeObj 1)).Hom (Q.codeObj (Q.slots + 2)) := by
  rw [Q.mergeMat_eq i]
  exact comp_mem (Q.split_mem (Q.slots + 2) 1) (adjoint_mem Q.mirrorData (Q.slotCopy_mem i))

end PlacedCode

end SymPlGH.Even.Support
