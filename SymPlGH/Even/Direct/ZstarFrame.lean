module

public import SymPlGH.Even.Direct.RecordDomain
public import SymPlGH.Even.Direct.GroupedConstraintFrame
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm

/-!
# The witness frame of `Z_*`

Lemma 14.34: the domain `Z_*` is a conjunction
of polynomially many conditions `g(i) = i` on slot images of group words, and has a witness
function for every `φ_κ` in use (Sections 12 and 14).

The conditions are written as a constraint satisfaction instance of bounded arity with one
auxiliary block of variables for every node of the word program, holding the slot images of
its value. Every table is preserved by the operation: the leaf tables are the permitted sets
`S_f` (Section 14); a node table relates the values of its children to its own value, ranging
over the **value sets** of the children (`valueSets`), the sets of all values the node can
take when its leaves range independently over their permitted sets; on these sets the slot
images commute with the operation (`SlotOperation.Good`), which is what Section 14 proves for
group words. `Z_*` is the projection of the solutions onto the record variables
(`zstar_iff`), so the Mal'tsev constraint fold `malTsevConstraintFoldProgram`, run once per arity, prints its
witness frame after truncation of the rows (`zstarFrame`).

* `combine`, `preserves_of_combine`: preservation of a table of rows.
* `SlotFrame.blockSize`, `SlotFrame.block`: a slot list as `Q = ∑_c q_c` labels.
* `SlotOperation.Good`: value sets closed under the operation with commuting slot images.
* `RecordLayout.valueSets`, `RecordLayout.WellFormed`.
* `RecordLayout.groups`: the instance; `RecordLayout.zstarFrame`: **(Lemma 14.36)**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d : ℕ}

/-! ## Combining rows -/

/-- The coordinatewise combination of three rows. -/
def combine (operation : Fin d → Fin d → Fin d → Fin d) : List (Fin d) → List (Fin d) → List (Fin d) → List (Fin d)
  | a :: as, b :: bs, c :: cs => operation a b c :: combine operation as bs cs
  | _, _, _ => []

/-! ## Blocks -/

namespace SlotFrame

variable (σ : SlotFrame d)

/-- `Q = ∑_c q_c`, the number of slot images of one list. -/
abbrev blockSize : ℕ := ∑ c, σ.size c

/-- The slot `(c, i)` of a block coordinate. -/
def blockSlot (t : Fin σ.blockSize) : (c : Fin σ.codes) × Fin (σ.size c) := finSigmaFinEquiv.symm t

/-- The label of the slot `(c, i)` of a list. -/
def blockEntry (g : σ.SlotList) (p : (c : Fin σ.codes) × Fin (σ.size c)) : Fin d := σ.embed p.1 (g p.1 p.2)

/-- A slot list as `Q` labels, the slot images in block order. -/
def block (g : σ.SlotList) : List (Fin d) := List.ofFn fun t => σ.blockEntry g (σ.blockSlot t)

end SlotFrame

namespace SlotOperation

variable {σ : SlotFrame d} {operation : Fin d → Fin d → Fin d → Fin d} (hop : SlotOperation σ operation)

/-- A set of lists closed under the operation with commuting slot images (Section 14). -/
def Good (V : Finset σ.SlotList) : Prop :=
  ∀ a₁ ∈ V, ∀ a₂ ∈ V, ∀ a₃ ∈ V, ∃ a ∈ V, hop.Commutes a₁ a₂ a₃ a

/-- The trivial subgroup is good. -/
theorem good_one : hop.Good {1} := by
  intro a₁ h₁ a₂ h₂ a₃ h₃
  rw [Finset.mem_singleton] at h₁ h₂ h₃
  subst h₁ h₂ h₃
  exact ⟨1,Finset.mem_singleton_self 1,hop.commuting.one_mem⟩

/-- The products of two good sets form a good set. -/
theorem good_mul {V W : Finset σ.SlotList} (hV : hop.Good V) (hW : hop.Good W) :
    hop.Good (Finset.image₂ (· * ·) V W) := by
  intro a₁ h₁ a₂ h₂ a₃ h₃
  obtain ⟨v₁,m₁,w₁,n₁,rfl⟩ := Finset.mem_image₂.mp h₁
  obtain ⟨v₂,m₂,w₂,n₂,rfl⟩ := Finset.mem_image₂.mp h₂
  obtain ⟨v₃,m₃,w₃,n₃,rfl⟩ := Finset.mem_image₂.mp h₃
  obtain ⟨v,mv,cv⟩ := hV v₁ m₁ v₂ m₂ v₃ m₃
  obtain ⟨w,mw,cw⟩ := hW w₁ n₁ w₂ n₂ w₃ n₃
  have prod := hop.commuting.mul_mem (show (v₁,v₂,v₃,v) ∈ hop.commuting from cv)
    (show (w₁,w₂,w₃,w) ∈ hop.commuting from cw)
  exact ⟨v * w,Finset.mem_image₂_of_mem mv mw,prod⟩

/-- The inverses of a good set form a good set. -/
theorem good_inv {V : Finset σ.SlotList} (hV : hop.Good V) : hop.Good (V.image (·⁻¹)) := by
  intro a₁ h₁ a₂ h₂ a₃ h₃
  obtain ⟨v₁,m₁,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨v₂,m₂,rfl⟩ := Finset.mem_image.mp h₂
  obtain ⟨v₃,m₃,rfl⟩ := Finset.mem_image.mp h₃
  obtain ⟨v,mv,cv⟩ := hV v₁ m₁ v₂ m₂ v₃ m₃
  have inv := hop.commuting.inv_mem (show (v₁,v₂,v₃,v) ∈ hop.commuting from cv)
  exact ⟨v⁻¹,Finset.mem_image_of_mem _ mv,inv⟩

end SlotOperation

end SymPlGH.Record.Direct
