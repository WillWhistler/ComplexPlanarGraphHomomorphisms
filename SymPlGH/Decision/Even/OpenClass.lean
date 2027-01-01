module

public import SymPlGH.Decision.Even.PlaneMaps

/-!
# The open class: a disk with one generic state on its outer boundary

Theorem 42.1 (in every region the old content supplies an allowed state `b` on the
inputs at that boundary by planar composition). A region of a drawing is closed by one extra node
on its boundary ribbons carrying a generic state `Ψ` on the virtual word `X`. Node states are then
functions of the ribbon assignment with values in the ring `(List ℕ → K) → K` of functions of `Ψ`,
and the class `OpenClass` of such states on a word of ports is:

* degree zero: a plane map of the word of the ports, independent of `Ψ`;
* degree one: `Σ_x Ψ(x) Σ_z u(x z w z̄)`, with `u` a plane map on `X Z W Z^∨` (the virtual word,
  the strands `Z` crossing a fixed arc between the virtual node and the ports, the ports, the
  crossing strands again);
* homogeneous of degree at least two in `Ψ`.

`openPlanarClass`: these states form a planar class (rotation adds one crossing strand by a cup;
juxtaposition inserts a plane map; the cap of two adjacent ends of a ribbon is the cap of the plane
maps). `OpenClass.closed`: on the empty word, a state linear in `Ψ` is `Σ_x Ψ(x) U(x)` with `U` a
plane map on `X` (the crossing strands are closed by one cap). `OpenClass.apex`: the closing node
`Ψ` read on its ports is in the class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {dim : ℕ → ℕ} {K : Type} [CommRing K] (S : PlaneMaps dim K) (word : ℕ → Word) (X : Word)

/-- **The open class** of states on a word of ports, with values in the functions of a generic
state `Ψ` on the virtual word `X`. -/
def OpenClass (w : List (ℕ × Bool)) (F : (ℕ → List ℕ) → (List ℕ → K) → K) : Prop :=
  LocalState Prod.fst w F ∧
  ((∃ t, S.mem (portsWord word w) t ∧
      ∀ c, ValidOn dim word c w → ∀ Ψ, F c Ψ = t (portsColour c w)) ∨
   (∃ (Z : Word) (u : List ℕ → K), S.mem (X ++ Z ++ portsWord word w ++ WordNode.dualWord Z) u ∧
      ∀ c, ValidOn dim word c w → ∀ Ψ, F c Ψ =
        sumOver dim X fun x => Ψ x * sumOver dim Z fun z => u (x ++ z ++ portsColour c w ++ z.reverse)) ∨
   (∃ d, 2 ≤ d ∧ ∀ c, ValidOn dim word c w → ∀ (s : K) Ψ, F c (s • Ψ) = s ^ d * F c Ψ))

section Lists

variable {word}

/-- The word of an appended port list is the appended words. -/
@[simp] theorem portsWord_append' (w w' : List (ℕ × Bool)) :
    portsWord word (w ++ w') = portsWord word w ++ portsWord word w' := by
  simp [portsWord]

/-- The colours of a concatenation of ports are the concatenation of the colours. -/
@[simp] theorem portsColour_append' (c : ℕ → List ℕ) (w w' : List (ℕ × Bool)) :
    portsColour c (w ++ w') = portsColour c w ++ portsColour c w' := by
  simp [portsColour]

/-- The word of a port list with a head is the port word followed by the rest. -/
@[simp] theorem portsWord_cons' (p : ℕ × Bool) (w : List (ℕ × Bool)) :
    portsWord word (p :: w) = portWord word p ++ portsWord word w := by
  simp [portsWord]

/-- The colours of `p :: w` are the colours of `p` followed by those of `w`. -/
@[simp] theorem portsColour_cons' (c : ℕ → List ℕ) (p : ℕ × Bool) (w : List (ℕ × Bool)) :
    portsColour c (p :: w) = portColour c p ++ portsColour c w := by
  simp [portsColour]

/-- The word of no ports is empty. -/
@[simp] theorem portsWord_nil' : portsWord word [] = [] := rfl

/-- The empty port list has no colours. -/
@[simp] theorem portsColour_nil' (c : ℕ → List ℕ) : portsColour c [] = [] := rfl

/-- A colouring is valid on a concatenation exactly when it is valid on both parts. -/
theorem validOn_append {c : ℕ → List ℕ} {w w' : List (ℕ × Bool)} :
    ValidOn dim word c (w ++ w') ↔ ValidOn dim word c w ∧ ValidOn dim word c w' :=
  ⟨fun h => ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩,
    fun h p hp => (List.mem_append.mp hp).elim (h.1 p) (h.2 p)⟩

/-- Changing the colouring at an edge away from the ports keeps their colours. -/
theorem portsColour_update {c : ℕ → List ℕ} {w : List (ℕ × Bool)} {e : ℕ} (l : List ℕ)
    (away : e ∉ w.map Prod.fst) : portsColour (Function.update c e l) w = portsColour c w := by
  unfold portsColour
  refine List.flatMap_congr fun p hp => ?_
  have : p.1 ≠ e := fun h => away (h ▸ List.mem_map_of_mem hp)
  simp only [portColour, Function.update_of_ne this]

/-- The dual of a concatenation is the concatenation of the duals in reverse order. -/
theorem dualWord_append' (A B : Word) :
    WordNode.dualWord (A ++ B) = WordNode.dualWord B ++ WordNode.dualWord A := by
  simp [WordNode.dualWord]

/-- The word of the reversed port is the dual of the word of the port. -/
theorem portWord_paired (p : ℕ × Bool) :
    portWord word (p.1, !p.2) = WordNode.dualWord (portWord word p) := by
  obtain ⟨e, b⟩ := p
  cases b <;> simp [portWord, dualWord_twice]

/-- **Summing a ribbon whose two ends are adjacent** is summing the word of the first end with the
reversed list at the second. -/
theorem sumOver_paired {M : Type} [AddCommMonoid M] (c : ℕ → List ℕ) (p : ℕ × Bool) (g : List ℕ → M) :
    sumOver dim (word p.1) (fun l => g (portColour (Function.update c p.1 l) p ++
      portColour (Function.update c p.1 l) (p.1, !p.2))) =
      sumOver dim (portWord word p) (fun a => g (a ++ a.reverse)) := by
  obtain ⟨e, b⟩ := p
  cases b
  · simp [portColour, portWord]
  · simp only [portColour, portWord, Function.update_self, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false]
    rw [sumOver_dualWord]
    simp

end Lists

section Sums

/-- The sum of zero over all assignments is zero. -/
theorem sumOver_zero' (W : Word) : sumOver dim W (fun _ => (0 : K)) = 0 := by
  have := sumOver_mul_left dim W (0 : K) (fun _ => 0)
  simpa using this

/-- The sum of `Ψ x · 0` over all assignments is zero. -/
theorem sumOver_mul_zero (W : Word) (Ψ : List ℕ → K) : sumOver dim W (fun x => Ψ x * 0) = 0 := by
  simp only [mul_zero]; exact sumOver_zero' W

/-- Moving a sum inside a weighted double sum. -/
theorem sumOver_swap3 (A X Z : Word) (Ψ : List ℕ → K) (h : List ℕ → List ℕ → List ℕ → K) :
    sumOver dim A (fun a => sumOver dim X fun x => Ψ x * sumOver dim Z fun z => h a x z) =
      sumOver dim X fun x => Ψ x * sumOver dim Z fun z => sumOver dim A fun a => h a x z := by
  rw [sumOver_comm]
  congr 1; funext x
  rw [sumOver_mul_left, sumOver_comm]

/-- A scalar multiple of the weight moves out of the double sum. -/
theorem sumOver_smul_weight (X Z : Word) (s : K) (Ψ : List ℕ → K) (g : List ℕ → List ℕ → K) :
    (sumOver dim X fun x => (s • Ψ) x * sumOver dim Z fun z => g x z) =
      s * sumOver dim X fun x => Ψ x * sumOver dim Z fun z => g x z := by
  rw [← sumOver_mul_left]
  congr 1; funext x
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

end Sums

variable {S word X}

/-- The functional of every open class is local in the edges of its ports. -/
theorem OpenClass.local {w : List (ℕ × Bool)} {F : (ℕ → List ℕ) → (List ℕ → K) → K}
    (h : OpenClass S word X w F) : LocalState Prod.fst w F := h.1

/-- States of the class are homogeneous in `Ψ` of degree zero, one, or at least two. -/
theorem OpenClass.hom {w : List (ℕ × Bool)} {F : (ℕ → List ℕ) → (List ℕ → K) → K}
    (h : OpenClass S word X w F) : ∃ d, ∀ c, ValidOn dim word c w → ∀ (s : K) Ψ,
      F c (s • Ψ) = s ^ d * F c Ψ := by
  obtain ⟨_, ⟨t, _, ht⟩ | ⟨Z, u, _, hu⟩ | ⟨d, _, hd⟩⟩ := h
  · exact ⟨0, fun c hc s Ψ => by rw [ht c hc, ht c hc]; simp⟩
  · exact ⟨1, fun c hc s Ψ => by rw [hu c hc, hu c hc, sumOver_smul_weight, pow_one]⟩
  · exact ⟨d, hd⟩

end SymPlGH.Decision.Even
