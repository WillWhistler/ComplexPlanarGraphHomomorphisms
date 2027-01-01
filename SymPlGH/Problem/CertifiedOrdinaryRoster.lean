module

public import SymPlGH.Problem.Native.NativeOrdinaryRosterFiniteType

/-!
# Certified assemblies from a finite ordinary coupon roster

The primitive and COPY placements have their literal typed
boundaries. A join or cap keeps its normalized local Gram data.
The same assembly produces the arithmetic norm certificate and
the actual chart read of the surviving ordered word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.OrderedRosterAssembly
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {S C K : Type} {Code : S → Type}
  (shore : S → Bool) (coordinates : ∀ s, Code s ↪ C)
  (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
  [Fintype C] [Field K] (embed : K →+* ℂ) (conjugate : K →+* K)
  (roster : Finset (OrderedCoupon C K)) (copies : Finset (Finset C))
  (one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K))
  (two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K))

/-- A typed ordinary decomposition with its primitive native
placements and its exact local contraction certificates. -/
inductive CertifiedOrdinaryRosterAssembly : ∀ n : ℕ, (Fin n → S) → ((Fin n → C) → K) → Prop
  | coupon {n : ℕ} {word : Fin n → S} {f : (Fin n → C) → K}
      (listed : (⟨n,f⟩ : OrderedCoupon C K) ∈ roster)
      (placed : Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed word f)) :
      CertifiedOrdinaryRosterAssembly n word f
  | copy {support : Finset C} (listed : support ∈ copies) (n : ℕ) {word : Fin (n+1) → S}
      (placed : Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed word (positiveCopyTensor support n))) :
      CertifiedOrdinaryRosterAssembly (n+1) word (positiveCopyTensor support n)
  | reindex {n m : ℕ} {word : Fin n → S} {f : (Fin n → C) → K} (order : Fin n ≃ Fin m)
      (ordered : ∀ G : NativeOrdinaryWordPlacement D shore coordinates chart embed word f,
        G.gadget.input.graph.HasOrderedBoundary (order.symm.toEmbedding.trans G.gadget.ports))
      (source : CertifiedOrdinaryRosterAssembly n word f) :
      CertifiedOrdinaryRosterAssembly m (word ∘ order.symm) (fun pins => f (pins ∘ order))
  | juxtapose {a b : ℕ} {u : Fin a → S} {v : Fin b → S}
      {f : (Fin a → C) → K} {g : (Fin b → C) → K}
      (left : CertifiedOrdinaryRosterAssembly a u f) (right : CertifiedOrdinaryRosterAssembly b v g) :
      CertifiedOrdinaryRosterAssembly (a+b) (Fin.append u v) (juxtaposeBoundaryTensors f g)
  | join {a b : ℕ} {u : Fin a → S} {v : Fin b → S} (site : S)
      {f : (Fin (a+1) → C) → K} {g : (Fin (b+1) → C) → K}
      (leftGram : normalizedOrdinaryReducedGram conjugate (finalBoundaryArray f) ∈ one)
      (rightGram : normalizedOrdinaryReducedGram conjugate (finalBoundaryArray g) ∈ one)
      (left : CertifiedOrdinaryRosterAssembly (a+1) (Fin.append u (fun _ : Fin 1 => site)) f)
      (right : CertifiedOrdinaryRosterAssembly (b+1) (Fin.append v (fun _ : Fin 1 => site)) g) :
      CertifiedOrdinaryRosterAssembly (a+b) (Fin.append u (v ∘ Fin.rev)) (joinFinalTensor f g)
  | cap {b : ℕ} {word : Fin b → S} (site : S) {f : (Fin (2+b) → C) → K}
      (gram : normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f) ∈ two)
      (source : CertifiedOrdinaryRosterAssembly (2+b) (Fin.append (fun _ : Fin 2 => site) word) f) :
      CertifiedOrdinaryRosterAssembly b word (capInitialTensor f)

namespace CertifiedOrdinaryRosterAssembly

variable {D shore coordinates chart embed conjugate roster copies one two}

/-- Keep both the exact finite-roster expression and its native
product-chart realization through the certified contractions. -/
theorem realizes {n : ℕ} {word : Fin n → S} {f : (Fin n → C) → K}
    (source : CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies one two n word f)
    (real : ∀ s p i, star (chart s p i) = chart s p i) (unit : ∀ s, (chart s)ᴴ * chart s = 1) :
    OrderedRosterAssembly conjugate roster copies one two n f ∧
      Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed word f) := by
  induction source with
  | coupon listed placed => exact ⟨.coupon listed,placed⟩
  | copy listed n placed => exact ⟨.copy listed n,placed⟩
  | reindex order ordered _ ih =>
    obtain ⟨arithmetic,⟨G⟩⟩ := ih
    exact ⟨.reindex (order.symm.arrowCongr (Equiv.refl C)) arithmetic,⟨G.reindex order (ordered G)⟩⟩
  | juxtapose _ _ first second =>
    obtain ⟨left,⟨G⟩⟩ := first
    obtain ⟨right,⟨H⟩⟩ := second
    exact ⟨.juxtapose left right,⟨G.juxtapose H⟩⟩
  | join site leftGram rightGram _ _ first second =>
    obtain ⟨left,⟨G⟩⟩ := first
    obtain ⟨right,⟨H⟩⟩ := second
    exact ⟨.join leftGram rightGram left right,G.joinFinal site H (real site) (unit site)⟩
  | cap site gram _ ih =>
    obtain ⟨arithmetic,⟨G⟩⟩ := ih
    exact ⟨.cap gram arithmetic,G.capInitial site (real site) (unit site)⟩

end CertifiedOrdinaryRosterAssembly

namespace FramedProductData

variable [∀ s, Fintype (Code s)] [Finite S] [NumberField K]

local notation "siteWord[" k "]" => (fun _ : Fin 1 => k)
local notation "doubleWord[" k "]" => MarkedRectangularOperator.neutralChannelWord k

end FramedProductData
end SymPlGH.TwoSorted
