module

public import SymPlGH.Problem.Ordinary.OrdinaryRosterContourCap
public import SymPlGH.Core.OrdinarySupportedGramRead

/-!
# One-wire joins of typed ordinary coupon discs

Cut each disc at the chosen wire. The right disc is reflected in
the drawing plane before joining. Both surviving intervals retain
their original orders and exact coefficient reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}
  {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

local notation "Assembly" => CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies one two

/-- Reverse the exterior order by reflecting the same drawing
without changing any coefficient or mark at its physical port. -/
theorem reflect {n : ℕ} {word : Fin n → S} {f : (Fin n → C) → K}
    (source : Assembly n word f) : Assembly n (word ∘ Fin.rev) (fun pins => f (pins ∘ Fin.rev)) := by
  change Assembly n (word ∘ (Fin.revPerm : Fin n ≃ Fin n)) (fun pins => f (pins ∘ Fin.revPerm))
  simpa only [Fin.revPerm_symm] using
    (CertifiedOrdinaryRosterAssembly.reindex Fin.revPerm (fun G => G.gadget.ordered.reverse_order) source)

omit [Fintype C] [Field K] in
/-- Composing a reversed concatenation with the flip of `m + n` gives the concatenation in the
    original order. -/
theorem append_afterFlip {X : Type} {m n : ℕ} (x : Fin m → X) (y : Fin n → X) :
    Fin.append y x ∘ (finAddFlip : Fin (m+n) ≃ Fin (n+m)) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]

omit [Fintype C] [Field K] in
private theorem append_afterRev {X : Type} {n : ℕ} (x : Fin n → X) (site : Fin 1 → X) :
    ((Fin.append (x ∘ Fin.rev) site) ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm 1 n) =
      Fin.append site x := by
  rw [Fin.append_comp_rev,Function.comp_assoc]
  have twice : (x ∘ Fin.rev) ∘ Fin.rev = x := funext fun i => by
    simp only [Function.comp_apply,Fin.rev_rev]
  have once : site ∘ Fin.rev = site := funext fun i => congrArg site (Subsingleton.elim _ _)
  rw [twice,once]
  rfl

/-- The left head is moved to the final position by changing the cut. -/
def leftHeadTensor (f : (Fin (1+a) → C) → K) (pins : Fin (a+1) → C) : K :=
  f (pins ∘ (finAddFlip : Fin (1+a) ≃ Fin (a+1)))

/-- Reflection moves the right head to the final position. -/
def rightHeadTensor (g : (Fin (1+b) → C) → K) (pins : Fin (b+1) → C) : K :=
  g ((pins ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm 1 b))

/-- Join the two first slots on one typed wire. The exact result
sums the common colour and preserves both residual intervals. -/
theorem joinHeads {u : Fin a → S} {v : Fin b → S}
    {f : (Fin (1+a) → C) → K} {g : (Fin (1+b) → C) → K} (site : S)
    (first : Assembly (1+a) (Fin.append (fun _ : Fin 1 => site) u) f)
    (second : Assembly (1+b) (Fin.append (fun _ : Fin 1 => site) v) g)
    (leftGram : normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f) ∈ one)
    (rightGram : normalizedOrdinaryReducedGram conjugate (initialBoundaryArray g) ∈ one) :
    Assembly (a+b) (Fin.append u v)
      (fun pins => ∑ colour : C, f (Fin.append (fun _ : Fin 1 => colour) (pins ∘ Fin.castAdd b)) *
        g (Fin.append (fun _ : Fin 1 => colour) (pins ∘ Fin.natAdd a))) := by
  have left : Assembly (a+1) (Fin.append u (fun _ : Fin 1 => site)) (leftHeadTensor f) := first.rotateBlocks
  have moved := (second.castPortCount (Nat.add_comm 1 b)).reflect
  have word : (Fin.append (fun _ : Fin 1 => site) v ∘ Fin.cast (Nat.add_comm 1 b).symm) ∘ Fin.rev =
      Fin.append (v ∘ Fin.rev) (fun _ : Fin 1 => site) := by
    funext i
    have h := congrFun (append_afterRev v (fun _ => site)) (Fin.cast (Nat.add_comm 1 b).symm i.rev)
    simpa only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self,Fin.rev_rev] using h.symm
  rw [word] at moved
  have right : Assembly (b+1) (Fin.append (v ∘ Fin.rev) (fun _ : Fin 1 => site)) (rightHeadTensor g) := moved
  have leftRead : finalBoundaryArray (leftHeadTensor f) = initialBoundaryArray f := by
    ext x z
    exact congrArg f (append_afterFlip z x)
  let reverse_order : (Fin b → C) ≃ (Fin b → C) := Fin.revPerm.arrowCongr (Equiv.refl _)
  have rightRead : finalBoundaryArray (rightHeadTensor g) =
      (initialBoundaryArray g).submatrix reverse_order id := by
    ext y z
    have reverseWord : (reverse_order y) ∘ Fin.rev = y := funext fun i => by
      change y i.rev.rev = y i
      rw [Fin.rev_rev]
    have head := congrArg g (append_afterRev (reverse_order y) z)
    rw [reverseWord] at head
    exact head
  have joined := CertifiedOrdinaryRosterAssembly.join site
    (by rw [leftRead]; exact leftGram)
    (by rw [rightRead,normalizedOrdinaryReducedGram_reindex_rows]; exact rightGram) left right
  have same : (v ∘ Fin.rev) ∘ Fin.rev = v := funext fun i => by simp only [Function.comp_apply,Fin.rev_rev]
  rw [same] at joined
  convert joined using 1
  funext pins
  unfold joinFinalTensor leftHeadTensor rightHeadTensor
  have reversed : (fun i : Fin b => pins (Fin.natAdd a i.rev)) = (pins ∘ Fin.natAdd a) ∘ Fin.rev := rfl
  simp only [reversed,append_afterFlip,append_afterRev]
  rfl

end SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly
