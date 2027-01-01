module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue
public import SymPlGH.Problem.Cyclic.CyclicSquareWire
public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions

/-!
# Joining paid COPY tensors at a single measured seam
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open scoped BigOperators Classical

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {word : Fin (n+1) → Bool} (G : ResidueBoundaryGadget R word)
  (uniform : ∀ i, word i = side) (rate : P.field.K)

private theorem typed_copy_at_joint
    (tile : ∀ p : Fin (n+1) → Fin q, G.tensor (cyclicShoreColour side ∘ p) =
      if ∀ i j, p i = p j then rate else 0)
    (x : Fin n → Fin q) (shared : Fin q) :
    G.tensor (Fin.append (cyclicShoreColour side ∘ x) (fun _ => cyclicShoreColour side shared)) =
      if ∀ i, x i = shared then rate else 0 := by
  let p : Fin (n+1) → Fin q := Fin.append x (fun _ => shared)
  have read : cyclicShoreColour side ∘ p =
      Fin.append (cyclicShoreColour side ∘ x) (fun _ => cyclicShoreColour side shared) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [p,Function.comp_apply,Fin.append_left]
    · intro j
      simp only [p,Function.comp_apply,Fin.append_right]
  rw [← read,tile]
  have same : (∀ i j, p i = p j) ↔ ∀ i, x i = shared := by
    constructor
    · intro equal i
      simpa only [p,Fin.append_left,Fin.append_right] using equal (Fin.castAdd 1 i) (Fin.natAdd n 0)
    · intro all i j
      have each (k : Fin (n+1)) : p k = shared := by
        refine Fin.addCases ?_ ?_ k
        · intro a
          rw [show p (Fin.castAdd 1 a) = x a from Fin.append_left _ _ a,all]
        · intro a
          exact Fin.append_right _ _ a
      exact (each i).trans (each j).symm
  exact if_congr same rfl rfl

include uniform in
private theorem off_shore_copy_at_joint (x : Fin n → Fin q) (shared : Fin q ⊕ Fin q)
    (wrong : shoreSide shared ≠ side) :
    G.tensor (Fin.append (cyclicShoreColour side ∘ x) (fun _ => shared)) = 0 := by
  have unsupported : ¬ ∀ i, shoreSide (Fin.append (cyclicShoreColour side ∘ x) (fun _ => shared) i) = word i := by
    intro all
    have atJoint := all (Fin.natAdd n (0 : Fin 1))
    rw [Fin.append_right,uniform] at atJoint
    exact wrong atJoint
  simp only [ResidueBoundaryGadget.tensor,ite_eq_right unsupported]

variable {a c : ℕ} {u : Fin ((a+1)+1) → Bool} {v : Fin (c+1) → Bool}
  (left : ResidueBoundaryGadget R u) (right : ResidueBoundaryGadget R v)

/-- Joining two paid diagonal regions at one legal connector
multiplies their exact units. The first exterior port is retained
and selects the only shared colour that can contribute. -/
theorem joinMarkedSeam_paidCopy
    (leftSide : ∀ i, u i = side) (rightSide : ∀ i, v i = side)
    (legal : left.MarkedSeamLaw right) (leftRate rightRate : P.field.K)
    (leftTile : ∀ p, left.tensor (cyclicShoreColour side ∘ p) =
      if ∀ i j, p i = p j then leftRate else 0)
    (rightTile : ∀ p, right.tensor (cyclicShoreColour side ∘ p) =
      if ∀ i j, p i = p j then rightRate else 0)
    (pins : Fin (a+1+c) → Fin q) :
    (left.joinMarkedSeam right (fun j => (leftSide _).trans (rightSide (Fin.natAdd c j)).symm) legal).tensor
        (cyclicShoreColour side ∘ pins) =
      if ∀ i, pins i = pins 0 then leftRate * rightRate else 0 := by
  rw [joinMarkedSeam_tensor]
  let xs : Fin (a+1) → Fin q := pins ∘ Fin.castAdd c
  let ys (j : Fin c) := pins (Fin.natAdd (a+1) j.rev)
  let anchor := pins 0
  let value (colour : Fin q ⊕ Fin q) :=
    left.tensor (Fin.append (cyclicShoreColour side ∘ xs) (fun _ => colour)) *
      right.tensor (Fin.append (cyclicShoreColour side ∘ ys) (fun _ => colour))
  let shared : (Fin 1 → Fin q ⊕ Fin q) ≃ Fin q ⊕ Fin q :=
    ⟨fun row => row 0,fun p _ => p,fun row => funext fun i => congrArg row (Subsingleton.elim (0 : Fin 1) i),
      fun _ => rfl⟩
  have ext : (∀ i, pins i = anchor) ↔ (∀ i, xs i = anchor) ∧ (∀ j, ys j = anchor) := by
    constructor
    · exact fun all => ⟨fun i => all (Fin.castAdd c i),fun j => all (Fin.natAdd (a+1) j.rev)⟩
    · rintro ⟨atLeft,atRight⟩ i
      refine Fin.addCases atLeft ?_ i
      intro j
      simpa only [ys,Fin.rev_rev] using atRight j.rev
  have transfer :
      boundarySeamContraction left.tensor right.tensor (cyclicShoreColour side ∘ pins) =
        ∑ colour : Fin q ⊕ Fin q, value colour := by
    unfold boundarySeamContraction
    refine Fintype.sum_equiv shared _ _ ?_
    intro row
    have constant : (fun _ : Fin 1 => row 0) = row := funext fun j => congrArg row (Subsingleton.elim 0 j)
    change left.tensor (Fin.append (cyclicShoreColour side ∘ xs) row) *
        right.tensor (Fin.append (cyclicShoreColour side ∘ ys) row) = value (row 0)
    unfold value
    rw [constant]
  rw [transfer]
  have select : (∑ colour : Fin q ⊕ Fin q, value colour) = value (cyclicShoreColour side anchor) := by
    apply Fintype.sum_eq_single
    intro colour differing
    by_cases on : shoreSide colour = side
    · have written : cyclicShoreColour side (colour.elim id id) = colour := by
        subst side
        cases colour <;> rfl
      let k := colour.elim id id
      have misplaced (all : ∀ i, xs i = k) : False := by
        apply differing
        rw [← show cyclicShoreColour side k = colour from written,← all 0]
        rfl
      change left.tensor (Fin.append (cyclicShoreColour side ∘ xs) (fun _ => colour)) * _ = _
      rw [← written,typed_copy_at_joint left leftRate leftTile xs k,ite_eq_right misplaced,zero_mul]
    · dsimp only [value]
      rw [off_shore_copy_at_joint left leftSide xs colour on,zero_mul]
  rw [select]
  dsimp only [value]
  rw [typed_copy_at_joint left leftRate leftTile,typed_copy_at_joint right rightRate rightTile]
  by_cases all : ∀ i, pins i = anchor
  · rw [ite_eq_left all,ite_eq_left ((ext.mp all).1),ite_eq_left ((ext.mp all).2)]
  · rw [ite_eq_right all]
    by_cases first : ∀ i, xs i = anchor
    · have second (given : ∀ i, ys i = anchor) : False := all (ext.mpr ⟨first,given⟩)
      rw [ite_eq_right second,mul_zero]
    · rw [ite_eq_right first,zero_mul]

/-- Pack the adjacent neutral COPY tiles using their actual marked
seam. The retained ports stay neutral and the unit is their product. -/
theorem exists_neutralMarkedJoin_paidCopy
    (leftSide : ∀ i, u i = side) (rightSide : ∀ i, v i = side)
    (first : left.HasNeutralPorts) (second : right.HasNeutralPorts)
    (leftRate rightRate : P.field.K)
    (leftTile : ∀ p, left.tensor (cyclicShoreColour side ∘ p) =
      if ∀ i j, p i = p j then leftRate else 0)
    (rightTile : ∀ p, right.tensor (cyclicShoreColour side ∘ p) =
      if ∀ i j, p i = p j then rightRate else 0) :
    ∃ joined : ResidueBoundaryGadget R (boundarySeamWord u v),
      joined.HasNeutralPorts ∧
        ∀ pins : Fin (a+1+c) → Fin q, joined.tensor (cyclicShoreColour side ∘ pins) =
          if ∀ i, pins i = pins 0 then leftRate * rightRate else 0 := by
  let paired (j : Fin 1) := (leftSide (Fin.natAdd (a+1) j)).trans (rightSide (Fin.natAdd c j)).symm
  have legal : left.MarkedSeamLaw right := left.markedSeamLaw_of_portCurrents right (fun j =>
    R.currentNeutral_add _ (first (Fin.natAdd (a+1) j)) ((paired j).symm ▸ second (Fin.natAdd c j)))
  obtain ⟨joined,neutral,value⟩ := left.exists_neutralMarkedSeam right paired first second
  refine ⟨joined,neutral,fun pins => ?_⟩
  rw [value,← left.joinMarkedSeam_tensor right paired legal]
  exact left.joinMarkedSeam_paidCopy right leftSide rightSide legal leftRate rightRate leftTile rightTile pins

end SymPlGH.TwoSorted.ResidueBoundaryGadget
