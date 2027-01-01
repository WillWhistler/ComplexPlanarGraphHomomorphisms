module

public import SymPlGH.Problem.SquareGadget
public import SymPlGH.Problem.CableCrossedTest
public import SymPlGH.Hardness.Ordinary.OuterSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# Drawn atoms of width two from gadgets

A gadget with `arity * w` ports is a drawn signature of width `w` once its
value is the signature read on the strands (`Gadget.toCable`); a linked
gadget joins its ports and a gadget with tallies `-t` at its ports is balanced
(`toCable_conn`, `toCable_balanced`).

The left equality atom of width two (`eqGadget`) is the base/outer square
with class-average spokes and loops: on the ports `b₀ o₀ b₁ o₁` it reads
`cX⁴ cE⁴ · baseOuterSquare H X E b₀ o₀ b₁ o₁` (`eqGadget_value`), which by
`Outer.baseOuterSquare_eq` is a constant times `[b₀ ~X b₁][o₀ ~E o₁]`.
-/

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher SymPlGH.Cable SymPlGH.HolantNetwork SymPlGH.Statement
open scoped BigOperators ComplexConjugate

section Convert

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b w : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ (Fin w → C)}

/-- The pins of a drawn signature of width `w` at an assignment. -/
def strandPins (colour : Fin d ≃ (Fin w → C)) (side : Bool) {n : ℕ} (x : Fin n → Fin d) (q : Fin (n * w)) : C :=
  colour (x (strandEdge q)) (strand side (strandIndex q))

/-- **A gadget as a drawn signature of width `w`.** -/
def Gadget.toCable {n : ℕ} (g : Gadget b n) (side : Bool) (σ : Statement.Signature A d) (hn : σ.arity * w = n)
    (hval : ∀ x, ι (σ.table x) = g.value M (fun q => strandPins colour side x (Fin.cast hn.symm q))) :
    CableDrawing w ι M colour side σ := by
  subst hn
  exact ⟨g.V, g.E, g.graph, g.drawing, g.kind, fun x => by simpa [Gadget.value, strandPins] using hval x⟩

/-- The cable of a connected gadget is connected. -/
theorem toCable_conn {n : ℕ} (g : Gadget b n) (side : Bool) (σ : Statement.Signature A d) (hn : σ.arity * w = n)
    (hval : ∀ x, ι (σ.table x) = g.value M (fun q => strandPins colour side x (Fin.cast hn.symm q)))
    (h : DrawingConn g.graph) : DrawingConn (g.toCable side σ hn hval).graph := by
  subst hn
  exact h

/-- If a gadget is tallied with boundary charge `-t` on every port, its cable is balanced for `t`. -/
theorem toCable_balanced {n : ℕ} (g : Gadget b n) (side : Bool) (σ : Statement.Signature A d) (hn : σ.arity * w = n)
    (hval : ∀ x, ι (σ.table x) = g.value M (fun q => strandPins colour side x (Fin.cast hn.symm q)))
    (charge : Fin b → ℤ) (t : ℤ) (h : Tallied g charge (fun _ => -t)) :
    (g.toCable side σ hn hval).Balanced charge t := by
  subst hn
  refine ⟨h.1, fun p => ?_⟩
  show graphTally g.graph (fun e => charge (g.kind e)) (.inl p) + t = 0
  rw [h.2 p]; ring

end Convert

/-- A fourfold sum over `C` can be reordered. -/
theorem sum4_perm {C R : Type} [Fintype C] [AddCommMonoid R] (F : C → C → C → C → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ d, ∑ b, ∑ c, ∑ a, F a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, F a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, F a b c d := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

section Equality

variable {b : ℕ}

/-- **The left equality atom of width two**: the base/outer square on the
ports `b₀ o₀ b₁ o₁` with spokes `lx, le, lx, le` and a loop of the same label at
every port. The cycle edges carry `hp` (`c₀ → c₁`, `c₂ → c₃`), `hmT`
(`c₁ → c₂`) and `hmc` (`c₀ → c₃`). -/
def eqGadget (hp hmT hmc lx le : Fin b) : Gadget b 4 :=
  loop (loop (loop (loop (squareGadget hp hmT hp hmc ![lx, le, lx, le]) 0 lx) 1 le) 2 lx) 3 le

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- The value of the equality gadget is the four-fold colour sum of the cycle of `M hmc`, `M hp`,
    `M hmT`, `M hp` weights with the leg weights `M lx` and `M le`, times the diagonal leg factors
    `M lx (x 0) (x 0) * M le (x 1) (x 1) * M lx (x 2) (x 2) * M le (x 3) (x 3)`. -/
theorem eqGadget_value_raw (hp hmT hmc lx le : Fin b) (x : Fin 4 → C) :
    (eqGadget hp hmT hmc lx le).value M x =
      (∑ c₃ : C, (∑ c₂ : C, (∑ c₁ : C, (∑ c₀ : C,
        M hmc c₀ c₃ * M hp c₂ c₃ * M hmT c₁ c₂ * M hp c₀ c₁ * M lx (x 0) c₀) *
          M le (x 1) c₁) * M lx (x 2) c₂) * M le (x 3) c₃) *
        M lx (x 0) (x 0) * M le (x 1) (x 1) * M lx (x 2) (x 2) * M le (x 3) (x 3) := by
  simp only [eqGadget, loop_value, squareGadget_value]
  rfl

/-- The equality gadget is linked. -/
theorem eqGadget_linked (hp hmT hmc lx le : Fin b) : Linked (eqGadget hp hmT hmc lx le) :=
  loop_linked _ _ _ (loop_linked _ _ _ (loop_linked _ _ _ (loop_linked _ _ _ (squareGadget_linked _ _ _ _ _))))

/-- The equality gadget is tallied. -/
theorem eqGadget_tallied (charge : Fin b → ℤ) (hp hmT hmc lx le : Fin b)
    (hp0 : charge hp + charge hmc = 0) (hpm : charge hp + charge hmT = 0)
    (lx0 : charge lx = 0) (le0 : charge le = 0) :
    Tallied (eqGadget hp hmT hmc lx le) charge (fun _ => 0) := by
  have sq := squareGadget_tallied charge hp hmT hp hmc ![lx, le, lx, le]
    (by simp [lx0]; omega) (by simp [le0]; omega) (by simp [lx0]; omega) (by simp [le0]; omega)
  have l1 := loop_tallied charge _ 0 lx sq
  have l2 := loop_tallied charge _ 1 le l1
  have l3 := loop_tallied charge _ 2 lx l2
  have l4 := loop_tallied charge _ 3 le l3
  refine l4.congr charge ?_
  funext p
  fin_cases p <;> simp [lx0, le0]

/-- **The value of the left equality atom** read in `ℂ`: with `hp ↦ H`,
`hmT ↦ H̄ᵀ`, `hmc ↦ H̄`, and the spokes and loops `cX [~X]`, `cE [~E]`, it is
`cX⁴ cE⁴ · baseOuterSquare H X E b₀ o₀ b₁ o₁`. -/
theorem eqGadget_value (ce : K →+* ℂ) (H : Matrix C C ℂ) (X E : Setoid C) [DecidableRel X.r] [DecidableRel E.r]
    (cX cE : ℂ) (hp hmT hmc lx le : Fin b)
    (hhp : ∀ u v, ce (M hp u v) = H u v) (hhmT : ∀ u v, ce (M hmT u v) = conj (H v u))
    (hhmc : ∀ u v, ce (M hmc u v) = conj (H u v))
    (hlx : ∀ u v, ce (M lx u v) = if X.r u v then cX else 0)
    (hle : ∀ u v, ce (M le u v) = if E.r u v then cE else 0) (x : Fin 4 → C) :
    ce ((eqGadget hp hmT hmc lx le).value M x) =
      cX ^ 4 * cE ^ 4 * SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare H X E (x 0) (x 1) (x 2) (x 3) := by
  rw [eqGadget_value_raw]
  simp only [map_mul, map_sum, hhp, hhmT, hhmc, hlx, hle]
  unfold SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare
  simp only [Setoid.refl, ite_true, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_perm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp_all
  all_goals ring

end Equality

end SymPlGH.Drawn
