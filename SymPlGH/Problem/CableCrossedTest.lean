module

public import SymPlGH.Problem.CableBaseBalance
public import SymPlGH.Hardness.Ordinary.PaletteMatching
public import SymPlGH.Hardness.Ordinary.RoutingSignatures
public import SymPlGH.Hardness.Ordinary.CrossedTest

/-!
# The crossed test from drawn atoms of width two

A palette `P` on the classes of a code has access to a host when the lifted
palette on pairs (base colour, outer colour), tied to the blocks of the base
strand, is drawn with cables of width two over binary labels with access to
the host (`atomPaletteAccess_of_cableLift`): the rooted compiler with the
block on the base strand (`rootedBaseCableCompileOn_undirected`) gives the
rooted compilation, the restriction to a block (`atomPaletteAccess_restrict`)
and the matching of the lifted palette with the pullback
(`Quotient.atomPaletteAccess_of_lifted`) give the access of `P`. With a
crossing, a seed of `N` and an equality in `P`, the crossed test
(`crossedTest_rankOne`) gives the rank-one equation of `N`
(`rankOne_of_cableLift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode SymPlGH.Statement SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Quotient
open SymPlGH.Bridge SymPlGH.Problem.GraphMatrix
open scoped Classical

section Primed

variable {h m D d' : ℕ} (host : SymPlGH.GHStatement.Presentation h) (L : Presentation D) (P : Presentation m)
variable {C B : Type} [Fintype C] (colour : Fin D ≃ (Fin 2 → C)) (blockOf : C → B) (β₀ : B)
variable (e : Fin d' ≃ {x : Fin D // blockOf (colour x 0) = β₀}) (κ'' : Fin d' → Fin m) (w : ℕ)
variable {F : ExactFieldPresentation} {b : ℕ} (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
variable (ι : L.K →+* F.K)
variable (drawLeft : ∀ i, CableDrawing 2 ι M colour false (L.palette.left.get i))
variable (drawRight : ∀ i, CableDrawing 2 ι M colour true (L.palette.right.get i))

/-- **Access of a palette on classes from a drawn palette of width two on
pairs**, which is tied to the blocks of the base strand and whose block of
`β₀` is the pullback of `P`. -/
theorem atomPaletteAccess_of_cableLift'
    (fib : ∀ j, Fintype.card {i // κ'' i = j} = w) (hw : (w : P.K) ≠ 0)
    (hmatch : restrictPresentation L blockOf (fun x => colour x 0) β₀ e = pullbackPresentation P κ'' w)
    (blockLocal : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf (colour (x p) 0) ≠ blockOf (colour (x p') 0)) → σ.table x = 0)
    (access : BinaryPaletteAccessU host F M charge)
    (recode : Program F.K L.K (numberFieldEncoding F.planarHomBasis).toFinEncoding (valueBitEncoding L))
    (hrecode : ∀ x, recode.run (ι x) = x)
    (tie bt bridge : Fin b) (tieId : M tie = 1)
    (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0) (btZero : charge bt = 0)
    (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0) (bridgeZero : charge bridge = 0)
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)
    (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
    (c₀ : C) (hc : blockOf c₀ = β₀) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host P := by
  have compile := rootedBaseCableCompileOn_undirected L drawLeft drawRight tie bt 0 charge balL balR btZero blockOf hbt
    blockLocal connL connR (by norm_num) tieId
  have restricted := atomPaletteAccess_restrict host L F M ι (fun x => colour x 0) blockOf
    (UndirectedPlaneValid charge) compile access bridge bridgeRead
    (probeClosed_undirected charge bridge bridgeZero) recode hrecode β₀ e c₀ hc
  rw [hmatch] at restricted
  exact atomPaletteAccess_of_pullback host P κ'' w fib hw restricted

/-- **The crossed test from a drawn palette of width two on pairs.** -/
theorem rankOne_of_cableLift'
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (fib : ∀ j, Fintype.card {i // κ'' i = j} = w) (hw : (w : P.K) ≠ 0)
    (hmatch : restrictPresentation L blockOf (fun x => colour x 0) β₀ e = pullbackPresentation P κ'' w)
    (blockLocal : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf (colour (x p) 0) ≠ blockOf (colour (x p') 0)) → σ.table x = 0)
    (access : BinaryPaletteAccessU host F M charge)
    (recode : Program F.K L.K (numberFieldEncoding F.planarHomBasis).toFinEncoding (valueBitEncoding L))
    (hrecode : ∀ x, recode.run (ι x) = x)
    (tie bt bridge : Fin b) (tieId : M tie = 1)
    (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0) (btZero : charge bt = 0)
    (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0) (bridgeZero : charge bridge = 0)
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)
    (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
    (c₀ : C) (hc : blockOf c₀ = β₀)
    (N : Fin m → Fin m → P.K)
    (cross : Fin P.palette.right.length) (hcross : (P.palette.right.get cross).arity = 4)
    (crossTable : ∀ a : Fin 4 → Fin m, (P.palette.right.get cross).table (a ∘ Fin.cast hcross) =
      if a 0 = a 2 ∧ a 1 = a 3 then 1 else 0)
    (seed : Fin P.palette.right.length) (hseed : (P.palette.right.get seed).arity = 4)
    (seedTable : ∀ a : Fin 4 → Fin m, (P.palette.right.get seed).table (a ∘ Fin.cast hseed) =
      if a 0 = a 3 ∧ a 1 = a 2 then N (a 0) (a 1) else 0)
    (eq : Fin P.palette.left.length) (heq : (P.palette.left.get eq).arity = 2)
    (eqTable : ∀ a : Fin 2 → Fin m, (P.palette.left.get eq).table (a ∘ Fin.cast heq) =
      if a 0 = a 1 then 1 else 0)
    (realize : P.K →+* ℝ) (inj : Function.Injective realize)
    (symm : ∀ i j, N i j = N j i) (nonneg : ∀ i j, 0 ≤ realize (N i j))
    (diag : ∀ i j, N i j ≠ 0 → N i i ≠ 0) :
    ∀ i j, N i j ≠ 0 → N i j * N j i = N i i * N j j :=
  crossedTest_rankOne host nonhard P
    (atomPaletteAccess_of_cableLift' host L P colour blockOf β₀ e κ'' w M charge ι drawLeft drawRight fib hw hmatch
      blockLocal access recode hrecode tie bt bridge tieId hbt btZero bridgeRead bridgeZero connL connR balL balR c₀ hc)
    N (Routing.routingOfSignatures N cross hcross crossTable seed hseed seedTable eq heq eqTable)
    realize inj symm nonneg diag

end Primed

variable {h m D d' : ℕ} (host : SymPlGH.GHStatement.Presentation h) (P : Presentation m)
variable (κ' : Fin D → Fin m) (w : ℕ) {C B : Type} [Fintype C] (colour : Fin D ≃ (Fin 2 → C))
variable (blockOf : C → B) (β₀ : B) (e : Fin d' ≃ {x : Fin D // blockOf (colour x 0) = β₀})
variable {F : ExactFieldPresentation} {b : ℕ} (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
variable (ι : P.K →+* F.K)
variable (drawLeft : ∀ i, CableDrawing 2 ι M colour false
  ((liftedPresentation P κ' w blockOf (fun x => colour x 0)).palette.left.get i))
variable (drawRight : ∀ i, CableDrawing 2 ι M colour true
  ((liftedPresentation P κ' w blockOf (fun x => colour x 0)).palette.right.get i))

end SymPlGH.Cable
