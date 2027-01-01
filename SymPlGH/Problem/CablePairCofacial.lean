module

public import SymPlGH.Problem.PairRootCofacial
public import SymPlGH.Problem.PairGlue

/-!
# The plane statements of the compiler with two roots

See Section 37.

* `cableRibbonFace`: the two strands of every cabled edge lie on one face.
* `pair_cable_cofacial`: the compiled cable of width two with the root `0` tied
  to the strand `0` and the root `1` to the strand `1` of one edge of every
  component is plane with its two roots on one face. The two strands of the
  chosen edge are consecutive ports of the left row of that edge, so this is
  `HolantNetwork.pairRootNetwork_pairCofacial` for the cable.
* `pair_glue_cofacial`: gluing a probe at two cofacial roots keeps the roots of
  the host cofacial.

No connectivity of the drawings is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.HolantNetwork PlanarHom.GraphComponentCode
open scoped Classical

variable {d b : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin 2 → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b)

/-- **The compiled cable of width two with its two roots tied to the two
strands of one edge of every component is plane, with the roots on one face.** -/
theorem pairCableCofacial_holds (input : PlaneInput pal) :
    MixedRootedPair.PairCofacial b ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ 0 1 input.val) := by
  let code := input.val
  have well := input.property.1
  let code' := cableCode 2 code
  have cwell := cable_wellFormed colour pal.palette code well
  have cplane := cableCode_isPlane code well.2.2.1 well.2.2.2 (by norm_num : 0 < 2) input.property.2
  have hlt : ∀ j : Fin (parts (variableGraph code')).length,
      (parts (variableGraph code'))[j].headD 0 / 2 < code.edgeCount := fun j => by
    have := head_lt code' j
    exact Nat.div_lt_of_lt_mul (by simpa [code', cableCode, Nat.mul_comm] using this)
  have hex : ∀ j : Fin (parts (variableGraph code')).length, ∃ (r : ℕ) (hr : r < code.left.length) (p : ℕ)
      (hp : p < (code.left[r]'hr).ports.length), (code.left[r]'hr).ports[p] = ⟨_, hlt j⟩ :=
    fun j => exists_leftPort code well.2.2.1 ⟨_, hlt j⟩
  choose row hrow at₀ hat hport using hex
  have rowEq : ∀ j, code'.left[row j]'(by simpa [code', cableCode] using hrow j) =
      cableRow 2 false (code.left[row j]'(hrow j)) := fun j => by simp [code', cableCode]
  have hlen : ∀ j, (code'.left[row j]'(by simpa [code', cableCode] using hrow j)).ports.length =
      (code.left[row j]'(hrow j)).ports.length * 2 := fun j => by
    rw [rowEq]; exact length_cablePorts false _
  have portFin : ∀ j (t : ℕ) (ht : t < 2),
      (code'.left[row j]'(by simpa [code', cableCode] using hrow j)).ports[2 * at₀ j + t]'(by
        rw [hlen]; have := hat j; omega) = cableEdge (⟨_, hlt j⟩ : Fin code.edgeCount) ⟨t, ht⟩ := by
    intro j t ht
    have h := getElem_cablePorts (w := 2) false (code.left[row j]'(hrow j)).ports (2 * at₀ j + t)
      (by rw [length_cablePorts]; have := hat j; omega)
    rw [List.getElem_of_eq (show (code'.left[row j]'(by simpa [code', cableCode] using hrow j)).ports =
      cablePorts 2 false (code.left[row j]'(hrow j)).ports from by rw [rowEq]; rfl)]
    refine h.trans ?_
    have hdiv : (2 * at₀ j + t) / 2 = at₀ j := by omega
    have hmod : (2 * at₀ j + t) % 2 = t := by omega
    congr 1
    · simp only [hdiv, hport]
    · simp [strand, hmod]
  refine pairRootNetwork_pairCofacial (cablePresentation pal 2 C colour) (cableLeft pal drawLeft)
    (cableRight pal drawRight) tie bt₀ bt₁ code' cwell cplane (cableTarget_in code well.2.2.1 0)
    (cableTarget_in code well.2.2.1 1) row (fun j => 2 * at₀ j)
    (fun j => by simpa [code', cableCode] using hrow j) (fun j => by rw [hlen]; have := hat j; omega)
    (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have e := congrArg Fin.val (portFin j 0 (by norm_num))
    simp only [add_zero] at e
    rw [e]; rfl
  · have e := congrArg Fin.val (portFin j 1 (by norm_num))
    rw [e]; rfl
  · simp only [cableTarget]; simp

end SymPlGH.Cable

namespace SymPlGH.MixedRootedPair

open SymPlGH.Cable

/-- **The compiled cable with two roots is plane, with its roots on one face.** -/
theorem pair_cable_cofacial : PairCableCofacial := by
  intro d b pal F C _ M colour ι drawLeft drawRight tie bt₀ bt₁ _ _ input
  exact pairCableCofacial_holds pal drawLeft drawRight tie bt₀ bt₁ input

end SymPlGH.MixedRootedPair
