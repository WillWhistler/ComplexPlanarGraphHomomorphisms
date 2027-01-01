module

public import SymPlGH.Problem.CableBaseRootedCompile
public import SymPlGH.Problem.HolantPairTargets

/-!
# The compiler of width `w` with two roots, one per strand

Section 32 and Lemma 37.2: the
restriction of the cabled CSP to one class `(i, p, k)` pins the cabled variable
on two strands, the F-block on the base strand and the outer class on the tag
strand. The compiled cable of a code with two free roots
(`pairCableGraph`): the root `0` is tied by `bt₀` to the strand `s₀`, the root
`1` by `bt₁` to the strand `s₁`, of one edge of every component. With the roots
pinned at `c₀`, `c₁`, the value is the Holant value of the palette restricted to
the arguments whose strand `s₁` lies in the block of `c₁` for `blockOf₁` and
whose strand `s₀` lies in the block of `c₀` for `blockOf₀`
(`pair_cable_value`), when every signature vanishes unless its arguments share
these blocks on both strands.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.GraphComponentCode SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement
open SymPlGH.MixedRootedClass PlanarHom.Fisher
open scoped Classical BigOperators

section Restrict

variable {A : Type} [CommSemiring A] {d : ℕ}

/-- Restricting the palette to a block does not change row validity. -/
theorem rowValid_restrictBlockBy (P : Fin d → Prop) (side : List (Statement.Signature A d)) {e : ℕ} (row : Row e) :
    row.Valid (side.map (restrictBlockBySig P)) ↔ row.Valid side := by
  unfold Row.Valid
  simp [List.get_eq_getElem, restrictBlockBySig]

/-- A code that is well formed for a palette is well formed for its block restriction. -/
theorem wellFormed_restrictBlockBy (P : Fin d → Prop) (pal : Palette A d) (code : RawCode)
    (well : code.WellFormed pal) : code.WellFormed (restrictBlockBy pal P) :=
  ⟨fun row h => (rowValid_restrictBlockBy P pal.left row).mpr (well.1 row h),
    fun row h => (rowValid_restrictBlockBy P pal.right row).mpr (well.2.1 row h), well.2.2.1, well.2.2.2⟩

/-- A restriction of a palette whose signatures vanish off the blocks of `blk`
vanishes off these blocks. -/
theorem blockLocal_restrictBlockBy {Bk : Type} (P : Fin d → Prop) (pal : Palette A d) (blk : Fin d → Bk)
    (blockLocal : ∀ σ ∈ pal.left ++ pal.right, ∀ x : Fin σ.arity → Fin d,
      (∃ p q, blk (x p) ≠ blk (x q)) → σ.table x = 0) :
    ∀ σ ∈ (restrictBlockBy pal P).left ++ (restrictBlockBy pal P).right, ∀ x : Fin σ.arity → Fin d,
      (∃ p q, blk (x p) ≠ blk (x q)) → σ.table x = 0 := by
  intro σ hσ x hx
  have hσ' : σ ∈ (pal.left ++ pal.right).map (restrictBlockBySig P) := by
    simpa [restrictBlockBy, List.map_append] using hσ
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ'
  show (if ∀ p, P (x p) then τ.table x else 0) = 0
  rw [blockLocal τ hτ x hx]
  simp

end Restrict

section Assembly

variable {d b w : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C Bk₀ Bk₁ : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b) (s₀ s₁ : Fin w)

/-- **The compiled cable with two roots**, the root `0` tied by `bt₀` to the
strand `s₀` and the root `1` tied by `bt₁` to the strand `s₁` of one edge of
every component. -/
abbrev pairCableGraph (code : RawCode) : MixedCode :=
  compile (templates (drawnFamily (cablePresentation pal w C colour).palette (cableLeft pal drawLeft)
    (cableRight pal drawRight) tie))
    (pairRootNetworkBy (cablePresentation pal w C colour).palette.left.length bt₀.val bt₁.val
      (cableTarget w s₀) (cableTarget w s₁) (cableCode w code))

variable (blockOf₀ : C → Bk₀) (blockOf₁ : C → Bk₁)
  (hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0)
  (hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0)
  (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
    (∃ p p', blockOf₀ (colour (x p) s₀) ≠ blockOf₀ (colour (x p') s₀)) → σ.table x = 0)
  (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
    (∃ p p', blockOf₁ (colour (x p) s₁) ≠ blockOf₁ (colour (x p') s₁)) → σ.table x = 0)

include hbt₀ hbt₁ blockLocal₀ blockLocal₁ in
/-- **The value with two pinned roots**: the Holant value of the palette
restricted to the block of `c₁` on the strand `s₁` and to the block of `c₀` on
the strand `s₀`. -/
theorem pair_cable_value (hw : 0 < w) (code : RawCode) (well : code.WellFormed pal.palette) (tieId : M tie = 1)
    (c₀ c₁ : C) :
    MixedRootedPair.rootedPairValue M id id (c₀, c₁)
        ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁ code) =
      ι (holant (restrictBlockBy (restrictBlockBy pal.palette (fun x => blockOf₁ (colour x s₁) = blockOf₁ c₁))
        (fun x => blockOf₀ (colour x s₀) = blockOf₀ c₀)) code) := by
  have cwell := cable_wellFormed colour pal.palette code well
  have htgt₀ := cableTarget_in code well.2.2.1 s₀
  have htgt₁ := cableTarget_in code well.2.2.1 s₁
  refine (pairValue_targets (pal := (cablePresentation pal w C colour).palette)
    (drawLeft := cableLeft pal drawLeft) (drawRight := cableRight pal drawRight) bt₀ bt₁ (cableCode w code)
    cwell tieId htgt₀ htgt₁ c₀ c₁).trans ?_
  unfold holant
  rw [map_sum]
  let blk₀ : Fin d → Bk₀ := fun x => blockOf₀ (colour x s₀)
  let blk₁ : Fin d → Bk₁ := fun x => blockOf₁ (colour x s₁)
  have targets : ∀ s : Fin w, TargetIn (cableCode w code) (cableTarget w s) →
      (∀ e ∈ (parts (variableGraph (cableCode w code))).map (fun P => cableTarget w s P / w), e < code.edgeCount) ∧
      ∀ x : Fin code.edgeCount, ∃ e ∈ (parts (variableGraph (cableCode w code))).map
        (fun P => cableTarget w s P / w), Reach (variableGraph code).edges e x.val := by
    intro s htgt
    refine ⟨fun e he => ?_, fun x => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      have := target_lt htgt ⟨j, hj⟩
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    · obtain ⟨P, hP, hq⟩ := vertex_mem_part (variableGraph (cableCode w code)) (cableEdge x s).val
        (cableEdge x s).isLt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      refine ⟨_, List.mem_map.mpr ⟨_, hP, rfl⟩, ?_⟩
      have reach := together_reach (variableGraph (cableCode w code)) ⟨_, hP, htgt ⟨j, hj⟩, hq⟩
      have := cable_reach_project code reach
      rwa [cableEdge_val_div] at this
  obtain ⟨hes₀, cover₀⟩ := targets s₀ htgt₀
  obtain ⟨hes₁, cover₁⟩ := targets s₁ htgt₁
  refine Fintype.sum_equiv (strandAssignmentEquiv w code.edgeCount colour) _ _ (fun a' => ?_)
  let a := strandAssignmentEquiv w code.edgeCount colour a'
  have hcol : ∀ (x : Fin code.edgeCount) (t : Fin w), colour (a x) t = colourIndex C (a' (cableEdge x t)) := by
    intro x t
    simp [a, strandAssignmentEquiv]
  have hrows : ((cableCode w code).left.map (rowValue (cablePresentation pal w C colour).palette.left a')).prod *
      ((cableCode w code).right.map (rowValue (cablePresentation pal w C colour).palette.right a')).prod =
      (code.left.map (rowValue pal.palette.left a)).prod * (code.right.map (rowValue pal.palette.right a)).prod := by
    simp only [cableCode, List.map_map]
    congr 2
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour false pal.palette.left a' row
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour true pal.palette.right a' row
  have hties : ∀ {B : Type} (s : Fin w) (blockOf : C → B) (bt : Fin b) (c : C),
      (∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0) →
      TargetIn (cableCode w code) (cableTarget w s) →
      ((parts (variableGraph (cableCode w code))).map
        (targetTie M bt (colourIndex C) c (cableTarget w s) a')).prod =
        (((parts (variableGraph (cableCode w code))).map fun P => cableTarget w s P / w).map
          (edgeTie (fun x => blockOf (colour x s)) (blockOf c) a)).prod := by
    intro B s blockOf bt c hbt htgt
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro P hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have hlt : cableTarget w s (parts (variableGraph (cableCode w code)))[j] < code.edgeCount * w :=
      target_lt htgt ⟨j, hj⟩
    have hlt' : cableTarget w s (parts (variableGraph (cableCode w code)))[j] / w < code.edgeCount :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    simp only [Function.comp_apply, targetTie, edgeTie]
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt'), hbt]
    simp only [hcol]
    rw [cableEdge_target s _ hlt hlt', eq_comm (a := blockOf c)]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hties s₀ blockOf₀ bt₀ c₀ hbt₀ htgt₀)
    (hties s₁ blockOf₁ bt₁ c₁ hbt₁ htgt₁)) (congrArg ι hrows)).trans ?_
  rw [mul_assoc, ties_block ι pal.palette blk₁ (blockOf₁ c₁) code well blockLocal₁ _ hes₁ cover₁ a]
  exact ties_block ι (restrictBlockBy pal.palette (fun x => blk₁ x = blockOf₁ c₁)) blk₀ (blockOf₀ c₀) code
    (wellFormed_restrictBlockBy _ pal.palette code well)
    (blockLocal_restrictBlockBy _ pal.palette blk₀ blockLocal₀) _ hes₀ cover₀ a

end Assembly

end SymPlGH.Cable
