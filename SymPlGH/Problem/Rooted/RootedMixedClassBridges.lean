module

public import SymPlGH.Problem.ColumnCornerValue
public import SymPlGH.Problem.Ising.IsingAmbientProbeBatchWriter
public import SymPlGH.Problem.ComponentMomentRecovery

/-!
# Root colour classes selected by labelled bridge probes

One bridge evaluates a fixed probe in the class of the original root.
The probes retain their own literal plane words and their own chosen
roots. A finite profile grid separates all distinct rooted class
contributions and averages equal profiles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient
open SymPlGH.GHStatement (ComponentMomentGrid componentProbeMoment componentMomentRecover
  componentMomentRecover_ofFn fp_componentMomentRecover)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.FixedGadgetNetwork
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C I K : Type} [Fintype C] [Fintype I] [Field K] {b : ℕ}

/-- Exact root-class contribution in an ordered binary mixed code. -/
def atRoot (M : Fin b → Matrix C C K) (classOf : C → I) (sector : I)
    (g : MixedCode) (root : Fin g.vertices) : K :=
  ∑ colour : Fin g.vertices → C,
    if classOf (colour root) = sector then binaryWeight g M colour else 0

/-- A rooted mixed code is valid when it is planar valid, connected, and its root is a vertex. -/
def RootedValid (b : ℕ) (p : ℕ × MixedCode) : Prop :=
  p.2.PlanarValid b 0 ∧ (PlanarHom.GraphComponentCode.support p.2).Connected ∧ p.1 < p.2.vertices

/-- The valid rooted mixed codes. -/
abbrev RootedInput (b : ℕ) := {p : ℕ × MixedCode // RootedValid b p}

/-- The rooted value of a mixed code with root colours restricted to a class sector, and zero when
    the root is not a vertex. -/
def rootedClassValue (M : Fin b → Matrix C C K) (classOf : C → I) (sector : I)
    (input : ℕ × MixedCode) : K :=
  if root : input.1 < input.2.vertices then atRoot M classOf sector input.2 ⟨input.1, root⟩ else 0

omit [Fintype I] in
private theorem atRoot_attachProbe
    (M : Fin b → Matrix C C K) (classOf : C → I) (bridge : Fin b) (scale : K)
    (bridgeRead : ∀ x y, M bridge x y = if classOf x = classOf y then scale else 0)
    (host : MixedCode) (hostValid : host.Valid b 0) (root : Fin host.vertices)
    (probe : LabelledProbe b) (sector : I) :
    let joined := attachProbe probe.code probe.root bridge (root.val, host)
    let joinedRoot : Fin joined.vertices := ⟨root.val, root.isLt.trans_le (Nat.le_add_right ..)⟩
    atRoot M classOf sector joined joinedRoot =
      atRoot M classOf sector host root * (scale * atRoot M classOf sector probe.code probe.root) := by
  let joined := attachProbe probe.code probe.root bridge (root.val, host)
  let joinedRoot := Fin.castAdd probe.code.vertices root
  let term (colour : Fin (host.vertices + probe.code.vertices) → C) :=
    if classOf (colour joinedRoot) = sector then binaryWeight joined M colour else 0
  change (∑ colour, term colour) = _
  unfold atRoot
  rw [sum_mergeColor term, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro hostColour _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro probeColour _
  change (if classOf (mergeColor hostColour probeColour joinedRoot) = sector then
    binaryWeight joined M (mergeColor hostColour probeColour) else 0) = _
  have sameRoot : mergeColor hostColour probeColour joinedRoot = hostColour root :=
    mergeColor_left hostColour probeColour root
  rw [sameRoot, binaryWeight_attachProbe_mergeColor probe.code probe.planar.1 probe.root bridge
    host hostValid root M hostColour probeColour, bridgeRead]
  by_cases keep : classOf (hostColour root) = sector
  · by_cases other : classOf (probeColour probe.root) = sector
    · simp only [keep, other, ↓reduceIte]
      ac_rfl
    · simp only [keep, other, Ne.symm other, ↓reduceIte, zero_mul, mul_zero]
  · simp only [keep, ↓reduceIte, zero_mul]

omit [Fintype I] in
private theorem atRoot_attachProbeWord
    (M : Fin b → Matrix C C K) (classOf : C → I) (bridge : Fin b) (scale : K)
    (bridgeRead : ∀ x y, M bridge x y = if classOf x = classOf y then scale else 0)
    (word : List (LabelledProbe b)) (host : MixedCode) (hostValid : host.PlanarValid b 0)
    (root : Fin host.vertices) (sector : I) :
    let joined := attachProbeWord word bridge (root.val, host)
    let joinedRoot : Fin joined.vertices :=
      ⟨root.val, by
        induction word generalizing host with
        | nil => exact root.isLt
        | cons p rest ih =>
            let next := attachProbe p.code p.root bridge (root.val, host)
            exact ih next (attachProbe_planarValid p.code p.planar p.root bridge host hostValid root)
              ⟨root.val, root.isLt.trans_le (Nat.le_add_right ..)⟩⟩
    atRoot M classOf sector joined joinedRoot =
      atRoot M classOf sector host root *
        (word.map fun p => scale * atRoot M classOf sector p.code p.root).prod := by
  induction word generalizing host with
  | nil => simp [attachProbeWord]
  | cons probe rest ih =>
      let next := attachProbe probe.code probe.root bridge (root.val, host)
      let nextRoot : Fin next.vertices := ⟨root.val, root.isLt.trans_le (Nat.le_add_right ..)⟩
      let nextValid := attachProbe_planarValid probe.code probe.planar probe.root bridge host hostValid root
      refine (ih next nextValid nextRoot).trans ?_
      let valProbe (p : LabelledProbe b) : K :=
        scale * atRoot M classOf sector p.code p.root
      change atRoot M classOf sector next nextRoot * (rest.map valProbe).prod =
        atRoot M classOf sector host root * ((probe :: rest).map valProbe).prod
      have single := atRoot_attachProbe M classOf bridge scale bridgeRead
        host hostValid.1 root probe sector
      exact (congrArg (· * (rest.map valProbe).prod) single).trans (by simp [mul_assoc, valProbe])

private theorem value_sum_rootChoices
    (M : Fin b → Matrix C C K) (classOf : C → I)
    (g : MixedCode) (valid : g.Valid b 0) (root : Fin g.vertices) :
    g.evaluate valid M Fin.elim0 (fun _ => 1) = ∑ i : I, atRoot M classOf i g root := by
  rw [evaluate_eq_sum_binaryWeight]
  unfold atRoot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro colour _
  symm
  rw [Finset.sum_eq_single (classOf (colour root))]
  · exact ite_eq_left rfl
  · intro sector _ different
    exact ite_eq_right (Ne.symm different)
  · simp

/-- A word of physical bridges yields the simultaneous probe moments
of the host root classes. -/
theorem evaluate_attachProbeWord_eq_rootMoments
    (M : Fin b → Matrix C C K) (classOf : C → I) (bridge : Fin b) (scale : K)
    (bridgeRead : ∀ x y, M bridge x y = if classOf x = classOf y then scale else 0)
    (word : List (LabelledProbe b)) (host : MixedCode) (hostValid : host.PlanarValid b 0)
    (root : Fin host.vertices) :
    (attachProbeWord word bridge (root.val, host)).evaluate
      (attachProbeWord_planarValid word bridge host hostValid root).1 M Fin.elim0 (fun _ => 1) =
      ∑ sector, atRoot M classOf sector host root *
        (word.map fun p => scale * atRoot M classOf sector p.code p.root).prod := by
  have bound : root.val < (attachProbeWord word bridge (root.val, host)).vertices := by
    induction word generalizing host with
    | nil => exact root.isLt
    | cons probe rest ih =>
        let next := attachProbe probe.code probe.root bridge (root.val, host)
        exact ih next (attachProbe_planarValid probe.code probe.planar probe.root bridge host hostValid root)
          ⟨root.val, root.isLt.trans_le (Nat.le_add_right ..)⟩
  rw [value_sum_rootChoices M classOf _ _ ⟨root.val, bound⟩]
  apply Finset.sum_congr rfl
  intro sector _
  exact atRoot_attachProbeWord M classOf bridge scale bridgeRead word host hostValid root sector

end SymPlGH.MixedRootedClass
