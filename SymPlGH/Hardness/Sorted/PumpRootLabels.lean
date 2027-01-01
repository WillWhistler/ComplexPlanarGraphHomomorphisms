module

public import SymPlGH.Hardness.Sorted.PumpTiedFree
public import SymPlGH.Problem.PromiseSliceTorus
public import SymPlGH.Problem.AllOnesTorusRoster

/-!
# (Section 28): labels prescribed on the root block

See Section 28. Let the atoms of a
palette, their mirrors and `eq3` be drawn atoms of the data of a drawn
palette whose physical labels have access to the host. A finite roster of
tied-free binaries carries every torus relation of the all-ones component
of the frame of the tied-free binaries
(`exists_allOnesComponent_unitRoster`). Each roster binary is, on the root
block, the blow-up of a block-local plane template
(`exists_blockTemplate_of_frameActual`). Paying the templates as neutral
labels and products of zero-extended characters of them
(`exists_promiseSliceTorusLabels`) gives, over one finite extension of the
field, a neutral label for every zero-free table of the component, reading
that table on every pair of colours of the root block (`exists_rootLabels`).
Off the root block each label is a product of characters of the templates.
In particular every zero-free tied table is paid on the root block
(`exists_tiedRootLabels`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.Hardness.Ordinary SymPlGH.HolantNetwork
open SymPlGH.Hardness.Sorted.PumpCtor SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.FiniteLanguageAliases
open SymPlGH.IsingProbes PlanarHom.Complexity.MixedCode SymPlGH
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal' : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal') (ha : P.a ≠ 0)
  (cupOff : ∀ x y, ¬ (nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀) →
    P.M P.labelTieLabel x y = 0)
  (pal : ℕ → Set (Cycles.Tensor e))
  (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → Nonempty (P.Atom n f))
  (mirrors : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → Nonempty (P.Atom n (mirrorT f)))
  (equality : Nonempty (P.Atom 3 eq3))

include ha cupOff atoms mirrors equality in
/-- **Labels prescribed on the root block** for finitely many zero-free
tables of the all-ones component of the frame of the tied-free binaries. -/
theorem exists_rootLabels
    (access : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host F P.M)
    {m : ℕ} (X : Fin m → CubeMatrix e F.K) (hX0 : ∀ j z z', X j z z' ≠ 0)
    (hXY : ∀ j, X j ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones) :
    ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K) (b' : ℕ)
      (M' : Fin b' → Matrix (Fin (P.l + P.r)) (Fin (P.l + P.r)) E.K) (ι : Fin P.b → Fin b')
      (pl : Fin m → Fin b'),
      (∀ z, E.intoQbar (embed z) = F.intoQbar z) ∧ Function.Injective ι ∧
      (∀ j x y, M' (ι j) x y = embed (P.M j x y)) ∧
      BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin b' => (0 : ℤ))) host E M' ∧
      ∀ j x y, P.rowBlock x = some P.l₀ → P.rowBlock y = some P.l₀ →
        M' (pl j) x y = embed (X j (P.cubeOf x) (P.cubeOf y)) := by
  let _ : NumberField F.K := F.numberField
  obtain ⟨a, roster, belongs, tests⟩ := exists_allOnesComponent_unitRoster (frameZero F pal)
    (PumpOne.frameActual F pal) frameZero_ones frameZero_isClosed
    (fun A hA B hB => frameZero_hadamard hA hB) (PumpOne.frameActual_subset F pal)
    (PumpOne.frameZero_subset_closure_actual F pal)
  have hroster : ∀ l, ∃ A ∈ PumpOne.frameActual F pal, ∀ z z', A z z' = (roster l (z, z') : F.K) := by
    intro l
    obtain ⟨A, ⟨-, hA⟩, hc⟩ := belongs l
    exact ⟨A, hA, fun z z' => congrFun hc (z, z')⟩
  choose A hA hAr using hroster
  choose T ht hb c Tp plane carries value loc rd using fun l =>
    exists_blockTemplate_of_frameActual P ha cupOff pal atoms mirrors equality (hA l)
  -- the targets as unit tuples of the component
  let tgt (j : Fin m) : Cube e × Cube e → F.Kˣ := fun p => Units.mk0 _ (hX0 j p.1 p.2)
  have tgtY : ∀ j, unitTupleValues (tgt j) ∈
      matrixCoordinates '' matrixAllOnesComponent (frameZero F pal) frameZero_ones := fun j =>
    ⟨X j, hXY j, by funext p; simp [matrixCoordinates, unitTupleValues, tgt]⟩
  -- the templates paid as neutral labels
  obtain ⟨pay⟩ := exists_promisePaidNeutralTemplateFamily undirectedPromise F.planarHomBasis P.M
    (fun _ => 0) T ht hb c plane carries
  have accU : BinaryPaletteAccessU host F P.M (fun _ => 0) := access
  obtain ⟨q⟩ := accU
  let Mt := appendFamily P.M (fun l => c l • templateInteraction (T l) P.M Fin.elim0)
  let ch1 := appendFamily (fun _ : Fin P.b => (0 : ℤ)) (fun _ : Fin a => 0)
  have hMt : ∀ l x y, Mt (Fin.natAdd P.b l) x y = c l * Tp l ![x, y] := by
    intro l x y
    simp only [Mt, appendFamily_new, value l, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  choose lift hlift using exists_rootLift P ha
  have hrd : ∀ l x y, P.rowBlock x = some P.l₀ → P.rowBlock y = some P.l₀ →
      Mt (Fin.natAdd P.b l) x y = (roster l (P.cubeOf x, P.cubeOf y) : F.K) := by
    intro l x y hx hy
    rw [hMt, ← rd l x y hx hy, hAr]
  -- products of characters of the templates
  obtain ⟨E, embed, R, hE, hR, hRdep, ⟨paid⟩⟩ := exists_promiseSliceTorusLabels undirectedPromise F
    Mt ch1 (fun l => Fin.natAdd P.b l) (fun l => by simp [ch1]) (fun p : Cube e × Cube e => lift p.1)
    (fun p => lift p.2) roster (fun j p => Units.map F.intoQbar.toMonoidHom (tgt j p))
    (fun l p => by
      rw [hrd l _ _ (hlift p.1).1 (hlift p.2).1, (hlift p.1).2, (hlift p.2).2])
    (fun j ex hex => by
      rw [torusCharacter_map]
      have hinj : Function.Injective (Units.map F.intoQbar.toMonoidHom) :=
        Units.map_injective F.intoQbar.injective
      have key : torusCharacter ex (tgt j) = 1 := by
        refine tests (tgt j) (tgtY j) ex fun l => ?_
        have hl := hex l
        rw [torusCharacter_map, ← map_one (Units.map F.intoQbar.toMonoidHom)] at hl
        rw [hinj hl]
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
      rw [key, map_one])
  let fm := promiseFieldMapStructuredFiniteQuery (Pr := undirectedPromise) F.planarHomBasis
    E.planarHomBasis embed Mt ch1
  have hch : appendFamily ch1 (fun _ : Fin m => (0 : ℤ)) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [appendFamily_old, ch1]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp
    · simp
  have accE : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (appendFamily ch1 (fun _ : Fin m => (0 : ℤ))))
      host E (appendFamily (fun l x y => embed (Mt l x y)) R) := ⟨((q.comp pay).comp fm).comp paid⟩
  rw [hch] at accE
  refine ⟨E, embed, _, _, fun j => Fin.castAdd m (Fin.castAdd a j), fun j => Fin.natAdd (P.b + a) j, hE,
    fun j j' hj => Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hj), fun j x y => ?_, accE,
    fun j x y hx hy => ?_⟩
  · refine (congrFun (congrFun (appendFamily_old (fun l x y => embed (Mt l x y)) R
      (Fin.castAdd a j)) x) y).trans ?_
    simp only [Mt, appendFamily_old]
  · refine (congrFun (congrFun (appendFamily_new (fun l x y => embed (Mt l x y)) R j) x) y).trans ?_
    have hsame := hRdep j x y (lift (P.cubeOf x)) (lift (P.cubeOf y)) fun l => by
      rw [hrd l x y hx hy, hrd l _ _ (hlift _).1 (hlift _).1, (hlift _).2, (hlift _).2]
    rw [hsame]
    apply E.intoQbar.injective
    have h1 := hR j (P.cubeOf x, P.cubeOf y)
    simp only at h1
    rw [h1, hE]
    rfl

end SymPlGH.Hardness.Sorted.Pump
