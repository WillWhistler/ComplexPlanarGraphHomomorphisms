module

public import SymPlGH.Structure.Cross.TwinData
public import SymPlGH.Structure.Characters.OfLaw
public import SymPlGH.Structure.Characters.FrameBridge
public import SymPlGH.Structure.Grid.Structure
public import SymPlGH.Problem.UniformShoreGridMoments
public import SymPlGH.Problem.Dressed.DressedPhysicalTensor
public import SymPlGH.Problem.Dressed.DressedGridPhysicalCoordinates

/-!
# The cross grid of a nonhard lifted sorted edge

Section 22, with the sign laws (Theorem 23.3)
on both shores.

The cross library proves Cross and Characters on
`TwinPhaseCompletionData` with a reduced zero-free invertible core:
`nonempty_dressedCoreGridFrame` (Section 22: the cross family, the fixed
pair of top isometries, polarization and the cross ratio, one class per word
in each component), `nonempty_physicalGridTensor` (Section 22: Hadamard core
with root-of-unity entries, the Gram gauges as physical phases) and
`PhysicalGridTensor.exists_uniformShoreGridMoments` (uniform fibres and one
character per degree on each shore). `Cross.exists_twinPhaseData` puts the
lifted edge in that form. This file reads the result as a `CrossGrid` of the
complex table and derives the probe conclusions `CrossGrid.Probes` from the
moment law (`frameInputs_of_law`). It proves `SortedGridInputs`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Cross

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped BigOperators ComplexConjugate

private theorem bit_decide :
    ∀ x : Fin 2, (if decide (x = 1) = true then (1 : Fin 2) else 0) = x := by decide

private theorem decide_bit_iff :
    ∀ x y : Fin 2, decide (x = 1) = decide (y = 1) ↔ x = y := by decide

private theorem decide_cubeBit :
    ∀ b : Bool, decide ((if b = true then (1 : Fin 2) else 0) = 1) = b := by decide

/-- A cube point read as a word: `true` is the bit `1`. -/
def cubeWord {d : ℕ} (c : Cube d) : Word d := fun i => if c i then 1 else 0

/-- Two cube points have the same word letter at `i` exactly when they agree at `i`. -/
theorem cubeWord_apply_eq_iff {d : ℕ} (c c' : Cube d) (i : Fin d) :
    cubeWord c i = cubeWord c' i ↔ c i = c' i := by
  unfold cubeWord
  cases c i <;> cases c' i <;> decide

/-- A cube point has word `s` exactly when it is the point of `s`. -/
theorem cubeWord_eq_iff {d : ℕ} (c : Cube d) (s : Word d) :
    cubeWord c = s ↔ c = wordToCube s := by
  constructor
  · rintro rfl
    funext i
    exact (decide_cubeBit (c i)).symm
  · rintro rfl
    funext i
    exact bit_decide (s i)

/-- The zero word is the zero cube point. -/
theorem wordToCube_zero {d : ℕ} : wordToCube (0 : Word d) = fun _ => false := by
  funext i
  simp [wordToCube]

/-- The coordinate product embeds as the grid factor of the words. -/
theorem gridFactor_cubeWord {d : ℕ} (κ : Fin d → Qbar) (c c' : Cube d) :
    qbarComplexEmbedding (cubeCoordinateProduct κ c c') =
      gridFactor (fun i => qbarComplexEmbedding (κ i)) (cubeWord c) (cubeWord c') := by
  unfold cubeCoordinateProduct gridFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : c i = c' i
  · have h' : cubeWord c i = cubeWord c' i := (cubeWord_apply_eq_iff c c' i).mpr h
    simp [h, h']
  · have h' : ¬ cubeWord c i = cubeWord c' i := fun e => h ((cubeWord_apply_eq_iff c c' i).mp e)
    simp [h, h']

/-- Boolean characters on cube points are the word characters. -/
theorem character_wordToCube {d : ℕ} (h : Cube d) (s : Word d) :
    ((PlanarHom.Boolean.character h (wordToCube s) : ℝ) : ℂ) = chi h s := by
  unfold PlanarHom.Boolean.character chi signCharacter
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold PlanarHom.Boolean.bitCharacter wordToCube spin
  generalize s i = x
  cases h i <;> fin_cases x <;> simp

private theorem xor_bit : ∀ x y : Bool,
    (if (xor x y) = true then (1 : Fin 2) else 0) =
      (if x = true then 1 else 0) + if y = true then 1 else 0 := by decide

/-- The word of the exclusive or of two cube points is the sum of their words. -/
theorem cubeWord_xor {d : ℕ} (c b : Cube d) :
    cubeWord (fun j => xor (c j) (b j)) = cubeWord c + cubeWord b := by
  funext j
  simp only [cubeWord, Pi.add_apply]
  exact xor_bit (c j) (b j)

/-- A root of unity embeds as a torsion element. -/
theorem isTorsion_of_unit {u : Qbarˣ} (h : IsOfFinOrder u) :
    IsTorsion (qbarComplexEmbedding (u : Qbar)) := by
  obtain ⟨n, hn, hu⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact ⟨n, hn, by rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]⟩

section Fibres

variable {X A I : Type} [Fintype X] [Fintype A] [Fintype I] [DecidableEq A]
  [DecidableEq I] {w : ℕ}

/-- Each coordinate fibre has `w` elements. -/
theorem card_coordFibre (coord : X ≃ A × (Fin w × I)) (a : A) (t : I) :
    Fintype.card {x // (coord x).1 = a ∧ (coord x).2.2 = t} = w := by
  refine (Fintype.card_congr (Equiv.subtypeEquiv (p := fun x => (coord x).1 = a ∧ (coord x).2.2 = t)
    (q := fun p : A × (Fin w × I) => p.1 = a ∧ p.2.2 = t) coord fun x => Iff.rfl)).trans ?_
  refine (Fintype.card_congr
    { toFun := fun p => p.1.2.1
      invFun := fun i => ⟨(a, i, t), rfl, rfl⟩
      left_inv := ?_
      right_inv := fun i => rfl }).trans (Fintype.card_fin w)
  rintro ⟨⟨a', i, t'⟩, h⟩
  obtain ⟨rfl, rfl⟩ := h
  rfl

end Fibres

section Shore

variable {nk : ℕ} {X : Type} [Fintype X] {count d w : ℕ}
  (L : Fin nk ≃ X) (coord : X ≃ Fin count × (Fin w × Cube d))
  (label : Fin nk → Fin count) (word : Fin nk → Word d)
  (read : ∀ x, (coord (L x)).1 = label x ∧ (coord (L x)).2.2 = wordToCube (word x))
include read

/-- Each shore fibre has `w` elements. -/
theorem card_shoreFibre (a : Fin count) (s : Word d) :
    Fintype.card {x // label x = a ∧ word x = s} = w := by
  rw [← card_coordFibre coord a (wordToCube s)]
  refine Fintype.card_congr (Equiv.subtypeEquiv L fun x => ?_)
  rw [(read x).1, (read x).2]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    funext i
    exact (decide_bit_iff _ _).mp (congrFun h i)

/-- The shore profile is the grid component moment. -/
theorem shoreProfile_eq_gridMoment (gauge : X → ℂ) (m : ℕ) (a : Fin count) (s : Word d) :
    shoreProfile label word (gauge ∘ L) m a s =
      gridComponentMoment coord gauge m a (wordToCube s) := by
  classical
  unfold shoreProfile gridComponentMoment
  rw [← sum_twinIndicator coord (fun x => gauge x ^ m) a (wordToCube s), Finset.sum_filter,
    ← L.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have iff : (label x = a ∧ word x = s) ↔
      ((coord (L x)).1 = a ∧ (coord (L x)).2.2 = wordToCube s) := by
    rw [(read x).1, (read x).2]
    refine and_congr Iff.rfl ⟨fun h => h ▸ rfl, fun h => ?_⟩
    rw [← cubeWord_eq_iff] at h
    rw [← h, (cubeWord_eq_iff _ _).mpr rfl]
  simp only [iff, Function.comp]
  congr 1

end Shore

/-- The cross grid of a single-colour edge: one class, no bits. -/
theorem exists_crossGrid_single {D : Fin 1 → Fin 1 → ℂ} (ne : D 0 0 ≠ 0) :
    ∃ G : CrossGrid D, G.Probes ∧ G.bits = 0 := by
  have card1 : ∀ (P : Fin 1 → Prop) [DecidablePred P], P 0 → Fintype.card {x // P x} = 1 := by
    intro P _ h
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, h⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
  let G : CrossGrid D :=
    { classes := 1
      bits := 0
      leftLabel := fun _ => 0
      rightLabel := fun _ => 0
      leftWord := fun _ => 0
      rightWord := fun _ => 0
      leftSize := 1
      rightSize := 1
      leftSize_pos := one_pos
      rightSize_pos := one_pos
      left_card := fun a s => card1 _ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      right_card := fun b u => card1 _ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      scale := D 0 0
      scale_ne_zero := ne
      leftPhase := fun _ => 1
      rightPhase := fun _ => 1
      leftPhase_torsion := fun _ => ⟨1, one_pos, one_pow _⟩
      rightPhase_torsion := fun _ => ⟨1, one_pos, one_pow _⟩
      core := 1
      core_torsion := fun a b => ⟨1, one_pos, by rw [Subsingleton.elim a b]; simp⟩
      hadamard := by simp
      coupling := Fin.elim0
      coupling_ne_zero := fun ν => ν.elim0
      coupling_ne_one := fun ν => ν.elim0
      coupling_ne_neg_one := fun ν => ν.elim0
      entry := fun x y => by
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
        simp [gridFactor] }
  refine ⟨G, ⟨fun m => ?_, fun m => ?_⟩, rfl⟩ <;>
    exact frameInputs_of_law _ (fun _ => false) fun a s => by
      rw [Subsingleton.elim s 0, chi_zero, mul_one]

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}

open Classical in
/-- The left cross domain has `l` colours. -/
theorem card_leftDomain : Fintype.card (crossDomains l r 0) = l := by
  exact (Fintype.card_congr (leftDomainEquiv l r).symm).trans (Fintype.card_fin l)

open Classical in
/-- The right cross domain has `r` colours. -/
theorem card_rightDomain : Fintype.card (crossDomains l r 1) = r := by
  exact (Fintype.card_congr (rightDomainEquiv l r).symm).trans (Fintype.card_fin r)

/-- The first dressed cross table reads the original block. -/
theorem dressedCrossTable_read {q : ℕ} (D : TwinPhaseCompletionData F l r q q) (x : Fin l)
    (y : Fin r) :
    D.dressedCrossTable 1 (leftDomainEquiv l r x) (rightDomainEquiv l r y) =
      F.intoQbar (D.originalPresentation.block x y) := by
  unfold dressedCrossTable
  simp only [Matrix.of_apply, Pi.one_apply, Units.val_one, mul_one]
  congr 1
  change symmetricBlock D.originalPresentation.block (finSumFinEquiv (.inl x))
    (finSumFinEquiv (.inr y)) = _
  simp [symmetricBlock]

open Classical in
/-- **The rectangular grid with the character law** at a nonhard lifted sorted edge with
more than one colour on some shore, together with the dressed grid frame of
the cross library whose cube coordinates are the words of the grid. -/
theorem exists_crossGrid_frame (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation)
    (small : ¬ (l ≤ 1 ∧ r ≤ 1)) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K) (G : D.DressedCoreGridFrame)
      (grid : CrossGrid (complexTable F B)), c ≠ 0 ∧
      (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧ D.HasReducedCore ∧
      (∀ i j, D.core i j ≠ 0) ∧ grid.Probes ∧
      ((∃ b : Cube G.dimension, ∀ (x : Fin l) (y : Fin r), x.val = y.val →
          (G.rightCoordinate (rightDomainEquiv l r y)).2 =
            fun j => xor ((G.leftCoordinate (leftDomainEquiv l r x)).2 j) (b j)) →
        ∃ b' : Word grid.bits, ∀ (x : Fin l) (y : Fin r), x.val = y.val →
          grid.rightWord y = grid.leftWord x + b') := by
  have lpos := lifted.1
  have rpos := lifted.2.1
  obtain ⟨q, D, c, hc, hOrig, hBlock, reduced, coreNe, inv, phaseOrder⟩ :=
    exists_twinPhaseData lifted
  have notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
    rw [hOrig]
    exact not_hard_scaled c⁻¹ (inv_ne_zero hc) notHard
  let Lx : Fin l ≃ crossDomains l r 0 := leftDomainEquiv l r
  let Ry : Fin r ≃ crossDomains l r 1 := rightDomainEquiv l r
  have : Nonempty (crossDomains l r 0) := ⟨Lx ⟨0, lpos⟩⟩
  have : Nonempty (crossDomains l r 1) := ⟨Ry ⟨0, rpos⟩⟩
  have sourceOrder : ∀ x y, IsOfFinOrder (SymPlGH.Statement.qbarComplexPhase
      (D.dressedCrossTable 1 x y)) := by
    intro x y
    obtain ⟨i, rfl⟩ := Lx.surjective x
    obtain ⟨j, rfl⟩ := Ry.surjective y
    rw [dressedCrossTable_read, hBlock]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (phaseOrder i j)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, qbarComplexEmbedding.injective ?_⟩
    rw [map_pow, SymPlGH.Statement.qbarComplexPhase_embed, map_one, ← hpow]
    rfl
  obtain ⟨G⟩ : Nonempty D.DressedCoreGridFrame := by
    rcases not_and_or.mp small with hl | hr
    · exact D.nonempty_dressedCoreGridFrame lpos rpos (shore := 0)
        (by rw [card_leftDomain]; omega) reduced coreNe inv notHardD
    · exact D.nonempty_dressedCoreGridFrame lpos rpos (shore := 1)
        (by rw [card_rightDomain]; omega) reduced coreNe inv notHardD
  obtain ⟨T⟩ := G.nonempty_physicalGridTensor reduced coreNe notHardD sourceOrder
  obtain ⟨wL, coordL, wLpos, pairL, momL⟩ :=
    T.exists_uniformShoreGridMoments reduced coreNe notHardD false
  obtain ⟨wR, coordR, wRpos, pairR, momR⟩ :=
    T.exists_uniformShoreGridMoments reduced coreNe notHardD true
  let e := qbarComplexEmbedding
  let leftLabel : Fin l → Fin G.count := fun x => (G.leftCoordinate (Lx x)).1
  let rightLabel : Fin r → Fin G.count := fun y => (G.rightCoordinate (Ry y)).1
  let leftWord : Fin l → Word G.dimension := fun x => cubeWord (G.leftCoordinate (Lx x)).2
  let rightWord : Fin r → Word G.dimension := fun y => cubeWord (G.rightCoordinate (Ry y)).2
  have readL : ∀ x, (coordL (Lx x)).1 = leftLabel x ∧
      (coordL (Lx x)).2.2 = wordToCube (leftWord x) := by
    intro x
    have h := pairL (Lx x)
    refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
    exact ((cubeWord_eq_iff _ _).mp rfl)
  have readR : ∀ y, (coordR (Ry y)).1 = rightLabel y ∧
      (coordR (Ry y)).2.2 = wordToCube (rightWord y) := by
    intro y
    have h := pairR (Ry y)
    refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
    exact ((cubeWord_eq_iff _ _).mp rfl)
  have strict : ∀ ν, e (G.parameter ν : Qbar) ^ 2 ≠ 1 := by
    intro ν h
    apply G.strict ν
    apply e.injective
    rw [map_pow, h, map_one]
  let grid : CrossGrid (complexTable F B) :=
    { classes := G.count
      bits := G.dimension
      leftLabel := leftLabel
      rightLabel := rightLabel
      leftWord := leftWord
      rightWord := rightWord
      leftSize := wL
      rightSize := wR
      leftSize_pos := wLpos
      rightSize_pos := wRpos
      left_card := card_shoreFibre Lx coordL leftLabel leftWord readL
      right_card := card_shoreFibre Ry coordR rightLabel rightWord readR
      scale := F.complexEmbedding c * e (T.scale : Qbar)
      scale_ne_zero := mul_ne_zero ((map_ne_zero _).mpr hc) ((map_ne_zero _).mpr T.scale.ne_zero)
      leftPhase := fun x => e (T.left (Lx x) : Qbar)
      rightPhase := fun y => e (T.right (Ry y) : Qbar)
      leftPhase_torsion := fun x => isTorsion_of_unit (T.leftOrder _)
      rightPhase_torsion := fun y => isTorsion_of_unit (T.rightOrder _)
      core := fun a b => e (T.hadamard a b : Qbar)
      core_torsion := fun a b => isTorsion_of_unit (T.hadamardOrder a b)
      hadamard := by
        have := T.isHadamard.mul_conjTranspose
        rwa [Fintype.card_fin] at this
      coupling := fun ν => e (G.parameter ν : Qbar)
      coupling_ne_zero := fun ν => (map_ne_zero _).mpr (G.parameter ν).ne_zero
      coupling_ne_one := fun ν h => strict ν (by rw [h, one_pow])
      coupling_ne_neg_one := fun ν h => strict ν (by rw [h]; norm_num)
      entry := fun x y => by
        have read := congrArg e (T.read (Lx x) (Ry y))
        rw [dressedCrossTable_read, hBlock] at read
        change F.complexEmbedding (B x y) = _
        have split : F.complexEmbedding (B x y) =
            F.complexEmbedding c * F.complexEmbedding (c⁻¹ * B x y) := by
          rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        rw [split]
        change F.complexEmbedding c * e (F.intoQbar (c⁻¹ * B x y)) = _
        rw [read]
        simp only [map_mul]
        rw [gridFactor_cubeWord]
        ring }
  refine ⟨q, D, c, G, grid, hc, hBlock, reduced, coreNe, ⟨fun m => ?_, fun m => ?_⟩, ?_⟩
  rotate_left 2
  · rintro ⟨b, hb⟩
    refine ⟨cubeWord b, fun x y hxy => ?_⟩
    change cubeWord (G.rightCoordinate (Ry y)).2 = cubeWord (G.leftCoordinate (Lx x)).2 + cubeWord b
    rw [hb x y hxy, cubeWord_xor]
  · obtain ⟨h, law⟩ := momL m
    refine frameInputs_of_law _ h fun a s => ?_
    have eq := fun s => shoreProfile_eq_gridMoment Lx coordL leftLabel leftWord readL
      (T.shoreMomentGauge false) m a s
    change shoreProfile leftLabel leftWord (T.shoreMomentGauge false ∘ Lx) m a s =
      shoreProfile leftLabel leftWord (T.shoreMomentGauge false ∘ Lx) m a 0 * chi h s
    refine (eq s).trans ((law a _).trans ?_)
    rw [character_wordToCube, ← wordToCube_zero]
    congr 1
    exact (eq 0).symm
  · obtain ⟨h, law⟩ := momR m
    refine frameInputs_of_law _ h fun a s => ?_
    have eq := fun s => shoreProfile_eq_gridMoment Ry coordR rightLabel rightWord readR
      (T.shoreMomentGauge true) m a s
    have conjProfile : ∀ s, shoreProfile rightLabel rightWord grid.rightPhase m a s =
        conj (shoreProfile rightLabel rightWord (T.shoreMomentGauge true ∘ Ry) m a s) := by
      intro s
      unfold shoreProfile
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_pow]
      show e (T.right (Ry y) : Qbar) ^ m = (starRingEnd ℂ) (star (e (T.right (Ry y) : Qbar))) ^ m
      rw [Complex.star_def, Complex.conj_conj]
    rw [conjProfile, conjProfile]
    refine (congrArg conj ((eq s).trans (law a _))).trans ?_
    rw [map_mul, Complex.conj_ofReal, character_wordToCube, ← wordToCube_zero]
    congr 1
    exact congrArg conj (eq 0).symm

/-- **The rectangular grid with the character law** at a nonhard lifted sorted edge, in the
form of the probe conclusions. -/
theorem exists_crossGrid_probes (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ G : CrossGrid (complexTable F B), G.Probes := by
  by_cases small : l ≤ 1 ∧ r ≤ 1
  · obtain rfl : l = 1 := by have := lifted.1; omega
    obtain rfl : r = 1 := by have := lifted.2.1; omega
    obtain ⟨G, probes, -⟩ := exists_crossGrid_single (lifted.2.2.1 0 0)
    exact ⟨G, probes⟩
  obtain ⟨-, -, -, -, grid, -, -, -, -, probes, -⟩ := exists_crossGrid_frame lifted notHard small
  exact ⟨grid, probes⟩

end SymPlGH.Structure.Cross

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

/-- **(for Theorem 24.2)**: the sorted grid input. -/
theorem sortedGridInputs : SortedGridInputs := by
  intro l r F B lifted notHard
  exact Cross.exists_crossGrid_probes lifted notHard

end SymPlGH.Assembly
