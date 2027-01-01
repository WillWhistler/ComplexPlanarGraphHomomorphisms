module

public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Paper.Section13StepsFamilySingle
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Paper.Section13StepsFamilyClosure
public import SymPlGH.Paper.Section13StepsBimoduleMaps
public import SymPlGH.Paper.Section13StepsWedderburnMatrices
public import SymPlGH.Paper.Section13StepsWedderburnFunctions

/-!
# Lemma 13.29: a family of label wires, as one statement

Let `F` be a family of label wires (`CodeFamily σ`) with passages as in Lemma 13.17, the slots of the
list wire listed by `sort`, each wire `L_s` with as many numbers as labels (`full`), and `R` the
orthonormal coordinates of the algebra of numberings `N` of the family. `FamilyNumbering R full`
collects the clauses (a)–(f) of Lemma 13.29, each field one statement of the lemma for the family;
`family_numbering` proves them all.

* (a) the algebra: `a_directSum`, `a_gamma_hom`, `a_comm_iff`, `a_functions`;
* (b) adjoining: `b_listPass`, `b_numbers`, `b_numberedWires`, `b_exchange`, `b_carrierMap`;
* (c) numbered wires: `c_beta_rightAction`, `c_beta_adjoint_actions`, `c_word_actions`,
  `c_numMap_commutes`;
* (d) decompositions: `d_parts`, `d_parts_commute`, `d_criterion`, `d_single`;
* (e) closures: `e_closure`;
* (f) the tree: `f_tree`, `f_bimoduleMaps`, `f_renumberings`, `f_restriction`.

`fam_gamma_hom` is the statement that the maps `γ^{(s)}_j` are homomorphisms, and
`StepsFamilyNumbering.fam_beta2_exchange` is the display of (b) under an ASCII name.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.StepsFamilyNumbering

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **Lemma 13.29(b), the display**: passing `L_s` through `L_t` exchanges the numbered wires,
`β^{(t,s)}_{j'j} (1 ⊗ P_{st}) = β^{(s,t)}_{jj'}`. -/
theorem fam_beta2_exchange (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s t : σ)
    (j : Fin (F.slotCount sort s)) (j' : Fin (F.slotCount sort t)) :
    (famWires R full).beta₂ t s j' j * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ F.cross s t) =
      (famWires R full).beta₂ s t j j' :=
  fam_beta₂_exchange R full s t j j'

end SymPlGH.Paper.StepsFamilyNumbering

namespace SymPlGH.Paper.FamilyOfLabelWires

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsFamilyNumbering
open SymPlGH.Paper.StepsFamilyTree SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsFamilyClosure
open SymPlGH.Paper.StepsBimoduleMaps SymPlGH.Paper.StepsWedderburn SymPlGH.Paper.StepsWedderburnExchange
open SymPlGH.Paper.StepsWedderburnFunctions SymPlGH.Paper.OneRestriction SymPlGH.Paper.Renumberings
open scoped Matrix Kronecker ComplexOrder

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ}

/-- The product of `N` is bilinear: on two linear combinations it is the double sum. -/
theorem NumAlg_mul_sum {K ι : Type} [Fintype K] [DecidableEq K] [Fintype ι] (A : NumAlg K)
    (c d : ι → ℂ) (x y : ι → K → ℂ) :
    A.mul (∑ a, c a • x a) (∑ b, d b • y b) = ∑ a, ∑ b, (c a * d b) • A.mul (x a) (y b) := by
  let B : (K → ℂ) →ₗ[ℂ] (K → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.mk₂ ℂ A.mul
    (fun x x' y => by
      funext t; simp only [NumAlg.mul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      funext t; simp only [NumAlg.mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun x y y' => by
      funext t; simp only [NumAlg.mul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      funext t; simp only [NumAlg.mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hB : ∀ x y, A.mul x y = B x y := fun _ _ => rfl
  rw [hB]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul,
    ← hB]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- **Lemma 13.29(a), the maps `γ` are homomorphisms**: the map `γ^{(s)}_j`, extended linearly from
the labels of `L_s`, carries the product of the label wire (`e_a e_b = [a = b] e_a`, the adjoint of
its copying tensor) to the product of `N`, and its vector `1 = ∑_a e_a` to the unit `1_N`. -/
theorem fam_gamma_hom (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (s : σ) (j : Fin (F.slotCount sort s)) :
    ∃ g : (F.X s → ℂ) →ₗ[ℂ] (Fin k → ℂ),
      (∀ a, g (Pi.single a 1) = (famWires R full).γ s j a) ∧
      (∀ v w, g (v * w) = (famAlg R).mul (g v) (g w)) ∧ g 1 = (famAlg R).u := by
  classical
  let γ := (famWires R full).γ s j
  let g : (F.X s → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun v => ∑ a, v a • γ a
      map_add' := fun v w => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have gApply : ∀ v, g v = ∑ a, v a • γ a := fun _ => rfl
  refine ⟨g, fun a => ?_, fun v w => ?_, ?_⟩
  · rw [gApply, Finset.sum_eq_single a]
    · simp [γ]
    · intro b _ hb; simp [hb]
    · simp
  · rw [gApply, gApply, gApply, NumAlg_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [(famWires R full).mul_same, ite_eq_left_iff.mpr (fun h => absurd rfl h), Pi.mul_apply, mul_smul]
    · intro b _ hb
      rw [(famWires R full).mul_same, if_neg (Ne.symm hb), smul_zero]
    · simp
  · rw [gApply]
    simp only [Pi.one_apply, one_smul]
    exact (famWires R full).sum_x s j

/-- **Lemma 13.29 (a family of label wires)**, clauses (a)–(f): everything proved in Sections 13.7
to 13.9 for one label wire holds for the family, with tuples of numberings and of renumberings in
the place of numberings and renumberings. -/
structure FamilyNumbering (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : Prop where
  /-- With its product, `N` is a direct sum of full matrix algebras with the unit `1_N`. -/
  a_directSum : ∃ W : Wedderburn (StepsFamilyNumbering.famAlg R),
        (∀ M M', (W.algEquiv (M * M')).1 =
          (StepsFamilyNumbering.famAlg R).mul (W.algEquiv M).1 (W.algEquiv M').1) ∧
          (W.algEquiv 1).1 = (StepsFamilyNumbering.famAlg R).u
  /-- The maps `γ^{(s)}_j : L_s → N` are homomorphisms: extended linearly from the labels, they carry the product of the labels (`e_a e_b = [a = b] e_a`) to the product of `N` and `1 = ∑_a e_a` to the unit. -/
  a_gamma_hom : ∀ (s : σ) (j : Fin (F.slotCount sort s)), ∃ g : (F.X s → ℂ) →ₗ[ℂ] (Fin k → ℂ),
      (∀ a, g (Pi.single a 1) = (famWires R full).γ s j a) ∧
      (∀ v w, g (v * w) = (famAlg R).mul (g v) (g w)) ∧ g 1 = (famAlg R).u
  /-- `N` is commutative if and only if every passage `P_{st}` is the exchange of the basis vectors. -/
  a_comm_iff : (∀ x y : Fin k → ℂ, (famAlg R).mul x y = (famAlg R).mul y x) ↔
        ∀ s t, IsExchange (F.cross s t)
  /-- Then `N` is the algebra of the functions on the numberings of the family. -/
  a_functions : ∀ (hX : ∀ s t, IsExchange (F.cross s t)),
      ∃ Φ : (Numberings F sort → ℂ) ≃ₗ[ℂ] (Fin k → ℂ),
        (∀ f g, Φ (f * g) = (famAlg R).mul (Φ f) (Φ g)) ∧ Φ 1 = (famAlg R).u ∧
          ∀ s j a, Φ (fun x => if x.1 (F.slotAt sort s j) = ⟨s, a⟩ then 1 else 0) =
            (famWires R full).γ s j a
  /-- A numbering of the family is adjoined to every carrier `Y` of the family with the clauses (a) and (b) of Lemma 13.19: the passage of the list wire through `Y`, restricted to `N`, is unitary on `N`, carries `1_N` across, respects the product of `N`, and carries `γ^{(s)}_j(v)` across as the wire `L_s` passes `Y`, keeping the number. -/
  b_listPass : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y),
      ∃ L : ListPass (famAlg R) (famWires R full) id (fun _ => Equiv.refl _) (fun _ j => j) Y,
        L.Pn = F.compPass P sort R.ι ∧ L.p = fun s => P.pass s
  /-- Clause (b) of Lemma 13.19 for each wire `L_s` and its numbers: the images of two numbers are orthogonal, `γ_j(e_a) γ_{j'}(e_a) = [j = j'] γ_j(e_a)`, and `∑_j γ_j(e_a) = 1_N`; and on the labels `γ_j(e_a) γ_j(e_b) = [a = b] γ_j(e_a)`, `∑_a γ_j(e_a) = 1_N`. -/
  b_numbers : (∀ s j j' x, (famAlg R).mul ((famWires R full).γ s j x) ((famWires R full).γ s j' x) =
        if j = j' then (famWires R full).γ s j x else 0) ∧
      (∀ s x, ∑ j, (famWires R full).γ s j x = (famAlg R).u) ∧
      (∀ s j x x', (famAlg R).mul ((famWires R full).γ s j x) ((famWires R full).γ s j x') =
        if x = x' then (famWires R full).γ s j x else 0) ∧
      (∀ s j, ∑ x, (famWires R full).γ s j x = (famAlg R).u)
  /-- With a numbering adjoined, `L_s` is the sum of its `|L_s|` numbered wires: the maps `β^{(s)}_j` together form a unitary from `N ⊗ L_s` onto the direct sum of `|L_s|` copies of `N`, commuting with the left action. -/
  b_numberedWires : (∀ (s : σ) (j j' : Fin (F.slotCount sort s)),
        (famWires R full).beta s j * ((famWires R full).beta s j')ᴴ = if j = j' then (famAlg R).O else 0) ∧
      (∀ s : σ, ∑ j, ((famWires R full).beta s j)ᴴ * (famWires R full).beta s j =
        (famAlg R).O ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) ∧
      (∀ (s : σ) (j : Fin (F.slotCount sort s)) (w : Fin k → ℂ),
        (famWires R full).beta s j * (famAlg R).lact w = leftMulM (famAlg R).m w * (famWires R full).beta s j)
  /-- For every pair of wires the passage exchanges the numbered wires, `β^{(t,s)}_{j'j}(1 ⊗ P_{st}) = β^{(s,t)}_{jj'}`. -/
  b_exchange : ∀ (s t : σ) (j : Fin (F.slotCount sort s)) (j' : Fin (F.slotCount sort t)),
      (famWires R full).beta₂ t s j' j * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ F.cross s t) =
        (famWires R full).beta₂ s t j j'
  /-- Clause (d) of Lemma 13.19: a map of carriers that commutes with the passages of the wires of the family commutes, tensored with `1_N`, with both actions. -/
  b_carrierMap : ∀ {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (P : F.Carrier Y) (Q : F.Carrier Y') (f : Matrix Y' Y ℂ) (hf : CodeFamily.Carrier.Hom P Q f) (w : Fin k → ℂ),
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (famAlg R).lact w =
          (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ∧
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (famAlg R).ract (F.compPass P sort R.ι) w =
          (famAlg R).ract (F.compPass Q sort R.ι) w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)
  /-- The maps `β` commute with the right action of `N` (Lemma 13.20). -/
  c_beta_rightAction : ∀ (s : σ) (j : Fin (F.slotCount sort s)) (w : Fin k → ℂ) (hw : (famAlg R).InNum w),
      (famWires R full).beta s j * (famAlg R).ract (F.compPass (F.lineCarrier s) sort R.ι) w =
        rightMulM (famAlg R).m w * (famWires R full).beta s j
  /-- The adjoints of the maps `β` commute with both actions of `N` (Lemma 13.20). -/
  c_beta_adjoint_actions : ∀ (s : σ) (j : Fin (F.slotCount sort s)) (w : Fin k → ℂ) (hw : (famAlg R).InNum w),
      (famAlg R).lact w * ((famWires R full).beta s j)ᴴ =
          ((famWires R full).beta s j)ᴴ * leftMulM (famAlg R).m w ∧
        (famAlg R).ract (F.compPass (F.lineCarrier s) sort R.ι) w * ((famWires R full).beta s j)ᴴ =
          ((famWires R full).beta s j)ᴴ * rightMulM (famAlg R).m w
  /-- For a word of numbered wires of any of the wires of the family, `β_J` and its adjoint commute with both actions (Lemma 13.21(a)). -/
  c_word_actions : ∀ (x : Leg F sort) (r : List (Leg F sort)) (w : Fin k → ℂ) (hw : (famAlg R).InNum w),
      (wordBeta R full x r * (famAlg R).lact w = leftMulM (famAlg R).m w * wordBeta R full x r ∧
        wordBeta R full x r * (famAlg R).ract (F.compPass (WordC F sort x r) sort R.ι) w =
          rightMulM (famAlg R).m w * wordBeta R full x r) ∧
      ((famAlg R).lact w * wordBetaAdj R full x r = wordBetaAdj R full x r * leftMulM (famAlg R).m w ∧
        (famAlg R).ract (F.compPass (WordC F sort x r) sort R.ι) w * wordBetaAdj R full x r =
          wordBetaAdj R full x r * rightMulM (famAlg R).m w)
  /-- A realisable map that commutes with the passages, taken with chosen numbered wires at its label legs, commutes with both actions (Lemma 13.21(b)). -/
  c_numMap_commutes : ∀ (x : Leg F sort) (r : List (Leg F sort)) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (P : F.Carrier X) (Q : F.Carrier Y) (t : Matrix Y (WordT F sort x r × X) ℂ) (ht : CodeFamily.Carrier.Hom ((WordC F sort x r).tensor P) Q t),
      (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass Q sort R.ι)
        (numMap (wordBetaAdj R full x r) t)
  /-- A decomposition of a carrier by one of the wires `L_s` has its `|L_s|` numbered parts: projections, pairwise orthogonal, of sum `1`. -/
  d_parts : ∀ (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y] (θ : Matrix Y (F.X s × Y) ℂ) (herm : ∀ a, (NumWires.decQ θ a).IsHermitian) (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a) (sum : ∑ a, NumWires.decQ θ a = 1),
      (∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
        (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
        (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
          if j = j' then (famWires R full).Theta θ j else 0) ∧
        ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ)
  /-- The numbered parts of a decomposition that commutes with the passages commute with both actions. -/
  d_parts_commute : ∀ (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ) (j : Fin (F.slotCount sort s)),
      (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) ((famWires R full).Theta θ j)
  /-- The criterion of Lemma 13.22 for a carried decomposition. -/
  d_criterion : ∀ (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ) (θ' : Matrix Y (Y × F.X s) ℂ) (passes' : ∀ a b, passageBlock (P.pass s) a b * θ' = θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b) (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian) (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) = Matrix.of fun y y' => θ' y (y', a)) (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1) (hθθ' : θ = θ' * P.pass s),
      (famWires R full).IsCarried (F.compPass P sort R.ι) θ (fun a => Matrix.of fun y y' => θ' y (y', a)) ∧
        ∀ j, F.compPass P sort R.ι * (famWires R full).Theta θ j * (F.compPass P sort R.ι)ᴴ =
          ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ
            (leftMulM (famAlg R).m ((famWires R full).γ s j a) * (famAlg R).O)
  /-- Under the hypotheses of Lemma 13.23 the numbered parts are single. -/
  d_single : ∀ (W : Wedderburn (famAlg R)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ) (herm : ∀ a, (NumWires.decQ θ a).IsHermitian) (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a) (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1) (Q' : F.X s → Matrix Y Y ℂ) (carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q') (rank' : ∀ a, (Q' a).rank ≤ 1),
      ((∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
        (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
        (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
          if j = j' then (famWires R full).Theta θ j else 0) ∧
        ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
      ∀ j, IsSingle (famAlg R) W (F.compPass P sort R.ι)
        (LinearMap.range ((famWires R full).Theta θ j).mulVecLin)
  /-- The closure of a map that commutes with both actions is an element of the centre of `N`, with the trace formula and the positivity of Lemma 13.24. -/
  e_closure : ∀ (t : σ) (T : Matrix (Fin k × F.X t) (Fin k × F.X t) ℂ) (hT : (famAlg R).Commutes (F.compPass (F.lineCarrier t) sort R.ι) (F.compPass (F.lineCarrier t) sort R.ι) T),
      (famAlg R).IsCentralNum (closedN T *ᵥ (famAlg R).u) ∧
        closedN T = leftMulM (famAlg R).m (closedN T *ᵥ (famAlg R).u) * (famAlg R).O ∧
        (∀ k', (famAlg R).IsCentralNum k' →
          (T * (famAlg R).lact k').trace =
            (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace) ∧
        (T.PosSemidef → ∀ k', IsCentralProjN (famAlg R) k' →
          0 ≤ (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace ∧
          ((leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace = 0 →
            T * (famAlg R).lact k' = 0))
  /-- Completions compose along the renumbering tree (Lemma 13.25). -/
  f_tree : ∀ {Y V Y'' X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (P : F.Carrier Y) (Q : F.Carrier V) (Q'' : F.Carrier Y'') (PX : F.Carrier X) (PX' : F.Carrier X') (f : Matrix V Y ℂ) (q : Matrix Y'' V ℂ) (f' : Matrix X' X ℂ),
      let A := famRegAlg R
      let PY := famRefPass R P
      let PV := famRefPass R Q
      -- (a)
      ((∀ x : Fin k → ℂ, completion A PY PV f * edgeLeftAct A x =
          (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * completion A PY PV f) ∧
        (∀ z : Fin k → ℂ, completion A PY PV f * edgeRightAct A PY z =
          numberedRightAct A PV z * completion A PY PV f) ∧
        completion A PY PV f * edgeUnits A = unitCols A * f ∧
        (∀ T : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
          (∀ x : Fin k → ℂ, T * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * T) →
          (∀ z : Fin k → ℂ, T * edgeRightAct A PY z = numberedRightAct A PV z * T) →
          T * edgeUnits A = unitCols A * f → T = completion A PY PV f) ∧
        (PV.c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * PY.c →
          completion A PY PV f = Matrix.of fun p r => A.mul p.1 r.1 * f p.2 r.2)) ∧
      -- (b)
      (completion A PY (famRefPass R Q'') (q * f) =
          compNode A (completion A PV (famRefPass R Q'') q) (completion A PY PV f) ∧
        ∀ (i : Fin k) (y'' : Y'') (a b : Fin k) (y : Y),
          completion A PY (famRefPass R Q'') (q * f) (i, y'') ((a, b), y) =
            ∑ t, ∑ v : V, completion A PV (famRefPass R Q'') q (i, y'') ((a, t), v) *
              ∑ u, A.unit u * completion A PY PV f (t, v) ((u, b), y)) ∧
      -- (c)
      completion A (famRefPass R (P.tensor PX)) (famRefPass R (Q.tensor PX')) (f ⊗ₖ f') =
        tensorNode A PY (completion A PY PV f) (completion A (famRefPass R PX) (famRefPass R PX') f') ∧
      -- (d)
      (∀ (z : Matrix Unit Unit ℂ) (i a b : Fin k),
        completion A (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) z (i, ()) ((a, b), ()) =
          z () () * A.mul i (a, b))
  /-- Maps with a numbering adjoined have the product `⊗_N` (Lemma 13.26). -/
  f_bimoduleMaps : ∀ {Y Y' Y'' X X' X'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] (P : F.Carrier Y) (P' : F.Carrier Y') (P'' : F.Carrier Y'') (Q : F.Carrier X) (Q' : F.Carrier X') (Q'' : F.Carrier X'') (T : Matrix (Fin k × Y') (Fin k × Y) ℂ) (T' : Matrix (Fin k × X') (Fin k × X) ℂ) (hT : IsBimod (famRegAlg R) (famRefPass R P) (famRefPass R P') T) (hT' : IsBimod (famRegAlg R) (famRefPass R Q) (famRefPass R Q') T'),
      -- (a)
      (∃! S : Matrix (Fin k × (Y' × X')) (Fin k × (Y × X)) ℂ,
        ∀ v v', S *ᵥ relTensorP (famRegAlg R) (famRefPass R P) v v' = relTensorP (famRegAlg R) (famRefPass R P') (T *ᵥ v) (T' *ᵥ v')) ∧
      -- (b)
      IsBimod (famRegAlg R) ((famRefPass R P).cable (famRefPass R Q)) ((famRefPass R P').cable (famRefPass R Q')) (bimTensor (famRefPass R P) T T') ∧
      -- (c)
      (∀ (S : Matrix (Fin k × Y'') (Fin k × Y') ℂ) (S' : Matrix (Fin k × X'') (Fin k × X') ℂ),
        IsBimod (famRegAlg R) (famRefPass R P') (famRefPass R P'') S → IsBimod (famRegAlg R) (famRefPass R Q') (famRefPass R Q'') S' →
          bimTensor (famRefPass R P) (S * T) (S' * T') = bimTensor (famRefPass R P') S S' * bimTensor (famRefPass R P) T T') ∧
      bimTensor (famRefPass R P) (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) (1 : Matrix (Fin k × X) (Fin k × X) ℂ) = 1 ∧
      (∀ (T'' : Matrix (Fin k × Y'') (Fin k × X'') ℂ), IsBimod (famRegAlg R) (famRefPass R Q'') (famRefPass R P'') T'' →
        (bimTensor ((famRefPass R P).cable (famRefPass R Q)) (bimTensor (famRefPass R P) T T') T'').submatrix (reassoc Y' X' Y'')
            (reassoc Y X X'') = bimTensor (famRefPass R P) T (bimTensor (famRefPass R Q) T' T'')) ∧
      IsBimod (famRegAlg R) (famRefPass R P') (famRefPass R P) Tᴴ ∧ IsBimod (famRegAlg R) (famRefPass R Q') (famRefPass R Q) T'ᴴ ∧
      (bimTensor (famRefPass R P) T T')ᴴ = bimTensor (famRefPass R P') Tᴴ T'ᴴ ∧
      -- (d)
      (∀ T₀ : Matrix (Fin k × Unit) (Fin k × Unit) ℂ,
        IsBimod (famRegAlg R) (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) T₀ ↔
          ∃ c : Fin k → ℂ, leftMulR (famRegAlg R) c = rightMulR (famRegAlg R) c ∧ T₀ = leftMulR (famRegAlg R) c ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∧
      -- (e)
      (∀ (f : Matrix Y' Y ℂ) (f' : Matrix X' X ℂ),
        bimTensor (famRefPass R P) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f') =
          (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (f ⊗ₖ f'))
  /-- An edge is the direct sum of its components over the renumberings of the family, with the five clauses of Lemma 13.27, the comparisons made for each number of each wire. -/
  f_renumberings : -- (a)
      (∀ g h, F.compPi sort R.ι R.α g * (F.compPi sort R.ι R.α h)ᴴ = if g = h then 1 else 0) ∧
      ∑ g, (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g = 1 ∧
      (∀ g h, resQ R g * resQ R h = if g = h then resQ R g else 0) ∧ (∀ g, (resQ R g)ᴴ = resQ R g) ∧
      -- (b)
      (∀ g (i a b c : Fin k), ∑ t, F.compPi sort R.ι R.α g i (t, c) * F.compMulOf sort R.ι t (a, b) =
        ∑ t, F.compMulOf sort R.ι i (a, t) * F.compPi sort R.ι R.α g t (b, c)) ∧
      (∀ g (i a b c : Fin k), ∑ t, F.compPi sort R.ι R.α g i (a, t) * F.compMulOf sort R.ι t (b, c) =
        ∑ t, ∑ s, F.compMulOf sort R.ι i (t, s) * F.compPi sort R.ι R.α g t (a, b) * R.α g s c) ∧
      (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) g,
        F.compPass P sort R.ι * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * F.compPass P sort R.ι) ∧
      -- (c)
      (∀ g h k', k' ≠ g * h →
        branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h *
          (F.compPi sort R.ι R.α k')ᴴ = 0) ∧
      -- (d)
      (∀ g j, F.compPi sort R.ι R.α g * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ slotMat F sort R j) =
        slotBeta F sort R (slotPerm sort g j)) ∧
      -- (e)
      (∀ j i, comparison R j i = ∑ g ∈ Finset.univ.filter (fun g : SlotPerm (F.slotCount sort) =>
        slotPerm sort g i = j), resQ R g) ∧
      (∀ g, resQ R g = (List.ofFn fun i => comparison R (slotPerm sort g i) i).prod)
  /-- One restriction at the root restricts every list of the family to numberings (Lemma 13.28). -/
  f_restriction : ∀ {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] (P : F.Carrier Y) (Q : F.Carrier V) (f : Matrix V Y ℂ),
      let p := R.ι * R.ιᴴ
      let fl := completion (frameRegAlg (F := F) (sort := sort)) (frameRefPass P) (frameRefPass Q) f
      F.frameMul sort * (p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) = p * F.frameMul sort ∧
      F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) = p * F.frameMul sort ∧
      (∀ {Z : Type} [Fintype Z] [DecidableEq Z] (PZ : F.Carrier Z),
        F.framePassage PZ sort * (p ⊗ₖ (1 : Matrix Z Z ℂ)) =
          ((1 : Matrix Z Z ℂ) ⊗ₖ p) * F.framePassage PZ sort) ∧
      fl * ((p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (p ⊗ₖ (1 : Matrix V V ℂ)) * fl ∧
      (p ⊗ₖ (1 : Matrix V V ℂ)) * fl =
        fl * (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
      (R.ιᴴ ⊗ₖ (1 : Matrix V V ℂ)) * ((p ⊗ₖ (1 : Matrix V V ℂ)) * fl) *
          ((R.ι ⊗ₖ R.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f

/-- **Lemma 13.29**, all clauses (a)–(f), for a family of label wires with as many numbers as labels
in each wire. -/
theorem family_numbering (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : FamilyNumbering R full where
  a_directSum := StepsWedderburn.famAlg_directSum R
  a_gamma_hom := fam_gamma_hom R full
  a_comm_iff := StepsWedderburnExchange.famAlg_comm_iff R full
  a_functions := StepsWedderburnFunctions.famAlg_functions R full
  b_listPass := fun P => ⟨famPass R full P, rfl, rfl⟩
  b_numbers := ⟨(famWires R full).mul_point, (famWires R full).sum_j, (famWires R full).mul_same, (famWires R full).sum_x⟩
  b_numberedWires := ⟨(famWires R full).beta_mul_adjoint, (famWires R full).sum_beta_adjoint_mul, (famWires R full).beta_leftAction⟩
  b_exchange := fam_beta₂_exchange R full
  b_carrierMap := fam_carrierMap R
  c_beta_rightAction := fam_beta_rightAction R full
  c_beta_adjoint_actions := fam_beta_adjoint_actions R full
  c_word_actions := fam_wordBeta_actions R full
  c_numMap_commutes := fam_numMap_commutes R full
  d_parts := fam_Theta_parts R full
  d_parts_commute := fam_Theta_commutes R full
  d_criterion := fam_criterion R full
  d_single := StepsFamilySingle.fam_numberedParts_single R full
  e_closure := StepsFamilyClosure.fam_closure R
  f_tree := StepsFamilyTree.fam_tree R
  f_bimoduleMaps := StepsBimoduleMaps.fam_bimoduleMaps R
  f_renumberings := StepsFamilyTree.fam_renumberings R full
  f_restriction := StepsFamilyTree.fam_restriction R

end SymPlGH.Paper.FamilyOfLabelWires
