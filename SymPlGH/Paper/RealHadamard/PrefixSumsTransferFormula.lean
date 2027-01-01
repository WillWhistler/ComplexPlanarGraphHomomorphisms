module

public import SymPlGH.Paper.RealHadamard.PrefixSumsLift
public import SymPlGH.Paper.RealHadamard.PrefixSumsTwins
public import SymPlGH.Paper.RealHadamard.PrefixSumsRecode
public import SymPlGH.Paper.Witnesses.PinnedSorted
public import SymPlGH.Paper.Witnesses.PinnedPrimaryPalette

/-!
# The value of an original edge with partially read colours

For Lemma 49.4, the stages of the spins and of the indices, for an original sorted edge `A` passing the lift
with zero sheet `D` (`SortedLiftData`): every entry is the scale times the two colour phases times
the core entry of the labels times the word factor, and on each shore the moments of the
original colours of a word and a label are the local factor times the zero-word moment of that
label in `D` times the character sign of the word.

* `restricted_formula`: over the colourings agreeing with a read restriction (core label in a
  set, word bits partly read, class index unread), the value is the scale per edge, the local
  factor per vertex, the zero sheet `D` over the colourings with labels in the read sets
  (`sheetSum`), and one Ising sum per bit with the read bits as indicators.
* `sheetSum_eq_zero`: if some vertex has a degree at which every zero-word moment of its shore
  vanishes, the zero sheet sum is zero.
* `twins_formula`: once all words and labels are read, the value over the colourings with
  indices in prescribed sets is the product of the label factors times one twin sum per vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Paper.Formula SymPlGH.Paper.Witnesses
open SymPlGH.TwoSorted
open scoped BigOperators

/-! ### Sums over colourings of two shores -/

section Sums

variable {Vl Vr : Type} [Fintype Vl] [Fintype Vr] [DecidableEq Vl] [DecidableEq Vr]

/-- The colouring of both shores made of one colouring per shore. -/
def sideJoin {X Y : Type} (σL : Vl → X) (σR : Vr → Y) : ∀ v, SideColours (Vl := Vl) (Vr := Vr) X Y v
  | .inl a => σL a
  | .inr b => σR b

theorem sum_sides_std {X Y M : Type} [Fintype X] [Fintype Y] [AddCommMonoid M]
    (F : (∀ v, SideColours (Vl := Vl) (Vr := Vr) X Y v) → M) :
    ∑ σ, F σ = ∑ σL : Vl → X, ∑ σR : Vr → Y, F (sideJoin σL σR) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumPiEquivProdPi _) _ _ fun σ => ?_
  congr 1
  funext v
  cases v <;> rfl

theorem sum_sides {X Y M : Type} [Fintype X] [Fintype Y] [AddCommMonoid M]
    [∀ v, Fintype (SideColours (Vl := Vl) (Vr := Vr) X Y v)]
    (F : (∀ v, SideColours (Vl := Vl) (Vr := Vr) X Y v) → M) :
    ∑ σ, F σ = ∑ σL : Vl → X, ∑ σR : Vr → Y, F (sideJoin σL σR) := by
  rw [← sum_sides_std F]
  congr 1
  exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)

theorem sum_pi_subtype {V : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (P : ∀ v, X v → Prop) [∀ v, DecidablePred (P v)] {M : Type}
    [AddCommMonoid M] (f : (∀ v, X v) → M) :
    ∑ σ : (∀ v, {x // P v x}), f (fun v => (σ v).1) =
      ∑ σ : (∀ v, X v), if ∀ v, P v (σ v) then f σ else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun σ : (∀ v, X v) => ∀ v, P v (σ v))
    (by simp) f]
  exact Fintype.sum_equiv (Equiv.subtypePiEquivPi).symm _ _ fun σ => rfl

end Sums

/-! ### The passing data of an original edge -/

/-- The word factor `∏_j κ_j^{s_j ⊕ u_j}` in a field. -/
def wordFactorIn {K : Type} [Field K] {e : ℕ} (κ : Fin e → K) (s u : Fin e → Bool) : K :=
  ∏ j, if s j = u j then 1 else κ j

/-- The character sign `(-1)^{b · s}` in a field. -/
def wordSignIn {K : Type} [Field K] {e : ℕ} (b s : Fin e → Bool) : K :=
  ∏ j, if b j = true ∧ s j = true then -1 else 1

/-- The zero-word moment `∑_{class y = a} θ_y^d` of a class of a phased block. -/
def zeroMoment {K : Type} [Field K] {n q : ℕ} (cls : Fin n → Fin q) (θ : Fin n → K) (a : Fin q)
    (d : ℕ) : K :=
  ∑ y ∈ Finset.univ.filter (fun y => cls y = a), θ y ^ d

/-- **An original sorted edge passing the lift with zero sheet `D`** (Lemma 20.4 on the original edge, for
Lemma 49.4). Every original colour has a grid word with `e` bits and a
core label among the classes of `D`. An entry of `A` is the scale times the phases of its two
colours times the core entry of `D` at their labels times the word factor. On each shore the
moment of the original colours of label `a` and word `s` at degree `d` is the local factor at
`d` times the zero-word moment of `a` in `D` times the character sign of `s` for the site rule
at `d`. Local factors and site rules are periodic in the degree. -/
structure SortedLiftData (F : ExactFieldPresentation) {l r l' r' q : ℕ} (A : Fin l → Fin r → F.K)
    (D : TwinPhaseCompletionData F l' r' q q) (e : ℕ) where
  left : ShoreLabels l e q
  right : ShoreLabels r e q
  leftPhase : Fin l → F.K
  rightPhase : Fin r → F.K
  scale : F.K
  coupling : Fin e → F.K
  leftFactor : ℕ → F.K
  rightFactor : ℕ → F.K
  leftSite : ℕ → Fin e → Bool
  rightSite : ℕ → Fin e → Bool
  period : ℕ
  period_pos : 0 < period
  leftFactor_mod : ∀ d, leftFactor d = leftFactor (d % period)
  rightFactor_mod : ∀ d, rightFactor d = rightFactor (d % period)
  leftSite_mod : ∀ d, leftSite d = leftSite (d % period)
  rightSite_mod : ∀ d, rightSite d = rightSite (d % period)
  entry : ∀ x y, A x y = scale * leftPhase x * rightPhase y * D.core (left.label x)
      (right.label y) *
    wordFactorIn coupling (left.word x) (right.word y)
  leftMoment : ∀ a s d, (∑ x ∈ Finset.univ.filter (fun x => left.label x = a ∧ left.word x = s),
    leftPhase x ^ d) = leftFactor d * zeroMoment D.leftClass D.leftPhase a d * wordSignIn
        (leftSite d) s
  rightMoment : ∀ a s d, (∑ y ∈ Finset.univ.filter (fun y => right.label y = a ∧ right.word y = s),
    rightPhase y ^ d) = rightFactor d * zeroMoment D.rightClass D.rightPhase a d *
      wordSignIn (rightSite d) s

/-! ### The formula with read restrictions -/

section Formula

variable {F : ExactFieldPresentation} {l r l' r' q e : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)
variable {Vl Vr E : Type} [Fintype Vl] [Fintype Vr] [DecidableEq Vl] [DecidableEq Vr]
  [Fintype E] [DecidableEq E] (srcL : E → Vl) (dstR : E → Vr)

/-- **The zero sheet with read labels**: the value of `D` over the colourings whose classes lie
in the read sets `AL`, `AR`. -/
def sheetSum (D : TwinPhaseCompletionData F l' r' q q) (AL : Vl → Fin q → Prop)
    (AR : Vr → Fin q → Prop)
    [∀ a, DecidablePred (AL a)] [∀ b, DecidablePred (AR b)] : F.K :=
  ∑ τL : Vl → Fin l', ∑ τR : Vr → Fin r',
    if (∀ a, AL a (D.leftClass (τL a))) ∧ (∀ b, AR b (D.rightClass (τR b))) then
      ∏ ε, D.leftPhase (τL (srcL ε)) * D.core (D.leftClass (τL (srcL ε)))
          (D.rightClass (τR (dstR ε))) *
        D.rightPhase (τR (dstR ε))
    else 0

/-- The value of `A` over the colourings of both shores satisfying the restrictions `PL`, `PR`. -/
def restrictedSum (A : Fin l → Fin r → F.K) (PL : Vl → Fin l → Prop) (PR : Vr → Fin r → Prop)
    [∀ a, DecidablePred (PL a)] [∀ b, DecidablePred (PR b)] : F.K :=
  ∑ σL : Vl → Fin l, ∑ σR : Vr → Fin r,
    if (∀ a, PL a (σL a)) ∧ (∀ b, PR b (σR b)) then ∏ ε, A (σL (srcL ε)) (σR (dstR ε)) else 0

/-- The unary weight of bit `j` at a vertex of degree `d` with site rule `site` and read value
`o`: the character sign at an unread bit, and the sign times the indicator at a read one. -/
def readBitWeight (site : ℕ → Fin e → Bool) (d : ℕ) (j : Fin e) (o : Option Bool) (c : Bool) : ℂ :=
  (if site d j = true ∧ c = true then -1 else 1) * readWeight o c

variable {srcL dstR}

theorem map_wordFactorIn (κ : Fin e → F.K) (s u : Fin e → Bool) :
    F.complexEmbedding (wordFactorIn κ s u) = wordFactor
        (fun j => F.complexEmbedding (κ j)) s u := by
  unfold wordFactorIn wordFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem map_wordSignIn (b s : Fin e → Bool) :
    F.complexEmbedding (wordSignIn b s) = wordSign b s := by
  unfold wordSignIn wordSign
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem classMoment_eq_sum {X Cr : Type} [Fintype X] [DecidableEq Cr] (label : X → Cr)
    (word : X → Fin e → Bool) (φ : X → F.K) (a : Cr) (s : Fin e → Bool) (d : ℕ) :
    classMoment label word (fun x => F.complexEmbedding (φ x)) a s d =
      F.complexEmbedding (∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = s),
          φ x ^ d) := by
  rw [map_sum, ← classMoment_eq_of_iff label word _ a s d (fun x => label x = a ∧ word x = s)
    (fun x => Iff.rfl)]
  exact Finset.sum_congr rfl fun x _ => by rw [map_pow]

/-- The local factor of a vertex of either shore. -/
def sideFactor : Vl ⊕ Vr → ℕ → ℂ
  | .inl _ => fun d => F.complexEmbedding (S.leftFactor d)
  | .inr _ => fun d => F.complexEmbedding (S.rightFactor d)

/-- The site rule of a vertex of either shore. -/
def sideSite : Vl ⊕ Vr → ℕ → Fin e → Bool
  | .inl _ => S.leftSite
  | .inr _ => S.rightSite

open Classical in
/-- A sum over the colourings of both shores satisfying a restriction at every vertex. -/
theorem sum_sides_subtype {X Y M : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommMonoid M] (P : ∀ v, SideColours (Vl := Vl) (Vr := Vr) X Y v → Prop)
        (f : (∀ v, SideColours (Vl := Vl) (Vr := Vr) X Y v) → M) :
    ∑ σ : (∀ v, {x // P v x}), f (fun v => (σ v).1) =
      ∑ σL : Vl → X, ∑ σR : Vr → Y,
        if (∀ a, P (.inl a) (σL a)) ∧ (∀ b, P (.inr b) (σR b)) then f (sideJoin σL σR) else 0 := by
  rw [sum_pi_subtype P f, sum_sides]
  refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
  have hiff : (∀ v, P v (sideJoin σL σR v)) ↔
      (∀ a, P (.inl a) (σL a)) ∧ (∀ b, P (.inr b) (σR b)) := by
    refine ⟨fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩, fun h v => ?_⟩
    cases v with
    | inl a => exact h.1 a
    | inr b => exact h.2 b
  exact if_congr hiff rfl rfl

open Classical in
/-- **The value of the original edge with read restrictions** (for Lemma 49.4, the stage of the
spins). Over the colourings of a bipartite multigraph whose colours have core labels in the
read sets `AL`, `AR` and word bits as read in `bL`, `bR`, the value of `A` is the scale per
edge, the local factor per vertex, the zero sheet over the colourings with classes in the read
sets, and one Ising sum per bit whose weight at a vertex is the character sign times the
indicator of the read bit. -/
theorem restricted_formula (AL : Vl → Fin q → Prop) (AR : Vr → Fin q → Prop)
    (bL : Vl → Fin e → Option Bool) (bR : Vr → Fin e → Option Bool) :
    F.complexEmbedding (restrictedSum srcL dstR A
        (fun a x => ReadAgrees S.left.label S.left.word (AL a) (bL a) x)
        (fun b y => ReadAgrees S.right.label S.right.word (AR b) (bR b) y)) =
      F.complexEmbedding S.scale ^ Fintype.card E *
        (∏ v, sideFactor S v ((sideGraph srcL dstR).degree v)) *
        F.complexEmbedding (sheetSum srcL dstR D AL AR) *
        ∏ j, unaryIsingSum (sideGraph srcL dstR) (F.complexEmbedding (S.coupling j))
          (fun v c => readBitWeight (sideSite S v) ((sideGraph srcL dstR).degree v) j
            (Sum.elim bL bR v j) (decide (c = 1))) := by
  classical
  let G := sideGraph (Vl := Vl) (Vr := Vr) srcL dstR
  let X := SideColours (Vl := Vl) (Vr := Vr) (Fin l) (Fin r)
  let Y := SideColours (Vl := Vl) (Vr := Vr) (Fin l') (Fin r')
  let labX : ∀ v, X v → Fin q := sideRec S.left.label S.right.label
  let wordX : ∀ v, X v → Fin e → Bool := sideRec S.left.word S.right.word
  let φ : ∀ v, X v → ℂ := sideRec (fun x => F.complexEmbedding (S.leftPhase x))
    (fun y => F.complexEmbedding (S.rightPhase y))
  let labY : ∀ v, Y v → Fin q := sideRec D.leftClass D.rightClass
  let wordY : ∀ v, Y v → Fin e → Bool := fun _ _ _ => false
  let θ : ∀ v, Y v → ℂ := sideRec (fun x => F.complexEmbedding (D.leftPhase x))
    (fun y => F.complexEmbedding (D.rightPhase y))
  let H : Fin q → Fin q → ℂ := fun a b => F.complexEmbedding (D.core a b)
  let κ : Fin e → ℂ := fun j => F.complexEmbedding (S.coupling j)
  let u : Vl ⊕ Vr → ℕ → Fin e → Bool → ℂ := fun v d j c =>
    if sideSite S v d j = true ∧ c = true then -1 else 1
  let Av : Vl ⊕ Vr → Fin q → Prop := Sum.elim AL AR
  let bits : Vl ⊕ Vr → Fin e → Option Bool := Sum.elim bL bR
  have compare : ∀ v a s d, classMoment (labX v) (wordX v) (φ v) a s d =
      sideFactor S v d * classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d *
        ∏ j, u v d j (s j) := by
    intro v a s d
    have hu : ∀ (site : ℕ → Fin e → Bool), (∏ j,
        (if site d j = true ∧ s j = true then (-1 : ℂ) else 1)) =
        F.complexEmbedding (wordSignIn (site d) s) := fun site => by
      rw [map_wordSignIn]; rfl
    cases v with
    | inl a' =>
      change classMoment S.left.label S.left.word
          (fun x => F.complexEmbedding (S.leftPhase x)) a s d =
        F.complexEmbedding (S.leftFactor d) * classMoment D.leftClass (fun _ _ => false)
          (fun x => F.complexEmbedding (D.leftPhase x)) a (fun _ => false) d *
          ∏ j, (if S.leftSite d j = true ∧ s j = true then (-1 : ℂ) else 1)
      rw [classMoment_eq_sum, classMoment_eq_sum, S.leftMoment, hu]
      simp only [and_true, map_mul]
      rfl
    | inr b' =>
      change classMoment S.right.label S.right.word
          (fun x => F.complexEmbedding (S.rightPhase x)) a s d =
        F.complexEmbedding (S.rightFactor d) * classMoment D.rightClass (fun _ _ => false)
          (fun x => F.complexEmbedding (D.rightPhase x)) a (fun _ => false) d *
          ∏ j, (if S.rightSite d j = true ∧ s j = true then (-1 : ℂ) else 1)
      rw [classMoment_eq_sum, classMoment_eq_sum, S.rightMoment, hu]
      simp only [and_true, map_mul]
      rfl
  have hf := read_dependent_formula G labX wordX φ labY wordY θ (F.complexEmbedding S.scale) 1
    one_ne_zero H κ (sideFactor S) u compare Av bits
  have lhs : (∑ σ : (∀ v, {x : X v // ReadAgrees (labX v) (wordX v) (Av v) (bits v) x}), ∏ ε,
        F.complexEmbedding S.scale * φ _ (σ (G.src ε)).1 * φ _ (σ (G.dst ε)).1 *
        H (labX _ (σ (G.src ε)).1) (labX _ (σ (G.dst ε)).1) *
        wordFactor κ (wordX _ (σ (G.src ε)).1) (wordX _ (σ (G.dst ε)).1)) =
      F.complexEmbedding (restrictedSum srcL dstR A
        (fun a x => ReadAgrees S.left.label S.left.word (AL a) (bL a) x)
        (fun b y => ReadAgrees S.right.label S.right.word (AR b) (bR b) y)) := by
    refine (sum_sides_subtype (fun v x => ReadAgrees (labX v) (wordX v) (Av v) (bits v) x)
      (fun σ => ∏ ε, F.complexEmbedding S.scale * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H (labX _ (σ (G.src ε))) (labX _ (σ (G.dst ε))) *
        wordFactor κ (wordX _ (σ (G.src ε))) (wordX _ (σ (G.dst ε))))).trans ?_
    unfold restrictedSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun σL _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun σR _ => ?_
    rw [apply_ite F.complexEmbedding, map_zero, map_prod]
    refine if_congr Iff.rfl ?_ rfl
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [S.entry, map_mul, map_mul, map_mul, map_mul, map_wordFactorIn]
    rfl
  have sheet : (∑ σ : (∀ v, {y : {y : Y v // ReadAgrees (labY v) (wordY v) (Av v) (fun _ => none) y}
      //
        wordY v y.1 = fun _ => false}), ∏ ε,
        1 * θ _ (σ (G.src ε)).1.1 * θ _ (σ (G.dst ε)).1.1 *
          H (labY _ (σ (G.src ε)).1.1) (labY _ (σ (G.dst ε)).1.1)) =
      F.complexEmbedding (sheetSum srcL dstR D AL AR) := by
    let e1 : ∀ v, ({y : {y : Y v // ReadAgrees (labY v) (wordY v) (Av v) (fun _ => none) y} //
        wordY v y.1 = fun _ => false}) ≃ {y : Y v // Av v (labY v y)} := fun v =>
      { toFun := fun y => ⟨y.1.1, y.1.2.1⟩
        invFun := fun y => ⟨⟨y.1, y.2, fun _ _ h => by simp at h⟩, rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Fintype.sum_equiv (Equiv.piCongrRight e1) _ (fun σ => ∏ ε,
        1 * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
          H (labY _ (σ (G.src ε)).1) (labY _ (σ (G.dst ε)).1)) (fun σ => rfl)).trans ?_
    refine (sum_sides_subtype (fun v y => Av v (labY v y)) (fun σ => ∏ ε,
        1 * θ _ (σ (G.src ε)) * θ _ (σ (G.dst ε)) *
          H (labY _ (σ (G.src ε))) (labY _ (σ (G.dst ε))))).trans ?_
    unfold sheetSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun τL _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun τR _ => ?_
    rw [apply_ite F.complexEmbedding, map_zero, map_prod]
    refine if_congr Iff.rfl ?_ rfl
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [map_mul, map_mul, one_mul]
    change F.complexEmbedding (D.leftPhase (τL (srcL ε))) * F.complexEmbedding
        (D.rightPhase (τR (dstR ε))) *
      F.complexEmbedding (D.core (D.leftClass (τL (srcL ε))) (D.rightClass (τR (dstR ε)))) = _
    ring
  rw [← lhs, hf, sheet, div_one]
  rfl

end Formula

end SymPlGH.Paper.RealHadamard
