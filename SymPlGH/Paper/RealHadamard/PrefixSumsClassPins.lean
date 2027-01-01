module

public import SymPlGH.Paper.RealHadamard.PrefixSumsTransferFormula

/-!
# The zero sheet with read classes

For Lemma 49.4: the stage of the odd core coordinates. The zero sheet `D` is a phased block: its entry is the
phase of each colour times the core entry of the two classes. Over the colourings with
restricted colours, the sum regroups by the class labels: per labelling, the core product
times one twin sum per vertex (`sheetPhys_eq_labels`). Hence

* if some vertex has a degree at which every zero-word moment of its shore vanishes, the sheet
  sum is zero whatever is read (`sheetSum_eq_zero`);
* reading the class `c` of a vertex is the same, up to the factor `m_c(d) / θ_y^d`, as pinning
  the vertex to one colour `y` of class `c` (`sheetPhys_classPin`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.Witnesses SymPlGH.TwoSorted
open scoped BigOperators

variable {F : ExactFieldPresentation} {l' r' q : ℕ} (D : TwinPhaseCompletionData F l' r' q q)
variable {Vl Vr E : Type} [Fintype Vl] [Fintype Vr] [DecidableEq Vl] [DecidableEq Vr]
  [Fintype E] [DecidableEq E] (srcL : E → Vl) (dstR : E → Vr)

theorem degree_eq_degree {V E' : Type} [Fintype E'] [DecidableEq V] (G : MultiGraph V E') (v : V) :
    degree G v = G.degree v := by
  unfold degree MultiGraph.degree
  congr 1 <;> exact Finset.card_bij (fun e _ => e) (by simp) (by simp) (by simp)

open Classical in
/-- The zero sheet over the colourings whose colours satisfy `PL`, `PR`. -/
def sheetPhys (PL : Vl → Fin l' → Prop) (PR : Vr → Fin r' → Prop) : F.K :=
  ∑ τL : Vl → Fin l', ∑ τR : Vr → Fin r',
    if (∀ a, PL a (τL a)) ∧ (∀ b, PR b (τR b)) then
      ∏ ε, D.leftPhase (τL (srcL ε)) * D.core (D.leftClass (τL (srcL ε)))
          (D.rightClass (τR (dstR ε))) *
        D.rightPhase (τR (dstR ε))
    else 0

omit [DecidableEq E] in
theorem sheetSum_eq_sheetPhys (AL : Vl → Fin q → Prop) (AR : Vr → Fin q → Prop)
    [∀ a, DecidablePred (AL a)] [∀ b, DecidablePred (AR b)] :
    sheetSum srcL dstR D AL AR =
      sheetPhys D srcL dstR (fun a y => AL a (D.leftClass y))
          (fun b y => AR b (D.rightClass y)) := by
  unfold sheetSum sheetPhys
  refine Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun τR _ => ?_
  split_ifs <;> rfl

omit [DecidableEq E] in
open Classical in
/-- **The zero sheet regrouped by class labels**: a sum over the labellings of the core
product times, at every vertex, the twin sum of the phases to the degree over its admissible
colours of that class. -/
theorem sheetPhys_eq_labels (PL : Vl → Fin l' → Prop) (PR : Vr → Fin r' → Prop) :
    sheetPhys D srcL dstR PL PR =
      ∑ labL : Vl → Fin q, ∑ labR : Vr → Fin q,
        (∏ ε, D.core (labL (srcL ε)) (labR (dstR ε))) *
          ((∏ a, ∑ y ∈ Finset.univ.filter (fun y => PL a y ∧ D.leftClass y = labL a),
              D.leftPhase y ^ (sideGraph srcL dstR).degree (.inl a)) *
            ∏ b, ∑ y ∈ Finset.univ.filter (fun y => PR b y ∧ D.rightClass y = labR b),
              D.rightPhase y ^ (sideGraph srcL dstR).degree (.inr b)) := by
  classical
  let G := sideGraph (Vl := Vl) (Vr := Vr) srcL dstR
  let Xc := SideColours (Vl := Vl) (Vr := Vr) (Fin l') (Fin r')
  let ℓ : ∀ v, Xc v → Fin q := sideRec D.leftClass D.rightClass
  let φ : ∀ v, Xc v → F.K := sideRec D.leftPhase D.rightPhase
  let P : ∀ v, Xc v → Prop := fun v => match v with
    | .inl a => PL a
    | .inr b => PR b
  let Sv : ∀ v, Finset (Xc v) := fun v => Finset.univ.filter (P v)
  let f : (∀ v, Xc v) → F.K := fun σ =>
    ∏ ε, D.core (ℓ _ (σ (G.src ε))) (ℓ _ (σ (G.dst ε))) * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε))
  -- the sheet sum as a sum over one colouring of all vertices
  have h1 : sheetPhys D srcL dstR PL PR = ∑ σ ∈ Fintype.piFinset Sv, f σ := by
    rw [show (Fintype.piFinset Sv) = Finset.univ.filter (fun σ : (∀ v, Xc v) => ∀ v, P v (σ v)) by
      ext σ; simp [Sv, Fintype.mem_piFinset]]
    rw [Finset.sum_filter, sum_sides]
    unfold sheetPhys
    refine Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun τR _ => ?_
    have hiff : (∀ v, P v (sideJoin τL τR v)) ↔ (∀ a, PL a (τL a)) ∧ ∀ b, PR b (τR b) := by
      refine ⟨fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩, fun h v => ?_⟩
      cases v with
      | inl a => exact h.1 a
      | inr b => exact h.2 b
    refine (if_congr hiff ?_ rfl).symm
    refine Finset.prod_congr rfl fun ε _ => ?_
    change D.core (D.leftClass (τL (srcL ε))) (D.rightClass (τR (dstR ε))) *
        D.leftPhase (τL (srcL ε)) * D.rightPhase (τR (dstR ε)) =
      D.leftPhase (τL (srcL ε)) * D.core (D.leftClass (τL (srcL ε))) (D.rightClass (τR (dstR ε))) *
        D.rightPhase (τR (dstR ε))
    ring
  -- regroup by labels
  have h2 : ∑ σ ∈ Fintype.piFinset Sv, f σ =
      ∑ lab : (∀ v : Vl ⊕ Vr, Fin q), ∑ σ ∈ Fintype.piFinset
          (fun v => (Sv v).filter fun x => ℓ v x = lab v),
        f σ := by
    rw [← Finset.sum_fiberwise (Fintype.piFinset Sv) (fun σ v => ℓ v (σ v)) f]
    refine Finset.sum_congr rfl fun lab _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩⟩
  rw [h1, h2]
  have h3 : ∀ lab : (∀ v : Vl ⊕ Vr, Fin q),
      ∑ σ ∈ Fintype.piFinset (fun v => (Sv v).filter fun x => ℓ v x = lab v), f σ =
        (∏ ε, D.core (lab (G.src ε)) (lab (G.dst ε))) *
          ∏ v, ∑ x ∈ (Sv v).filter (fun x => ℓ v x = lab v), φ v x ^ degree G v :=
    fun lab => sum_twins_factor G ℓ lab Sv (fun a b => D.core a b) φ
  rw [Finset.sum_congr rfl fun lab _ => h3 lab]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun lab => ?_
  simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
    Fintype.prod_sum_type]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [degree_eq_degree]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    simp only [Sv, Finset.filter_filter]
    congr 1
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [degree_eq_degree]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    simp only [Sv, Finset.filter_filter]
    congr 1

/-! ### Consequences -/

omit [DecidableEq E] in
open Classical in
/-- **Comparing restrictions vertex by vertex**: if at every vertex the twin sums of the
restriction `PL` are `ρ` times those of `PL'`, class by class, the sheet sums compare by the
product of the `ρ`. -/
theorem sheetPhys_compare (PL PL' : Vl → Fin l' → Prop) (PR PR' : Vr → Fin r' → Prop)
    (ρL : Vl → F.K) (ρR : Vr → F.K)
    (hL : ∀ a c, ∑ y ∈ Finset.univ.filter (fun y => PL a y ∧ D.leftClass y = c),
        D.leftPhase y ^ (sideGraph srcL dstR).degree (.inl a) =
      ρL a * ∑ y ∈ Finset.univ.filter (fun y => PL' a y ∧ D.leftClass y = c),
        D.leftPhase y ^ (sideGraph srcL dstR).degree (.inl a))
    (hR : ∀ b c, ∑ y ∈ Finset.univ.filter (fun y => PR b y ∧ D.rightClass y = c),
        D.rightPhase y ^ (sideGraph srcL dstR).degree (.inr b) =
      ρR b * ∑ y ∈ Finset.univ.filter (fun y => PR' b y ∧ D.rightClass y = c),
        D.rightPhase y ^ (sideGraph srcL dstR).degree (.inr b)) :
    sheetPhys D srcL dstR PL PR = ((∏ a, ρL a) * ∏ b, ρR b) * sheetPhys D srcL dstR PL' PR' := by
  rw [sheetPhys_eq_labels, sheetPhys_eq_labels, Finset.mul_sum]
  refine Finset.sum_congr rfl fun labL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun labR _ => ?_
  simp only [hL, hR, Finset.prod_mul_distrib]
  ring

omit [DecidableEq E] in
/-- **A vanishing moment kills the sheet**: if at the degree of some left vertex every zero-word
moment of the left shore vanishes, the sheet sum is zero whatever is read. -/
theorem sheetSum_eq_zero_left (AL : Vl → Fin q → Prop) (AR : Vr → Fin q → Prop)
    [∀ a, DecidablePred (AL a)] [∀ b, DecidablePred (AR b)] (a₀ : Vl)
    (h : ∀ c, zeroMoment D.leftClass D.leftPhase c ((sideGraph srcL dstR).degree (.inl a₀)) = 0) :
    sheetSum srcL dstR D AL AR = 0 := by
  classical
  rw [sheetSum_eq_sheetPhys, sheetPhys_eq_labels]
  refine Finset.sum_eq_zero fun labL _ => Finset.sum_eq_zero fun labR _ => ?_
  have h0 : ∑ y ∈ Finset.univ.filter (fun y => AL a₀ (D.leftClass y) ∧ D.leftClass y = labL a₀),
      D.leftPhase y ^ (sideGraph srcL dstR).degree (.inl a₀) = 0 := by
    by_cases hA : AL a₀ (labL a₀)
    · rw [← h (labL a₀)]
      unfold zeroMoment
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hA, h⟩⟩
    · refine Finset.sum_eq_zero fun y hy => absurd ?_ hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy.2 ▸ hy.1
  rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by convert h0)]
  ring

omit [DecidableEq E] in
/-- As `sheetSum_eq_zero_left`, for a right vertex. -/
theorem sheetSum_eq_zero_right (AL : Vl → Fin q → Prop) (AR : Vr → Fin q → Prop)
    [∀ a, DecidablePred (AL a)] [∀ b, DecidablePred (AR b)] (b₀ : Vr)
    (h : ∀ c, zeroMoment D.rightClass D.rightPhase c ((sideGraph srcL dstR).degree (.inr b₀)) = 0) :
    sheetSum srcL dstR D AL AR = 0 := by
  classical
  rw [sheetSum_eq_sheetPhys, sheetPhys_eq_labels]
  refine Finset.sum_eq_zero fun labL _ => Finset.sum_eq_zero fun labR _ => ?_
  have h0 : ∑ y ∈ Finset.univ.filter (fun y => AR b₀ (D.rightClass y) ∧ D.rightClass y = labR b₀),
      D.rightPhase y ^ (sideGraph srcL dstR).degree (.inr b₀) = 0 := by
    by_cases hA : AR b₀ (labR b₀)
    · rw [← h (labR b₀)]
      unfold zeroMoment
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hA, h⟩⟩
    · refine Finset.sum_eq_zero fun y hy => absurd ?_ hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy.2 ▸ hy.1
  rw [Finset.prod_eq_zero (Finset.mem_univ b₀) (by convert h0)]
  ring

/-! ### Reading a class is pinning a representative -/

/-- The representative of a class: its first colour, if any. -/
def classRep {n : ℕ} (cls : Fin n → Fin q) (c : Fin q) : Option (Fin n) := fibreElem cls c 0

theorem classRep_class {n : ℕ} {cls : Fin n → Fin q} {c : Fin q} {y : Fin n}
    (h : classRep cls c = some y) : cls y = c :=
  ((fibreElem_eq_some cls).mp h).1

theorem classRep_none {n : ℕ} {cls : Fin n → Fin q} {c : Fin q} (h : classRep cls c = none)
    (y : Fin n) : cls y ≠ c := by
  intro hy
  unfold classRep fibreElem at h
  have hmem : y ∈ fibreList cls c := (mem_fibreList cls).mpr hy
  rw [List.getElem?_eq_none_iff] at h
  have := List.length_pos_of_mem hmem
  omega

/-- The class restriction of a vertex: a read class `c`, or none. -/
def ClassRestrict (o : Option (Fin q)) (c : Fin q) : Prop := ∀ c₀, o = some c₀ → c = c₀

instance (o : Option (Fin q)) : DecidablePred (ClassRestrict o) := fun c => by
  unfold ClassRestrict
  cases o with
  | none => exact isTrue fun _ h => absurd h (by simp)
  | some c₀ => exact decidable_of_iff (c = c₀) (by simp)

/-- The pin of a vertex at the representative of its read class. -/
def RepRestrict {n : ℕ} (cls : Fin n → Fin q) (o : Option (Fin q)) (y : Fin n) : Prop :=
  ∀ c₀, o = some c₀ → classRep cls c₀ = some y

/-- The factor turning a read class into a pinned representative: `m_c(d) / θ_y^d` for the
representative `y` of `c`, zero for an empty class, one for an unread vertex. -/
def classRatio {n : ℕ} (cls : Fin n → Fin q) (θ : Fin n → F.K) (o : Option (Fin q)) (d : ℕ) : F.K :=
  match o with
  | none => 1
  | some c => match classRep cls c with
    | none => 0
    | some y => zeroMoment cls θ c d / θ y ^ d

open Classical in
theorem twinSum_classRestrict {n : ℕ} (cls : Fin n → Fin q) (θ : Fin n → F.K) (hθ : ∀ y, θ y ≠ 0)
    (o : Option (Fin q)) (d : ℕ) (c : Fin q) :
    ∑ y ∈ Finset.univ.filter (fun y => ClassRestrict o (cls y) ∧ cls y = c), θ y ^ d =
      classRatio cls θ o d * ∑ y ∈ Finset.univ.filter (fun y => RepRestrict cls o y ∧ cls y = c),
        θ y ^ d := by
  cases o with
  | none =>
    simp only [classRatio, one_mul]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [ClassRestrict, RepRestrict]
  | some c₀ =>
    have hA : ∀ y, ClassRestrict (some c₀) (cls y) ↔ cls y = c₀ := fun y => by simp [ClassRestrict]
    have hB : ∀ y, RepRestrict cls (some c₀) y ↔ classRep cls c₀ = some y := fun y => by
      simp [RepRestrict]
    simp only [hA, hB]
    by_cases hc : c = c₀
    · subst hc
      cases hr : classRep cls c with
      | none =>
        simp only [classRatio, hr, zero_mul]
        refine Finset.sum_eq_zero fun y hy => ?_
        simp only [Finset.mem_filter] at hy
        exact absurd hy.2.2 (classRep_none hr y)
      | some y₀ =>
        simp only [classRatio, hr]
        have h1 : Finset.univ.filter (fun y => some y₀ = some y ∧ cls y = c) = {y₀} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Option.some.injEq]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h ▸ classRep_class hr⟩⟩
        rw [h1, Finset.sum_singleton, div_mul_cancel₀ _ (pow_ne_zero _ (hθ y₀))]
        unfold zeroMoment
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y
        simp
    · have h0 : ∀ y, ¬ (cls y = c₀ ∧ cls y = c) := fun y h => hc (h.2.symm.trans h.1)
      have h0' : ∀ y, ¬ (classRep cls c₀ = some y ∧ cls y = c) := fun y h =>
        hc (h.2.symm.trans (classRep_class h.1))
      rw [Finset.sum_eq_zero (fun y hy => absurd (Finset.mem_filter.mp hy).2 (h0 y)),
        Finset.sum_eq_zero (fun y hy => absurd (Finset.mem_filter.mp hy).2 (h0' y)), mul_zero]

omit [DecidableEq E] in
/-- **Reading classes is pinning representatives**: the sheet with classes `cL`, `cR` read at
some vertices is the product of the class ratios times the sheet with those vertices pinned to
the representatives of their classes. -/
theorem sheetSum_classPins (hθL : ∀ y, D.leftPhase y ≠ 0) (hθR : ∀ y, D.rightPhase y ≠ 0)
    (cL : Vl → Option (Fin q)) (cR : Vr → Option (Fin q)) :
    sheetSum srcL dstR D (fun a => ClassRestrict (cL a)) (fun b => ClassRestrict (cR b)) =
      ((∏ a, classRatio D.leftClass D.leftPhase (cL a) ((sideGraph srcL dstR).degree (.inl a))) *
        ∏ b, classRatio D.rightClass D.rightPhase (cR b) ((sideGraph srcL dstR).degree (.inr b))) *
      sheetPhys D srcL dstR (fun a => RepRestrict D.leftClass (cL a))
        (fun b => RepRestrict D.rightClass (cR b)) := by
  classical
  rw [sheetSum_eq_sheetPhys]
  exact sheetPhys_compare D srcL dstR _ _ _ _ _ _
    (fun a c => by
      convert twinSum_classRestrict D.leftClass D.leftPhase hθL (cL a)
        ((sideGraph srcL dstR).degree (.inl a)) c using 3)
    (fun b c => by
      convert twinSum_classRestrict D.rightClass D.rightPhase hθR (cR b)
        ((sideGraph srcL dstR).degree (.inr b)) c using 3)

end SymPlGH.Paper.RealHadamard
