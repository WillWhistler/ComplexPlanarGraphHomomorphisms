module

public import SymPlGH.Evaluation.Odd.Record.HullReaderTerms
public import SymPlGH.Evaluation.Odd.Record.HullCapGroups
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSandwich
public import SymPlGH.Evaluation.Odd.Record.CupWordTerm
public import SymPlGH.Evaluation.Odd.Record.DensitySlotMove
public import SymPlGH.Evaluation.Odd.Record.PassageRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cup state of a cap system factors through the interval of every cap

See Section 15.

The adjoint of an operation put in a gap is the adjoint operation in the gap (`oadj_gapIns`). The cup state `C^*` of a
cap system `C` is, read from the outside in, the cup states of its caps inserted in the gaps: at a cap step the cup of
the cap is put in its gap after the cup state of the rest (`cupOf_cap_of`). `HullFactCup c ℓ lo len`: the cup state
factors as the cup state of a cap system on the interval `[lo, lo + len)` of the word, put in the gap between the outer
words, after a right-linear map. Every cap of a cap system has this factorization at its hull
(`hullFactCup_of_capSystem`), by induction on the cap steps: the cap closed first is its own interval
(`hullFactCup_new`); an interval of the rest moves past the cap closed first when that cap lies before it, keeps its
place when the cap lies after it, and its cap system gains the cap when the cap lies inside it (`hullFactCup_left`,
`hullFactCup_right`, `hullFactCup_inside`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ## The adjoint of an operation in a gap -/

variable {laws}

/-- **The adjoint of an operation in a gap is the adjoint operation in the gap.** -/
theorem oadj_gapIns (a₁ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} (Y : R.OMap u v) :
    oadj laws (gapIns laws a₁ a₂ Y) = gapIns laws a₁ a₂ (oadj laws Y) := by
  have e : oadj laws (otensor laws (oid laws a₁) (otensor laws Y (oid laws a₂))) =
      otensor laws (oid laws a₁) (otensor laws (oadj laws Y) (oid laws a₂)) := by
    refine eq_of_atUnit laws (leftLinear_oadj laws _) (leftLinear_otensor laws _ _) ?_
    rw [atUnit_oadj, atUnit_otensor_oid_oid, atUnit_otensor_oid_oid, R.adj_sandwich, atUnit_oadj]
  apply eq_of_heq
  exact (heq_oadj (by simp) (by simp) (heq_oid_otensor_otensor_oid a₁ a₂ Y).symm).trans
    ((heq_of_eq e).trans (heq_oid_otensor_otensor_oid a₁ a₂ (oadj laws Y)))

/-! ## The cup state of a cap step -/

variable (laws) in
/-- **The cup state of a cap system**: the adjoint of its term. -/
abbrev cupOf {w : List (Fin R.letters)} (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) :
    R.OMap [] w :=
  oadj laws (termOf R laws c ℓ)

/-- **The cup state of a consistent cap step** is the cup of the cap put in its gap after the cup state of the rest. -/
theorem cupOf_cap_of {l r Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest))
    (hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ) :
    cupOf laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ =
      ocomp laws (gapIns laws l r (oadj laws (termOf R laws cap ℓ.2.1.2.1.2.2))) (cupOf laws rest ℓ.2.2) := by
  have hA : termOf R laws (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) ℓ.2.1 =
      gapIns laws l r (termOf R laws cap ℓ.2.1.2.1.2.2) := by
    rw [termOf_tensor_of laws _ _ ℓ.2.1 hc.1, termOf_tensor_of laws _ _ ℓ.2.1.2.1 hc.1.1,
      termOf_id_of laws l _ hc.1.1.1, termOf_id_of laws r _ hc.1.2.1]
    rfl
  unfold cupOf
  rw [termOf_comp_of laws _ rest ℓ hc, hA, oadj_ocomp, oadj_gapIns]

/-! ## The factorization of a cup state through an interval -/

variable (laws) in
/-- **The cup state of a cap system factors through an interval**: the cup state of a cap system on the interval
`[lo, lo + len)` of its word, put in the gap between the outer words, after a right-linear map. -/
def HullFactCup {w : List (Fin R.letters)} (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c)
    (lo len : ℕ) : Prop :=
  ∃ (a₁ M a₂ : List (Fin R.letters)) (cb : Expr R.signature M []) (ℓb : Expr.Labels R.Perms R.readerCount cb)
    (y : R.OMap [] (a₁ ++ [] ++ a₂)),
    IsCapSystem cb ∧ a₁.length = lo ∧ M.length = len ∧ a₁ ++ M ++ a₂ = w ∧ R.OLin laws y ∧
      HEq (cupOf laws c ℓ) (ocomp laws (gapIns laws a₁ a₂ (cupOf laws cb ℓb)) y)

/-- The cup state of a cap system is right-linear at the unit. -/
theorem olin_cupOf {w : List (Fin R.letters)} (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) :
    R.OLin laws (cupOf laws c ℓ) :=
  olin_oadj (olin_termOf laws c ℓ)

/-- The cup state of a cap system at the unit is twisted by `α` of the inverse of its top label. -/
theorem twisted_cupOf {w : List (Fin R.letters)} (c : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) :
    R.Twisted laws (R.topLabel c ℓ)⁻¹ (atUnit (R.regAlgebra laws) (cupOf laws c ℓ)) := by
  unfold cupOf
  rw [atUnit_oadj]
  exact R.twisted_adj laws (twisted_termOf c ℓ)

/-- **A zero cup state factors through every interval of its word.** -/
theorem hullFactCup_of_zero {w : List (Fin R.letters)} (c : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) (h0 : cupOf laws c ℓ = 0) {a₁ M a₂ : List (Fin R.letters)}
    (cb : Expr R.signature M []) (ℓb : Expr.Labels R.Perms R.readerCount cb) (hcb : IsCapSystem cb)
    (hw : a₁ ++ M ++ a₂ = w) : HullFactCup laws c ℓ a₁.length M.length := by
  refine ⟨a₁, M, a₂, cb, ℓb, 0, hcb, rfl, rfl, hw, olin_zero, ?_⟩
  rw [h0, ocomp_zero_right]
  subst hw
  exact HEq.rfl

/-- The cup state of a cap system with inconsistent labels vanishes. -/
theorem cupOf_eq_zero {w : List (Fin R.letters)} (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c)
    (hc : ¬ R.ConsistentNode laws c ℓ) : cupOf laws c ℓ = 0 := by
  unfold cupOf
  rw [R.term_eq_zero_of_not_consistentNode laws c ℓ hc, oadj_zero]

/-- A labelling of an expression cast along an equality of its domain, with the same term, consistency and top
label. -/
theorem exists_labels_castDom {u u' : List (Fin R.letters)} (hu : u = u') (e : Expr R.signature u [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount (castExpr hu rfl e),
      termOf R laws (castExpr hu rfl e) ℓ' = ocast R hu rfl (termOf R laws e ℓ) ∧
        (R.ConsistentNode laws (castExpr hu rfl e) ℓ' ↔ R.ConsistentNode laws e ℓ) ∧
        R.topLabel (castExpr hu rfl e) ℓ' = R.topLabel e ℓ := by
  subst hu
  exact ⟨ℓ, rfl, Iff.rfl, rfl⟩

/-! ## The cases of the factorization -/

/-- **The cap closed first before an interval of the rest**: the interval keeps its cap system and moves by the length
of the cap. -/
theorem hullFactCup_left {l r Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest))
    {lo len : ℕ} (hf : HullFactCup laws rest ℓ.2.2 lo len) (hpos : l.length ≤ lo) :
    HullFactCup laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ (lo + Xi.length)
      len := by
  obtain ⟨a₁, M, a₂, cb, ℓb, y, hcb, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨ha₁, hr⟩ := split_left (X := ([] : List (Fin R.letters))) hw (by simpa using hpos)
  set d := a₁.drop (l.length + ([] : List (Fin R.letters)).length)
  have hl' : (l ++ Xi ++ d).length = a₁.length + Xi.length := by
    have := congrArg List.length ha₁
    simp only [List.length_append, List.length_nil] at this ⊢
    omega
  have hw' : (l ++ Xi ++ d) ++ M ++ a₂ = l ++ Xi ++ r := by rw [hr]; simp
  by_cases hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ
  · have hXm : R.OLin laws (R.moveRef ((R.topLabel cb ℓb)⁻¹)⁻¹ (oadj laws (termOf R laws cap ℓ.2.1.2.1.2.2))) := by
      rw [moveRef_oadj]
      exact olin_oadj (olin_moveRef_termOf _ cap _)
    obtain ⟨y', hy', hT'⟩ := step_left (oadj laws (termOf R laws cap ℓ.2.1.2.1.2.2)) (cupOf laws cb ℓb) hXm
      (twisted_cupOf cb ℓb) ha₁ hr y hy (cupOf laws rest ℓ.2.2) hT
    refine ⟨l ++ Xi ++ d, M, a₂, cb, ℓb, y', hcb, hl', rfl, hw', hy', ?_⟩
    rw [cupOf_cap_of cap rest ℓ hc]
    exact hT'
  · have h := hullFactCup_of_zero _ ℓ (cupOf_eq_zero _ ℓ hc) cb ℓb hcb hw'
    rwa [hl'] at h

/-- **The cap closed first after an interval of the rest**: the interval keeps its place, its cap system moved by the
twist of the cup of the cap. -/
theorem hullFactCup_right {l r Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest))
    {lo len : ℕ} (hf : HullFactCup laws rest ℓ.2.2 lo len) (hpos : lo + len ≤ l.length) :
    HullFactCup laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ lo len := by
  obtain ⟨a₁, M, a₂, cb, ℓb, y, hcb, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨hl, ha₂⟩ := split_right (X := ([] : List (Fin R.letters))) hw hpos
  set c' := l.drop (a₁.length + M.length)
  have hw' : a₁ ++ M ++ (c' ++ (Xi ++ r)) = l ++ Xi ++ r := by
    conv_rhs => rw [hl]
    simp
  set ℓb' := VerificationInput.movedLabels (R.topLabel cap ℓ.2.1.2.1.2.2)⁻¹ cb ℓb
  by_cases hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ
  · obtain ⟨y', hy', hT'⟩ := step_right (oadj laws (termOf R laws cap ℓ.2.1.2.1.2.2)) (cupOf laws cb ℓb)
      (twisted_cupOf cap _) (olin_cupOf cap _) (olin_cupOf cb ℓb) hl ha₂ y hy (cupOf laws rest ℓ.2.2) hT
    refine ⟨a₁, M, c' ++ (Xi ++ r), cb, ℓb', y', hcb, rfl, rfl, hw', hy', ?_⟩
    have hmv : cupOf laws cb ℓb' = R.moveRef (R.topLabel cap ℓ.2.1.2.1.2.2)⁻¹ (cupOf laws cb ℓb) := by
      unfold cupOf
      rw [R.termOf_movedLabels laws, moveRef_oadj]
    rw [cupOf_cap_of cap rest ℓ hc, hmv]
    exact hT'
  · exact hullFactCup_of_zero _ ℓ (cupOf_eq_zero _ ℓ hc) cb ℓb' hcb hw'

/-- **The cap closed first inside an interval of the rest**: the interval cap system is extended by the cap. -/
theorem hullFactCup_inside {l r Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest))
    (hcap : ∀ {M₁ M₂ : List (Fin R.letters)} (cb : Expr R.signature (M₁ ++ [] ++ M₂) []), IsCapSystem cb →
      IsCapSystem (Expr.comp (Expr.tensor (Expr.tensor (Expr.id M₁) cap) (Expr.id M₂)) cb))
    {lo len : ℕ} (hf : HullFactCup laws rest ℓ.2.2 lo len) (hpos1 : lo ≤ l.length) (hpos2 : l.length ≤ lo + len) :
    HullFactCup laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ lo
      (len + Xi.length) := by
  obtain ⟨a₁, M, a₂, cb, ℓb, y, hcb, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨hl, hM, hr⟩ := split_inside (X := ([] : List (Fin R.letters))) hw hpos1 (by simpa using hpos2)
  set M₁ := l.drop a₁.length
  set M₂ := M.drop (l.length - a₁.length + ([] : List (Fin R.letters)).length)
  obtain ⟨ℓcast, hcastT, hcastC, hcastTop⟩ := exists_labels_castDom (laws := laws) hM cb ℓb
  set A' := Expr.tensor (Expr.tensor (Expr.id M₁) cap) (Expr.id M₂) with hA'
  set cb' := Expr.comp A' (castExpr hM rfl cb) with hcb'
  set ℓb' : Expr.Labels R.Perms R.readerCount cb' :=
    (R.topLabel (castExpr hM rfl cb) ℓcast * R.topLabel A' ℓ.2.1, ℓ.2.1, ℓcast) with hℓb'
  have hcap' : IsCapSystem cb' := hcap _ (Bend.IsCapSystem.castDom hM hcb)
  have hlen' : (M₁ ++ Xi ++ M₂).length = M.length + Xi.length := by
    have := congrArg List.length hM
    simp only [List.length_append, List.length_nil] at this ⊢
    omega
  have hw' : a₁ ++ (M₁ ++ Xi ++ M₂) ++ a₂ = l ++ Xi ++ r := by
    conv_rhs => rw [hl, hr]
    simp
  by_cases hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ
  · by_cases hcb : R.ConsistentNode laws cb ℓb
    · have hcb'' : R.ConsistentNode laws cb' ℓb' := ⟨hc.1, hcastC.mpr hcb, rfl⟩
      have hT' := step_inside (oadj laws (termOf R laws cap ℓ.2.1.2.1.2.2)) (cupOf laws cb ℓb) (twisted_cupOf cap _)
        (olin_cupOf cb ℓb) hM hl hr y (cupOf laws rest ℓ.2.2) hT
      refine ⟨a₁, M₁ ++ Xi ++ M₂, a₂, cb', ℓb', y, hcap', rfl, hlen', hw', hy, ?_⟩
      have hnew : cupOf laws cb' ℓb' = ocomp laws (gapIns laws M₁ M₂ (oadj laws (termOf R laws cap ℓ.2.1.2.1.2.2)))
          (ocast R rfl hM (cupOf laws cb ℓb)) := by
        rw [cupOf_cap_of cap (castExpr hM rfl cb) ℓb' hcb'']
        unfold cupOf
        rw [hcastT, ← ocast_oadj]
      rw [cupOf_cap_of cap rest ℓ hc, hnew]
      exact hT'
    · have h0 : cupOf laws rest ℓ.2.2 = 0 := by
        have e := hT
        unfold cupOf at e
        rw [R.term_eq_zero_of_not_consistentNode laws cb ℓb hcb, oadj_zero] at e
        have hz : gapIns laws a₁ a₂ (0 : R.OMap [] M) = 0 := by
          have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap [] M) = 0 := by
            ext p q
            simp [atUnit]
          have hr0 : otensor laws (oid laws a₁) (0 : R.OMap [] M) = 0 := by
            ext p q
            simp [otensor, tensorNode, tensorConj, leftExtend, h0]
          unfold gapIns
          rw [hr0, otensor_zero_left]
        have hl0 : ∀ f : R.OMap [] (a₁ ++ [] ++ a₂), ocomp laws (0 : R.OMap (a₁ ++ [] ++ a₂) (a₁ ++ M ++ a₂)) f = 0 :=
          fun f => by
            ext p q
            simp [ocomp, compNode]
        rw [hz, hl0] at e
        have key : ∀ {W W' : List (Fin R.letters)} (hW : W = W') (f : R.OMap [] W'),
            HEq f (0 : R.OMap [] W) → f = 0 := by
          intro W W' hW f hf
          subst hW
          exact eq_of_heq hf
        exact key hw _ e
      have ht0 : cupOf laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ = 0 := by
        rw [cupOf_cap_of cap rest ℓ hc, h0, ocomp_zero_right]
      have h := hullFactCup_of_zero _ ℓ ht0 cb' ℓb' hcap' hw'
      rwa [hlen'] at h
  · have h := hullFactCup_of_zero _ ℓ (cupOf_eq_zero _ ℓ hc) cb' ℓb' hcap' hw'
    rwa [hlen'] at h

/-- Inserting between two words preserves a heterogeneous equality of maps with equal codomains. -/
theorem heq_gapIns_of (a₁ a₂ : List (Fin R.letters)) {u v v' : List (Fin R.letters)} (h : v = v')
    {Y : R.OMap u v} {Y' : R.OMap u v'} (hY : HEq Y Y') : HEq (gapIns laws a₁ a₂ Y) (gapIns laws a₁ a₂ Y') := by
  subst h
  rw [eq_of_heq hY]

/-- **The system of one cap.** -/
def oneCap {Xi : List (Fin R.letters)} (cap : Expr R.signature Xi []) : Expr R.signature ([] ++ Xi ++ []) [] :=
  Expr.comp (Expr.tensor (Expr.tensor (Expr.id []) cap) (Expr.id [])) (Expr.id [])

/-- The labels of the system of one cap from the labels of the cap in its gap. -/
def oneCapLabels {Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (ℓA : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id ([] : List (Fin R.letters))) cap) (Expr.id ([] : List (Fin R.letters))))) :
    Expr.Labels R.Perms R.readerCount (oneCap cap) :=
  (R.topLabel (Expr.id ([] : List (Fin R.letters))) (1 : R.Perms) *
    R.topLabel (Expr.tensor (Expr.tensor (Expr.id ([] : List (Fin R.letters))) cap)
      (Expr.id ([] : List (Fin R.letters)))) ℓA, ℓA, (1 : R.Perms))

/-- The cup state of a system of one cap is the cup of the cap. -/
theorem cupOf_one_cap {Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (ℓA : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id ([] : List (Fin R.letters))) cap) (Expr.id ([] : List (Fin R.letters)))))
    (hcA : R.ConsistentNode laws
      (Expr.tensor (Expr.tensor (Expr.id ([] : List (Fin R.letters))) cap) (Expr.id ([] : List (Fin R.letters)))) ℓA) :
    HEq (cupOf laws (oneCap cap) (oneCapLabels cap ℓA)) (oadj laws (termOf R laws cap ℓA.2.1.2.2)) := by
  have hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id ([] : List (Fin R.letters))) cap)
      (Expr.id ([] : List (Fin R.letters)))) (Expr.id ([] : List (Fin R.letters)))) (oneCapLabels cap ℓA) :=
    ⟨hcA, rfl, rfl⟩
  have e := cupOf_cap_of (laws := laws) (l := []) (r := []) cap (Expr.id []) (oneCapLabels cap ℓA) hc
  have hid : cupOf laws (Expr.id ([] : List (Fin R.letters))) (1 : R.Perms) = oid laws [] := by
    unfold cupOf
    rw [termOf_id_of laws [] _ rfl, oadj_oid]
  unfold oneCap
  rw [e]
  change HEq (ocomp laws (gapIns laws [] [] (oadj laws (termOf R laws cap ℓA.2.1.2.2)))
    (cupOf laws (Expr.id ([] : List (Fin R.letters))) (1 : R.Perms))) _
  rw [hid, ocomp_oid_right]
  exact heq_gapIns_nil _ (leftLinear_oadj laws _)

/-- **The cap closed first is its own interval**: its cup is put in its gap after the cup state of the rest. -/
theorem hullFactCup_new {l r Xi : List (Fin R.letters)} (cap : Expr R.signature Xi [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest))
    (hcap : ∀ {M₁ M₂ : List (Fin R.letters)} (cb : Expr R.signature (M₁ ++ [] ++ M₂) []), IsCapSystem cb →
      IsCapSystem (Expr.comp (Expr.tensor (Expr.tensor (Expr.id M₁) cap) (Expr.id M₂)) cb)) :
    HullFactCup laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ l.length
      Xi.length := by
  have hcb₁ : IsCapSystem (oneCap cap) := hcap (M₁ := []) (M₂ := []) (Expr.id []) IsCapSystem.done
  have hlen : ([] ++ Xi ++ []).length = Xi.length := by simp
  have hw : l ++ ([] ++ Xi ++ []) ++ r = l ++ Xi ++ r := by simp
  by_cases hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) cap) (Expr.id r)) rest) ℓ
  · have hone := cupOf_one_cap (laws := laws) cap ℓ.2.1 hc.1
    refine ⟨l, [] ++ Xi ++ [], r, oneCap cap, oneCapLabels cap ℓ.2.1, cupOf laws rest ℓ.2.2, hcb₁, rfl, hlen, hw,
      olin_cupOf rest _, ?_⟩
    rw [cupOf_cap_of cap rest ℓ hc]
    exact heq_ocomp rfl (by simp) (by simp) (heq_gapIns_of l r (by simp) hone.symm) HEq.rfl
  · have h := hullFactCup_of_zero _ ℓ (cupOf_eq_zero _ ℓ hc) (oneCap cap) (oneCapLabels cap ℓ.2.1) hcb₁ hw
    rwa [hlen] at h

open HullProduct

/-- **The cup state of a cap system factors through the hull of every nonempty cap** (Lemma 15.18
and Theorem 15.20: a noncrossing
cup system on an interval is a tree; the cups closed inside the interval of a cap form the cap system of the
interval). -/
theorem hullFactCup_of_capSystem {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c), ∀ x ∈ capVertices c ℓ (List.range w.length), x.positions ≠ [] →
      HullFactCup laws c ℓ (lo x.positions) (len x.positions) := by
  induction hc with
  | done =>
    intro ℓ x hx
    exact absurd (show x ∈ ([] : List (CapVertex R.signature R.Perms)) from hx) List.not_mem_nil
  | @cap l r k hk rest hrest ih =>
    intro ℓ x hx hne
    rw [CapFold.capVertices_step k hk rest ℓ] at hx
    have hN : ((l ++ R.signature.input k) ++ r).length = l.length + (R.signature.input k).length + r.length := by
      simp only [List.length_append]
    rw [hN, take_drop_range] at hx
    have horig : (List.range (l.length + (R.signature.input k).length + r.length)).take l.length ++
        (List.range (l.length + (R.signature.input k).length + r.length)).drop
          (l.length + (R.signature.input k).length) =
        (List.range (l.length + r.length)).map (gapMove l.length (R.signature.input k).length) := by
      rw [CapFold.range_take_drop _ l.length (R.signature.input k).length (by omega),
        show l.length + (R.signature.input k).length + r.length - (R.signature.input k).length = l.length + r.length
          by omega]
      refine List.map_congr_left fun i _ => ?_
      simp only [gapMove]
      split_ifs <;> omega
    rw [horig, CapFold.capVertices_map _ hrest] at hx
    have hcapS : ∀ {M₁ M₂ : List (Fin R.letters)} (cb : Expr R.signature (M₁ ++ [] ++ M₂) []), IsCapSystem cb →
        IsCapSystem (Expr.comp (Expr.tensor (Expr.tensor (Expr.id M₁)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id M₂)) cb) :=
      fun cb hcb => IsCapSystem.cap k hk cb hcb
    rcases List.mem_cons.mp hx with rfl | hx
    · -- the cap closed first
      have hm : 0 < (R.signature.input k).length := by
        rcases Nat.eq_zero_or_pos (R.signature.input k).length with h0 | h0
        · exact absurd (by simp only [List.range'_eq_nil_iff.mpr h0]) hne
        · exact h0
      rw [lo_range' _ _ hm, len_range' _ _ hm]
      exact hullFactCup_new _ rest ℓ hcapS
    · -- a cap closed later
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      have hne₀ : x₀.positions ≠ [] := fun h0 => hne (by simp [CapFold.mapPos, h0])
      have hf := ih ℓ.2.2 x₀ (by simpa using hx₀) hne₀
      have hs₀ : x₀.positions.Pairwise (· < ·) := by
        have hB := built_capVertices hrest ℓ.2.2
        refine hB.sorted _ ?_
        simp only [List.map_reverse, List.mem_reverse, List.mem_map]
        exact ⟨x₀, by simpa using hx₀, rfl⟩
      have hlast := getLastD_eq_lo_len hs₀
      have h1 := one_le_len hs₀
      simp only [CapFold.mapPos]
      rw [lo_map_of_ne hne₀, len_map_of_ne hne₀, hlast]
      generalize lo x₀.positions = p at hf h1 ⊢
      generalize len x₀.positions = n at hf h1 ⊢
      by_cases hL : l.length ≤ p
      · have hL' : l.length ≤ p + n - 1 := by omega
        simp only [gapMove, hL, hL', ↓reduceIte]
        rw [show p + n - 1 + (R.signature.input k).length + 1 - (p + (R.signature.input k).length) = n by omega]
        exact hullFactCup_left _ rest ℓ hf hL
      · by_cases hR : p + n ≤ l.length
        · have hR' : ¬ l.length ≤ p + n - 1 := by omega
          simp only [gapMove, hL, hR', ↓reduceIte]
          rw [show p + n - 1 + 1 - p = n by omega]
          exact hullFactCup_right _ rest ℓ hf hR
        · have hR' : l.length ≤ p + n - 1 := by omega
          simp only [gapMove, hL, hR', ↓reduceIte]
          rw [show p + n - 1 + (R.signature.input k).length + 1 - p = n + (R.signature.input k).length by omega]
          exact hullFactCup_inside _ rest ℓ hcapS hf (by omega) (by omega)

section Readers

variable {p : ℕ} {base : Fin p → Fin R.letters} (rd : R.PieceReaders base) (hrb : ∀ a, R.OBimod laws (rd a))

include hrb in
/-- **The readers of a cup state factor at the hull of every nonempty cap** (Section 15): the reader-projected cup
state of a cap system on `U` is `(Θ_L ⊗ (Θ_M ∘ C_b^*) ⊗ Θ_{R'}) ∘ y`, up to the word casts, with `L`, `M`, `R'` the
pieces before, in and after the hull of the positions of the cap, `C_b` a cap system on the hull and `y` right-linear.
-/
theorem readerHull_of_capSystem (U : List (Fin p)) {c : Expr R.signature (U.map base) []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R.Perms R.readerCount c) {x : CapVertex R.signature R.Perms}
    (hx : x ∈ capVertices c ℓ (List.range (U.map base).length)) (hne : x.positions ≠ []) :
    ∃ (cb : Expr R.signature (((U.drop (lo x.positions)).take (len x.positions)).map base) [])
      (ℓb : Expr.Labels R.Perms R.readerCount cb)
      (y : R.OMap [] ((U.take (lo x.positions)).map base ++ [] ++
        (U.drop (lo x.positions + len x.positions)).map base)),
      IsCapSystem cb ∧ R.OLin laws y ∧
      HEq (ocomp laws (readerWord laws rd U) (cupOf laws c ℓ))
        (ocomp laws (otensor laws (otensor laws (readerWord laws rd (U.take (lo x.positions)))
            (ocomp laws (readerWord laws rd ((U.drop (lo x.positions)).take (len x.positions)))
              (cupOf laws cb ℓb)))
          (readerWord laws rd (U.drop (lo x.positions + len x.positions)))) y) := by
  obtain ⟨a₁, M, a₂, cb, ℓb, y, hcb, h1, h2, hw, hy, hT⟩ := hullFactCup_of_capSystem (laws := laws) hc ℓ x hx hne
  obtain ⟨e1, e2, e3⟩ := map_parts_of_append base hw
  rw [h1] at e1 e2 e3
  rw [h2] at e2 e3
  subst e1 e2 e3
  refine ⟨cb, ℓb, y, hcb, hy, ?_⟩
  have hU : U = U.take (lo x.positions) ++ (U.drop (lo x.positions)).take (len x.positions) ++
      U.drop (lo x.positions + len x.positions) := (take_append_take_drop U _ _).symm
  have hR : HEq (readerWord laws rd U)
      (otensor laws (otensor laws (readerWord laws rd (U.take (lo x.positions)))
        (readerWord laws rd ((U.drop (lo x.positions)).take (len x.positions))))
        (readerWord laws rd (U.drop (lo x.positions + len x.positions)))) :=
    (congr_arg_heq (readerWord laws rd) hU).trans ((readerWord_append rd _ _).trans
      (heq_otensor (by simp) (by simp) rfl rfl (readerWord_append rd _ _) HEq.rfl))
  have hmap : U.map base = (U.take (lo x.positions)).map base ++
      ((U.drop (lo x.positions)).take (len x.positions)).map base ++
        (U.drop (lo x.positions + len x.positions)).map base := by
    conv_lhs => rw [hU]
    simp
  refine (heq_ocomp (laws := laws) rfl hmap hmap hR hT).trans (heq_of_eq ?_)
  have hRM := obimod_readerWord_of laws hrb ((U.drop (lo x.positions)).take (len x.positions))
  have hRR := obimod_readerWord_of laws hrb (U.drop (lo x.positions + len x.positions))
  rw [ocomp_assoc]
  unfold gapIns
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor (olin_oid _) (olin_cupOf cb ℓb)) hRR.2.1,
    otensor_ocomp laws _ _ _ _ (olin_oid _) hRM.2.1, ocomp_oid_right, ocomp_oid_right]

end Readers

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
