module

public import SymPlGH.Even.Direct.Route.RouteListOne
public import SymPlGH.Even.Direct.Route.RouteTableReps
public import SymPlGH.Even.Direct.IslandEnlargedValue

/-!
# The entries of the coupons of the island cores over the datum of the route

Lemma 14.37 (at a local map the enlarged disk applies the local map inside the two rails, with one coevaluation
1 -> A_i A_i^v inserted between successive child ports), Lemma 14.34; Section 14 (COPY of the rails).

The enlarged recipe of an island owner has the coupons of five shapes (`IslandShape`). Over the datum of the route,
the coupons of the enlarged COPY have entries built from the COPY coupons of the rail letters and the genuine cups:

* the unit `[Aᵛ, A] → [Aᵛ, Aᵛ, A]` (`cuEntry`): the two rails pass, the unit state of COPY (`legOne`) starts the
  strand on the leg;
* the split `[Aᵛ, Aᵛ, A] → [Aᵛ, Aᵛ, A, Aᵛ, Aᵛ, A]` (`dpEntry`): the left rail passes to the first leg and the right
  rail to the second, the duplication of COPY (`legDup`) takes the leg to the two legs, and the genuine cup of the
  rail letter joins the right rail of the first leg to the left rail of the second.

The values are computed once over any signature (`mapRep_unitShape`, `mapRep_splitShape`): with the COPY entries of
the rail letters, the genuine cups and the laws of the unit and the split (Lemma 14.37,
`ReplayTable.EnlargedUnitLaw`, `ReplayTable.EnlargedSplitLaw`), the entries represent the coupons of the table at
their labels (`mapRep_cuEntry`, `mapRep_dpEntry`). They are coupons of the datum with no reader:
they are forced when the COPY coupons of the rail
letters are natural (`forced_cuEntry`, `forced_dpEntry`). The closure of a chart has no entry here: it is an
occurrence of the catalogue at its closure types, whose coupon carries the entries of the table at its label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K}

/-! ## The shapes over any signature -/

/-- Three colours are equal when the last two equal the first. -/
theorem allEqual_three (a b c : ℕ) : AllEqual [a, b, c] ↔ b = a ∧ c = a := by
  constructor
  · intro h
    exact ⟨h b (by simp) a (by simp), h c (by simp) a (by simp)⟩
  · rintro ⟨rfl, rfl⟩ x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx hy
    rw [hx, hy]

section Shapes

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K} (lo : Letter → Fin n)

/-- **The unit shape** (Lemma 14.37): the two rails pass and a unit state of COPY starts the strand on the leg. -/
theorem mapRep_unitShape {lab : IslandShape → ℕ} {s : Bool} (hcu : T.EnlargedUnitLaw lab s)
    (X : OExpr S [] [lo (T.L.strand s, true)]) (hX : MapRep dim mat X fun o _ => if AllEqual o then 1 else 0) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (T.L.strand s, true)])
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor X
          (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (T.L.strand s, false)])))
      (T.alphabet.coupon (lab (.cu (T.L.strand s))) [(T.L.strand s, true), (T.L.strand s, false)]
        (enlargedLegWord (T.L.strand s))) := by
  have h := mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo (T.L.strand s, true)])
    (mapRep_tensor hX (mapRep_id (S := S) (dim := dim) (mat := mat) [lo (T.L.strand s, false)]))
  refine h.congr fun y x => ?_
  have hy : (idxList dim _ y).length = 3 := by rw [length_idxList]; rfl
  have hx : (idxList dim _ x).length = 2 := by rw [length_idxList]; rfl
  generalize idxList dim _ y = o at hy ⊢
  generalize idxList dim _ x = i at hx ⊢
  obtain ⟨z', c, x', rfl⟩ := List.length_eq_three.mp hy
  obtain ⟨z, x, rfl⟩ := List.length_eq_two.mp hx
  rw [hcu, ReplayTable.alphabet_copy]
  by_cases h₁ : z' = z <;> by_cases h₃ : x' = x <;> simp [h₁, h₃, AllEqual]

/-- **The split shape** (Lemma 14.37): the left rail passes to the first leg and the right rail to the second, a
duplication of COPY takes the leg to the two legs, and a cup of the rail letter joins the right rail of the first leg
to the left rail of the second. -/
theorem mapRep_splitShape {lab : IslandShape → ℕ} {s : Bool} (hdp : T.EnlargedSplitLaw lab s)
    (D : OExpr S [lo (T.L.strand s, true)] [lo (T.L.strand s, true), lo (T.L.strand s, true)])
    (hD : MapRep dim mat D fun o i => if o = i ++ i then 1 else 0)
    (U : OExpr S [] [lo (T.L.strand s, false), lo (dualLetter (T.L.strand s, false))])
    (hU : MapRep dim mat U (cupRep 1)) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (T.L.strand s, true)])
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.comp D
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor
              (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (T.L.strand s, true)])
              (SymPlGH.Evaluation.Odd.Record.Expr.tensor U
                (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (T.L.strand s, true)]))))
          (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (T.L.strand s, false)])))
      (T.alphabet.coupon (lab (.dp (T.L.strand s))) (enlargedLegWord (T.L.strand s))
        (enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s))) := by
  have hid := fun (w : List (Fin n)) => mapRep_id (S := S) (dim := dim) (mat := mat) w
  have h := mapRep_tensor (hid [lo (T.L.strand s, true)])
    (mapRep_tensor (mapRep_comp hD
      (mapRep_tensor (hid [lo (T.L.strand s, true)]) (mapRep_tensor hU (hid [lo (T.L.strand s, true)]))))
      (hid [lo (T.L.strand s, false)]))
  refine h.congr fun y x => ?_
  obtain ⟨x₁, x₂, x₃, ⟨⟩⟩ := x
  have ex : idxList dim ([lo (T.L.strand s, true)] ++ ([lo (T.L.strand s, true)] ++ [lo (T.L.strand s, false)]))
      (x₁, x₂, x₃, PUnit.unit) = [x₁.val, x₂.val, x₃.val] := rfl
  rw [ex]
  have hy : (idxList dim _ y).length = 6 := by rw [length_idxList]; rfl
  generalize idxList dim _ y = o at hy ⊢
  rcases o with _ | ⟨z₁, _ | ⟨c₁, _ | ⟨y₁, _ | ⟨z₂, _ | ⟨c₂, _ | ⟨y₂, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hy <;> try omega
  rw [hdp, ReplayTable.alphabet_copy]
  simp only [allEqual_three, lsum, idxList, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.cons.injEq, and_true, cupRep,
    List.reverse_cons, List.reverse_nil]
  rw [Finset.sum_eq_single ((x₂, x₂, PUnit.unit) : WordIdx dim [lo (T.L.strand s, true), lo (T.L.strand s, true)])
    (fun b _ hb => ?_) (by simp)]
  · simp only [eq_comm (a := z₂) (b := y₁)]
    by_cases h₁ : z₁ = x₁.val <;> by_cases h₂ : c₁ = x₂.val <;> by_cases h₃ : y₁ = z₂ <;>
      by_cases h₄ : c₂ = x₂.val <;> by_cases h₅ : y₂ = x₃.val <;> simp [h₁, h₂, h₃, h₄, h₅]
  · obtain ⟨b₁, b₂, ⟨⟩⟩ := b
    have : ¬((b₁ : ℕ) = x₂ ∧ (b₂ : ℕ) = x₂) := fun ⟨e₁, e₂⟩ => hb (by rw [Fin.ext e₁, Fin.ext e₂])
    simp [this]

end Shapes

/-! ## The entries over the datum of the route -/

variable {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)

/-- The unit state of COPY on the leg letter: the coupon of the datum. -/
def legOne (A : ℕ) (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    OExpr (C.datum f conj).signature [] [C.lo (A, true)] :=
  castTarget (H.oneIdx_output (f := f) (conj := conj) nodup _ hj.1)
    (castSource (H.oneIdx_input (f := f) (conj := conj) _ hj.1)
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj (H.oneIdx (C.lo (A, true)) hj.1))))

/-- **The entry of the unit of the enlarged COPY** (Lemma 14.37): the two rails pass and the unit state of COPY
starts the strand on the leg. -/
def cuEntry (A : ℕ) (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    OExpr (C.datum f conj).signature ([(A, true), (A, false)].map C.lo) ((enlargedLegWord A).map C.lo) :=
  SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [C.lo (A, true)])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (H.legOne f conj nodup A hj)
      (SymPlGH.Evaluation.Odd.Record.Expr.id [C.lo (A, false)]))

/-- The duplication of COPY on the leg letter: the coupon of the datum. -/
def legDup (A : ℕ) (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    OExpr (C.datum f conj).signature [C.lo (A, true)] [C.lo (A, true), C.lo (A, true)] :=
  castTarget (H.dupIdx_output (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl)
    (castSource (H.dupIdx_input (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl)
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon
        (C.tableCoupon f conj (H.dupIdx (C.lo (A, true)) (C.lo (A, true)) hj.1 hj.1 rfl))))

/-- **The entry of the split of an enlarged leg** (Lemma 14.37, a node with two child ports): the left rail passes
to the first leg and the right rail to the second, the duplication of COPY takes the leg to the two legs, and the
genuine cup of the rail letter joins the right rail of the first leg to the left rail of the second. -/
def dpEntry (A : ℕ) (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    OExpr (C.datum f conj).signature ((enlargedLegWord A).map C.lo)
      ((enlargedLegWord A ++ enlargedLegWord A).map C.lo) :=
  SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [C.lo (A, true)])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (H.legDup f conj nodup A hj)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [C.lo (A, true)])
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (letterCupOf (R := C.datum f conj) C.lo (C.lo_dualLetter (f := f) (conj := conj)) (A, false))
            (SymPlGH.Evaluation.Odd.Record.Expr.id [C.lo (A, true)]))))
      (SymPlGH.Evaluation.Odd.Record.Expr.id [C.lo (A, false)]))

variable {f conj nodup}

/-- The unit state of COPY on the leg letter has the COPY entries. -/
theorem mapRep_legOne (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (A : ℕ)
    (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.legOne f conj nodup A hj)
      (fun o _ => if AllEqual o then 1 else 0) := by
  have h : MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.legOne f conj nodup A hj)
      fun _ _ => 1 := by
    unfold legOne
    refine (mapRep_castTarget (H.oneIdx_output (f := f) (conj := conj) nodup _ hj.1) _ _).mpr
      ((mapRep_castSource (H.oneIdx_input (f := f) (conj := conj) _ hj.1) _ _).mpr ?_)
    exact (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf _).congr
      fun y x => by rw [RingHom.id_apply, H.oneIdx_table]
  refine h.congr fun yo yi => ?_
  rcases yo with ⟨x, ⟨⟩⟩
  simp [idxList, allEqual_single]

/-- The duplication of COPY on the leg letter has the COPY entries. -/
theorem mapRep_legDup (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (A : ℕ)
    (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.legDup f conj nodup A hj)
      (fun o i => if o = i ++ i then 1 else 0) := by
  unfold legDup
  refine (mapRep_castTarget (H.dupIdx_output (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl) _ _).mpr
    ((mapRep_castSource (H.dupIdx_input (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl) _ _).mpr ?_)
  exact (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf _).congr
    fun y x => by rw [RingHom.id_apply, H.dupIdx_table]

/-- **The unit of the enlarged COPY has the entries of its law** (Lemma 14.37): the rails pass, the leg is free. -/
theorem mapRep_cuEntry (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) {lab : IslandShape → ℕ}
    {s : Bool} (hcu : T.EnlargedUnitLaw lab s) (hj : IsRailOn (κ := κ) (T.L.strand s) (C.lo (T.L.strand s, true))) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.cuEntry f conj nodup (T.L.strand s) hj)
      (T.alphabet.coupon (lab (.cu (T.L.strand s))) [(T.L.strand s, true), (T.L.strand s, false)]
        (enlargedLegWord (T.L.strand s))) :=
  mapRep_unitShape (S := (C.datum f conj).signature) C.lo hcu _ (H.mapRep_legOne hf (T.L.strand s) hj)

/-- **The split of an enlarged leg has the entries of its law** (Lemma 14.37): the left rail passes to the first
leg, the right rail to the second, the coevaluation joins the two legs, and the leg is duplicated. -/
theorem mapRep_dpEntry (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) {lab : IslandShape → ℕ}
    {s : Bool} (hdp : T.EnlargedSplitLaw lab s) (hj : IsRailOn (κ := κ) (T.L.strand s) (C.lo (T.L.strand s, true))) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.dpEntry f conj nodup (T.L.strand s) hj)
      (T.alphabet.coupon (lab (.dp (T.L.strand s))) (enlargedLegWord (T.L.strand s))
        (enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s))) :=
  mapRep_splitShape (S := (C.datum f conj).signature) C.lo hdp _ (H.mapRep_legDup hf (T.L.strand s) hj) _
    (by
      unfold letterCupOf
      rw [mapRep_castTarget, mapRep_castSource]
      exact mapRep_cupCoupon _ (C.cupsGenuine hf) _)

end RouteCoupons

end SymPlGH.Record.Direct
