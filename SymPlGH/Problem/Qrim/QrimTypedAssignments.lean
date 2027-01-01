module

public import SymPlGH.Problem.Qrim.QrimTypedCouponSum
public import SymPlGH.Problem.Qrim.QrimSharedUnaryRead

/-!
# Domain filtering on the same shared assignment as the gate sum

The original domain marks and the two literally appended blocks
give the occupied assignment range for the numeric entry. This
permits the row-cut and column sums on their original variables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_eq_iff)
open scoped Classical BigOperators


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {g : MixedCode} {b domains l r : ℕ} {valid : g.Valid b (domains+2)} {K : Type} [Field K]
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column)

local notation "Colour" => Fin (l+r)
local notation "Domain" => crossDomains l r

/-- The original row/column mark uses the same shore bit read by
the measured contour. -/
def qrimOldTag (column : Fin g.vertices → Bool) (tag : Fin 2) (v : Fin g.vertices) : Fin 2 :=
  if column v then 1-tag else tag

/-- The domains on the original shared variables and on both newly
issued auxiliary blocks. -/
def sharedQrimTag (tag : Fin 2) : C.SharedSite → Fin 2
  | .inl (.inl v) => qrimOldTag column tag v
  | .inl (.inr _) => 1-tag
  | .inr _ => tag

/-- Original assignments with their actual occupied shores. -/
abbrev OccupiedQrimOriginal (tag : Fin 2) :=
  ∀ v : Fin g.vertices, Domain (qrimOldTag column tag v)

abbrev CutVariables (tag : Fin 2) :=
  {e // e ∈ C.activeReturns} → Fin 4 → Domain tag

local instance sharedQrimSiteDecidableEq : DecidableEq C.SharedSite := Classical.decEq _
local instance privateQrimSiteDecidableEq : DecidableEq C.PrivateColumnSite := Classical.decEq _

private def occupiedQrimEquiv (tag : Fin 2) :
    (OccupiedQrimOriginal (l := l) (r := r) (column := column) tag ×
      ((C.PrivateColumnSite → Domain (1-tag)) × C.CutVariables (l := l) (r := r) tag)) ≃
        {a : C.SharedSite → Colour // ∀ s, nativeColourTag (a s) = C.sharedQrimTag tag s} where
  toFun x :=
    ⟨C.sharedOccupiedColours tag (fun v => (x.1 v).val) x.2.1 x.2.2, by
      rintro ((v | p) | ⟨e,j⟩)
      · exact (nativeColourTag_eq_iff _ _).mpr (x.1 v).property
      · exact (nativeColourTag_eq_iff _ _).mpr (x.2.1 p).property
      · exact (nativeColourTag_eq_iff _ _).mpr (x.2.2 e j).property⟩
  invFun x :=
    (fun v => ⟨x.val (.inl (.inl v)),(nativeColourTag_eq_iff _ _).mp (x.property (.inl (.inl v)))⟩,
      fun p => ⟨x.val (.inl (.inr p)),(nativeColourTag_eq_iff _ _).mp (x.property (.inl (.inr p)))⟩,
      fun e j => ⟨x.val (.inr (e,j)),(nativeColourTag_eq_iff _ _).mp (x.property (.inr (e,j)))⟩)
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext (by rintro ((v | p) | ⟨e,j⟩) <;> rfl))

/-- Reindex a shared sum supported by its printed domain marks, in
the order needed for the two subsequent constrained contractions. -/
theorem sum_sharedQrim_occupied (tag : Fin 2) (f : (C.SharedSite → Colour) → K)
    (off : ∀ a, (¬ ∀ s, nativeColourTag (a s) = C.sharedQrimTag tag s) → f a = 0) :
    (∑ a, f a) =
      ∑ old : OccupiedQrimOriginal (l := l) (r := r) (column := column) tag,
        ∑ q : C.PrivateColumnSite → Domain (1-tag), ∑ cuts : C.CutVariables (l := l) (r := r) tag,
          f (C.sharedOccupiedColours tag (fun v => (old v).val) q cuts) := by
  let legal (a : C.SharedSite → Colour) := ∀ s, nativeColourTag (a s) = C.sharedQrimTag tag s
  have supported : (∑ a, f a) = ∑ a, if legal a then f a else 0 :=
    Finset.sum_congr rfl fun a _ => by
      by_cases live : legal a
      · rw [ite_eq_left live]
      · rw [ite_eq_right live,off a live]
  rw [supported,← Finset.sum_filter,Finset.sum_subtype _ (p := legal) (fun a => by simp)]
  calc
    _ = ∑ x : OccupiedQrimOriginal (l := l) (r := r) (column := column) tag ×
          ((C.PrivateColumnSite → Domain (1-tag)) × C.CutVariables (l := l) (r := r) tag),
          f (C.sharedOccupiedColours tag (fun v => (x.1 v).val) x.2.1 x.2.2) :=
      Fintype.sum_equiv (C.occupiedQrimEquiv tag).symm _ _
        (fun x => congrArg (fun o : {a // legal a} => f o.val) ((C.occupiedQrimEquiv tag).apply_symm_apply x).symm)
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

/-- The precise original domain evidence can be checked on the
unary occurrence list of the existing code. -/
def HasOriginalQrimMarks (column : Fin g.vertices → Bool) (tag : Fin 2) (domains : ℕ) : Prop :=
  ∀ v, (v.val,domains+(qrimOldTag column tag v).val) ∈ g.unaries

/-- The actual original list vanishes off the marked shore because
at least one of its original unary occurrences is zero. -/
theorem originalQrimUnary_off (column : Fin g.vertices → Bool) (tag : Fin 2)
    (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (marks : HasOriginalQrimMarks column tag domains)
    (a : Fin g.vertices → Colour) (v : Fin g.vertices)
    (off : nativeColourTag (a v) ≠ qrimOldTag column tag v) :
    (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U a)).prod = 0 := by
  apply List.prod_eq_zero
  let k := qrimOldTag column tag v
  have fits : v.val < g.vertices ∧ domains+k.val < domains+2 :=
    ⟨v.isLt,Nat.add_lt_add_left k.isLt domains⟩
  refine List.mem_map.mpr ⟨(v.val,domains+k.val),marks v,?_⟩
  simp only [MixedCode.unaryValue,dite_eq_left fits]
  exact (domain k (a v)).trans (ite_eq_right off)

variable (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

/-- The emitted base really vanishes on any colour assignment
outside the three exact occupied blocks. -/
theorem actualQrimBase_unaryProduct_off (paidP paidQ : Fin b) (tag : Fin 2)
    (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (marks : HasOriginalQrimMarks column tag domains)
    (a : C.SharedSite → Colour)
    (off : ¬ ∀ s, nativeColourTag (a s) = C.sharedQrimTag tag s) :
    let w := (numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
      (g,numberedQrimContactRowsProgram.run input)
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    (w.base.unaries.map (MixedCode.unaryValue w.base.vertices (domains+2) U (a ∘ chart.symm))).prod = 0 := by
  intro w chart
  obtain ⟨s,wrong⟩ := not_forall.mp off
  rw [C.actualQrimBase_unaryProduct input component read paidP paidQ tag U a]
  rcases s with (v | p) | x
  · have zero := originalQrimUnary_off column tag U domain marks (fun v => a (.inl (.inl v))) v wrong
    rw [zero,zero_mul,zero_mul]
  · have dead :
        (∏ p : C.PrivateColumnSite, U (Fin.natAdd domains (1-tag)) (a (.inl (.inr p)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) ((domain _ _).trans (ite_eq_right wrong))
    rw [dead,mul_zero,zero_mul]
  · have dead :
        (∏ p : {e // e ∈ C.activeReturns} × Fin 4, U (Fin.natAdd domains tag) (a (.inr p))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) ((domain _ _).trans (ite_eq_right wrong))
    rw [dead,mul_zero]

/-- On an occupied shared assignment all the fresh domain factors
equal one, leaving literally the original unary factors. -/
theorem actualQrimBase_unaryProduct_occupied (paidP paidQ : Fin b) (tag : Fin 2)
    (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (old : Fin g.vertices → Colour)
    (q : C.PrivateColumnSite → Domain (1-tag)) (cut : C.CutVariables (l := l) (r := r) tag) :
    let a := C.sharedOccupiedColours tag old q cut
    let w := (numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
      (g,numberedQrimContactRowsProgram.run input)
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    (w.base.unaries.map (MixedCode.unaryValue w.base.vertices (domains+2) U (a ∘ chart.symm))).prod =
      (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U old)).prod := by
  intro a w chart
  rw [C.actualQrimBase_unaryProduct input component read paidP paidQ tag U a]
  have col (p : C.PrivateColumnSite) : nativeColourTag (a (.inl (.inr p))) = 1-tag :=
    (nativeColourTag_eq_iff _ _).mpr (q p).property
  have row (p : {e // e ∈ C.activeReturns} × Fin 4) : nativeColourTag (a (.inr p)) = tag :=
    (nativeColourTag_eq_iff _ _).mpr (cut p.1 p.2).property
  simp only [domain,col,row,ite_true,Finset.prod_const_one,mul_one]
  rfl

end SymPlGH.TwoSorted.QrimPlacedRows
