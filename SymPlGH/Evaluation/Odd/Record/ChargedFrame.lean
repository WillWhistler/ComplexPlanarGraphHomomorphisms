module

public import SymPlGH.Evaluation.Odd.Record.OldFrameRoot
public import SymPlGH.Evaluation.Odd.Record.DegreeLetters
public import SymPlGH.Evaluation.Odd.Record.ExpansionCoupons

/-!
# The odd record datum on the charge-typed letters (Lemmas 15.7 and 15.17 and Theorem 15.1)

Lemma 15.7,
Section 15 (the leg expansion `V → Vᵛ ⊗ V` by the dual seed).

The letters are `l(s, d)` for a shore `s` and a degree `d` on the shore (`Charged.dletter`), carried by the
charged carrier of the shore at the grade of the charge of `d` (`chargedDCarrier`); the dual of `l(s, d)` is
`l(s, −d)`. The sorts and readers of a letter are those of its charged letter (`Charged.chargeOf`), and the passages
of a resolved frame through the charged letters give those through the letters (`ResolvedLetters.pullback`). The
coupons (`ChargedCoupon`) are, on each shore: the unit states on `l(s, 0)`, the counits on `l(s, h_s k)` (`h_s` the
shore order of the residue palette), the coordinate coproducts `l(s, a + b) → l(s, a) l(s, b)` and products for
degrees `a`, `b`, where the degree of the charge `0`, `h_s k` or `a + b` is either end of its window
(`Degree.canonOf`), so that the reflection of each is a coupon; the field effects on `l(s, r_i)` at the canonical
degree, the edge maps `l(s, −1) → l(!s, 1)`, the edge caps on `l(s, −1) l(!s, −1)`, the leg expansion
`l(s, −1) → l(s, 1) l(s, −1)` by the seed and its adjoint, and the reflections of these. The expansion table takes
the canonical ends. With the genuine cups and caps, the inputs give the datum on a resolved frame `Fr` with passages
`Lt` through the charged letters and given readers (`chargedResolvedInputs`, `chargedResolvedData`: the frame enters
only through its product, unit, slot action and passages), and its coupons form a `ComplexExpansionTable`
(`chargedResolvedTable`) with its laws (`chargedResolvedTable_laws`). On a slot resolution `R` of a code family the
inputs `chargedInputs` give the datum on old letters (`oldFrameDatumAt`), which is the datum on the resolved frame of
`R` with the opened readers of the natural actions (`chargedFrameDatum_eq_resolved`); its table and laws
(`chargedTable`, `chargedTable_laws`) are those of the resolved frame. The coupons are numbered by
`chargedCouponEquiv`; their number `chargedCoupons` is irreducible.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons

/-- The coordinate product of two letters into one. -/
def nodeAdjMat (q : ℕ) : Matrix (Fin q × Unit) (Fin q × (Fin q × Unit)) ℂ :=
  Matrix.of fun x yz => if yz.1 = x.1 ∧ yz.2.1 = x.1 then 1 else 0

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)

/-- The kinds of coupons on one shore: unit states, counits, coproducts, products, field effects,
edge map, edge cap, leg expansion and its adjoint, and the reflections (letter order reversed, letters dualized,
entries conjugated) of the field effects, the edge map, the edge cap and the two leg expansions; the reflections
of the other kinds are kinds of the same family. A unit state, a counit, a coproduct and a product carry an end of
the window (`Degree.canonOf`) for the degree of their charge. -/
abbrev ChargedKind (s : Bool) : Type :=
  Bool ⊕ (ZMod N × Bool) ⊕ (Degree N × Degree N × Bool) ⊕ (Degree N × Degree N × Bool) ⊕
    Fin (shoreFields Pr s).length ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin (shoreFields Pr s).length ⊕ Unit ⊕ Unit ⊕ Unit ⊕
    Unit

/-- **The coupons of the expanded diagram on the charge-typed letters.** -/
abbrev ChargedCoupon : Type := Σ s : Bool, ChargedKind N Pr s

namespace ChargedFrame

/-- The letter `l(s, d)`. -/
abbrev l (s : Bool) (d : Degree N) : Fin (Charged.dLetters N) := Charged.dletter N s d

/-- The input word of a coupon. -/
def inWord : ChargedCoupon N Pr → List (Fin (Charged.dLetters N))
  | ⟨_, .inl _⟩ =>
    []
  | ⟨s, .inr (.inl (k, f))⟩ =>
    [l N s (Degree.canonOf f ((Res.shoreOrder s : ZMod N) * k))]
  | ⟨s, .inr (.inr (.inl (a, b, f)))⟩ =>
    [l N s (Degree.canonOf f (a.charge + b.charge))]
  | ⟨s, .inr (.inr (.inr (.inl (a, b, _))))⟩ =>
    [l N s a, l N s b]
  | ⟨s, .inr (.inr (.inr (.inr (.inl i))))⟩ =>
    [l N s (Degree.canon (shoreFieldGrade Res s i : ZMod N))]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩ =>
    [l N s Degree.negOne]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩ =>
    [l N s Degree.negOne, l N (!s) Degree.negOne]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩ =>
    [l N s Degree.negOne]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩ =>
    [l N s Degree.one, l N s Degree.negOne]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))⟩ =>
    [l N s (-Degree.canon (shoreFieldGrade Res s i : ZMod N))]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))⟩ =>
    [l N s Degree.one]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))⟩ =>
    [l N (!s) Degree.one, l N s Degree.one]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))⟩ =>
    [l N s Degree.one]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))))))))⟩ =>
    [l N s Degree.one, l N s Degree.negOne]

/-- The output word of a coupon. -/
def outWord : ChargedCoupon N Pr → List (Fin (Charged.dLetters N))
  | ⟨s, .inl f⟩ =>
    [l N s (Degree.canonOf f 0)]
  | ⟨_, .inr (.inl _)⟩ =>
    []
  | ⟨s, .inr (.inr (.inl (a, b, _)))⟩ =>
    [l N s a, l N s b]
  | ⟨s, .inr (.inr (.inr (.inl (a, b, f))))⟩ =>
    [l N s (Degree.canonOf f (a.charge + b.charge))]
  | ⟨_, .inr (.inr (.inr (.inr (.inl _))))⟩ =>
    []
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩ =>
    [l N (!s) Degree.one]
  | ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩ =>
    []
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩ =>
    [l N s Degree.one, l N s Degree.negOne]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩ =>
    [l N s Degree.negOne]
  | ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))⟩ =>
    []
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))⟩ =>
    [l N (!s) Degree.negOne]
  | ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))⟩ =>
    []
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))⟩ =>
    [l N s Degree.one, l N s Degree.negOne]
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))))))))⟩ =>
    [l N s Degree.one]

variable (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ)

/-- The matrix of a coupon. -/
def couponMat : (c : ChargedCoupon N Pr) → Matrix (WordIdx (fun _ : Fin (Charged.dLetters N) => q) (outWord N Pr c))
    (WordIdx (fun _ : Fin (Charged.dLetters N) => q) (inWord N Pr Res c)) ℂ
  | ⟨_, .inl _⟩ =>
    unitStateMat q
  | ⟨_, .inr (.inl _)⟩ =>
    counitMat q
  | ⟨_, .inr (.inr (.inl _))⟩ =>
    nodeMat q
  | ⟨_, .inr (.inr (.inr (.inl _)))⟩ =>
    nodeAdjMat q
  | ⟨s, .inr (.inr (.inr (.inr (.inl i))))⟩ =>
    fieldMat (fields s i)
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩ =>
    edgeMapMat invRoot (block s)
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩ =>
    edgeCapMat invRoot (block s)
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩ =>
    legInMat (seed s)
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩ =>
    legOutMat (seed s)
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))⟩ =>
    fieldMat (fun x => star (fields s i x))
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))⟩ =>
    edgeMapMat (star invRoot) (fun x y => star (block s x y))
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))⟩ =>
    Matrix.of fun _ yx => star (invRoot * block s yx.2.1 yx.1)
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))⟩ =>
    Matrix.of fun zy x => star (seed s zy.2.1) * if zy.1 = x.1 then 1 else 0
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))))))))⟩ =>
    Matrix.of fun x zy => seed s zy.2.1 * if zy.1 = x.1 then 1 else 0

end ChargedFrame

open ChargedFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin q))
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)

/-- The number of the coupons. It is irreducible, so that comparing two data on different presentations does not
count their coupons. -/
def chargedCoupons : ℕ := Fintype.card (ChargedCoupon N Pr)

/-- The number of charged coupons is the cardinality of the charged coupon type. -/
theorem chargedCoupons_eq : chargedCoupons N Pr = Fintype.card (ChargedCoupon N Pr) := rfl

attribute [irreducible] chargedCoupons

/-- The numbering of the coupons. -/
def chargedCouponEquiv : ChargedCoupon N Pr ≃ Fin (chargedCoupons N Pr) :=
  (Fintype.equivFin _).trans (finCongr (chargedCoupons_eq N Pr).symm)

/-- The dual of the letter of degree `d` on shore `s` has degree `-d`. -/
theorem dual_letter (s : Bool) (d : Degree N) : Charged.ddual N (l N s d) = l N s (-d) :=
  Charged.ddual_dletter N s d

section Resolved

variable {slots : σ → ℕ}

/-- **The inputs of the odd datum on the degree letters of a resolved frame**, with the given readers of the charged
letters: the sort and the readers of a letter are those of its charged letter, the coupons of the expanded diagram
and the genuine cups and caps (equality of the two coordinates decided classically, as in `chargedInputs`). -/
def chargedResolvedInputs (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ) :
    ResolvedRecordInputs slots k (Charged.dLetters N) (fun _ => q) (Charged.ddual N) where
  letterSort a := letterSort (Charged.chargeOf N a)
  reader a := reader (Charged.chargeOf N a)
  coupons := chargedCoupons N Pr
  couponIn c := inWord N Pr Res ((chargedCouponEquiv N Pr).symm c)
  couponOut c := outWord N Pr ((chargedCouponEquiv N Pr).symm c)
  coupon c := couponMat N Pr Res fields block invRoot seed ((chargedCouponEquiv N Pr).symm c)
  cup _ := Matrix.of fun yy _ => @ite ℂ (yy.1 = yy.2.1) (Classical.propDecidable _) 1 0
  cap _ := Matrix.of fun _ yy => @ite ℂ (yy.1 = yy.2.1) (Classical.propDecidable _) 1 0
  root := 0
  reading := 0

/-- The cups of the resolved charged inputs. -/
theorem chargedResolvedInputs_cups (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ) :
    GenuineCupsOf (Charged.ddual N) (fun _ => rfl)
      (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader).cup := by
  intro a y₁ y₂
  dsimp only [chargedResolvedInputs, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
  · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
  · rfl

/-- The caps of the resolved charged inputs. -/
theorem chargedResolvedInputs_caps (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ) :
    GenuineCapsOf (Charged.ddual N) (fun _ => rfl)
      (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader).cap := by
  intro a z' z
  dsimp only [chargedResolvedInputs, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (congrArg Fin.val h1)) h2
  · exact absurd (Fin.ext (congrArg Fin.val h2)) h1
  · rfl

/-- **The odd record datum on the degree letters of a resolved frame**, from the passages `Lt` and the readers of
the charged letters, rooted at `h` and read at `e`. -/
abbrev chargedResolvedData (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
    (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
    (h e : Fin k → ℂ) : ComplexRecordData :=
  resolvedData Fr (Lt.pullback (Charged.chargeOf N))
    ((chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader).withRootReading Fr h e)

variable (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
  (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
  (h e : Fin k → ℂ)

/-- The coupon matrix of the resolved charged datum. -/
theorem couponMatrix_chargedResolved {k' : Fin (chargedCoupons N Pr)} {c : ChargedCoupon N Pr}
    (hc : (chargedCouponEquiv N Pr).symm k' = c)
    (hin : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).couponIn k' =
      inWord N Pr Res c)
    (hout : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).couponOut k' =
      outWord N Pr c) :
    (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).couponMatrix k' hin hout =
      couponMat N Pr Res fields block invRoot seed c := by
  subst hc
  rfl

/-- **The coupons of the charged datum on a resolved frame as an expansion table.** -/
def chargedResolvedTable :
    ComplexExpansionTable (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e)
      Pr Res N where
  legLetter := l N
  legDim _ _ := rfl
  dualCharge s d := dual_letter N s d
  unitState s := chargedCouponEquiv N Pr ⟨s, .inl false⟩
  unitState_in s := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  unitState_out s := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  counit s g := chargedCouponEquiv N Pr ⟨s, .inr (.inl (g, false))⟩
  counit_in s g := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  counit_out s g := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  node s a b := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inl (a, b, false)))⟩
  node_in s a b := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  node_out s a b := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  nodeAdj s a b := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inr (.inl (a, b, false))))⟩
  nodeAdj_in s a b := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  nodeAdj_out s a b := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  fieldEffect s i := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inr (.inr (.inl i))))⟩
  fieldEffect_in s i := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  fieldEffect_out s i := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  edgeMap s := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩
  edgeMap_in s := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  edgeMap_out s := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  edgeCap s := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩
  edgeCap_in s := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  edgeCap_out s := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  legIn s := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩
  legIn_in s := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  legIn_out s := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  legOut s := chargedCouponEquiv N Pr ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩
  legOut_in s := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl
  legOut_out s := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr _)) = _
    rw [Equiv.symm_apply_apply]; rfl

/-- **The laws of the coupons of the charged datum on a resolved frame**, for normalised seeds. -/
theorem chargedResolvedTable_laws (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1) :
    (chargedResolvedTable N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).Laws fields block
      invRoot := by
  set T := chargedResolvedTable N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
  have cm : ∀ (c : ChargedCoupon N Pr) hin hout,
      (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).couponMatrix
        (chargedCouponEquiv N Pr c) hin hout = couponMat N Pr Res fields block invRoot seed c :=
    fun c hin hout => couponMatrix_chargedResolved N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
      (Equiv.symm_apply_apply _ _) hin hout
  refine ⟨fun s x => ?_, fun s g x => ?_, fun s a b y z x => ?_, fun s a b x y z => ?_,
    fun s i x => ?_, fun s y x => ?_, fun s x y => ?_, fun s => ?_, fun s u x y => ?_⟩
  · exact (congrFun (congrFun (cm _ (T.unitState_in s) (T.unitState_out s)) _) _).trans rfl
  · exact (congrFun (congrFun (cm _ (T.counit_in s g) (T.counit_out s g)) _) _).trans rfl
  · exact (congrFun (congrFun (cm _ (T.node_in s a b) (T.node_out s a b)) _) _).trans rfl
  · exact (congrFun (congrFun (cm _ (T.nodeAdj_in s a b) (T.nodeAdj_out s a b)) _) _).trans rfl
  · exact (congrFun (congrFun (cm _ (T.fieldEffect_in s i) (T.fieldEffect_out s i)) _) _).trans rfl
  · exact (congrFun (congrFun (cm _ (T.edgeMap_in s) (T.edgeMap_out s)) _) _).trans rfl
  · exact (congrFun (congrFun (cm _ (T.edgeCap_in s) (T.edgeCap_out s)) _) _).trans rfl
  · have h1 := cm _ (T.legOut_in s) (T.legOut_out s)
    have h2 := cm _ (T.legIn_in s) (T.legIn_out s)
    erw [h1, h2]
    exact legOutMat_mul_legInMat (seed s) (norm s)
  · show @ite ℂ _ (Classical.propDecidable _) 1 0 = _
    split_ifs with h1 h2 h2
    · rfl
    · refine absurd (Fin.ext ?_) h2
      have h3 := congrArg Fin.val h1
      simp only [ComplexExpansionTable.colour, Fin.val_cast]
      exact h3
    · refine absurd (Fin.ext ?_) h1
      have h3 := congrArg Fin.val h2
      simp only [ComplexExpansionTable.colour, Fin.val_cast] at h3
      exact h3
    · rfl

end Resolved

/-- **The charged letters**: the legs of every grade on both shores, whole carriers; their passages are read
through the letters of the datum. -/
abbrev chargedCLetters : EvenLetterFamily F :=
  EvenLetterFamily.ofOld (2 * N) (fun _ => q) (chargedCarrier N V W) (Charged.dual N)

/-- **The letters of the datum**: the degree letters of both shores, whole carriers of their charged letters. -/
abbrev chargedLetters : EvenLetterFamily F :=
  EvenLetterFamily.ofOld (Charged.dLetters N) (fun _ => q) (chargedDCarrier N V W) (Charged.ddual N)

open scoped Classical in
/-- **The inputs of the odd datum on the degree letters**, on the slot resolution `R`: the sort of a letter is that
of its charged letter. -/
def chargedInputs : EvenRecordInputs F (chargedLetters N V W) k where
  slots := F.slotCount sort
  slotAction := R.α
  letterSort a := letterSort (Charged.chargeOf N a)
  reader := fun _ _ => 0
  coupons := chargedCoupons N Pr
  couponIn c := inWord N Pr Res ((chargedCouponEquiv N Pr).symm c)
  couponOut c := outWord N Pr ((chargedCouponEquiv N Pr).symm c)
  coupon c := couponMat N Pr Res fields block invRoot seed ((chargedCouponEquiv N Pr).symm c)
  cup _ := Matrix.of fun yy _ => if yy.1 = yy.2.1 then 1 else 0
  cap _ := Matrix.of fun _ yy => if yy.1 = yy.2.1 then 1 else 0
  root := 0
  reading := 0

variable (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a)) (h e : Fin k → ℂ)

/-- **The odd record datum on the degree letters**, the readers of a letter those of its charged letter, rooted at
`h` and read at `e`. -/
abbrev chargedFrameDatum : ComplexRecordData :=
  oldFrameDatumAt R (Charged.dLetters N) (fun _ => q) (chargedDCarrier N V W) (Charged.ddual N)
    (chargedInputs N Pr Res R V W fields block invRoot seed letterSort) (fun a => rd (Charged.chargeOf N a)) h e

/-- **The coupons of the charged datum as an expansion table**: the table of the charged datum on the resolved frame
of the slot resolution. -/
def chargedTable :
    ComplexExpansionTable (chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e)
      Pr Res N :=
  chargedResolvedTable N Pr Res fields block invRoot seed letterSort R.resolvedFrame
    ((chargedCLetters N V W).resolvedLetters R)
    (fun a i => openedActionReader R (2 * N) (fun _ => q) (chargedCarrier N V W) a (rd a) i) h e

end SymPlGH.Evaluation.Odd.Record
