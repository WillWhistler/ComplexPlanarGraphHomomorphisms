module

public import SymPlGH.Paper.Section15FullFormsAuditExpansionFrame
public import SymPlGH.Evaluation.Odd.Record.ChargedFrame
public import SymPlGH.Evaluation.Odd.Record.CompileRecord
public import SymPlGH.Evaluation.Odd.Record.CompileProgram
public import SymPlGH.Geometry.PlaneTreeTwoProgram
public import SymPlGH.Geometry.ContourPrograms

/-!
# The finite set of tensors of Lemma 15.7, at every period

The datum of the expansion along a spanning tree (Lemma 15.7), read in a field `L`: the letters are the legs
`l(s, d)` of a side `s` and a degree `d`, each of dimension `n`, the dual of `l(s, d)` being `l(s, -d)`; the coupons
are, on each side, the function `1` on the legs of degree zero and its adjoint at the degrees `h_s k`, the copying maps
`l(s, a + b) → l(s, a) l(s, b)` and their adjoints, the effect of each weight, the normalised edge `C̃ = C/√n` as a map
and as a cap, and the leg expansion `l(s, -1) → l(s, 1) l(s, -1)` by the first basis vector and its adjoint
(`plainDatum`). These coupons form an expansion table with its laws at every entry period (`plainTable`,
`plainTable_laws`), and give the record compilation of the connected inputs of a cyclic presentation along every plane
tree program (`plainCompilation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryPeriod

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.ChargedFrame

section Datum

variable {q : ℕ}

/-- The function `1` on a leg. -/
def unitMatL (K : Type) [Field K] : Matrix (Fin q × Unit) Unit K := Matrix.of fun _ _ => 1

/-- The adjoint of the function `1`. -/
def counitL (K : Type) [Field K] : Matrix Unit (Fin q × Unit) K := Matrix.of fun _ _ => 1

/-- The copying map of a leg into two. -/
def nodeL (K : Type) [Field K] : Matrix (Fin q × (Fin q × Unit)) (Fin q × Unit) K :=
  Matrix.of fun yz x => if yz.1 = x.1 ∧ yz.2.1 = x.1 then 1 else 0

/-- Its adjoint. -/
def nodeAdjL (K : Type) [Field K] : Matrix (Fin q × Unit) (Fin q × (Fin q × Unit)) K :=
  Matrix.of fun x yz => if yz.1 = x.1 ∧ yz.2.1 = x.1 then 1 else 0

/-- The effect of a weight `g`. -/
def fieldL {K : Type} [Field K] (g : Fin q → K) : Matrix Unit (Fin q × Unit) K := Matrix.of fun _ x => g x.1

/-- A tree edge `c · B(x, y)`, the colour of the input first. -/
def edgeMapL {K : Type} [Field K] (c : K) (B : Fin q → Fin q → K) : Matrix (Fin q × Unit) (Fin q × Unit) K :=
  Matrix.of fun y x => c * B x.1 y.1

/-- An edge closed as a cap, `c · B(x, y)`. -/
def edgeCapL {K : Type} [Field K] (c : K) (B : Fin q → Fin q → K) : Matrix Unit (Fin q × (Fin q × Unit)) K :=
  Matrix.of fun _ xy => c * B xy.1 xy.2.1

/-- The leg expansion `v ↦ e₀ ⊗ v` by the first basis vector. -/
def legInL (K : Type) [Field K] : Matrix (Fin q × (Fin q × Unit)) (Fin q × Unit) K :=
  Matrix.of fun yz x => if yz.1.val = 0 ∧ yz.2.1 = x.1 then 1 else 0

/-- Its adjoint. -/
def legOutL (K : Type) [Field K] : Matrix (Fin q × Unit) (Fin q × (Fin q × Unit)) K :=
  Matrix.of fun x yz => if yz.1.val = 0 ∧ yz.2.1 = x.1 then 1 else 0

/-- **The leg expansion is an isometry.** -/
theorem legOutL_mul_legInL (K : Type) [Field K] :
    legOutL (q := q) K * legInL (q := q) K = (1 : Matrix (Fin q × Unit) (Fin q × Unit) K) := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  cases u
  cases u'
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  simp only [legOutL, legInL, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.one_apply, Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single (⟨0, hq⟩ : Fin q) (fun y _ hy => Finset.sum_eq_zero fun z _ => by
      have : y.val ≠ 0 := fun h => hy (Fin.ext h)
      simp [this]) (by simp)]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
  by_cases h : x = x' <;> simp [h]

variable (N : ℕ) [NeZero N] (Pr : Presentation q q) (Res : ResiduePalette Pr) {L : ExactFieldPresentation}
  (embed : Pr.field.K →+* L.K) (invRoot : L.K)

/-- The matrix of a coupon read in `L`; the reflected kinds of the charged coupon type are not used by the expansion
and carry the zero matrix. -/
def plainCouponMat : (c : ChargedCoupon N Pr) →
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters N) => q) (outWord N Pr c))
      (WordIdx (fun _ : Fin (Charged.dLetters N) => q) (inWord N Pr Res c)) L.K
  | ⟨_, .inl _⟩ => unitMatL L.K
  | ⟨_, .inr (.inl _)⟩ => counitL L.K
  | ⟨_, .inr (.inr (.inl _))⟩ => nodeL L.K
  | ⟨_, .inr (.inr (.inr (.inl _)))⟩ => nodeAdjL L.K
  | ⟨s, .inr (.inr (.inr (.inr (.inl i))))⟩ => fieldL (fun x => embed ((shoreFields Pr s).get i x))
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩ => edgeMapL invRoot (fun x y => embed (blockAt Pr s x y))
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩ => edgeCapL invRoot (fun x y => embed (blockAt Pr s x y))
  | ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩ => legInL L.K
  | ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩ => legOutL L.K
  | ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))))⟩ => 0

/-- **The datum of the expansion** in `L`: the letters `l(s, d)` of dimension `n`, the coupons of the expansion
(`plainCouponMat`) and the genuine cups and caps; it has one slot sort with no slot and the regular summand of
dimension one. -/
def plainDatum : RecordDatum L where
  sorts := Unit
  slots := fun _ => 0
  rdim := 1
  mul := Matrix.of fun _ _ => 1
  unit := fun _ => 1
  slotAction := fun _ => 1
  letters := Charged.dLetters N
  letterDim := fun _ => q
  dual := Charged.ddual N
  letterSort := fun _ => ()
  passage := fun _ => Matrix.of fun yv uy => if yv.1 = uy.2 then 1 else 0
  reader := fun _ _ => 1
  coupons := chargedCoupons N Pr
  couponIn c := inWord N Pr Res ((chargedCouponEquiv N Pr).symm c)
  couponOut c := outWord N Pr ((chargedCouponEquiv N Pr).symm c)
  coupon c := plainCouponMat N Pr Res embed invRoot ((chargedCouponEquiv N Pr).symm c)
  cup _ := Matrix.of fun yy _ => if yy.1 = yy.2.1 then 1 else 0
  cap _ := Matrix.of fun _ yy => if yy.1 = yy.2.1 then 1 else 0
  root := fun _ => 1
  reading := fun _ => 1
  conj := RingHom.id L.K

/-- The coupon matrix of the datum. -/
theorem plainDatum_couponMatrix {k' : Fin (chargedCoupons N Pr)} {c : ChargedCoupon N Pr}
    (hc : (chargedCouponEquiv N Pr).symm k' = c)
    (hin : (plainDatum N Pr Res embed invRoot).couponIn k' = inWord N Pr Res c)
    (hout : (plainDatum N Pr Res embed invRoot).couponOut k' = outWord N Pr c) :
    (plainDatum N Pr Res embed invRoot).couponMatrix k' hin hout = plainCouponMat N Pr Res embed invRoot c := by
  subst hc
  rfl

/-- **The coupons of the expansion as an expansion table.** -/
def plainTable : ExpansionTable (plainDatum N Pr Res embed invRoot) Pr Res N embed where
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
  invRoot := invRoot

/-- **The laws of the expansion table**, at a root inverse to `invRoot`. -/
theorem plainTable_laws (root : L.K) (hroot : invRoot * root = 1) :
    (plainTable N Pr Res embed invRoot).Laws root := by
  set T := plainTable N Pr Res embed invRoot
  have cm : ∀ (c : ChargedCoupon N Pr) hin hout,
      (plainDatum N Pr Res embed invRoot).couponMatrix (chargedCouponEquiv N Pr c) hin hout =
        plainCouponMat N Pr Res embed invRoot c :=
    fun c hin hout => plainDatum_couponMatrix N Pr Res embed invRoot (Equiv.symm_apply_apply _ _) hin hout
  refine ⟨hroot, fun s x => ?_, fun s g x => ?_, fun s a b y z x => ?_, fun s a b x y z => ?_,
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
    exact legOutL_mul_legInL L.K
  · rfl

end Datum

section Compilation

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period]

/-- The plane tree program of the connected inputs. -/
abbrev plainPlaneTree {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K) :
    Geometry.PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period)) :=
  Classical.choice (Geometry.nonempty_planeTreeProgram_odd ι Geometry.mapContourProgram)

/-- The datum of the expansion of a cyclic presentation, read in its field, with the edge `C/√n`. -/
abbrev cyclicDatum (C : FramedCyclicPresentation D period) : RecordDatum C.field :=
  plainDatum period (recordPresentation D C.embed) (recordPalette D period C.embed) (RingHom.id C.field.K) C.root⁻¹

/-- The expansion table of a cyclic presentation. -/
abbrev cyclicTable (C : FramedCyclicPresentation D period) :=
  plainTable period (recordPresentation D C.embed) (recordPalette D period C.embed) (RingHom.id C.field.K) C.root⁻¹

theorem cyclicTable_laws (C : FramedCyclicPresentation D period) : (cyclicTable C).Laws C.root :=
  plainTable_laws _ _ _ _ _ C.root (inv_mul_cancel₀ C.rootNonzero)

/-- **The record compilation of the connected inputs of a cyclic presentation along the expansion**, with the
root `√n` of its field. -/
def plainCompilation (C : FramedCyclicPresentation D period) :
    RecordCompilation (period := period) C.embed (cyclicDatum C) C.root :=
  recordCompilationOfPlaneTree C.embed (cyclicDatum C) C.root (cyclicTable C) (cyclicTable_laws C)
    (plainPlaneTree C.embed)

/-- The printer of the compiled expression. -/
def plainPrinter (C : FramedCyclicPresentation D period) :
    SymPlGH.Complexity.Structured.Program (OddContext D period C.embed) (List ExprToken) (oddContextBits D period C.embed)
      tokensBits :=
  compiledTokensProgram (cyclicTable C) (plainPlaneTree C.embed)

theorem plainPrinter_run (C : FramedCyclicPresentation D period) (x : OddContext D period C.embed) :
    (plainPrinter C).run x = ((plainCompilation C).expr x).tokens :=
  compiledTokensProgram_run (cyclicTable C) (cyclicTable_laws C) (plainPlaneTree C.embed) x

/-- The expansion frame of a cyclic presentation. -/
def plainFrame (C : FramedCyclicPresentation D period) : ExpansionFrame D period where
  L := C.field
  ι := C.embed
  datum := cyclicDatum C
  root := C.root
  compilation := plainCompilation C

end Compilation

end SymPlGH.Paper.OddWeightEveryPeriod
