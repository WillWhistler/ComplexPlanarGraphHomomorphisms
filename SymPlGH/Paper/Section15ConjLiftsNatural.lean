module

public import SymPlGH.Paper.Section15ConjFineMap
public import SymPlGH.Paper.Section15StepsLiftsRuleMaps

/-!
# Section 15.11, Lemmas 15.43 and 15.66: the maps of `𝔉₀` with the conjugate passages commute with the passages, and their lifts

The product `m_{J′}` of the second structure of piece labels (Lemma 15.66) is composed of `cp*`, of the
conjugate `ū` of the passage of Step 1, of passages of Step 1 and of the anchored projection of `J′`; so it commutes
with the passages of the objects of grade zero and has a lift. Here, for the passages `FPc` of Lemma 15.39, and given
that the conjugate passages `ū` satisfy (15.passingnat):

* `FineMapC.stringNaturalC`: every map of `FineMapC` satisfies (15.passingnat);
* `F0MapC.pass_naturalC`: every map of `F0MapC` commutes with the passages of the objects of grade zero through every
  padded string;
* `rule_L2C`, `rule_L2_shoreC`: rule (L2) for the maps of `F0MapC`: each has exactly one lift, the adjoint of a lift
  is the lift of the adjoint, and the lifts commute with the passages through every string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **Every map of `𝔉₁` with the conjugate passages commutes with the passages of the strings** through every
padded string (15.passingnat), for the passages of Lemma 15.39: the generators of `𝔉₁`, the conjugate passages, and
the closure under the operations of `𝔉₁`. -/
theorem FineMapC.stringNaturalC {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) (hpassC : ∀ i j : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [(i, false), (j, false)]
      [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ)))
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMapC M d sort pc (fun T => FPc (padded T)) L L' g) :
    StringNatural M d sort pc (fun T => FPc (padded T)) L L' g := by
  induction hg with
  | mul b => exact h39.mul b
  | unit b => exact h39.unit b
  | pass i j => exact h39.pass i j
  | passConj i j => exact hpassC i j
  | cup b df => exact h39.cup b df
  | anchored L e he => exact h39.anchored L e he
  | objProj L Pz e _ _ _ _ hk => exact stringNatural_of_keeps hk
  | id L => exact stringNatural_id L
  | comp _ _ ih₁ ih₂ => exact stringNatural_comp ih₁ ih₂
  | adjoint _ ih => exact stringNatural_adjoint ih
  | juxt _ _ ih₁ ih₂ => exact stringNatural_juxt ih₁ ih₂

/-- **Every map of `𝔉₀` with the conjugate passages commutes with the passages of the objects of grade zero through
every padded string** (15.passingnat), for the passages of Lemma 15.39. -/
theorem F0MapC.pass_naturalC {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) (hpassC : ∀ i j : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [(i, false), (j, false)]
      [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ)))
    {X X' : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    (hk : X.KeepsAll) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0MapC X X' f) (T : List Bool) :
    X'.pass T * (f ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ f) * X.pass T := by
  obtain ⟨g, hg, hcomm, rfl⟩ := hf
  exact GradeZeroRange.pass_natural hk (FineMapC.stringNaturalC h39 hpassC hg) hcomm T

/-- **(L2) Lifts of maps, with the conjugate passages**, for two lifted objects: every map of `F0MapC` has exactly one
lift; lifting respects adjoints; and the lifts commute with the passages through every string. -/
def rule_L2C {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X X' : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Y' : Lifted X') : Prop :=
  (∀ f, F0MapC X X' f → ∃! fl, IsLiftOf Y Y' f fl) ∧
  (∀ f fl, F0MapC X X' f → IsLiftOf Y Y' f fl → IsLiftOf Y' Y fᴴ flᴴ) ∧
  (∀ f fl, F0MapC X X' f → IsLiftOf Y Y' f fl →
    ∀ T, Y'.R T * (fl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ) ⊗ₖ fl) * Y.R T)

/-- Rule (L2) with the conjugate passages gives rule (L2): every map of `𝔉₀` is one of `F0MapC`. -/
theorem rule_L2_of_rule_L2C {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X X' : GradeZeroRange M d sort pc FP} {Y : Lifted X} {Y' : Lifted X'} (h : rule_L2C Y Y') : rule_L2 Y Y' :=
  ⟨fun f hf => h.1 f (F0MapC.ofF0Map hf), fun f fl hf hfl => h.2.1 f fl (F0MapC.ofF0Map hf) hfl,
    fun f fl hf hfl => h.2.2 f fl (F0MapC.ofF0Map hf) hfl⟩

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Rule (L2), lifts of maps, with the conjugate passages** (Lemmas 15.43, 15.66): at a place, for the passages of
Lemma 15.39, every map of `F0MapC` between two lifted objects of grade zero has exactly one lift; the adjoint of a
lift is the lift of the adjoint; and the lifts commute with the passages through every string. -/
theorem rule_L2_shoreC (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) (hpassC : ∀ i j : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [(i, false), (j, false)]
      [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ)))
    {X X' : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    (Y : Lifted X) (Y' : Lifted X') : rule_L2C Y Y' := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  have hk := GradeZeroRange.keepsAll xfer conj keep X
  refine ⟨fun f hf => ?_, fun f fl _ hfl => isLiftOf_adjoint hpc hfl,
    fun f fl hf hfl T => isLiftOf_passage hpc hfl T (F0MapC.pass_naturalC h39 hpassC hk hf T)⟩
  have hex := isLiftOf_liftOfMap hpc Y Y' f (liftHostPass_nat f (F0MapC.pass_naturalC h39 hpassC hk hf []))
  exact ⟨_, hex, fun fl' h' => isLiftOf_unique hpc h' hex⟩

end SymPlGH.Paper.Section15Steps
