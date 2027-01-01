module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGen
public import SymPlGH.Paper.Section15StepsLiftsContraction
public import SymPlGH.Paper.Section15StepsLiftsAnchoredNaturalGen

/-!
# Lemma 15.43(i) over a variable `K`: the fine classes pass the host from the contraction at the place

For any charts `K` of the wires of Part D (the charts of the shore, and those with the dual leg in the place of the
leg, Lemma 15.17(a)), the product of the host is its left action on the empty padded string, both being the
contraction `ε_{V, Vᵛ}` of two copies of the host (`hostMulGen_eq_hostLeftGen`). So when the contraction at the
place commutes with the passages of the fine classes of both sides (Lemma 15.42, (8a)), they pass the product of the
host and its two actions on every padded string (`fineHost_of_capConcatGen`); with the half braids of the passages of Lemma 15.26 through every padded
string, the passages have all the properties `FinePasses39Gen` that the lifts use (`finePasses39_of_capConcatGen`).

Paper: Lemma 15.43(i); Lemma 15.42; Lemma 15.17(a).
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
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

/-- The cap of the two middle letters of two copies of the host is the cap of the junction `ε_{V, Vᵛ}`. -/
theorem hostCapMid_eq_capJunction : hostCapMid M sort = capJunction M sort [true] [false] (padded []) rfl := by
  ext a b
  rcases b with ⟨g, t1, t2, t3, t4, u⟩
  rcases a with ⟨g', s1, s2, u'⟩
  cases u; cases u'
  simp only [hostCapMid, capJunction, Matrix.of_apply]
  apply if_congr _ rfl rfl
  change (g' = g ∧ s1 = t1 ∧ s2 = t4 ∧ t2 = t3) ↔ (g' = g ∧ ((s1, ()) : strType q [true]) = (t1, ()) ∧ t2 = t3 ∧
    ((s2, ()) : strType q [false]) = (t4, ()))
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; subst h2 h3; exact ⟨h1, rfl, h4, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, congrArg Prod.fst h2, congrArg Prod.fst h4, h3⟩

/-- **The product of the host is its left action on the empty padded string**: both are `ε_{V, Vᵛ}` on two copies
of the host. -/
theorem hostMulGen_eq_hostLeftGen : hostMulGen M K sort pc = hostLeftGen M K sort pc [] := by
  unfold hostMulGen hostLeftGen
  rw [hostCapMid_eq_capJunction]
  rfl

variable {d : FineCodeData M.X charts.right charts.left}
  (FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T)

/-- **The fine classes pass the host** (Lemma 15.43(i)) over a variable `K`: if the contraction at the place commutes
with the passages of the fine classes of both sides, they pass the product of the host and its two actions on every
padded string. -/
theorem fineHost_of_capConcatGen
    (h : ∀ b : Bool, CapConcatPasses M K sort pc (fun T => finePassOfGen (FPc T) b)) :
    FineHostGen M K d sort pc (fun T => FPc (padded T)) := by
  have hl : ∀ (b : Bool) (T : List Bool), PassesHostMap (finePassOfGen (FPc (padded [])) b)
      (finePassOfGen (FPc (padded T)) b) (finePassOfGen (FPc (padded T)) b) (hostLeftGen M K sort pc T) :=
    fun b T => h b [true] (T ++ [false]) (padded T) rfl (List.cons_ne_nil _ _) (by simp)
  have hr : ∀ (b : Bool) (T : List Bool), PassesHostMap (finePassOfGen (FPc (padded T)) b)
      (finePassOfGen (FPc (padded [])) b) (finePassOfGen (FPc (padded T)) b) (hostRightGen M K sort pc T) :=
    fun b T => h b (true :: T) [false] (padded T) (by simp [padded]) (List.cons_ne_nil _ _) (by simp)
  refine ⟨fun b => ?_, hl, hr⟩
  change PassesHostMap _ _ _ (hostMulGen M K sort pc)
  rw [hostMulGen_eq_hostLeftGen]
  exact hl b []

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer conj keep in
/-- **The passages of Lemma 15.39 as the lifts use them** (Lemma 15.43), over a variable `K`: if the contraction at
the place commutes with the passages of the fine classes of both sides, and the passages of Lemma 15.26 are half
braids with the passages through every padded string, then the passages pass the host and its actions and the
junctions, and the passages of Lemma 15.26, the products, units and cups of the letters and the anchored projections
commute with them. -/
theorem finePasses39_of_capConcatGen
    (h : ∀ b : Bool, CapConcatPasses M K sort pc (fun T => finePassOfGen (FPc T) b))
    (hbraid : ∀ (i j : Bool) (T : List Bool), ProbeHalfBraid (finePass d i j)
      (paddedFinePassGen M K d sort pc (fun T => FPc (padded T)) T i)
      (paddedFinePassGen M K d sort pc (fun T => FPc (padded T)) T j)) :
    FinePasses39Gen M K d sort pc FPc := by
  have hpass : ∀ i j : Bool, StringNaturalGen M K d sort pc (fun T => FPc (padded T))
      [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j) :=
    fun i j => stringNatural_pass_of_braidGen i j (hbraid i j)
  exact
    { host := fineHost_of_capConcatGen M K sort pc FPc h
      junction := fun b T T' => h b (true :: T) (T' ++ [false]) (padded (T ++ T')) (padded_junction_eq T T')
        (List.cons_ne_nil _ _) (by simp)
      pass := hpass
      mul := fun b => stringNatural_mulGen b
      unit := fun b => stringNatural_unitGen b
      cup := fun b dualFirst => stringNatural_cupGen b dualFirst
      anchored := fun L e he => AnchoredGen.stringNatural xfer conj keep hpass he }

end SymPlGH.Paper.Section15Steps
