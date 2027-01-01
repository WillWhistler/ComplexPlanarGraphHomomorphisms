module

public import SymPlGH.Evaluation.Odd.Record.FamLineTuples
public import SymPlGH.Evaluation.Odd.Record.FamProbeSize
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairSymm
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Family
public import SymPlGH.Decision.Compile.Bal.OddRows
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The tuple bound of the table of a support pair at the passages of the total-zero lifts (Section 44)

Lemma 15.16 and Section 44 (the passages of the lifts, the tensor of units fixed by the lift projection and
passed literally).

* `ProbeSide.unitPow_actual`: the tensor of units of a power of a probe is actual;
* `ProbeSide.card_power_succ_le`, `TotalZeroLift.card_range_le`: **the realized powers `P^{n+1}` of a probe have
  dimension at most `p^{n+1}`** when the realized probe has dimension at most `p`, and the range of a lift is at most
  its power;
* `card_slotPerm_le`: at most `(Q!)²` slot permutations when each sort has at most `Q` slots;
* `WordPassages.LineTuples.mono`: the tuple bound for a larger length;
* `TwistLines.lineTuples_of_lifts`: **the tuple bound of a table on twisted lines at the passages of a family of
  total-zero lifts** (`lineTuples_of_native`): the passages are actual (`letterPassage_actual`), the compressed tensors
  of units are actual, have the retractions by the units of the probes when the lifts fix the tensors of units
  (`unitPow_ruPow`) and pass every word (`TotalZeroLift.state_flip`); lifts of length two have realized ranges beside a
  line of dimension at most `p² k`;
* `famLiftTuples`: **the tuple bound `oddTableN Q h` of the table of a support pair at the passages of its total-zero
  lifts**, with the native data of `famLineTuples`, the projection rule of Lemma 15.16 (`famLifts_projRule`,
  `famLineProj`), at most `(Q!)²` slot permutations, a reference of dimension at most `k = Q^{2Q}`, at most `2Q ≤ 4Q`
  lifts, realized probes of dimension at most `p = (kQ)³`, and `b = φ(h)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

private alias cardLeOfMulEqOne := SymPlGH.Decision.Compile.Bal.card_le_of_mul_eq_one

namespace SymPlGH.Evaluation.Odd.Chains.ChainData.ProbeSide

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- **The tensor of units of a power of a probe is actual** when the unit of the probe is. -/
theorem unitPow_actual (s : D.ProbeSide) (hu : s.probe.unit ∈ act.actual) : ∀ n, s.unitPow n ∈ act.actual
  | 0 => act.id_mem _
  | n + 1 => by
    have hl : (λ_ (𝟙_ C)).inv ∈ act.actual := by
      rw [← d.adjoint_leftUnitor]
      exact act.adjoint_mem (act.leftUnitor_mem _)
    show (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n) ∈ act.actual
    refine act.comp_mem hl ?_
    rw [MonoidalCategory.tensorHom_def]
    exact act.comp_mem (act.whiskerRight_mem _ hu) (act.whiskerLeft_mem _ (unitPow_actual s hu n))

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realized powers `P^{n+1}` of a probe have dimension at most `p^{n+1}`** when the realized probe has dimension
at most `p`: the first factor beside the unit is the probe (the right unitor), and each further factor multiplies the
dimension by at most `p` (`card_tensor_le`). -/
theorem card_power_succ_le (s : D.ProbeSide) {p : ℕ} (hP : Fintype.card (G.obj s.probe.obj).bim.ι ≤ p) :
    ∀ n, Fintype.card (G.obj (s.power (n + 1))).bim.ι ≤ p ^ (n + 1)
  | 0 => by
    have h : Fintype.card (G.obj (s.probe.obj ⊗ 𝟙_ C)).bim.ι ≤ Fintype.card (G.obj s.probe.obj).bim.ι :=
      cardLeOfMulEqOne (BimCat.mat (G.map (ρ_ s.probe.obj).inv)) (BimCat.mat (G.map (ρ_ s.probe.obj).hom)) (by
        rw [← BimCat.mat_comp, ← G.map_comp, Iso.hom_inv_id, G.map_id, BimCat.mat_id])
    rw [pow_one]
    exact h.trans hP
  | n + 1 => by
    have h1 : Fintype.card (G.obj (s.probe.obj ⊗ s.power (n + 1))).bim.ι ≤
        Fintype.card (G.obj s.probe.obj ⊗ G.obj (s.power (n + 1))).bim.ι :=
      cardLeOfMulEqOne (BimCat.mat (G.μ s.probe.obj (s.power (n + 1))).hom)
        (BimCat.mat (G.μ s.probe.obj (s.power (n + 1))).inv) (by
          rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id])
    have h2 := (h1.trans (Decision.Compile.Bal.card_tensor_le _ _)).trans
      (Nat.mul_le_mul hP (card_power_succ_le s hP n))
    change Fintype.card (G.obj (s.probe.obj ⊗ s.power (n + 1))).bim.ι ≤ p ^ (n + 1 + 1)
    exact h2.trans_eq (by ring)

end SymPlGH.Evaluation.Odd.Chains.ChainData.ProbeSide

namespace SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realized range of a lift has dimension at most that of the realized power of the probe**, by the isometric
inclusion. -/
theorem card_range_le {s : D.ProbeSide} (X : TotalZeroLift s) :
    Fintype.card (G.obj X.range).bim.ι ≤ Fintype.card (G.obj (s.power X.n)).bim.ι :=
  cardLeOfMulEqOne (BimCat.mat (G.map (d.adjoint X.incl))) (BimCat.mat (G.map X.incl)) (by
    rw [← BimCat.mat_comp, ← G.map_comp, X.incl_iso, G.map_id, BimCat.mat_id])

end SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift

namespace SymPlGH.Evaluation.Frames

/-- **At most `(Q!)²` slot permutations** of two sorts with at most `Q` slots each. -/
theorem card_slotPerm_le {n : Bool → ℕ} {Q : ℕ} (h : ∀ s, n s ≤ Q) :
    Fintype.card (SlotPerm n) ≤ Q.factorial ^ 2 := by
  rw [Fintype.card_pi, Fintype.prod_bool, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, sq]
  exact Nat.mul_le_mul (Nat.factorial_le (h true)) (Nat.factorial_le (h false))

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Decision.Spaces.Pair.WordPassages

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] {d : MonoidalDagger C} {Ξ : Type} {T : LineData C} {Xs : Ξ → WordPassages d T}

/-- The tuple bound holds for every larger length. -/
theorem LineTuples.mono {n n' : ℕ} (h : LineTuples Xs n) (hn : n ≤ n') : LineTuples Xs n' := by
  obtain ⟨l, hl, hmem⟩ := h
  exact ⟨l, hl.trans hn, hmem⟩

end SymPlGH.Decision.Spaces.Pair.WordPassages

namespace SymPlGH.Decision.Spaces.Pair.TwistLines

open CategoryTheory MonoidalCategory Module SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
  SymPlGH.Decision.GroupBound

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F} (Tl : TwistLines D G)
  {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}

/-- **The tuple bound of a table on twisted lines at the passages of a family of total-zero lifts** (Section 44;
`lineTuples_of_native`): the passages of the lifts are actual (`letterPassage_actual`); the tensor of units of the
power of the probe compressed to a lift is actual, passes every word (`TotalZeroLift.state_flip`), and has the
retraction by the units of the probes when the lift fixes the tensor of units (`unitPow_ruPow`); lifts of length two
with realized probes of dimension at most `p` have realized ranges beside a line of dimension at most `p² k`. -/
theorem lineTuples_of_lifts {T : IntermediateField ℚ ℂ} [FiniteDimensional ℚ T] (Nc : G.NativeCoords)
    (hN : Nc.Native T act) (hfin : ActualFiniteRays act)
    (hmix : Tl.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst))
    {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} [Fintype Ξ] [Fintype Tl.Gl] {side : Ξ → Pk}
    (X : ∀ x, TotalZeroLift (S (side x))) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
    (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
    (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
    (proj : WordPassages.LineProj (fun x => Tl.wordPassages (lst := lst) (fun T => (X x).wordPassage T)))
    (hn : ∀ x, (X x).n = 2) {p : ℕ} (hP : ∀ b, Fintype.card (G.obj (S b).probe.obj).bim.ι ≤ p)
    {a k j : ℕ} (ha : Fintype.card Tl.Gl ≤ a) (hk : F.k ≤ k) (hj : Fintype.card Ξ ≤ j) :
    WordPassages.LineTuples (fun x => Tl.wordPassages (lst := lst) (fun T => (X x).wordPassage T))
      (a * 2 ^ k * (3 ^ (finrank ℚ T * (p ^ 2 * k) ^ 2)) ^ j) := by
  have hrp : ∀ x T, ((X x).wordPassage T).map ∈ act.actual := fun x T =>
    Realized.cablePassage_actual (fun b => (X x).letterPassage_actual b) T
  have hξa : ∀ x, ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ∈ act.actual := fun x =>
    act.comp_mem (ChainData.ProbeSide.unitPow_actual _ (ChainData.FamilyLaws.unit_actual (side x)) _)
      (act.adjoint_mem (X x).incl_actual)
  have hρu : ∀ x, ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫
      ((X x).incl ≫ ruPow ru (side x) (X x).n) = 𝟙 _ := fun x => by
    have e : ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ ((X x).incl ≫ ruPow ru (side x) (X x).n) =
        ((S (side x)).unitPow (X x).n ≫ (X x).proj) ≫ ruPow ru (side x) (X x).n := by
      simp only [TotalZeroLift.proj, Category.assoc]
    exact e.trans ((congrArg (· ≫ ruPow ru (side x) (X x).n) (fix x)).trans (unitPow_ruPow ru hru (side x) _))
  have hξ : ∀ x w, ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ▷ D.wordObj w ≫
      ((X x).wordPassage w).map = (λ_ (D.wordObj w)).hom ≫ (ρ_ (D.wordObj w)).inv ≫
        D.wordObj w ◁ ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) := fun x w => by
    have h := (X x).state_flip (ChainData.FamilyLaws.laws (side x)) w
    unfold ObjNatural at h
    exact h.trans (Category.assoc _ _ _)
  have ht : ∀ (g : Tl.Gl) (x : Ξ), Fintype.card (G.obj (X x).range ⊗ lineObj F (Tl.aut g)).bim.ι ≤ p ^ 2 * k :=
    fun g x => by
      have hr := TotalZeroLift.card_range_le G (X x)
      rw [hn x] at hr
      have hpow := ChainData.ProbeSide.card_power_succ_le G (S (side x)) (hP (side x)) 1
      have hline : Fintype.card (lineObj F (Tl.aut g)).bim.ι ≤ k := (Fintype.card_fin _).trans_le hk
      exact (Decision.Compile.Bal.card_tensor_le _ _).trans (Nat.mul_le_mul (hr.trans hpow) hline)
  exact Tl.lineTuples_of_native Nc hN hfin hmix (Xo := fun x => (X x).range) (fun x T => (X x).wordPassage T) hrp
    (fun x => (S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) hξa
    (fun x => (X x).incl ≫ ruPow ru (side x) (X x).n) hρu hξ proj ha hk hj ht

end SymPlGH.Decision.Spaces.Pair.TwistLines

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Decision.Arithmetic
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Compile.Bal (oddTableN oddTableK oddTableP oddTableT oddDimP factF phiC factF_eq phiC_eq)
open scoped Kronecker

variable (L : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Sides Notation.Real

set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

open scoped Notation.Tlf Notation.SN Notation.mN Notation.hN Notation.ExtN


set_option hygiene false in
local notation "GW" => ReadWords.functor (ReadWords.extRead (Act) (Fm).toShores.read)


include l₀ hl₀ r₀ hr₀ in
/-- **The tuple bound of the table of a support pair at the passages of its total-zero lifts** (Section 44):
when the record matrices of the leaves are realized, the tuples of the nonzero expressions of the table on the twisted
lines of the slot permutations, at the passages of the lifts of all the shores through the words, lie in a list of
length at most `n = (Q!)² 2^k 3^{4Qφ(h)t²}` (`oddTableN Q h`), `h` the tag period, for any `Q ≥ q`: with at most
`(Q!)²` slot permutations, a reference of dimension at most `k = Q^{2Q}`, at most `2Q ≤ 4Q` lifts and realized probes
of dimension at most `p = (kQ)³`. -/
theorem famLiftTuples (lxfer : LocalToFine D period M.X hl hr) {Q : ℕ} (hq : q ≤ Q)
    {mm : ℕ} {ll : Fin mm → SlotPerm (S.outer.slotCount O.sort)} {lw : Fin mm → List Bool}
    {lst : ∀ i, BimCat.lineObj (cornerRefFrobenius hV) ((Tlf).aut (ll i)) ⟶ (GW).obj ((ExtN).wordObj (lw i))}
    (hleaf : ∀ i, (SN).Realized O.sort O.res (.prod .ref (.word [])) (.prod .ref (.word (recWord rnatRecLetter (lw i))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData mm ll lw lst) i))) :
    Pair.WordPassages.LineTuples (fun x => (Tlf).wordPassages (lst := lst) (fun T => ((Lifts) x).wordPassage T))
      (oddTableN Q C.tagPeriod) := by
  have hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ Q := fun b => (M.card_outerFamily_X_le b).trans hq
  have hQ : 1 ≤ Q := positive.trans_le hq
  have hkp : oddTableK Q ≤ oddTableP Q := by
    have hk1 : 1 ≤ oddTableK Q := Nat.one_le_pow _ _ hQ
    calc oddTableK Q ≤ oddTableK Q * Q := Nat.le_mul_of_pos_right _ hQ
      _ ≤ (oddTableK Q * Q) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hdimP : oddDimP Q = oddTableP Q := max_eq_right hkp
  have := finiteDimensional_cycField C.tag_period_positive
  let inst : Fintype (Tlf).Gl := inferInstanceAs (Fintype (SlotPerm (S.outer.slotCount O.sort)))
  refine Pair.WordPassages.LineTuples.mono ((Tlf).lineTuples_of_lifts (T := cycField C.tagPeriod)
    (Pk := Fin (Fm).hR ⊕ Fin (Fm).hL) (S := Sides) (side := ofLex)
    (ReadWords.NativeReading.coords _)
    (ReadWords.NativeReading.native_coords _
      (famExt_native L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv))
    (ReadWords.extAct_finite _ _ _ _ _ (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots))
    (famRealMixed L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv hleaf)
    (Lifts) (fun k => ((Real) k).retract) (fun k => ((Real) k).unit_retract)
    (famLifts_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famLineProj L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv
      (fun x T => ((Lifts) x).wordPassage T)
      (famLifts_projRule M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ lxfer) hleaf)
    (famLifts_n M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (fun b => (card_famProbe_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw hq c₀
      b).trans_eq hdimP)
    (a := factF Q ^ 2) (k := oddTableK Q) (j := 4 * Q) ?_ ?_ ?_) ?_
  · simp only [factF_eq]
    exact card_slotPerm_le fun s => (O.full s).trans_le (hX s)
  · exact M.cornerRefFrobenius_k_le_oddTableK O hV hX
  · exact (M.card_famShores_le O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hX).trans (by omega)
  · rw [finrank_cycField C.tag_period_positive, ← phiC_eq, oddTableN, ← pow_mul,
      show oddTableP Q ^ 2 * oddTableK Q = oddTableT Q by rw [oddTableT, mul_comm],
      show phiC C.tagPeriod * oddTableT Q ^ 2 * (4 * Q) = 4 * Q * phiC C.tagPeriod * oddTableT Q ^ 2 by ring]

end SymPlGH.Evaluation.Odd.Record
