module

public import SymPlGH.Paper.Section14PlusDiscPrograms
public import SymPlGH.Paper.Section14PlusDiscLinkDisc
public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14Rule1Lemma

/-!
# The direction codes and the directions of the values of the discs of `D⁺` (proof of Lemma 14.36)

* `dirCodeOf_eq_discPairCode`: the code of the direction of a value of a disc at a station (`dirCodeOf`, the pair of the
  top label and the index of the line) is the pair code of the tables of the discs (`discPairCode`), so that the direction
  query by the table of pair codes (`discPairOut`, `codeList_getD`) reads it;
* `pairCodes_getD`: **the query of the pair codes reads the pair codes**, when every value is a nonzero multiple of the
  map of its shape at its choice at the values of its row, every line is among the directions and every top label is
  that of the shape at the choice;
* `plusDiscVal_directions`: **one list of directions for the values of the discs of `D⁺`** at a bound on the ports
  (Lemma 14.56): every value of a key that is a station row of an expression of the expansion, read with mirrors, at an
  input word of length at most `N` and a front of lines, has its direction in the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

/-! ## The direction code as a pair code -/

section Code

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} [Fintype R.Perms]

/-- **The direction code of a value of a disc is its pair code**: the code of its line among the directions and the
index of its top label. -/
theorem dirCodeOf_eq_discPairCode {r : ℕ} [NeZero r] (hr : 0 < r) (dir : Fin r → M.PRow) (g : R.Perms) (x : M.PRow) :
    dirCodeOf hr dir g x = discPairCode (K := L.K) dir x (Fintype.equivFin R.Perms g) := by
  unfold dirCodeOf discPairCode dirCode
  congr 2

end Code

/-! ## The map of Rule 1 up to the scalar of its local matrix -/

section Scalar

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- The composite step is linear in the local matrix. -/
theorem compPL_smul (v : List (Fin R.letters)) (c : L.K) (B : M.LMat) :
    compPL (M := M) v (c • B) = c • compPL (M := M) v B := by
  refine LinearMap.ext fun G => funext fun p => funext fun o => funext fun q => ?_
  simp only [compPL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, MoritaLines.compP, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **The map of Rule 1 at a local tensor whose local matrix is a multiple of `B`** is the same multiple of the map
at `B`: the composite step at `B` after the map of the arrangement. -/
theorem rule1Map_eq_smul (ρ : H) (c : Fin M.blocks) {u w v : List (Fin n)} (Λ' : Expr S u w)
    (μΛ : Expr.Labels R.Perms readers Λ') (F : C1Front S w v) (lab : F.Local readers R.Perms) (a : L.K) (B : M.LMat)
    (hB : ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' μΛ 1 1) = a • B) :
    rule1Map ML T mat A readers hreaders act ρ c Λ' μΛ F lab =
      a • (compPL (T.word w (leftLift T.σ w ρ)) B).compMultilinearMap
        (c1Map ML T mat A readers hreaders act ρ 1 1 c F lab) := by
  rw [rule1Map, hB, compPL_smul]
  rfl

open Classical in
/-- **The map `Λ_𝐥` of Rule 1 at a local tensor whose local matrix is a multiple of `B`**: the same multiple of the map
at `B` where the lists compose, zero where they do not. -/
theorem rule1Lam_eq_smul (ρ : H) (c : Fin M.blocks) {u w v : List (Fin n)} (Λ' : Expr S u w)
    (μΛ : Expr.Labels R.Perms readers Λ') (k : R.Perms) (F : C1Front S w v) (lab : F.Local readers R.Perms) (a : L.K)
    (B : M.LMat)
    (hB : ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' μΛ 1 1) = a • B) :
    rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ k F lab =
      a • (if R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' μΛ ∧
          C1Front.ListsAgree laws T mat A readers act ρ F lab ∧
          k = F.topList lab * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ) then
        (compPL (T.word w (leftLift T.σ w ρ)) B).compMultilinearMap
          (c1Map ML T mat A readers hreaders act ρ 1 1 c F lab) else 0) := by
  unfold rule1Lam
  split_ifs
  · exact rule1Map_eq_smul ML T mat A readers hreaders act ρ c Λ' μΛ F lab a B hB
  · rw [smul_zero]

end Scalar

/-! ## The query of the pair codes -/

section PairQuery

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r₀ g : ℕ} [NeZero r₀] [NeZero (r₀ * g)]
  (Sh : DiscShapes K V (r₀ * g)) (dir : Fin r₀ → V) (topOf : Fin Sh.count → Fin (r₀ * g) → Fin g)
  {E : Type} {eE : BitEncoding E} {d : ℕ}
  (entsP : Program E (List (FoldDiscEntry Sh.count)) eE (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((E × ℕ) × List (Fin d)) (Fin (r₀ * g))
    (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding (r₀ * g)))

/-- **The query of the pair codes is a program** of the environment, the entry and the tuple. -/
theorem exists_pairQueryP :
    ∃ P : Program ((E × ℕ) × List (Fin d)) (Fin (r₀ * g))
        (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding (r₀ * g)),
      ∀ e t zs, P.run ((e, t), zs) = (codeList Sh entsP chooseP (discPairOutB Sh dir topOf) e zs).getD t 0 :=
  exists_codeQueryP Sh entsP chooseP (discPairOutB Sh dir topOf) Sh.maxHoles (discPairOutB_long Sh dir topOf)

variable {n : ℕ}

/-- **The query of the pair codes reads the pair codes** (the field `read` of `FoldHyps`, at the directions): let the
value of every entry at a tuple of `Inv` be a nonzero multiple of the map of its shape at its choice at the values of
the earlier entries of its row, with rows of the lengths of the shape, let the line of every value be among the
directions, and let the top label of every entry be that of its shape at its choice. Then the codes computed at the
tuple are the pair codes of the values and the top labels. -/
theorem pairCodes_getD (e : E) (dom : (Fin n → Fin d) → Prop) (val : ℕ → (Fin n → Fin d) → V)
    (top : ℕ → (Fin n → Fin d) → Fin g)
    (hval : ∀ t (ht : t < (entsP.run e).length) z, dom z →
      ((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).length =
          Sh.holes (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z)) ∧
        (∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z)), p < t) ∧
        top t z = topOf (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z)) ∧
        ∃ c : K, c ≠ 0 ∧ val t z = c • Sh.map (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z))
          (fun j => val (((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).getD j 0) z))
    (hrange : ∀ t < (entsP.run e).length, ∀ z, dom z → lineDir K (val t z) ∈ Set.range dir)
    {t : ℕ} (ht : t < (entsP.run e).length) {z : Fin n → Fin d} (hz : dom z) :
    (codeList Sh entsP chooseP (discPairOutB Sh dir topOf) e (List.ofFn z)).getD t 0 =
      discPairCode (K := K) dir (val t z) (top t z) := by
  refine codeList_getD Sh entsP chooseP (discPairOutB Sh dir topOf) e dom
    (fun p z => discPairCode (K := K) dir (val p z) (top p z)) (fun m hm z hz => ?_) ht hz
  obtain ⟨hlen, hlt, htop, c, hc, hv⟩ := hval m hm z hz
  refine ⟨hlt, ?_⟩
  set row := (entsP.run e)[m].row (chooseP.run ((e, m), List.ofFn z))
  have hlen' : (row.map fun p => val p z).length = Sh.holes (entsP.run e)[m].1 (chooseP.run ((e, m), List.ofFn z)) := by
    rw [List.length_map]; exact hlen
  rw [discPairOutB_eq Sh dir topOf _ _ _ (by rw [List.length_map]; exact hlen)]
  refine discPairCode_eq_out Sh dir topOf _ _ _ _ _ _ ?_ hlen' (fun x hx => ?_) c hc ?_ htop
  · simp only [List.map_map, Function.comp_def, discPairLine_code]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hrange p (lt_trans (hlt p hp) hm) z hz
  · rw [hv]
    congr 2
    funext j
    have hj : (j : ℕ) < row.length := by rw [hlen]; exact j.isLt
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map, List.getD_eq_getElem _ _ hj]

variable (topOfT : Fin Sh.count → Fin (r₀ * g) → List (Fin g) → Fin g)

/-- **The query of the pair codes with the top from the inner tops is a program.** -/
theorem exists_pairQueryPT :
    ∃ P : Program ((E × ℕ) × List (Fin d)) (Fin (r₀ * g))
        (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding (r₀ * g)),
      ∀ e t zs, P.run ((e, t), zs) = (codeList Sh entsP chooseP (discPairOutTB Sh dir topOfT) e zs).getD t 0 :=
  exists_codeQueryP Sh entsP chooseP (discPairOutTB Sh dir topOfT) Sh.maxHoles (discPairOutTB_long Sh dir topOfT)

/-- **The query of the pair codes with the top from the inner tops reads the pair codes** (the field `read` of
`FoldHyps`): as `pairCodes_getD`, the top label of every entry being that of its shape at its choice and the top labels
of the entries of its row (the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ` of a disc of Rule 1). -/
theorem pairCodes_getD_T (e : E) (dom : (Fin n → Fin d) → Prop) (val : ℕ → (Fin n → Fin d) → V)
    (top : ℕ → (Fin n → Fin d) → Fin g)
    (hval : ∀ t (ht : t < (entsP.run e).length) z, dom z →
      ((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).length =
          Sh.holes (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z)) ∧
        (∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z)), p < t) ∧
        top t z = topOfT (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z))
          (((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).map fun p => top p z) ∧
        ∃ c : K, c ≠ 0 ∧ val t z = c • Sh.map (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z))
          (fun j => val (((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).getD j 0) z))
    (hrange : ∀ t < (entsP.run e).length, ∀ z, dom z → lineDir K (val t z) ∈ Set.range dir)
    {t : ℕ} (ht : t < (entsP.run e).length) {z : Fin n → Fin d} (hz : dom z) :
    (codeList Sh entsP chooseP (discPairOutTB Sh dir topOfT) e (List.ofFn z)).getD t 0 =
      discPairCode (K := K) dir (val t z) (top t z) := by
  refine codeList_getD Sh entsP chooseP (discPairOutTB Sh dir topOfT) e dom
    (fun p z => discPairCode (K := K) dir (val p z) (top p z)) (fun m hm z hz => ?_) ht hz
  obtain ⟨hlen, hlt, htop, c, hc, hv⟩ := hval m hm z hz
  refine ⟨hlt, ?_⟩
  set row := (entsP.run e)[m].row (chooseP.run ((e, m), List.ofFn z))
  have hlen' : (row.map fun p => val p z).length = Sh.holes (entsP.run e)[m].1 (chooseP.run ((e, m), List.ofFn z)) := by
    rw [List.length_map]; exact hlen
  rw [discPairOutTB_eq Sh dir topOfT _ _ _ (by rw [List.length_map]; exact hlen)]
  refine discPairCode_eq_outT Sh dir topOfT _ _ _ _ _ _ ?_ hlen' (fun x hx => ?_) c hc ?_ ?_
  · simp only [List.map_map, Function.comp_def, discPairLine_code]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hrange p (lt_trans (hlt p hp) hm) z hz
  · rw [hv]
    congr 2
    funext j
    have hj : (j : ℕ) < row.length := by rw [hlen]; exact j.isLt
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map, List.getD_eq_getElem _ _ hj]
  · rw [htop]
    simp only [List.map_map, Function.comp_def, discPairTop_code]

end PairQuery

/-! ## The choices read by the query of the labels -/

section Choice

variable {E : Type} {eE : BitEncoding E} {d r : ℕ}

/-- **The choice of an entry is the value of a label at the tuple**: from the query of the labels and the program of
the label of every entry (the label of the local labels of its local tensor), the choice program. -/
theorem exists_labelChooseP
    (labQ : Program ((E × ℕ) × List (Fin d)) (Fin r)
      (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
    (lblP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    ∃ P : Program ((E × ℕ) × List (Fin d)) (Fin r)
        (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r),
      ∀ e t zs, P.run ((e, t), zs) = labQ.run ((e, lblP.run (e, t)), zs) :=
  ⟨labQ.comp ((((projectFirst eE NB).comp (projectFirst _ _)).fanout
      (lblP.comp (projectFirst (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))))).fanout
    (projectSecond _ _)), fun e t zs => by
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]⟩

/-- **The choice program reads the labels of the entries** on the domain, when the query reads the labels there. -/
theorem labelChoose_read {arity : E → ℕ} (dom : (x : E) → (Fin (arity x) → Fin d) → Prop)
    (lab : (x : E) → ℕ → (Fin (arity x) → Fin d) → Fin r)
    (labQ P : Program ((E × ℕ) × List (Fin d)) (Fin r)
      (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
    (lblP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (hP : ∀ e t zs, P.run ((e, t), zs) = labQ.run ((e, lblP.run (e, t)), zs))
    (hread : ∀ x i a, dom x a → labQ.run ((x, i), List.ofFn a) = lab x i a) :
    ∀ x t a, dom x a → P.run ((x, t), List.ofFn a) = lab x (lblP.run (x, t)) a := fun x t a ha => by
  rw [hP, hread x _ a ha]

end Choice

/-! ## Every labelling with mirrors comes from a labelling -/

section LabelsMap

open SymPlGH.Evaluation.Odd.Record.Expr in
/-- **The labels carried along a map of coupon types are onto**: every labelling of the image of an expression is the
image of a labelling of the expression. -/
theorem labelsMap_onto {n : ℕ} {S S' : CouponSignature n} (G : Type) (readers : Fin n → ℕ)
    (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (μ' : Expr.Labels G readers (mapSig f hin hout e)),
      ∃ μ, labelsMap G readers f hin hout e μ = μ'
  | _, _, .coupon k, μ' => ⟨cast (labels_cast G readers (hin k) (hout k) (.coupon (f k))) μ', by
      simp only [labelsMap]
      exact (cast_cast _ _ _).trans (cast_eq _ _)⟩
  | _, _, .id _, μ' => ⟨μ', rfl⟩
  | _, _, .read _, μ' => ⟨μ', rfl⟩
  | _, _, .comp e e', μ' => by
      obtain ⟨μ₁, h₁⟩ := labelsMap_onto G readers f hin hout e μ'.2.1
      obtain ⟨μ₂, h₂⟩ := labelsMap_onto G readers f hin hout e' μ'.2.2
      exact ⟨(μ'.1, μ₁, μ₂), by
        change (μ'.1, labelsMap G readers f hin hout _ μ₁, labelsMap G readers f hin hout _ μ₂) = μ'
        rw [h₁, h₂]
        rfl⟩
  | _, _, .tensor e e', μ' => by
      obtain ⟨μ₁, h₁⟩ := labelsMap_onto G readers f hin hout e μ'.2.1
      obtain ⟨μ₂, h₂⟩ := labelsMap_onto G readers f hin hout e' μ'.2.2
      exact ⟨(μ'.1, μ₁, μ₂), by
        change (μ'.1, labelsMap G readers f hin hout _ μ₁, labelsMap G readers f hin hout _ μ₂) = μ'
        rw [h₁, h₂]
        rfl⟩

end LabelsMap

/-! ## The directions of the values of the discs of `D⁺` -/

section Directions

open SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **A value of a disc of `D⁺` at a station**: a station row of an expression of the expansion read with mirrors, at
an input word of length at most `N` and a front of lines. -/
def PlusStationValue (N : ℕ) (w : (plusML X R ex).PRow) : Prop :=
  ∃ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (u v : List (Fin (plusRD X R ex).letters))
    (e : Expr (plusRD X R ex).signature u v)
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e) (tw : TSel (𝐫𝐝))
    (hw : tw.letters = v) (c : Fin (plusML X R ex).blocks),
    u.length ≤ N ∧
      (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (plusML X R ex).isLine y.1) ∧
      w = stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors e)
        ((plusRD X R ex).labelsToMirrors e μ) tw hw c

/-- **One list of directions for the values of the discs of `D⁺`** (Lemma 14.56, the field `hrange`): at a bound `N`
on the ports, a finite injective list of directions contains the direction of every value of a disc at a station, and
in particular of every value `discVal x key ℓ` of a key of the list of the discs that is such a value. -/
theorem plusDiscVal_directions (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    ∃ (r : ℕ) (dir : Fin r → (plusML X R ex).PRow), Function.Injective dir ∧
      ∀ w, PlusStationValue X R ex N w → lineDir (routeLetters X).K.K w ∈ Set.range dir := by
  obtain ⟨r, dir, hi, hd⟩ := plusStationRow_directions_toMirrors X R ex Cp finite hcoupon N
  refine ⟨r, dir, hi, ?_⟩
  rintro w ⟨ρ, u, v, e, μ, tw, hw, c, hu, hl, rfl⟩
  exact hd ρ e μ hu tw hw hl c

/-- **The directions of the values at labellings with mirrors** (Lemma 14.56, the field `hrange`, in the form of
`plusDisc_rule1`): every station row of an expression of the expansion read with mirrors, at any labelling of its
image with mirrors, an input word of length at most `N` and a front of lines, has its direction in the list. -/
theorem plusDiscVal_directions_mirrors (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    ∃ (r : ℕ) (dir : Fin r → (plusML X R ex).PRow), Function.Injective dir ∧
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
        (e : Expr (plusRD X R ex).signature u v)
        (μ' : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) ((plusRD X R ex).toMirrors e)), u.length ≤ N →
        ∀ (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
          (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (plusML X R ex).isLine y.1) →
          ∀ c : Fin (plusML X R ex).blocks,
            lineDir (routeLetters X).K.K (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
              ((plusRD X R ex).toMirrors e) μ' tw hw c) ∈ Set.range dir := by
  obtain ⟨r, dir, hi, hd⟩ := plusStationRow_directions_toMirrors X R ex Cp finite hcoupon N
  refine ⟨r, dir, hi, fun ρ u v e μ' hu tw hw hl c => ?_⟩
  obtain ⟨μ, rfl⟩ := labelsMap_onto _ _ _ _ _ e μ'
  exact hd ρ e μ hu tw hw hl c

end Directions

end SymPlGH.Paper.Section14Record
