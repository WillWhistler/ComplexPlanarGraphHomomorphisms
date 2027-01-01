module

public import SymPlGH.Paper.RealHadamard.PrefixSumsIsingFull

/-!
# The prefix sums of the transfer in closed form

For Lemma 49.4: the word and label stages. Outside the zero case, the prefix sum at a node of the word
stage is the scale per edge, the local factor per vertex, the closed zero sheet computed by the
scalar split, the signs of the read bits and the pinned Ising sums of the flat graph
(`prefixValue_word_eq`). In the zero case it is zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r l' r' e q m n : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H) (g : PlaneInput)

/-- The degree of a vertex of either shore. -/
abbrev sideDegree (v : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices) : ℕ :=
  (sideGraph (edgeLeft g) (edgeRight g)).degree v

/-- The local factor of a vertex of either shore, in the coefficient field. -/
def sideFactorIn : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices → F.K
  | .inl a => S.leftFactor (sideDegree g (.inl a))
  | .inr b => S.rightFactor (sideDegree g (.inr b))

/-- The scale per edge and the local factor per vertex. -/
def scaleFactor' : F.K := S.scale ^ g.val.edges.length * ∏ v, sideFactorIn S g v

/-- The shores of the flat vertices: `true` on the left. -/
def shoresList : List Bool :=
  List.ofFn fun v : Fin (g.val.leftVertices + g.val.rightVertices) => decide
      (v.val < g.val.leftVertices)

/-- The word pins of a node at a vertex of either shore. -/
def sideBits (u : List Bool) : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices → Fin e →
    Option Bool :=
  Sum.elim (leftBits g (orderW g) u) (rightBits g (orderW g) u)

/-- The signs of the read word bits. -/
def wordSigns (u : List Bool) : F.K :=
  ∏ v, ∏ j, pinSign (sideSite S v (sideDegree g v) j) (sideBits g u v j)

/-- The pinned Ising sums of the flat graph, as computed by `isingPrefixProgram`. -/
def isingWord (u : List Bool) : F.K :=
  (isingPrefixProgram F S.coupling S.leftSite S.rightSite S.period S.period_pos S.leftSite_mod
    S.rightSite_mod).run ((flatPlane g, shoresList g), u)

/-- The closed zero sheet, computed by the scalar split at the end of the greedy run. -/
def closedSheet (c₀ : Fin q) : F.K :=
  sheetFormula SP hH g (fun _ => none) (fun _ => none)
    (greedyRun (flatCode g.val).vertices (flatCode g.val).edges).length
    (List.ofFn fun _ : Fin (g.val.leftVertices + g.val.rightVertices) => ((row c₀).2 : ℕ)) []

/-- **The prefix sum of the word stage in closed form.** -/
def wordValue (c₀ : Fin q) (u : List Bool) : F.K :=
  scaleFactor' S g * closedSheet SP hH g (row := row) c₀ * (wordSigns S g u * isingWord S g u)

theorem sideBits_flat (u : List Bool) (v : Fin (g.val.leftVertices + g.val.rightVertices))
    (ν : Fin e) :
    sideBits g u (flatVertexEquiv g v) ν = isingPin (orderW g)
        (g.val.leftVertices + g.val.rightVertices)
      u v ν.val := by
  induction v using Fin.addCases with
  | left a =>
    simp only [flatVertexEquiv, finSumFinEquiv_symm_apply_castAdd, sideBits, Sum.elim_inl, leftBits]
  | right b =>
    simp only [flatVertexEquiv, finSumFinEquiv_symm_apply_natAdd, sideBits, Sum.elim_inr, rightBits]

theorem sideSite_flat (v : Fin (g.val.leftVertices + g.val.rightVertices)) :
    sideSite S (flatVertexEquiv g v) = if (shoresList g).getD v.val true then S.leftSite else
        S.rightSite := by
  have hget : (shoresList g).getD v.val true = decide (v.val < g.val.leftVertices) := by
    simp [shoresList, List.getD_eq_getElem?_getD, v.2]
  rw [hget]
  induction v using Fin.addCases with
  | left a =>
    simp only [flatVertexEquiv, finSumFinEquiv_symm_apply_castAdd, sideSite, Fin.val_castAdd, a.2,
      decide_true, ite_true]
  | right b =>
    have : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
    simp only [flatVertexEquiv, finSumFinEquiv_symm_apply_natAdd, sideSite, this, decide_false]
    rfl

/-- The pinned Ising sums of the word stage are those computed by `isingPrefixProgram`. -/
theorem pinnedIsing_word (u : List Bool) :
    ∏ j, pinnedSiteIsingSum (sideGraph (edgeLeft g) (edgeRight g)) (S.coupling j)
        (fun v => sideSite S v (sideDegree g v) j) (fun v => sideBits g u v j) =
            isingWord S g u := by
  unfold isingWord
  rw [isingPrefixProgram_run]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold pinnedSiteIsingSum
  rw [unaryIsingSum_flat]
  congr 1
  funext v c
  beta_reduce
  rw [sideBits_flat, sideSite_flat, sideDegree, degree_flat]
  rfl

/-! ### The word stage -/

theorem leftPhase_ne_zero (y : Fin l') : D.leftPhase y ≠ 0 := fun h => by
  have := D.leftPhase_pow y
  rw [h, zero_pow D.period_pos.ne'] at this
  exact zero_ne_one this

theorem rightPhase_ne_zero (y : Fin r') : D.rightPhase y ≠ 0 := fun h => by
  have := D.rightPhase_pow y
  rw [h, zero_pow D.period_pos.ne'] at this
  exact zero_ne_one this

theorem map_scaleFactor' :
    F.complexEmbedding S.scale ^ Fintype.card (Fin g.val.edges.length) *
        ∏ v, sideFactor S v (sideDegree g v) = F.complexEmbedding (scaleFactor' S g) := by
  unfold scaleFactor'
  rw [map_mul, map_pow, map_prod, Fintype.card_fin]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> rfl

open Classical in
theorem sheetSum_true_eq :
    sheetSum (edgeLeft g) (edgeRight g) D (fun _ _ => True) (fun _ _ => True) =
      sheetSum (edgeLeft g) (edgeRight g) D (fun _ => ClassRestrict (none : Option (Fin q)))
        (fun _ => ClassRestrict (none : Option (Fin q))) := by
  unfold sheetSum
  refine Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun τR _ => ite_of_iff ?_ _ _
  simp [ClassRestrict]

open Classical in
/-- Outside the zero case, the closed zero sheet is the value computed by the scalar split. -/
theorem sheetSum_closed (c₀ : Fin q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (hz : ¬ ZeroCase g D) :
    sheetSum (edgeLeft g) (edgeRight g) D (fun _ _ => True) (fun _ _ => True) =
      closedSheet SP hH g (row := row) c₀ := by
  classical
  obtain ⟨ss, hcode, hss, hfull⟩ := exists_fullRun g D hodd hz
  rw [sheetSum_true_eq, sheetSum_classPins D _ _ leftPhase_ne_zero rightPhase_ne_zero]
  simp only [classRatio, Finset.prod_const_one, mul_one, one_mul]
  have h1 := ratio_sheetPhys_eq_pinned D g (fun _ => none) (fun _ => none) 1 (by
    rintro (⟨a, c, h, -⟩ | ⟨b, c, h, -⟩) <;> simp at h)
  rw [one_mul, one_mul] at h1
  rw [h1]
  have hk : (FlatState.initial.run (ss.take ss.length) : FlatState _ _).alive = ∅ := by
    rw [List.take_length]; exact hfull
  have h2 := pinnedPhysicalValue_eq_sheetFormula SP hH g hcode hss (fun _ => none) (fun _ => none)
    (fun _ => (row c₀).2) ss.length [] List.nodup_nil (by simp) (by simp)
    (fun i => by rw [hk]; simp) (fun j => by rw [hk]; simp) (by simp) (by simp)
  have hrep : ∀ {V : Type} {n' : ℕ} (cls : Fin n' → Fin q),
      repPins cls (fun _ : V => (none : Option (Fin q))) = fun _ => none := fun _ => rfl
  rw [hrep, hrep, h2]
  have hl : (greedyRun (flatCode g.val).vertices (flatCode g.val).edges).length = ss.length := by
    rw [hcode, List.length_map]
  unfold closedSheet
  rw [hl]
  rfl

/-- **The word stage in closed form** (for Lemma 49.4, the word stage): zero in the zero case,
and otherwise the scale per edge, the local factors, the closed sheet, the signs of the read bits
and the pinned Ising sums of the flat graph. -/
theorem prefixValue_word_eq (c₀ : Fin q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (u : List Bool) (hu : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices)) :
    prefixValue g S.left S.right A (orderW g) (orderC g) u =
      if ZeroCase g D then 0 else wordValue S SP hH g (row := row) c₀ u := by
  apply F.complexEmbedding.injective
  rw [prefixValue_word g S.left S.right A (orderW_perm g) u hu]
  have hf := restricted_formula S (srcL := edgeLeft g) (dstR := edgeRight g) (fun _ _ => True)
    (fun _ _ => True) (leftBits g (orderW g) u) (rightBits g (orderW g) u)
  rw [hf]
  split_ifs with hz
  · rw [sheetSum_eq_zero_of_zeroCase g D hz]
    simp
  · rw [map_scaleFactor']
    have hI := isingSums_word (sideGraph (edgeLeft g) (edgeRight g)) S.coupling (sideSite S)
        (sideBits g u)
    have hI' : (∏ j, unaryIsingSum (sideGraph (edgeLeft g) (edgeRight g))
        (F.complexEmbedding (S.coupling j)) (fun v c => readBitWeight (sideSite S v)
          ((sideGraph (edgeLeft g) (edgeRight g)).degree v) j
          (Sum.elim (leftBits g (orderW g) u) (rightBits g (orderW g) u) v j) (decide (c = 1)))) =
        F.complexEmbedding (wordSigns S g u * isingWord S g u) := by
      rw [← pinnedIsing_word]
      exact hI
    rw [hI']
    unfold wordValue
    rw [map_mul F.complexEmbedding (scaleFactor' S g * closedSheet SP hH g c₀),
      map_mul F.complexEmbedding (scaleFactor' S g) (closedSheet SP hH g c₀)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
    convert congrArg F.complexEmbedding (sheetSum_closed SP hH g c₀ hodd hz) using 2
    congr 1

/-! ### The label stage -/

/-- The label digits of a node. -/
abbrev labelDigits (u : List Bool) : List Bool := u.drop
    (e * (g.val.leftVertices + g.val.rightVertices))

/-- The class read at a left vertex by a node of the label stage, with class `d` at the vertex
being read. -/
abbrev leftClassRead (u : List Bool) (d : Fin q) (a : Fin g.val.leftVertices) : Option (Fin q) :=
  labelPin (orderC g) (q + 1) (labelDigits (e := e) g u) d (Fin.castAdd g.val.rightVertices a).val

/-- The class read at a right vertex by a node of the label stage. -/
abbrev rightClassRead (u : List Bool) (d : Fin q) (b : Fin g.val.rightVertices) : Option (Fin q) :=
  labelPin (orderC g) (q + 1) (labelDigits (e := e) g u) d (Fin.natAdd g.val.leftVertices b).val

/-- The product of the class ratios of a node of the label stage. -/
def classRatios (u : List Bool) (d : Fin q) : F.K :=
  (∏ a, classRatio D.leftClass D.leftPhase (leftClassRead (e := e) g u d a) (sideDegree g (.inl a)))
      *
    ∏ b, classRatio D.rightClass D.rightPhase (rightClassRead (e := e) g u d b)
        (sideDegree g (.inr b))

/-- The zero sheet of a node of the label stage, computed by the scalar split at the boundary of
the vertex being read. -/
def labelSheet (c₀ : Fin q) (u : List Bool) (d : Fin q) : F.K :=
  sheetFormula SP hH g (repPins D.leftClass (leftClassRead (e := e) g u d))
    (repPins D.rightClass (rightClassRead (e := e) g u d))
    (codeBoundary (greedyRun (flatCode g.val).vertices (flatCode g.val).edges)
      ((labelDigits (e := e) g u).length / (q + 1)))
    (labelBeta (row := row) (column := column) c₀ (orderC g)
        (labelDigits (e := e) g u) d g.val.leftVertices
      (g.val.leftVertices + g.val.rightVertices))
    (codeUnread (greedyRun (flatCode g.val).vertices (flatCode g.val).edges)
      ((labelDigits (e := e) g u).length / (q + 1)))

/-- The word of a vertex read by a node whose word stage is complete. -/
def sideWord (u : List Bool) : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices → Fin e → Bool :=
  Sum.elim (fun a ν => fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
    (Fin.castAdd g.val.rightVertices a).val ν)
    (fun b ν => fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
      (Fin.natAdd g.val.leftVertices b).val ν)

/-- The Ising sums once every bit is read: the signs of the words times the word factors. -/
def isingFull (u : List Bool) : F.K :=
  (∏ v, wordSignIn (sideSite S v (sideDegree g v)) (sideWord g u v)) *
    ∏ ε, wordFactorIn S.coupling (sideWord g u ((sideGraph (edgeLeft g) (edgeRight g)).src ε))
      (sideWord g u ((sideGraph (edgeLeft g) (edgeRight g)).dst ε))

/-- **A term of the label stage in closed form.** -/
def labelTerm (c₀ : Fin q) (u : List Bool) (d : Fin q) : F.K :=
  scaleFactor' S g * (classRatios (e := e) (D := D) g u d * labelSheet SP hH g (e := e) (row := row)
      (column := column) c₀ u d) *
    isingFull S g u

open Classical in
/-- **A term of the label stage** (for Lemma 49.4, the label stage): zero in the zero case, and
otherwise the scale per edge, the local factors, the class ratios times the sheet computed by the
scalar split, and the explicit Ising sums. -/
theorem restricted_label_eq (c₀ : Fin q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (u : List Bool) (hval : LabelsValid (q + 1) q (labelDigits (e := e) g u))
    (hj : (labelDigits (e := e) g u).length / (q + 1) < g.val.leftVertices + g.val.rightVertices)
        (d : Fin q) :
    restrictedSum (edgeLeft g) (edgeRight g) A
        (fun a x => ReadAgrees S.left.label S.left.word
            (ClassRestrict (leftClassRead (e := e) g u d a))
          (fun ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
            (Fin.castAdd g.val.rightVertices a).val ν)) x)
        (fun b y => ReadAgrees S.right.label S.right.word
            (ClassRestrict (rightClassRead (e := e) g u d b))
          (fun ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
            (Fin.natAdd g.val.leftVertices b).val ν)) y) =
      if ZeroCase g D then 0 else labelTerm S SP hH g (row := row) (column := column) c₀ u d := by
  apply F.complexEmbedding.injective
  have hf := restricted_formula S (srcL := edgeLeft g) (dstR := edgeRight g)
    (fun a => ClassRestrict (leftClassRead (e := e) g u d a))
        (fun b => ClassRestrict (rightClassRead (e := e) g u d b))
    (fun a ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
      (Fin.castAdd g.val.rightVertices a).val ν))
    (fun b ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
      (Fin.natAdd g.val.leftVertices b).val ν))
  rw [hf]
  have hI : (∏ j, unaryIsingSum (sideGraph (edgeLeft g) (edgeRight g))
      (F.complexEmbedding (S.coupling j))
      (fun v c => readBitWeight (sideSite S v) ((sideGraph (edgeLeft g) (edgeRight g)).degree v) j
        (Sum.elim (fun a ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
          (Fin.castAdd g.val.rightVertices a).val ν))
          (fun b ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
            (Fin.natAdd g.val.leftVertices b).val ν)) v j) (decide (c = 1)))) =
      F.complexEmbedding (isingFull S g u) := by
    have hs : ∀ v (j : Fin e), Sum.elim (fun a ν => some
        (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
          (Fin.castAdd g.val.rightVertices a).val ν))
          (fun b ν => some (fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u
            (Fin.natAdd g.val.leftVertices b).val ν)) v j = some (sideWord g u v j) := by
      intro v j; cases v <;> rfl
    simp only [hs]
    exact isingSums_full (sideGraph (edgeLeft g) (edgeRight g)) S.coupling (sideSite S)
        (sideWord g u)
  rw [hI]
  split_ifs with hz
  · rw [map_zero]
    have h0 := sheetSum_eq_zero_of_zeroCase g D hz
        (fun a => ClassRestrict (leftClassRead (e := e) g u d a))
      (fun b => ClassRestrict (rightClassRead (e := e) g u d b))
    have h0' : F.complexEmbedding (sheetSum (edgeLeft g) (edgeRight g) D
        (fun a => ClassRestrict (leftClassRead (e := e) g u d a))
        (fun b => ClassRestrict (rightClassRead (e := e) g u d b))) = 0 := by
      rw [h0, map_zero]
    rw [mul_eq_zero]
    left
    rw [mul_eq_zero]
    right
    convert h0' using 2
    congr 1
  · obtain ⟨ss, hcode, hss, hfull⟩ := exists_fullRun g D hodd hz
    have hcp := sheetSum_classPins D (edgeLeft g) (edgeRight g) leftPhase_ne_zero rightPhase_ne_zero
      (leftClassRead (e := e) g u d) (rightClassRead (e := e) g u d)
    have hrl := ratio_sheet_label SP hH g c₀ hcode hss hfull (labelDigits (e := e) g u) hval hj d
      (classRatios (e := e) (D := D) g u d) (by
        rintro (⟨a, c, h, hr⟩ | ⟨b, c, h, hr⟩)
        · unfold classRatios
          rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [classRatio, h, hr]), zero_mul]
        · unfold classRatios
          rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [classRatio, h, hr]), mul_zero])
    rw [map_scaleFactor']
    unfold labelTerm
    rw [map_mul F.complexEmbedding (scaleFactor' S g * _),
      map_mul F.complexEmbedding (scaleFactor' S g) (classRatios (e := e) (D := D) g u d * _)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
    convert congrArg F.complexEmbedding (hcp.trans hrl) using 2
    all_goals first | rfl | congr 1

theorem ite_congr_iff {α : Type*} {p p' : Prop} {hp : Decidable p} {hp' : Decidable p'}
    {a a' b b' : α}
    (h : p ↔ p') (ha : p → a = a') (hb : ¬ p → b = b') : @ite α p hp a b = @ite α p' hp' a' b' := by
  by_cases hq : p
  · rw [ite_eq_left hq, ite_eq_left (h.mp hq), ha hq]
  · rw [ite_eq_right hq, ite_eq_right (mt h.mpr hq), hb hq]

open Classical in
/-- **The label stage in closed form.** -/
theorem prefixValue_label_eq (c₀ : Fin q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (u : List Bool) (hu1 : e * (g.val.leftVertices + g.val.rightVertices) ≤ u.length)
    (hj : (labelDigits (e := e) g u).length / (q + 1) < g.val.leftVertices + g.val.rightVertices) :
    prefixValue g S.left S.right A (orderW g) (orderC g) u =
      if LabelsValid (q + 1) q (labelDigits (e := e) g u) then
        ∑ d : Fin q,
          if (digits (q + 1) d.val).take ((labelDigits (e := e) g u).length % (q + 1)) =
              (labelDigits (e := e) g u).drop ((labelDigits (e := e) g u).length / (q + 1) *
                  (q + 1)) then
            (if ZeroCase g D then 0 else labelTerm S SP hH g (row := row) (column := column) c₀ u d)
          else 0
      else 0 := by
  rw [prefixValue_label g S.left S.right A (orderW_perm g) (orderC_perm g) u hu1 hj]
  refine ite_congr_iff Iff.rfl (fun hval => Finset.sum_congr rfl fun d _ =>
    ite_congr_iff Iff.rfl (fun _ => ?_) (fun _ => rfl)) (fun _ => rfl)
  convert restricted_label_eq S SP hH g c₀ hodd u hval hj d using 1

/-! ### The index stage -/

/-- The class read at a vertex by a node of the index stage. -/
def labelRead (c₀ : Fin q) (u : List Bool) (v : ℕ) : Fin q :=
  if h : bitsValue (chunkOf (q + 1) (labelDigits (e := e) g u) ((orderC g).idxOf v)) < q then
      ⟨_, h⟩ else c₀

/-- The key (word and class) read at a vertex of either shore. -/
def sideKey (c₀ : Fin q) (u : List Bool) (v : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices) :
    (Fin e → Bool) × Fin q :=
  (sideWord g u v, labelRead (e := e) g c₀ u
      (Sum.elim (fun a => (Fin.castAdd g.val.rightVertices a).val)
    (fun b => (Fin.natAdd g.val.leftVertices b).val) v))

/-- The label factor of an edge between two keys. -/
def keyFactor (k k' : (Fin e → Bool) × Fin q) : F.K :=
  S.scale * D.core k.2 k'.2 * wordFactorIn S.coupling k.1 k'.1

open Classical in
/-- **The index stage in closed form**: the label factors of the edges times one twin sum per
vertex over the colours agreeing with the node. -/
def indexValue (c₀ : Fin q) (u : List Bool) : F.K :=
  (∏ ε, keyFactor S (sideKey (e := e) g c₀ u ((sideGraph (edgeLeft g) (edgeRight g)).src ε))
      (sideKey (e := e) g c₀ u ((sideGraph (edgeLeft g) (edgeRight g)).dst ε))) *
    ((∏ a, ∑ x ∈ Finset.univ.filter (fun x => IndexOK (orderW g) (orderC g)
        (g.val.leftVertices + g.val.rightVertices) (q + 1) (l + r + 1) u
            (Fin.castAdd g.val.rightVertices a).val
        (S.left.word x) (S.left.label x) (S.left.index x)), S.leftPhase x ^ sideDegree g (.inl a)) *
      ∏ b, ∑ y ∈ Finset.univ.filter (fun y => IndexOK (orderW g) (orderC g)
        (g.val.leftVertices + g.val.rightVertices) (q + 1) (l + r + 1) u
            (Fin.natAdd g.val.leftVertices b).val
        (S.right.word y) (S.right.label y) (S.right.index y)), S.rightPhase y ^ sideDegree g
            (.inr b))

theorem key_of_indexOK (c₀ : Fin q) (u : List Bool) (v : ℕ) {w : Fin e → Bool} {c : Fin q} {i : ℕ}
    (h : IndexOK (orderW g) (orderC g) (g.val.leftVertices + g.val.rightVertices) (q + 1)
        (l + r + 1) u v
      w c i) :
    w = (fun ν => fullBit (orderW g) (g.val.leftVertices + g.val.rightVertices) u v ν) ∧
      c = labelRead (e := e) g c₀ u v := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨funext h1, ?_⟩
  have hc : (c : ℕ) < 2 ^ (q + 1) := lt_of_lt_of_le c.2 ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h3 := ((digits_eq_iff hc _).mp h2).1
  unfold labelRead
  rw [dite_eq_left (by rw [← h3]; exact c.2)]
  exact Fin.ext h3

open Classical in
/-- **The index stage in closed form** (for Lemma 49.4, the index stage): once all words and
labels are read, the prefix sum is the label factors of the edges times one twin sum per vertex
(`sum_twins_factor`). -/
theorem prefixValue_index_eq (c₀ : Fin q) (u : List Bool)
    (hu1 : e * (g.val.leftVertices + g.val.rightVertices) +
        (g.val.leftVertices + g.val.rightVertices) * (q + 1)
      ≤ u.length)
    (hu2 : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) +
      (g.val.leftVertices + g.val.rightVertices) * (q + 1) +
        (g.val.leftVertices + g.val.rightVertices) * (l + r + 1)) :
    prefixValue g S.left S.right A (orderW g) (orderC g) u = indexValue S g (e := e) c₀ u := by
  rw [prefixValue_index g S.left S.right A (orderW_perm g) (orderC_perm g) u hu1 hu2]
  set N := g.val.leftVertices + g.val.rightVertices with hN
  let G := sideGraph (edgeLeft g) (edgeRight g)
  let Xc := SideColours (Vl := Fin g.val.leftVertices) (Vr := Fin g.val.rightVertices) (Fin l)
      (Fin r)
  let ℓ : ∀ v, Xc v → (Fin e → Bool) × Fin q :=
    sideRec (fun x => (S.left.word x, S.left.label x)) (fun y => (S.right.word y, S.right.label y))
  let φ : ∀ v, Xc v → F.K := sideRec S.leftPhase S.rightPhase
  let P : ∀ v, Xc v → Prop := fun v => match v with
    | .inl a => fun x => IndexOK (orderW g) (orderC g) N (q + 1) (l + r + 1) u (Fin.castAdd g.val.rightVertices a).val
        (S.left.word x) (S.left.label x) (S.left.index x)
    | .inr b => fun y => IndexOK (orderW g) (orderC g) N (q + 1) (l + r + 1) u (Fin.natAdd g.val.leftVertices b).val
        (S.right.word y) (S.right.label y) (S.right.index y)
  have hPdec : ∀ v, DecidablePred (P v) := fun v => match v with
    | .inl _ => fun _ => inferInstance
    | .inr _ => fun _ => inferInstance
  let Sv : ∀ v, Finset (Xc v) := fun v => Finset.univ.filter (P v)
  have hkey : ∀ v, ∀ x ∈ Sv v, ℓ v x = sideKey (e := e) g c₀ u v := by
    intro v x hx
    have hx' := (Finset.mem_filter.mp hx).2
    cases v with
    | inl a =>
      obtain ⟨h1, h2⟩ := key_of_indexOK g c₀ u _ hx'
      change (S.left.word x, S.left.label x) = (sideWord g u (.inl a), _)
      rw [h1, h2]
      rfl
    | inr b =>
      obtain ⟨h1, h2⟩ := key_of_indexOK g c₀ u _ hx'
      change (S.right.word x, S.right.label x) = (sideWord g u (.inr b), _)
      rw [h1, h2]
      rfl
  have hfilt : ∀ v, (Sv v).filter (fun x => ℓ v x = sideKey (e := e) g c₀ u v) = Sv v := fun v =>
    Finset.filter_true_of_mem (hkey v)
  have htw := sum_twins_factor G ℓ (sideKey (e := e) g c₀ u) Sv (keyFactor S) φ
  simp only [hfilt] at htw
  -- the left side as a sum over the colourings of all vertices
  have hL : restrictedSum (edgeLeft g) (edgeRight g) A
      (fun a x => IndexOK (orderW g) (orderC g) N (q + 1) (l + r + 1) u
        (Fin.castAdd g.val.rightVertices a).val (S.left.word x) (S.left.label x) (S.left.index x))
      (fun b y => IndexOK (orderW g) (orderC g) N (q + 1) (l + r + 1) u
        (Fin.natAdd g.val.leftVertices b).val (S.right.word y) (S.right.label y) (S.right.index y))
            =
      ∑ σ ∈ Fintype.piFinset Sv, ∏ ε, keyFactor S (ℓ _ (σ (G.src ε))) (ℓ _ (σ (G.dst ε))) *
        φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) := by
    rw [show (Fintype.piFinset Sv) = Finset.univ.filter (fun σ : (∀ v, Xc v) => ∀ v, P v (σ v)) by
      ext σ; simp [Sv, Fintype.mem_piFinset]]
    rw [Finset.sum_filter]
    refine Eq.trans ?_ (sum_sides (Vl := Fin g.val.leftVertices) (Vr := Fin g.val.rightVertices)
      (X := Fin l) (Y := Fin r) (fun σ => if ∀ v, P v (σ v) then ∏ ε, keyFactor S
          (ℓ _ (σ (G.src ε)))
        (ℓ _ (σ (G.dst ε))) * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) else 0)).symm
    unfold restrictedSum
    refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
    refine ite_congr_iff ⟨fun h => fun v => ?_, fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩⟩
      (fun _ => ?_) (fun _ => rfl)
    · cases v with
      | inl a => exact h.1 a
      | inr b => exact h.2 b
    · refine Finset.prod_congr rfl fun ε _ => ?_
      rw [S.entry]
      change _ = keyFactor S (S.left.word (σL (edgeLeft g ε)), S.left.label (σL (edgeLeft g ε)))
        (S.right.word (σR (edgeRight g ε)), S.right.label (σR (edgeRight g ε))) *
          S.leftPhase (σL (edgeLeft g ε)) * S.rightPhase (σR (edgeRight g ε))
      unfold keyFactor
      ring
  rw [hL, htw]
  unfold indexValue
  congr 1
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [degree_eq_degree]
    exact Finset.sum_congr (by simp only [Sv]; congr 1) fun _ _ => rfl
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [degree_eq_degree]
    exact Finset.sum_congr (by simp only [Sv]; congr 1) fun _ _ => rfl

end SymPlGH.Paper.RealHadamard
