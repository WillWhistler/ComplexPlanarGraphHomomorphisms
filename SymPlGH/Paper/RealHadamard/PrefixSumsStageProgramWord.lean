module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageProgramBase
public import SymPlGH.Paper.RealHadamard.PrefixSumsSheetProgram

/-!
# The word stage in polynomial time: the factors

For Lemma 49.4: the word stage. Every factor of the closed form `wordValue` of the word stage
is computed in polynomial time from the input word and the node: the scale per edge and the
local factors (`fp_scaleFactor'`), the signs of the read bits (`fp_wordSigns`), the pinned Ising
sums of the flat graph (`fp_isingWord`), and the closed zero sheet from any program computing
`sheetFormula` (`fp_closedSheet`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured
open scoped BigOperators

local notation "Bits" => PlanarHom.Complexity.BitEncoding

abbrev PrefixSumsStageProgramWord.Nb := PlanarHom.Complexity.BitEncoding.nat
open PrefixSumsStageProgramWord
abbrev PrefixSumsStageProgramWord.Ub := PlanarHom.Complexity.BitEncoding.unaryNat
abbrev PrefixSumsStageProgramWord.Bb := PlanarHom.Complexity.BitEncoding.bool

/-! ### Reading values in the field -/

/-- Values of an exact field are read from their public value words in polynomial time. -/
theorem fp_readValue (F : ExactFieldPresentation) :
    FP (BitEncoding.ofLocal (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation))
      (numberFieldEncoding F.planarHomBasis) (id : F.K → F.K) := by
  rcases SymPlGH.GHStatement.binaryMixedHolant_valueToFieldPolytime F with ⟨m⟩
  exact ⟨m⟩

/-! ### Read bits -/

/-- The bit of axis `ν` at the flat vertex `v` read by the node `u` in the order `W` of `N`
vertices, `false` when `u` does not reach it. -/
def readBit (W : List ℕ) (N : ℕ) (u : List Bool) (v ν : ℕ) : Bool :=
  decide (ν * N + W.idxOf v < u.length) && u.getD (ν * N + W.idxOf v) false

theorem pinSign_isingPin {F : ExactFieldPresentation} (s : Bool) (W : List ℕ) (N : ℕ) (u : List
    Bool)
    (v : Fin N) (ν : ℕ) :
    (pinSign s (isingPin W N u v ν) : F.K) = if (s && readBit W N u v.val ν) = true then -1 else 1
        := by
  unfold pinSign isingPin readBit
  by_cases h : ν * N + W.idxOf v.val < u.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h]

/-! ### Contexts -/

variable {F : ExactFieldPresentation}

/-- The site bit of axis `ν` at a flat vertex `v` of degree `d`, with `nL` left vertices. -/
def flatSite {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (nL d v : ℕ) (ν : Fin e) : Bool :=
  if v < nL then siteL d ν else siteR d ν

theorem fp_flatSite {α : Type} {ea : Bits α} {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (P : ℕ)
    (hP : 0 < P) (hL : ∀ d, siteL d = siteL (d % P)) (hR : ∀ d, siteR d = siteR (d % P)) (ν : Fin e)
    {n d i : α → ℕ} (hn : FP ea Nb n) (hd : FP ea Ub d) (hi : FP ea Nb i) :
    FP ea Bb (fun a => flatSite siteL siteR (n a) (d a) (i a) ν) :=
  (fp_sideTable Bb hn hd hi (fun d => siteL d ν) (fun d => siteR d ν) P hP
    (fun d => by rw [hL d]) (fun d => by rw [hR d])).congr fun a => by
      unfold flatSite
      split_ifs <;> rfl

/-- The read bit, computed from the order, the vertex count, the node, the vertex and the axis. -/
theorem fp_readBit {α : Type} {ea : Bits α} {W : α → List ℕ} {N : α → ℕ} {u : α → List Bool}
    {v : α → ℕ} (hW : FP ea Nb.list W) (hN : FP ea Nb N) (hu : FP ea Bb.list u) (hv : FP ea Nb v)
    (ν : ℕ) : FP ea Bb (fun a => readBit (W a) (N a) (u a) (v a) ν) := by
  have hidx : FP ea Nb (fun a => ν * N a + (W a).idxOf (v a)) :=
    PlanarHom.RadialPotts.Numeric.fp_add
      (PlanarHom.RadialPotts.Numeric.fp_mul (fp_const _ _ ν) hN)
      ((hv.pair hW).comp PlanarHom.GraphComponentMachines.fp_index)
  have hlt := PlanarHom.RadialPotts.Numeric.fp_lt hidx (hu.comp (ListCodecMachines.fp_length _))
  have hget := (hu.pair hidx).comp (PlanarHom.FisherCodeMachines.fp_getD Bb false)
  exact (fp_band hlt hget).congr fun a => rfl

/-! ### The scale and the local factors -/

section Lift

variable {l r l' r' e q : ℕ} {A : Fin l → Fin r → F.K} {D : TwinPhaseCompletionData F l' r' q q}
  (S : SortedLiftData F A D e)

theorem sideFactorIn_flat (g : PlaneInput) (w : Fin (g.val.leftVertices + g.val.rightVertices)) :
    sideFactorIn S g (flatVertexEquiv g w) =
      if w.val < g.val.leftVertices then S.leftFactor (sideDegree g (flatVertexEquiv g w))
      else S.rightFactor (sideDegree g (flatVertexEquiv g w)) := by
  induction w using Fin.addCases with
  | left a =>
    have : (Fin.castAdd g.val.rightVertices a).val < g.val.leftVertices := by simp
    rw [ite_eq_left this]
    have he : flatVertexEquiv g (Fin.castAdd g.val.rightVertices a) = .inl a := by simp
    rw [he]
    rfl
  | right b =>
    have : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
    rw [ite_eq_right this]
    have he : flatVertexEquiv g (Fin.natAdd g.val.leftVertices b) = .inr b := by simp
    rw [he]
    rfl

/-- **The scale per edge and the local factors in polynomial time.** -/
theorem fp_scaleFactor' : FP planeBits (numberFieldEncoding F.planarHomBasis) (scaleFactor' S) := by
  have hE := fp_edgeProd (ec := Nb) id (fp_id _) (fun g : PlaneInput => g.val.leftVertices)
    fp_leftCount F.planarHomBasis (fun _ _ _ => S.scale) (fp_const _ _ _)
  have hφ : FP (Nb.prod (Ub.prod Nb)) (numberFieldEncoding F.planarHomBasis)
      (fun p => (fun (n d v : ℕ) => if v < n then S.leftFactor d else S.rightFactor d)
        p.1 p.2.1 p.2.2) :=
    fp_sideTable _ (fp_fst _ _) ((fp_snd _ _).comp (fp_fst _ _)) ((fp_snd _ _).comp (fp_snd _ _))
      S.leftFactor S.rightFactor S.period S.period_pos S.leftFactor_mod S.rightFactor_mod
  have hV := fp_vertexProd id (fp_id _) (fun g : PlaneInput => g.val.leftVertices) fp_leftCount
    F.planarHomBasis (fun (n d v : ℕ) => if v < n then S.leftFactor d else S.rightFactor d) hφ
  refine ((hE.pair hV).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication _)).congr fun g => ?_
  simp only [Function.comp_apply, id_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold scaleFactor'
  rw [prod_sides_flat]
  congr 1
  exact Finset.prod_congr rfl fun w _ => (sideFactorIn_flat S g w).symm

/-! ### The signs of the read bits -/

/-- The context of the read bits: left count, vertex count, order and node. -/
abbrev bitCtx : Bits (ℕ × (ℕ × (List ℕ × List Bool))) := Nb.prod (Nb.prod (Nb.list.prod Bb.list))

theorem fp_bitCtx : FP stageBits bitCtx (fun z : PlaneInput × List Bool =>
    (z.1.val.leftVertices, (z.1.val.leftVertices + z.1.val.rightVertices, (orderW z.1, z.2)))) :=
  (fp_stagePlane.comp fp_leftCount).pair ((fp_stagePlane.comp fp_vertexCount).pair
    ((fp_stagePlane.comp fp_orderW).pair fp_stageNode))

/-- The signs of the read bits at a flat vertex. -/
def vertexSigns (c : ℕ × (ℕ × (List ℕ × List Bool))) (d v : ℕ) : F.K :=
  ∏ ν : Fin e, if (flatSite S.leftSite S.rightSite c.1 d v ν && readBit c.2.2.1 c.2.1 c.2.2.2 v ν)
      = true
    then -1 else 1

theorem fp_vertexSigns : FP (bitCtx.prod (Ub.prod Nb)) (numberFieldEncoding F.planarHomBasis)
    (fun p => vertexSigns S p.1 p.2.1 p.2.2) := by
  refine fp_finsetProd F.planarHomBasis _ Finset.univ _ fun ν _ => ?_
  have h1 : FP (bitCtx.prod (Ub.prod Nb)) bitCtx (fun p => p.1) := fp_fst bitCtx (Ub.prod Nb)
  have h12 : FP (bitCtx.prod (Ub.prod Nb)) (Nb.prod (Nb.list.prod Bb.list)) (fun p => p.1.2) :=
    h1.comp (fp_snd Nb (Nb.prod (Nb.list.prod Bb.list)))
  have h122 : FP (bitCtx.prod (Ub.prod Nb)) (Nb.list.prod Bb.list) (fun p => p.1.2.2) :=
    h12.comp (fp_snd Nb (Nb.list.prod Bb.list))
  have hn : FP (bitCtx.prod (Ub.prod Nb)) Nb (fun p => p.1.1) :=
    h1.comp (fp_fst Nb (Nb.prod (Nb.list.prod Bb.list)))
  have hN : FP (bitCtx.prod (Ub.prod Nb)) Nb (fun p => p.1.2.1) := h12.comp (fp_fst Nb _)
  have hW : FP (bitCtx.prod (Ub.prod Nb)) Nb.list (fun p => p.1.2.2.1) := h122.comp (fp_fst _ _)
  have hu : FP (bitCtx.prod (Ub.prod Nb)) Bb.list (fun p => p.1.2.2.2) := h122.comp (fp_snd _ _)
  have h2 : FP (bitCtx.prod (Ub.prod Nb)) (Ub.prod Nb) (fun p => p.2) := fp_snd bitCtx (Ub.prod Nb)
  have hd : FP (bitCtx.prod (Ub.prod Nb)) Ub (fun p => p.2.1) := h2.comp (fp_fst Ub Nb)
  have hv : FP (bitCtx.prod (Ub.prod Nb)) Nb (fun p => p.2.2) := h2.comp (fp_snd Ub Nb)
  exact fp_iteBool (fp_band (fp_flatSite S.leftSite S.rightSite S.period S.period_pos S.leftSite_mod
    S.rightSite_mod ν hn hd hv) (fp_readBit hW hN hu hv ν.val)) (fp_const _ _ _) (fp_const _ _ _)

theorem wordSigns_flat (g : PlaneInput) (u : List Bool) :
    wordSigns S g u = ∏ w : Fin (g.val.leftVertices + g.val.rightVertices),
      vertexSigns S (g.val.leftVertices, (g.val.leftVertices + g.val.rightVertices, (orderW g, u)))
        (sideDegree g (flatVertexEquiv g w)) w.val := by
  unfold wordSigns vertexSigns
  rw [prod_sides_flat]
  refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun ν _ => ?_
  rw [sideBits_flat, pinSign_isingPin]
  congr 3
  unfold flatSite
  induction w using Fin.addCases with
  | left a =>
    have : (Fin.castAdd g.val.rightVertices a).val < g.val.leftVertices := by simp
    rw [ite_eq_left this]
    have he : flatVertexEquiv g (Fin.castAdd g.val.rightVertices a) = .inl a := by simp
    rw [he]
    rfl
  | right b =>
    have : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
    rw [ite_eq_right this]
    have he : flatVertexEquiv g (Fin.natAdd g.val.leftVertices b) = .inr b := by simp
    rw [he]
    rfl

/-- **The signs of the read bits in polynomial time.** -/
theorem fp_wordSigns : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool => wordSigns S z.1 z.2) :=
  (fp_vertexProd Prod.fst fp_stagePlane _ fp_bitCtx F.planarHomBasis (vertexSigns S)
    (fp_vertexSigns S)).congr fun z => (wordSigns_flat S z.1 z.2).symm

/-! ### The pinned Ising sums -/

theorem shoresList_eq (g : PlaneInput) :
    shoresList g = List.ofFn fun w : Fin (g.val.leftVertices + g.val.rightVertices) =>
      (fun (n _ v : ℕ) => decide (v < n)) g.val.leftVertices (sideDegree g (flatVertexEquiv g w))
          w.val :=
  rfl

/-- **The pinned Ising sums of the word stage in polynomial time.** -/
theorem fp_isingWord : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool => isingWord S z.1 z.2) := by
  have hshores : FP stageBits Bb.list (fun z : PlaneInput × List Bool => shoresList z.1) :=
    (fp_vertexList Prod.fst fp_stagePlane _ (fp_stagePlane.comp fp_leftCount) Bb
      (fun (n _ v : ℕ) => decide (v < n))
      (PlanarHom.RadialPotts.Numeric.fp_lt ((fp_snd _ _).comp (fp_snd _ _)) (fp_fst _ _))).congr
      fun z => (shoresList_eq z.1).symm
  have hflat : FP stageBits (BitEncoding.ofLocal graphBits) (fun z : PlaneInput × List Bool =>
      flatPlane z.1) := fp_stagePlane.comp fp_flatPlane
  have hin := fp_localPair (fp_localPair hflat (hshores.comp (WritesAs.list writesAs_bool)))
    fp_stageNodeLocal
  exact (hin.comp (fp_isingPrefixValue F S.coupling S.leftSite S.rightSite S.period S.period_pos
    S.leftSite_mod S.rightSite_mod)).congr fun z => rfl

end Lift

/-! ### The closed zero sheet -/

section Sheet

variable {l' r' q m n : ℕ} {D : TwinPhaseCompletionData F l' r' q q}
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H)

/-- The input word of a program for `sheetFormula`. -/
abbrev sheetBits : SymPlGH.BitEncoding ((PlaneInput × (List (Option ℕ) × List (Option ℕ))) ×
    (ℕ × (List ℕ × List ℕ))) :=
  SymPlGH.prodBitEncoding (SymPlGH.prodBitEncoding publicInputBits
      (SymPlGH.prodBitEncoding
        (SymPlGH.listBitEncoding (optionBits PlanarHom.Complexity.BitEncoding.nat 0).toFinEncoding)
        (SymPlGH.listBitEncoding (optionBits PlanarHom.Complexity.BitEncoding.nat
            0).toFinEncoding)))
    (SymPlGH.prodBitEncoding SymPlGH.natBitEncoding
      (SymPlGH.prodBitEncoding (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)
        (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)))

variable (sp : Program ((PlaneInput × (List (Option ℕ) × List (Option ℕ))) × (ℕ × (List ℕ × List
    ℕ)))
    F.K sheetBits (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation))

/-- Calling a program for `sheetFormula` on computed arguments. -/
theorem fp_callSheet {α : Type} {ea : Bits α} {g : α → PlaneInput} {pL pR : α → List (Option ℕ)}
    {k : α → ℕ} {βl Ul : α → List ℕ} (hg : FP ea planeBits g)
    (hL : FP ea (optionBits Nb 0).list pL) (hR : FP ea (optionBits Nb 0).list pR) (hk : FP ea Nb k)
    (hβ : FP ea Nb.list βl) (hU : FP ea Nb.list Ul) :
    FP ea (numberFieldEncoding F.planarHomBasis)
      (fun a => sp.run ((g a, (pL a, pR a)), (k a, (βl a, Ul a)))) := by
  have hopt : WritesAs (optionBits Nb 0).list
      (SymPlGH.listBitEncoding (optionBits PlanarHom.Complexity.BitEncoding.nat 0).toFinEncoding) :=
    WritesAs.list (fp_id _)
  have hin := fp_localPair (fp_localPair hg (fp_localPair (hL.comp hopt) (hR.comp hopt)))
    (fp_localPair (hk.comp writesAs_nat) (fp_localPair (hβ.comp (WritesAs.list writesAs_nat))
      (hU.comp (WritesAs.list writesAs_nat))))
  exact (hin.comp ((FP.ofLocalProgram sp).comp (fp_readValue F))).congr fun _ => rfl

theorem take_ofFn_add {β : Type} {a b : ℕ} (f : Fin (a + b) → β) :
    (List.ofFn f).take a = List.ofFn fun i : Fin a => f (Fin.castAdd b i) := by
  rw [List.ofFn_add, List.take_left' (by simp)]
  rfl

theorem drop_ofFn_add {β : Type} {a b : ℕ} (f : Fin (a + b) → β) :
    (List.ofFn f).drop a = List.ofFn fun j : Fin b => f (Fin.natAdd a j) := by
  rw [List.ofFn_add, List.drop_left' (by simp)]

/-- **The closed zero sheet in polynomial time.** -/
theorem fp_closedSheet (c₀ : Fin q) : FP planeBits (numberFieldEncoding F.planarHomBasis)
    (fun g => closedSheet SP hH g (row := row) c₀) := by
  have hNone := fp_vertexList id (fp_id planeBits) id (fp_id _) (optionBits Nb 0)
    (fun _ _ _ => (none : Option ℕ)) (fp_const _ _ _)
  have hL := (fp_leftCount.pair hNone).comp (PlanarHom.PositiveBlockProgram.fp_take _ none)
  have hR := (fp_leftCount.pair hNone).comp (PlanarHom.ListDropMachines.fp_drop _ none)
  have hk := fp_flatGreedy.comp (FP.ofLocalProgram (lengthFramedList stepCodeEncoding))
  have hβ := fp_vertexList id (fp_id planeBits) id (fp_id _) Nb
    (fun _ _ _ => ((row c₀).2 : ℕ)) (fp_const _ _ _)
  refine (fp_callSheet (sheetFormulaProgram SP hH) (fp_id _) hL hR hk hβ (fp_const _ Nb.list
      [])).congr fun g => ?_
  unfold closedSheet
  rw [← sheetFormulaProgram_run SP hH g (fun _ => none) (fun _ => none)]
  simp only [id_eq, Function.comp_apply, lengthFramedList_run, take_ofFn_add, drop_ofFn_add,
    Option.map_none]

end Sheet

/-! ### The word stage -/

section Word

variable {l r l' r' e q m n : ℕ} {A : Fin l → Fin r → F.K} {D : TwinPhaseCompletionData F l' r' q q}
  (S : SortedLiftData F A D e) {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H)

/-- **The word stage in polynomial time**: zero in the zero case, and otherwise the closed form
`wordValue`. -/
theorem fp_wordStage (c₀ : Fin q) : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool =>
      if ZeroCase z.1 D then 0 else wordValue S SP hH z.1 (row := row) c₀ z.2) := by
  have hmul := PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis
  have h1 := ((fp_stagePlane.comp (fp_scaleFactor' S)).pair
    (fp_stagePlane.comp (fp_closedSheet SP hH c₀))).comp hmul
  have h2 := ((fp_wordSigns S).pair (fp_isingWord S)).comp hmul
  have hw := (h1.pair h2).comp hmul
  exact FP.ite (fp_stagePlane.comp (fp_zeroCase D)) (fp_const _ _ 0) (hw.congr fun z => rfl)

/-- **The program of the word stage** (for Lemma 49.4, the word stage): on a plane two-sorted
input and a node of the word stage, zero in the zero case and otherwise the closed form
`wordValue`. -/
def wordProgram (c₀ : Fin q) : Program (PlaneInput × List Bool) F.K
    (SymPlGH.prodBitEncoding publicInputBits pathBits)
    (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation) :=
  Program.ofPolytime _ _
    (fun z => if ZeroCase z.1 D then 0 else wordValue S SP hH z.1 (row := row) c₀ z.2)
    ((fp_wordStage S SP hH c₀).comp
      ((FP.ofLocalProgram_toFin (SymPlGH.GHStatement.ghFieldAnswerToPublic F)).congr fun _ => rfl))

/-- **The run of the word-stage program.** -/
theorem wordProgram_run (c₀ : Fin q) (g : PlaneInput) (u : List Bool) :
    (wordProgram S SP hH c₀).run (g, u) =
      if ZeroCase g D then 0 else wordValue S SP hH g (row := row) c₀ u :=
  rfl

end Word

end SymPlGH.Paper.RealHadamard
