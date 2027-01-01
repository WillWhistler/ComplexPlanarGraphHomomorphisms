module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageValue

/-!
# The prefix sums of the transfer as one program

For Lemma 49.4. From programs for the three stage values (word, label, index), the
prefix sum at any node is computed by testing the length of the node against `e N` and
`e N + N (q + 1)` (`stageProgram`, `stageProgram_run`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Problem
open scoped BigOperators

abbrev Nn := natBitEncoding
abbrev PrefixSumsTransferProgram.Pb {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
open PrefixSumsTransferProgram

abbrev PrefixSumsTransferProgram.fstP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (Pb A Bt)) : Program I α IE A := (projectFirst A Bt).comp p

abbrev PrefixSumsTransferProgram.sndP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (Pb A Bt)) : Program I β IE Bt := (projectSecond A Bt).comp p

/-- The encoding of an input and a node. -/
abbrev stageInputBits : BitEncoding (PlaneInput × List Bool) := prodBitEncoding publicInputBits pathBits

variable {F : ExactFieldPresentation}

/-- The number of vertices of a two-sorted input, from its unary degree rows. -/
def vertexCountProgram' : Program PlaneInput ℕ publicInputBits Nn :=
  let rows := OneClassIsingGrid.unaryDegreeRowsProgram
  add.comp (((lengthFramedList unaryNatBitEncoding).comp (fstP rows)).fanout
    ((lengthFramedList unaryNatBitEncoding).comp (sndP rows)))

theorem vertexCountProgram'_run (g : PlaneInput) :
    vertexCountProgram'.run g = g.val.leftVertices + g.val.rightVertices := by
  simp [vertexCountProgram', OneClassIsingGrid.unaryDegreeRowsProgram_run]

/-- **The prefix sums by stages as one program**: the word program up to `e N` bits, the label
program up to `e N + N (q + 1)` bits, the index program afterwards. -/
def stageProgram (e q : ℕ)
    (wp lp ip : Program (PlaneInput × List Bool) F.K stageInputBits
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation)) :
    Program (PlaneInput × List Bool) F.K stageInputBits
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation) :=
  let IE := stageInputBits
  let Vb := SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation
  let gP := projectFirst publicInputBits pathBits
  let uP := projectSecond publicInputBits pathBits
  let N := vertexCountProgram'.comp gP
  let len := (lengthFramedList boolBitEncoding).comp uP
  let eN := multiplication.comp ((constant IE Nn e).fanout N)
  let t1 := lessThan.comp (len.fanout (addOne.comp (eN.fanout (constant IE Nn 0))))
  let bound := add.comp (eN.fanout (multiplication.comp (N.fanout (constant IE Nn (q + 1)))))
  let t2 := lessThan.comp (len.fanout bound)
  (selectByBool Vb).comp (t1.fanout (wp.fanout ((selectByBool Vb).comp (t2.fanout (lp.fanout ip)))))

theorem stageProgram_run (e q : ℕ)
    (wp lp ip : Program (PlaneInput × List Bool) F.K stageInputBits
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation)) (g : PlaneInput) (u : List Bool) :
    (stageProgram e q wp lp ip).run (g, u) =
      if u.length < e * (g.val.leftVertices + g.val.rightVertices) + 0 + 1 then wp.run (g, u)
      else if u.length < e * (g.val.leftVertices + g.val.rightVertices) +
          (g.val.leftVertices + g.val.rightVertices) * (q + 1) then lp.run (g, u)
      else ip.run (g, u) := by
  change (if decide (u.length < e * vertexCountProgram'.run g + 0 + 1) = true then wp.run (g, u)
      else if decide (u.length < e * vertexCountProgram'.run g +
          vertexCountProgram'.run g * (q + 1)) = true then lp.run (g, u)
      else ip.run (g, u)) = _
  simp only [vertexCountProgram'_run, decide_eq_true_eq]

variable {l r l' r' e q m n : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H)

/-- **The stage program computes the stage values**, given programs for the three stages. -/
theorem stageProgram_run_eq (c₀ : Fin q)
    (wp lp ip : Program (PlaneInput × List Bool) F.K stageInputBits
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation))
    (hw : ∀ g u, wp.run (g, u) = if ZeroCase g D then 0 else wordValue S SP hH g (row := row) c₀ u)
    (hl : ∀ g u, lp.run (g, u) = labelValue S SP hH g (row := row) (column := column) c₀ u)
    (hi : ∀ g u, ip.run (g, u) = indexValue S g (e := e) c₀ u) (g : PlaneInput) (u : List Bool) :
    (stageProgram e q wp lp ip).run (g, u) = stageValue S SP hH g (row := row) (column := column) c₀ u := by
  rw [stageProgram_run, hw, hl, hi]
  unfold stageValue
  have h1 : u.length < e * (g.val.leftVertices + g.val.rightVertices) + 0 + 1 ↔
      u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) := by omega
  refine ite_congr_iff h1 (fun _ => rfl) (fun hn => ite_congr_iff ?_ (fun _ => rfl) (fun _ => rfl))
  have hl' : (labelDigits (e := e) g u).length = u.length - e * (g.val.leftVertices + g.val.rightVertices) :=
    List.length_drop
  rw [hl', Nat.div_lt_iff_lt_mul (by omega)]
  omega

/-- **The prefix sums of the recoded colourings by one program** (for Lemma 49.4):
given programs for the three stage values, the stage program computes the prefix sum at every
node of depth at most the length of the recoded words, when odd degrees have vanishing zero-word
moments. -/
theorem stageProgram_prefixValue (c₀ : Fin q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (wp lp ip : Program (PlaneInput × List Bool) F.K stageInputBits
      (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation))
    (hw : ∀ g u, wp.run (g, u) = if ZeroCase g D then 0 else wordValue S SP hH g (row := row) c₀ u)
    (hl : ∀ g u, lp.run (g, u) = labelValue S SP hH g (row := row) (column := column) c₀ u)
    (hi : ∀ g u, ip.run (g, u) = indexValue S g (e := e) c₀ u) (g : PlaneInput) (u : List Bool)
    (hu : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) +
      (g.val.leftVertices + g.val.rightVertices) * (q + 1) +
        (g.val.leftVertices + g.val.rightVertices) * (l + r + 1)) :
    (stageProgram e q wp lp ip).run (g, u) = prefixValue g S.left S.right A (orderW g) (orderC g) u := by
  rw [stageProgram_run_eq S SP hH c₀ wp lp ip hw hl hi g u,
    prefixValue_eq_stageValue S SP hH g c₀ hodd u hu]

end SymPlGH.Paper.RealHadamard
