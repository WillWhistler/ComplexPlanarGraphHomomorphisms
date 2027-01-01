module

public import SymPlGH.Evaluation.Odd.Record.OpenEndFused
public import SymPlGH.Evaluation.Odd.Record.PassHeights
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCables
public import SymPlGH.Evaluation.Odd.Record.NeutralPassAt

/-!
# The passage coefficients of the letter families at the whole lifts

Lemma 15.24 (the passage coefficients: `p(g_k ⊗_R v) = ∑_l Π_{lk}(v) ⊗_R g'_l`), Theorem 15.20
(every saved matrix element of a test, comparison, restricted passage, action, inclusion, generator product or
projected input is an ambient contraction between such columns, with polynomially many bounded maps and projectors),
Lemma 15.24.

For an opened action `Wa` and a letter family `xs`:

* `PhaseWire.sXs`, `PhaseWire.sPi`: **the actions of the letter family** on its letters and **its passage
  coefficients** across a word, at the frames of the letter (`PhaseComp.frameIdx`), zero beyond the frames;
* `PhaseWire.exists_passCoeff_geom_of`: the passage coefficients of finitely many movers have a coordinate bound
  geometric in the length of the receiving word when the restricted passages have one (the mover tensored with the
  identity of the word is bounded and column-sparse); `PhaseWire.exists_sPi_geom`: so do those of the letter family.

At the whole lifts:

* `WholeLifts.exists_rpassWord_geom`: **the passage of a whole word through the reader word of a path** has a
  coordinate bound geometric in the length of the path, for finitely many moving words: at each piece of the path the
  bound is multiplied by fixed factors (`WholeLifts.heq_rpassWord_cons`);
* `WholeLifts.exists_phaseWire_rpass_geom`: so does the restricted passage of the opened action of moving wires
  (`WholeLifts.phaseWire_rpass`), and `WholeLifts.exists_phaseWire_sPi_geom`: so do the passage coefficients of a
  letter family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators Kronecker

open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound sDen sNum sDen_pos exists_matBound_sigma
  exists_bound_of_fintype matBound_otensor_oid matBound_oid_otensor colSparse_atUnit_otensor_oid matBound_ocast
  colSparse_ocast matBound_atUnit_heq)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The letter families at an opened action -/

namespace PhaseWire

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) {d : ℕ}

/-- **The actions of a letter family** on its letters. -/
def sXs (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (b : Fin V.pieces) (g : Fin d) :
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K :=
  Wa.sAct [b] (xs b g)

/-- **The passage coefficients of a letter family** across `U`: from the member `g` to the member `k` of the family of
`a`, the passage coefficients of `xs a g` at the frame of `k`, and `0` when `k` is beyond the frames. -/
def sPi (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (U : List (Fin V.pieces)) (a : Fin V.pieces) (k g : Fin d) :
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K :=
  match PhaseComp.frameIdx A d a k with
  | some t => Wa.passCoeff U a (xs a g) t
  | none => 0

/-- **The passage coefficients of finitely many movers are geometric in the length of the receiving word** when the
restricted passages are Theorem 15.20: the mover tensored with the identity of the word is bounded and column-sparse. -/
theorem exists_passCoeff_geom_of {D₀ B₀ α β : ℕ} (hD₀ : 0 < D₀)
    (hN : ∀ (ν : List (Fin V.pieces)) (a : Fin V.pieces),
      MatBound (recPres L) (D₀ * α ^ ν.length) (B₀ * β ^ ν.length) (atUnit (R.regAlgebra laws) (Wa.rpass ν [a])))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) :
    ∃ E F : ℕ, 0 < E ∧ ∀ (ν : List (Fin V.pieces)) (a : Fin V.pieces) (g : ℕ), g < d →
      ∀ t, MatBound (recPres L) (E * α ^ ν.length) (F * β ^ ν.length) (Wa.passCoeff ν a (xs a g) t) := by
  obtain ⟨Dg, Bg, hDg, hg⟩ := exists_matBound_sigma (L := L)
    fun ag : Fin V.pieces × Fin d => atUnit (R.regAlgebra laws) (xs ag.1 ag.2)
  obtain ⟨S₀, hS₀⟩ := exists_bound_of_fintype fun a : Fin V.pieces =>
    Fintype.card (R.Reg × WordIdx R.letterDim (A.nw [a]))
  refine ⟨D₀ * Dg * sDen (recPres L), S₀ * ((recPres L).dimension * (recPres L).dimension * B₀ * Bg * sNum (recPres L)),
    Nat.mul_pos (Nat.mul_pos hD₀ hDg) (sDen_pos _), fun ν a g hgd t => ?_⟩
  have hn : A.nw [] ++ ν.map V.base = ν.map V.base := by rw [A.nw_nil]; rfl
  have hst := matBound_ocast (laws := laws) hn rfl _
    (matBound_otensor_oid (laws := laws) (xs a g) (ν.map V.base) (hg (a, ⟨g, hgd⟩)))
  have hss := (colSparse_ocast (laws := laws) hn rfl _
    (colSparse_atUnit_otensor_oid (laws := laws) (xs a g) (ν.map V.base))).mono (hS₀ a)
  have hprod := (hN ν a).mul_colSparse hst hss
  rw [← atUnit_compNode] at hprod
  exact (hprod.submatrix _ _).of_eq_le (by ring) (le_of_eq (by ring))

/-- **The passage coefficients of a letter family are geometric in the length of the word**
(Theorem 15.20): at the frames
by `exists_passCoeff_geom_of`, zero beyond. -/
theorem exists_sPi_geom {D₀ B₀ α β : ℕ} (hD₀ : 0 < D₀) (hα : 0 < α)
    (hN : ∀ (ν : List (Fin V.pieces)) (a : Fin V.pieces),
      MatBound (recPres L) (D₀ * α ^ ν.length) (B₀ * β ^ ν.length) (atUnit (R.regAlgebra laws) (Wa.rpass ν [a])))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) :
    ∃ E F γ δ : ℕ, 0 < E ∧ 0 < γ ∧ ∀ (U : List (Fin V.pieces)) (b : Fin V.pieces) (k g : Fin d),
      MatBound (recPres L) (E * γ ^ U.length) (F * δ ^ U.length) (Wa.sPi xs U b k g) := by
  obtain ⟨E, F, hE, h⟩ := Wa.exists_passCoeff_geom_of (d := d) hD₀ hN xs
  refine ⟨E, F, α, β, hE, hα, fun U b k g => ?_⟩
  have hpos : 0 < E * α ^ U.length := Nat.mul_pos hE (pow_pos hα _)
  unfold sPi
  split
  · exact h U b g g.isLt _
  · exact ⟨hpos, fun _ _ => (recPres L).coordinateBound_zero _ _ hpos⟩

end PhaseWire

/-! ## The restricted passages at the whole lifts -/

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {V : VerShared R laws} {rd₀ : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K}

/-- **The passage of a whole word through the reader word of a path has a coordinate bound geometric in the length of
the path** (Theorem 15.20), for finitely many moving words: the passage through the first piece
tensored with the identity
of the rest is bounded and column-sparse, and the identity of the first piece tensored with the passage through the
rest multiplies the bound by fixed factors. -/
theorem exists_rpassWord_geom {ι : Type} [Fintype ι] (Us : ι → List W.T) :
    ∃ D₀ B₀ α β : ℕ, 0 < D₀ ∧ 0 < α ∧ ∀ (Lw : List (Fin V.pieces)) (i : ι),
      MatBound (recPres L) (D₀ * α ^ Lw.length) (B₀ * β ^ Lw.length)
        (atUnit (R.regAlgebra laws) (W.rpassWord rd₀ Lw (Us i))) := by
  obtain ⟨Dp, Bp, hDp, hp⟩ := exists_matBound_sigma (L := L)
    fun ci : Fin V.pieces × ι => atUnit (R.regAlgebra laws) (W.rpass rd₀ ci.1 (Us ci.2))
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_sigma (L := L)
    fun i : ι => atUnit (R.regAlgebra laws) (W.rpassWord rd₀ [] (Us i))
  obtain ⟨Dc, Bc, hDc, hc⟩ := exists_matBound_sigma (L := L)
    fun c : Fin V.pieces => (wordPassage (R.refPassage laws) [V.base c]).c
  obtain ⟨Dci, Bci, hDci, hci⟩ := exists_matBound_sigma (L := L)
    fun c : Fin V.pieces => (wordPassage (R.refPassage laws) [V.base c]).cinv
  obtain ⟨Y₀, hY₀⟩ := exists_bound_of_fintype fun c : Fin V.pieces => Fintype.card (WordIdx R.letterDim [V.base c])
  obtain ⟨S₀, hS₀⟩ := exists_bound_of_fintype fun ci : Fin V.pieces × ι =>
    Fintype.card (R.Reg × WordIdx R.letterDim ([V.base ci.1] ++ W.wword (Us ci.2)))
  refine ⟨D₀, B₀, Dci * sDen (recPres L) * Dc * sDen (recPres L) * Dp * sDen (recPres L),
    S₀ * ((recPres L).dimension * (recPres L).dimension * (Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg *
      ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension * Bci *
        sNum (recPres L)) * Bc * sNum (recPres L))))) * Bp * sNum (recPres L)),
    hD₀, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDci (sDen_pos _)) hDc) (sDen_pos _)) hDp)
      (sDen_pos _), fun Lw i => ?_⟩
  induction Lw with
  | nil => simpa only [List.length_nil, pow_zero, mul_one] using h₀ i
  | cons c Lw ih =>
    -- the two factors of the cabling at the first piece
    have h₁ := matBound_oid_otensor (laws := laws) [V.base c] (W.rpassWord rd₀ Lw (Us i)) ih (hc c) (hci c)
    have h₂ := matBound_ocast (laws := laws) (List.append_assoc _ _ _) (List.append_assoc _ _ _) _
      (matBound_otensor_oid (laws := laws) (W.rpass rd₀ c (Us i)) (Lw.map V.base) (hp (c, i)))
    have hs₂ := (colSparse_ocast (laws := laws) (List.append_assoc _ _ _) (List.append_assoc _ _ _) _
      (colSparse_atUnit_otensor_oid (laws := laws) (W.rpass rd₀ c (Us i)) (Lw.map V.base))).mono (hS₀ (c, i))
    have hprod := h₁.mul_colSparse h₂ hs₂
    rw [← atUnit_compNode] at hprod
    have hpass := matBound_atUnit_heq (by simp) (by simp) (heq_rpassWord_cons (W := W) rd₀ c Lw (Us i)) hprod
    have hY := hY₀ c
    refine hpass.of_eq_le (by rw [List.length_cons]; ring) ?_
    calc _ ≤ S₀ * ((recPres L).dimension * (recPres L).dimension * (Y₀ * (Fintype.card R.Reg *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
            (recPres L).dimension * Bci * (B₀ * (S₀ * ((recPres L).dimension * (recPres L).dimension *
              (Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
                ((recPres L).dimension * (recPres L).dimension * Bci * sNum (recPres L)) * Bc *
                  sNum (recPres L))))) * Bp * sNum (recPres L))) ^ Lw.length) * sNum (recPres L)) * Bc *
                    sNum (recPres L))))) * Bp * sNum (recPres L)) := by
          gcongr
      _ = _ := by rw [List.length_cons]; ring

/-- **The restricted passage of the opened action of moving wires at the whole lifts has a coordinate bound geometric
in the length of the receiving word** (Theorem 15.20): it is the passage through the reader word
after the range projection
of the moving word (`phaseWire_rpass`), bounded and column-sparse when tensored with the identity of the word. -/
theorem exists_phaseWire_rpass_geom (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (snake : R.Snake) :
    ∃ D₀ B₀ α β : ℕ, 0 < D₀ ∧ 0 < α ∧ ∀ (ν : List (Fin V.pieces)) (a : Fin V.pieces),
      MatBound (recPres L) (D₀ * α ^ ν.length) (B₀ * β ^ ν.length)
        (atUnit (R.regAlgebra laws) ((phaseWire V Ch c₀).rpass ν [a])) := by
  obtain ⟨D₁, B₁, α, β, hD₁, hα, h⟩ :=
    exists_rpassWord_geom (W := W) (V := V) (rd₀ := rd₀) fun a : Fin V.pieces => [a].map Ch.ty
  obtain ⟨Dq, Bq, hDq, hq⟩ := exists_matBound_sigma (L := L)
    fun a : Fin V.pieces => atUnit (R.regAlgebra laws) (W.projWord ([a].map Ch.ty))
  obtain ⟨S₀, hS₀⟩ := exists_bound_of_fintype fun a : Fin V.pieces =>
    Fintype.card (R.Reg × WordIdx R.letterDim (W.wword ([a].map Ch.ty)))
  refine ⟨D₁ * Dq * sDen (recPres L), S₀ * ((recPres L).dimension * (recPres L).dimension * B₁ * Bq * sNum (recPres L)),
    α, β, Nat.mul_pos (Nat.mul_pos hD₁ hDq) (sDen_pos _), hα, fun ν a => ?_⟩
  rw [phaseWire_rpass hW hC hrb snake ν [a]]
  have hst := matBound_otensor_oid (laws := laws) (W.projWord ([a].map Ch.ty)) (ν.map V.base) (hq a)
  have hss := (colSparse_atUnit_otensor_oid (laws := laws) (W.projWord ([a].map Ch.ty)) (ν.map V.base)).mono (hS₀ a)
  have hprod := (h ν a).mul_colSparse hst hss
  rw [← atUnit_compNode] at hprod
  exact hprod.of_eq_le (by ring) (le_of_eq (by ring))

/-- **The passage coefficients of a letter family at the whole lifts are geometric in the length of the word**
(Theorem 15.20). -/
theorem exists_phaseWire_sPi_geom (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (snake : R.Snake) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → (phaseAction V Ch c₀).St [b]) :
    ∃ E F γ δ : ℕ, 0 < E ∧ 0 < γ ∧ ∀ (U : List (Fin V.pieces)) (b : Fin V.pieces) (k g : Fin d),
      MatBound (recPres L) (E * γ ^ U.length) (F * δ ^ U.length) ((phaseWire V Ch c₀).sPi xs U b k g) := by
  obtain ⟨D₀, B₀, α, β, hD₀, hα, hN⟩ := exists_phaseWire_rpass_geom (c₀ := c₀) hW hC hrb snake
  exact (phaseWire V Ch c₀).exists_sPi_geom hD₀ hα hN xs

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
