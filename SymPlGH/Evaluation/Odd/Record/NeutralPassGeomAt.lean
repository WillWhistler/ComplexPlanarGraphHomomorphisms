module

public import SymPlGH.Evaluation.Odd.Record.NeutralReceiverAt
public import SymPlGH.Evaluation.Odd.Record.PassHeights

/-!
# The coordinate bounds of the neutral passage coefficients

Lemma 15.24 (the passage coefficients: `p(g_k ⊗_R v) = ∑_l Π_{lk}(v) ⊗_R g'_l`); every
saved matrix element of a test, comparison, restricted passage, action, inclusion, generator product or
projected input is an ambient contraction between such columns, with polynomially many bounded maps and
projectors (Theorem 15.20 and the proof of Lemma 15.24).

At a member `C` of the phase calculation reading every piece:

* `PhaseComp.splitSymm_cons`: **the symmetry carrying a letter past `c ν`** on split words is the symmetry past `c`
  beside the identity of `ν`, then the identity of `c` beside the symmetry past `ν`; the identity of `ν` is absorbed by
  the symmetry past `ν`, which leaves the plain identity of the neutral word of `ν` (`PhaseComp.splitSymm_cons_oid`);
* `PhaseComp.exists_splitSymm_geom`: hence **the symmetry carrying a letter past a word has a coordinate bound geometric
  in the length of the word**: at each letter of the word the bound is multiplied by fixed factors;
* `PhaseComp.nPass_eq_oid`: the passage of a letter element is the symmetry after the element beside the plain identity
  of the word, and `PhaseComp.exists_nPi_geom`: **the passage coefficients of a letter family of open-end elements are
  geometric in the length of the word**.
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

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The symmetry past a word, letter by letter -/

/-- Reassociation of the neutral words of `[a] ++ ([c] ++ ν)`. -/
theorem nw_cons_src (a c : Fin V.pieces) (ν : List (Fin V.pieces)) :
    A.nw [a] ++ A.nw ([c] ++ ν) = (A.nw [a] ++ A.nw [c]) ++ A.nw ν := by
  rw [A.nw_append, List.append_assoc]

/-- Reassociation of the neutral words of `([c] ++ ν) ++ [a]`. -/
theorem nw_cons_tgt (a c : Fin V.pieces) (ν : List (Fin V.pieces)) :
    A.nw ([c] ++ ν) ++ A.nw [a] = A.nw [c] ++ (A.nw ν ++ A.nw [a]) := by
  rw [A.nw_append, List.append_assoc]

/-- **The symmetry carrying a letter past `c ν` on split words**: past `c` beside the identity of `ν`, then the
identity of `c` beside the symmetry past `ν`. -/
theorem splitSymm_cons (a c : Fin V.pieces) (ν : List (Fin V.pieces)) (ha : C.LiveWord [a]) (hc : C.LiveWord [c])
    (hν : C.LiveWord ν) :
    ocast R (nw_cons_src a c ν) (nw_cons_tgt a c ν) (splitSymm C [a] ([c] ++ ν)) =
      ocomp laws (otensor laws (NMor.id C [c]).1 (splitSymm C [a] ν))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (splitSymm C [a] [c]) (NMor.id C ν).1)) := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans ?_)
  rw [moveBlock_append [a] [c] ν ha hc hν]
  refine (NMor.heq_castTgt _ _).trans ?_
  refine heq_ocomp (by simp only [A.nw_append, List.append_assoc]) (by simp only [A.nw_append])
    (by simp only [A.nw_append]) ?_ ?_
  · refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor rfl rfl (A.nw_append [a] ν) (A.nw_append ν [a]) HEq.rfl (heq_ocast _ _ _).symm
  · refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (NMor.heq_castTgt _ _).trans ((NMor.heq_castSrc _ _).trans ?_)
    refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor (A.nw_append [a] [c]) (A.nw_append [c] [a]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **The identity of `ν` beside the symmetry past `c` is absorbed by the symmetry past `ν`**, on a word of read
pieces: only the plain identity of the neutral word of `ν` remains. -/
theorem splitSymm_cons_oid (hA : A.Laws) (a c : Fin V.pieces) (ν : List (Fin V.pieces))
    (haν : C.LiveWord ([a] ++ ν)) :
    ocomp laws (otensor laws (NMor.id C [c]).1 (splitSymm C [a] ν))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (splitSymm C [a] [c]) (NMor.id C ν).1)) =
      ocomp laws (otensor laws (NMor.id C [c]).1 (splitSymm C [a] ν))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (splitSymm C [a] [c]) (oid laws (A.nw ν)))) := by
  have hσ := obimod_splitSymm (C := C) [a] [c]
  have hσν := obimod_splitSymm (C := C) [a] ν
  have hP := C.actual_bimodule _ (NMor.id C ν).2
  -- the identity of `ν` moved before the symmetry past `c`
  have e1 : otensor laws (splitSymm C [a] [c]) (NMor.id C ν).1 =
      ocomp laws (otensor laws (oid laws (A.nw [c] ++ A.nw [a])) (NMor.id C ν).1)
        (otensor laws (splitSymm C [a] [c]) (oid laws (A.nw ν))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hσ hP, ocomp_oid_left laws _ hσ.1, ocomp_oid_right]
  -- regrouped beside `c` and `a`
  have e2 : ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (oid laws (A.nw [c] ++ A.nw [a])) (NMor.id C ν).1) =
      otensor laws (oid laws (A.nw [c])) (otensor laws (oid laws (A.nw [a])) (NMor.id C ν).1) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    rw [← otensor_oid_oid]
    exact heq_otensor_assoc _ _ _
  -- the symmetry past `ν` absorbs it
  have e3 : ocomp laws (splitSymm C [a] ν) (otensor laws (oid laws (A.nw [a])) (NMor.id C ν).1) =
      splitSymm C [a] ν :=
    actual_ocomp_oid_otensor_id hA haν (NMor.moveBlock C [a] ν).2 (A.nw_append ν [a])
  rw [e1, ocast_ocomp laws rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _), e2, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hσν, ocomp_oid_right, e3]

/-- **The symmetry carrying a letter past a word has a coordinate bound geometric in the length of the word**
(Theorem 15.20), at a member reading every piece: at each letter `c` of the word, the identity of
`c` beside the symmetry
past the rest multiplies the bound by the passage matrices of `c`, and the identity of `c` and the symmetry past `c`,
each beside a plain identity, are bounded and column-sparse. -/
theorem exists_splitSymm_geom (hA : A.Laws) (hlive : ∀ p, C.Live p) :
    ∃ D₀ B₀ α β : ℕ, 0 < D₀ ∧ 0 < α ∧ ∀ (ν : List (Fin V.pieces)) (a : Fin V.pieces),
      MatBound (recPres L) (D₀ * α ^ ν.length) (B₀ * β ^ ν.length)
        (atUnit (R.regAlgebra laws) (splitSymm C [a] ν)) := by
  have hlw : ∀ U : List (Fin V.pieces), C.LiveWord U := fun U p _ => hlive p
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_sigma (L := L)
    fun a : Fin V.pieces => atUnit (R.regAlgebra laws) (splitSymm C [a] [])
  obtain ⟨Dp, Bp, hDp, hp⟩ := exists_matBound_sigma (L := L)
    fun c : Fin V.pieces => atUnit (R.regAlgebra laws) (NMor.id C [c]).1
  obtain ⟨Ds, Bs, hDs, hs⟩ := exists_matBound_sigma (L := L)
    fun ac : Fin V.pieces × Fin V.pieces => atUnit (R.regAlgebra laws) (splitSymm C [ac.1] [ac.2])
  obtain ⟨Dc, Bc, hDc, hc⟩ := exists_matBound_sigma (L := L)
    fun c : Fin V.pieces => (wordPassage (R.refPassage laws) (A.nw [c])).c
  obtain ⟨Dci, Bci, hDci, hci⟩ := exists_matBound_sigma (L := L)
    fun c : Fin V.pieces => (wordPassage (R.refPassage laws) (A.nw [c])).cinv
  obtain ⟨Y₀, hY₀⟩ := exists_bound_of_fintype fun c : Fin V.pieces => Fintype.card (WordIdx R.letterDim (A.nw [c]))
  obtain ⟨S₁, hS₁⟩ := exists_bound_of_fintype fun c : Fin V.pieces =>
    Fintype.card (R.Reg × WordIdx R.letterDim (A.nw [c]))
  obtain ⟨S₂, hS₂⟩ := exists_bound_of_fintype fun ac : Fin V.pieces × Fin V.pieces =>
    Fintype.card (R.Reg × WordIdx R.letterDim (A.nw [ac.2] ++ A.nw [ac.1]))
  refine ⟨D₀, B₀,
    Dci * sDen (recPres L) * Dc * sDen (recPres L) * Dp * sDen (recPres L) * Ds * sDen (recPres L),
    S₂ * ((recPres L).dimension * (recPres L).dimension * (S₁ * ((recPres L).dimension * (recPres L).dimension *
      (Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        ((recPres L).dimension * (recPres L).dimension * Bci * sNum (recPres L)) * Bc * sNum (recPres L))))) * Bp *
          sNum (recPres L))) * Bs * sNum (recPres L)),
    hD₀, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDci (sDen_pos _))
      hDc) (sDen_pos _)) hDp) (sDen_pos _)) hDs) (sDen_pos _), fun ν a => ?_⟩
  induction ν with
  | nil => simpa only [List.length_nil, pow_zero, mul_one] using h₀ a
  | cons c ν ih =>
    have hPc := C.actual_bimodule _ (NMor.id C [c]).2
    have hσν := obimod_splitSymm (C := C) [a] ν
    -- the identity of `c` beside the symmetry past `ν`, split off the identity of `c`
    have hX : otensor laws (NMor.id C [c]).1 (splitSymm C [a] ν) =
        ocomp laws (otensor laws (oid laws (A.nw [c])) (splitSymm C [a] ν))
          (otensor laws (NMor.id C [c]).1 (oid laws (A.nw [a] ++ A.nw ν))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hPc hσν, ocomp_oid_left laws _ hPc.1, ocomp_oid_right]
    have hΦ : ocast R (nw_cons_src a c ν) (nw_cons_tgt a c ν) (splitSymm C [a] ([c] ++ ν)) =
        ocomp laws (ocomp laws (otensor laws (oid laws (A.nw [c])) (splitSymm C [a] ν))
          (otensor laws (NMor.id C [c]).1 (oid laws (A.nw [a] ++ A.nw ν))))
          (ocast R rfl (List.append_assoc _ _ _) (otensor laws (splitSymm C [a] [c]) (oid laws (A.nw ν)))) := by
      rw [splitSymm_cons a c ν (hlw _) (hlw _) (hlw _), splitSymm_cons_oid hA a c ν (hlw _), hX]
    -- the three factors
    have h₁ := matBound_oid_otensor (laws := laws) (A.nw [c]) (splitSymm C [a] ν) ih (hc c) (hci c)
    have h₂ := matBound_otensor_oid (laws := laws) (NMor.id C [c]).1 (A.nw [a] ++ A.nw ν) (hp c)
    have hs₂ := (colSparse_atUnit_otensor_oid (laws := laws) (NMor.id C [c]).1 (A.nw [a] ++ A.nw ν)).mono (hS₁ c)
    have h₃ := matBound_ocast (laws := laws) rfl (List.append_assoc _ _ _) _
      (matBound_otensor_oid (laws := laws) (splitSymm C [a] [c]) (A.nw ν) (hs (a, c)))
    have hs₃ := (colSparse_ocast (laws := laws) rfl (List.append_assoc _ _ _) _
      (colSparse_atUnit_otensor_oid (laws := laws) (splitSymm C [a] [c]) (A.nw ν))).mono (hS₂ (a, c))
    have hprod := (h₁.mul_colSparse h₂ hs₂).mul_colSparse h₃ hs₃
    rw [← atUnit_compNode, ← atUnit_compNode] at hprod
    have hpass := matBound_atUnit_heq (nw_cons_src a c ν) (nw_cons_tgt a c ν)
      ((heq_ocast _ _ (splitSymm C [a] ([c] ++ ν))).symm.trans (heq_of_eq hΦ)) hprod
    have hY := hY₀ c
    refine hpass.of_eq_le (by rw [List.length_cons]; ring) ?_
    calc _ ≤ S₂ * ((recPres L).dimension * (recPres L).dimension * (S₁ * ((recPres L).dimension *
          (recPres L).dimension * (Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension *
            (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension * Bci *
              (B₀ * (S₂ * ((recPres L).dimension * (recPres L).dimension * (S₁ * ((recPres L).dimension *
                (recPres L).dimension * (Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg *
                  ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension *
                    Bci * sNum (recPres L)) * Bc * sNum (recPres L))))) * Bp * sNum (recPres L))) * Bs *
                      sNum (recPres L))) ^ ν.length) * sNum (recPres L)) * Bc * sNum (recPres L))))) * Bp *
                        sNum (recPres L))) * Bs * sNum (recPres L)) := by
          gcongr
      _ = _ := by rw [List.length_cons]; ring

/-! ## The passage coefficients of a letter family -/

/-- **The passage of a letter element is the symmetry after the element beside the plain identity of the word**: the
symmetry absorbs the identity of the word, on a word of read pieces. -/
theorem nPass_eq_oid (hA : A.Laws) (ν : List (Fin V.pieces)) (a : Fin V.pieces) (haν : C.LiveWord ([a] ++ ν))
    {x : A.St [a]} (hx : A.IsOE [a] x) :
    nPass C ν a x = ocomp laws (splitSymm C [a] ν) (otensor laws (stCol x) (oid laws (A.nw ν))) := by
  have hP := C.actual_bimodule _ (NMor.id C ν).2
  have e : otensor laws (stCol x) (NMor.id C ν).1 =
      ocomp laws (otensor laws (oid laws (A.nw [a])) (NMor.id C ν).1) (otensor laws (stCol x) (oid laws (A.nw ν))) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_stCol hx) hP.2.1, ocomp_oid_left laws _ (leftLinear_stCol hx),
      ocomp_oid_right]
  have e3 : ocomp laws (splitSymm C [a] ν) (otensor laws (oid laws (A.nw [a])) (NMor.id C ν).1) =
      splitSymm C [a] ν :=
    actual_ocomp_oid_otensor_id hA haν (NMor.moveBlock C [a] ν).2 (A.nw_append ν [a])
  rw [nPass_eq, e, ocomp_assoc, e3]

/-- **The passage coefficients of a letter family of open-end elements are geometric in the length of the word**
(Theorem 15.20), at a member reading every piece: at the frames the symmetry past the word after the
letter element beside
the plain identity of the word, zero beyond the frames. -/
theorem exists_nPi_geom (hA : A.Laws) (hlive : ∀ p, C.Live p) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (hxs : ∀ b g, A.IsOE [b] (xs b g)) :
    ∃ E F γ δ : ℕ, 0 < E ∧ 0 < γ ∧ ∀ (U : List (Fin V.pieces)) (b : Fin V.pieces) (k g : Fin d),
      MatBound (recPres L) (E * γ ^ U.length) (F * δ ^ U.length) (nPi C xs U b k g) := by
  obtain ⟨D₀, B₀, α, β, hD₀, hα, hN⟩ := exists_splitSymm_geom (C := C) hA hlive
  obtain ⟨Dg, Bg, hDg, hg⟩ := exists_matBound_sigma (L := L)
    fun bg : Fin V.pieces × Fin d => atUnit (R.regAlgebra laws) (stCol (xs bg.1 bg.2))
  obtain ⟨S₀, hS₀⟩ := exists_bound_of_fintype fun b : Fin V.pieces =>
    Fintype.card (R.Reg × WordIdx R.letterDim (A.nw [b]))
  have hE : 0 < D₀ * Dg * sDen (recPres L) := Nat.mul_pos (Nat.mul_pos hD₀ hDg) (sDen_pos _)
  refine ⟨D₀ * Dg * sDen (recPres L), S₀ * ((recPres L).dimension * (recPres L).dimension * B₀ * Bg * sNum (recPres L)),
    α, β, hE, hα, fun U b k g => ?_⟩
  have hpos : 0 < D₀ * Dg * sDen (recPres L) * α ^ U.length := Nat.mul_pos hE (pow_pos hα _)
  unfold nPi
  split
  · have hst := matBound_otensor_oid (laws := laws) (stCol (xs b g)) (A.nw U) (hg (b, g))
    have hss := (colSparse_atUnit_otensor_oid (laws := laws) (stCol (xs b g)) (A.nw U)).mono (hS₀ b)
    have hprod := (hN U b).mul_colSparse hst hss
    rw [← atUnit_compNode] at hprod
    unfold passRows
    rw [nPass_eq_oid hA U b (fun p _ => hlive p) (hxs b g)]
    exact (hprod.submatrix _ _).of_eq_le (by ring) (le_of_eq (by ring))
  · exact ⟨hpos, fun _ _ => (recPres L).coordinateBound_zero _ _ hpos⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
